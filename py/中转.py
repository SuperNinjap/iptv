#!/usr/bin/env python3
"""
IPTV m3u 播放列表批量中转器
================================
解决两类问题：
  1. 源站播放 token 只有约 30 秒寿命 → 后台自动续期，播放器无感
  2. 整份 m3u 里几十上百个频道要同时处理 → 按需启动，不播就不续，省流量不惹源站

原理：
  把 m3u 里每个频道的原始地址（通常是 /play/live.php?...&extension=ts）改写成
  extension=m3u8，后台每 18 秒换一次 token、抢先下载切片、重拼成本地滚动 m3u8。
  播放器只读本地地址，因此能无限连续播放。

用法：
    python3 3.py                      # 直接跑，用内置远程列表
    python3 3.py 你的列表.m3u          # 用本地文件
    python3 3.py -p 8080 -o local.m3u  # 改端口/输出名
    cat 你的列表.m3u | python3 3.py -  # 从管道读

然后：
    · 本机播放：播放器打开 http://127.0.0.1:8080/playlist.m3u
    · 局域网/电视盒子：http://<电脑IP>:8080/playlist.m3u

代理（部分频道切片被墙时用）：
    python3 3.py -x http://127.0.0.1:7890
    默认分类「美国探险 / HBO / 美国剧场 / 海曼剧场 / 美国电影」的频道直接走代理；
    其余频道优先直连，直连 18 秒走不通自动切代理并记忆该 host 10 分钟。

参数：
    src         列表来源：本地路径 / http(s) 地址 / - (stdin)，不填用内置远程列表
    -p/--port   本地端口，默认 8080
    -o/--out    生成到本地的 m3u 文件名
    -u/--ua     请求用的 User-Agent，默认 MAG 机顶盒 UA
    -i/--idle   每个频道停看多少秒后停止缓存并删除切片目录，默认 90
    --single    只缓存当前在看的那个频道（默认关闭：多台设备看不同频道可同时缓存）
    --max-channels 同时缓存频道数上限，0=不限制（默认 0）
    -f/--filter 只处理名字包含该关键字的频道
    -s/--segdir 切片缓存目录
    -w/--window 保留切片数，每片约 10 秒
    -r/--reload 每隔多少分钟重新拉取远程列表，0 表示只拉一次，默认 30
    -x/--proxy        HTTP 代理，如 http://127.0.0.1:7890
    --proxy-hosts     逗号分隔 host 关键词，如 googlevideo.com,youtube.com
    --proxy-keywords  逗号分隔分类/频道关键词，默认「美国探险,HBO,美国剧场,海曼剧场,美国电影」
    --direct-timeout  直连尝试超时秒数，超时自动切代理，默认 18
    --no-proxy-fallback  直连失败不自动回退代理

清单保持原版行为：30 片滚动窗口 + #EXT-X-PLAYLIST-TYPE:EVENT + 固定
TARGETDURATION:14 + 整片预下载后再写进清单——这几项是原版播着不卡的根，
一个字都没动。
"""

import argparse
import http.server
import os
import re
import shutil
import socketserver
import sys
import threading
import time
import urllib.error
import urllib.request
from collections import OrderedDict
from urllib.parse import urljoin

MAG_UA = ("Mozilla/5.0 (QtEmbedded; U; Linux; C) AppleWebKit/533.3 "
          "(KHTML, like Gecko) MAG200 stbapp ver: 2 rev: 250 Safari/533.3")

REFRESH_INTERVAL = 18      # token 活约 30s，18s 换一次才安全
WINDOW = 30                # 本地保留切片数（每片约 10s）

# ---- 按需缓存相关 ----
SINGLE_ACTIVE = False      # False=多台设备看不同频道可同时缓存；--single 开启只缓存一个
SWITCH_GRACE = 5.0         # --single 模式下切台后给旧频道几秒宽限再清盘
MAX_CHANNELS = 0           # 同时缓存频道数上限，0=不限制
IDLE_GRACE = 15.0          # 超过这么多秒没人请求，才算"闲着的台"
FIRST_SEG_WAIT = 2.0       # 首次请求清单时最多等首片多久

# ---- 代理相关 ----
PROXY = None               # "http://host:port"；None=不启用
PROXY_HOSTS = []           # host 白名单（子串/后缀），命中走代理
# 默认：这几个分类的所有频道直接走代理（不尝试直连）
PROXY_KW = ["美国探险", "HBO剧场", "美国剧场", "海曼剧场", "美国电影","美国体育"]
PROXY_FALLBACK = True      # 直连连不上自动用代理重试
DIRECT_TIMEOUT = 18        # 直连尝试超时秒数，超时/失败即切代理
_opener_cache = {}
_PROXY_OK = {}             # host -> 到期时间戳（直连失败后记忆一段时间）

# 默认放在脚本同级目录，避免 /tmp 容量不足
SEG_ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "segs")

DEFAULT_PLAYLIST = (
    "https://ghfast.top/https://raw.githubusercontent.com/SuperNinjap/iptv/main/USA.m3u"
)
CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".playlist_cache.m3u")


def log(*a):
    print(time.strftime("[%H:%M:%S]"), *a, flush=True)


# ---------------------------------------------------------------- 代理工具
class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _host_of(url):
    m = re.match(r"^https?://([^/]+)", url or "")
    return (m.group(1) if m else "").split(":")[0].lower()


def _host_hit(host):
    for pat in PROXY_HOSTS:
        p = pat.lower().lstrip(".")
        if host == p or host.endswith("." + p) or p in host:
            return True
    return False


def _need_proxy(url, ch=None):
    """是否需要走代理。
       顺序：失败记忆 → host 白名单 → 分类/频道关键词。
       命中关键词（如「HBO」「美国剧场」）直接走代理，不尝试直连。
    """
    if not PROXY:
        return False
    h = _host_of(url)
    if _PROXY_OK.get(h, 0) > time.time():      # 之前直连失败过，直接走代理
        return True
    if _host_hit(h):
        return True
    if ch is not None and PROXY_KW:
        blob = (getattr(ch, "name", "") or "") + " " + (getattr(ch, "group", "") or "")
        for kw in PROXY_KW:
            if kw and kw in blob:
                return True
    return False


def _get_opener(use_proxy, no_redirect=False):
    key = (bool(use_proxy), bool(no_redirect))
    op = _opener_cache.get(key)
    if op is None:
        handlers = []
        if use_proxy and PROXY:
            handlers.append(urllib.request.ProxyHandler({"http": PROXY, "https": PROXY}))
        if no_redirect:
            handlers.append(_NoRedirect)
        op = urllib.request.build_opener(*handlers)
        _opener_cache[key] = op
    return op


def _open(url, headers, timeout, ch=None, no_redirect=False):
    """统一请求入口：
       - 命中 host 白名单 / 分类关键词 / 失败记忆 → 直接用代理，不试直连
       - 否则先直连，固定等 DIRECT_TIMEOUT 秒；连不上且允许回退 → 切代理并记忆 host
       - HTTP 状态错误（如 302/404）不触发回退，交给调用方处理
    """
    use_proxy = _need_proxy(url, ch)
    req = urllib.request.Request(url, headers=headers or {})
    if use_proxy:
        return _get_opener(True, no_redirect).open(req, timeout=timeout)
    if not (PROXY and PROXY_FALLBACK):
        # 没配代理或关闭回退：直连用完整 timeout，不缩短
        return _get_opener(False, no_redirect).open(req, timeout=timeout)
    # 直连固定等 DIRECT_TIMEOUT 秒，超时/连不上立即切代理
    try:
        return _get_opener(False, no_redirect).open(req, timeout=DIRECT_TIMEOUT)
    except urllib.error.HTTPError:
        raise
    except Exception as e:
        log(f"直连 {DIRECT_TIMEOUT}s 未连上({type(e).__name__})，切代理：{_host_of(url)}")
        req2 = urllib.request.Request(url, headers=headers or {})
        r = _get_opener(True, no_redirect).open(req2, timeout=timeout)
        _PROXY_OK[_host_of(url)] = time.time() + 600
        return r


# ---------------------------------------------------------------- 列表加载
def load_playlist(src, ua=MAG_UA, timeout=90):
    """从 本地文件 / http(s) URL / stdin 读取 m3u 文本，带缓存回退。"""
    if src == "-":
        log("从标准输入读取列表")
        return sys.stdin.read()

    if re.match(r"^https?://", src):
        log(f"从远程拉取列表：{src}")
        try:
            with _open(src, {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)",
                "Accept": "*/*",
            }, timeout) as r:
                data = r.read()
            text = data.decode("utf-8", "ignore")
            if "#EXTM3U" not in text[:2000].upper():
                raise ValueError("返回内容不像 m3u（缺少 #EXTM3U）")
            try:
                with open(CACHE_FILE, "w", encoding="utf-8") as f:
                    f.write(text)
            except OSError:
                pass
            log(f"拉取成功：{len(data)} 字节，已更新本地缓存")
            return text
        except Exception as e:
            log(f"远程拉取失败：{e}")
            if os.path.exists(CACHE_FILE):
                log(f"回退使用本地缓存 {CACHE_FILE}")
                with open(CACHE_FILE, encoding="utf-8", errors="ignore") as f:
                    return f.read()
            raise

    log(f"读取本地文件：{src}")
    if not os.path.exists(src):
        raise FileNotFoundError(
            f"找不到列表文件 {src!r}。"
            f"提示：不填参数会用内置远程列表；"
            f"手机上若 App 传参丢了 -p，纯数字会被自动当端口处理"
        )
    with open(src, encoding="utf-8", errors="ignore") as f:
        return f.read()


# ---------------------------------------------------------------- m3u 解析
def parse_m3u(text):
    """返回 [(title, group, logo, url), ...]"""
    chans = []
    meta = {}
    title = ""
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("#EXTINF"):
            attrs = dict(re.findall(r'([\w-]+)="([^"]*)"', line))
            meta = {
                "group": attrs.get("group-title", ""),
                "logo": attrs.get("tvg-logo", ""),
                "name": attrs.get("tvg-name", ""),
            }
            title = line.split(",", 1)[-1].strip() if "," in line else meta["name"]
        elif line.startswith("#"):
            continue
        else:
            if title or meta:
                chans.append((title or meta.get("name", "") or f"频道{len(chans)+1}",
                              meta.get("group", ""), meta.get("logo", ""), line))
                title, meta = "", {}
            else:
                chans.append((f"频道{len(chans)+1}", "", "", line))
    return chans


# ---------------------------------------------------------------- 单频道中转
class ChannelRelay:
    def __init__(self, idx, name, group, logo, url, ua):
        self.idx = idx
        self.name = name
        self.group = group
        self.logo = logo
        self.ua = ua
        self.entry = self._to_m3u8(url)
        self.segs = OrderedDict()
        self.lock = threading.Lock()
        self.running = False
        self.last_touch = time.time()
        self.fail = 0
        self.seg_dir = os.path.join(SEG_ROOT, str(idx))
        self.gen = 0
        self.start_lock = threading.Lock()
        self.stop_at = 0.0

    @staticmethod
    def _to_m3u8(u):
        if "extension=" in u:
            return re.sub(r"extension=\w*", "extension=m3u8", u)
        if ".m3u8" in u:
            return u
        sep = "&" if "?" in u else "?"
        return u + sep + "extension=m3u8"

    def touch(self):
        self.last_touch = time.time()
        if not SINGLE_ACTIVE:
            self.stop_at = 0.0

    def start(self):
        with self.start_lock:
            if self.running:
                return
            self.gen += 1
            g = self.gen
            self.running = True
            self.fail = 0
            self.last_touch = time.time()
            threading.Thread(target=self.refresher, args=(g,), daemon=True).start()
            threading.Thread(target=self.downloader, args=(g,), daemon=True).start()

    def stop(self, purge=True):
        self.running = False
        self.gen += 1
        self.stop_at = 0.0
        with self.lock:
            self.segs.clear()
        if purge:
            self.purge()
        log(f"[{self.idx}]{self.name} 已停止缓存" + ("，缓存目录已删除" if purge else ""))

    def purge(self):
        try:
            if os.path.isdir(self.seg_dir):
                shutil.rmtree(self.seg_dir, ignore_errors=True)
        except Exception:
            pass

    def cache_bytes(self):
        total = 0
        try:
            for n in os.listdir(self.seg_dir):
                try:
                    total += os.path.getsize(os.path.join(self.seg_dir, n))
                except OSError:
                    pass
        except OSError:
            pass
        return total

    def has_ready(self):
        with self.lock:
            return any(i["local"] for i in self.segs.values())

    def wait_first(self, timeout=FIRST_SEG_WAIT):
        end = time.time() + timeout
        while time.time() < end:
            if self.has_ready():
                return True
            if not self.running:
                break
            time.sleep(0.2)
        return self.has_ready()

    def _playlist_url(self):
        # 不跟随跳转，自己读 Location；没有跳转就用原地址。
        try:
            with _open(self.entry, {"User-Agent": self.ua}, 20,
                       ch=self, no_redirect=True) as r:
                loc = r.headers.get("Location")
                return urljoin(self.entry, loc) if loc else self.entry
        except urllib.error.HTTPError as e:
            loc = e.headers.get("Location") if e.headers else None
            if loc:
                return urljoin(self.entry, loc)
            return f"__ERR_{e.code}"
        except Exception as e:
            return f"__ERR_{type(e).__name__}"

    def _parse(self, text, base):
        m = re.search(r"#EXT-X-MEDIA-SEQUENCE:(\d+)", text)
        bseq = int(m.group(1)) if m else 0
        out, dur, i = [], 10.0, 0
        for line in text.splitlines():
            line = line.strip()
            if line.startswith("#EXTINF:"):
                try:
                    dur = float(line.split(":")[1].split(",")[0])
                except Exception:
                    dur = 10.0
            elif line and not line.startswith("#") and ".ts" in line:
                url = line if line.startswith("http") else urljoin(base, line)
                mm = re.search(r"_(\d+)\.ts", line)
                out.append((int(mm.group(1)) if mm else bseq + i, url, dur))
                i += 1
        return out

    def refresher(self, g):
        while self.running and self.gen == g:
            pl = self._playlist_url()
            if pl and not pl.startswith("__ERR"):
                try:
                    with _open(pl, {"User-Agent": self.ua}, 15, ch=self) as r:
                        text = r.read().decode("utf-8", "ignore")
                    items = self._parse(text, pl)
                    with self.lock:
                        new = 0
                        for seq, url, dur in items:
                            old = self.segs.get(seq)
                            if old is None:
                                self.segs[seq] = {"url": url, "dur": dur,
                                                  "local": None, "tries": 0}
                                new += 1
                            elif old["local"] is None and old["url"] != url:
                                # 同一 seq 的 URL 变新（token 轮换），重置重试次数
                                old["url"] = url
                                old["tries"] = 0
                        while len(self.segs) > WINDOW + 5:
                            old_seq, info = self.segs.popitem(last=False)
                            lp = info.get("local")
                            if lp and os.path.exists(lp):
                                try:
                                    os.remove(lp)
                                except OSError:
                                    pass
                    self.fail = 0
                    log(f"[{self.idx}]{self.name} 续期OK 新增{new} 池{len(self.segs)}")
                except Exception as e:
                    self.fail += 1
                    log(f"[{self.idx}]{self.name} 拉列表失败 {e}")
            else:
                self.fail += 1
                log(f"[{self.idx}]{self.name} 取token失败 {pl}")
                if self.fail >= 3:
                    log(f"[{self.idx}]{self.name} 连续失败，暂停 30s")
                    for _ in range(30):
                        if not self.running or self.gen != g:
                            return
                        time.sleep(1)

            if time.time() - self.last_touch > IDLE_SEC:
                log(f"[{self.idx}]{self.name} 停看超过 {IDLE_SEC} 秒，停止缓存并删除切片目录")
                self.stop()
                return

            for _ in range(int(REFRESH_INTERVAL)):
                if not self.running or self.gen != g:
                    return
                if self.stop_at and time.time() >= self.stop_at:
                    log(f"[{self.idx}]{self.name} 已切到其它频道，停止缓存并删除切片目录")
                    self.stop()
                    return
                if time.time() - self.last_touch > IDLE_SEC:
                    log(f"[{self.idx}]{self.name} 停看超过 {IDLE_SEC} 秒，停止缓存并删除切片目录")
                    self.stop()
                    return
                time.sleep(1)

    def downloader(self, g):
        os.makedirs(self.seg_dir, exist_ok=True)
        while self.running and self.gen == g:
            todo = []
            with self.lock:
                for s, i in self.segs.items():
                    if i["local"] is None and i.get("tries", 0) < SEG_FAIL_MAX:
                        todo.append((s, i["url"]))
            for s, u in todo:
                if not self.running or self.gen != g:
                    break
                p = os.path.join(self.seg_dir, f"{s}.ts")
                tmp = p + ".part"
                try:
                    with _open(u, {"User-Agent": self.ua}, 25, ch=self) as r, \
                            open(tmp, "wb") as f:
                        shutil.copyfileobj(r, f)
                    size = os.path.getsize(tmp) if os.path.exists(tmp) else 0
                    if size > 1000:
                        os.replace(tmp, p)
                        with self.lock:
                            if s in self.segs:
                                self.segs[s]["local"] = p
                            else:
                                # 下载期间已被 refresher 淘汰，删孤儿文件
                                try:
                                    os.remove(p)
                                except OSError:
                                    pass
                    else:
                        try:
                            os.remove(tmp)
                        except OSError:
                            pass
                except Exception:
                    try:
                        if os.path.exists(tmp):
                            os.remove(tmp)
                    except OSError:
                        pass
                    with self.lock:
                        it = self.segs.get(s)
                        if it is not None:
                            it["tries"] = it.get("tries", 0) + 1
            time.sleep(1.5)
        if not self.running:
            self.purge()

    def build_m3u8(self):
        with self.lock:
            ready = sorted([(s, i) for s, i in self.segs.items() if i["local"]])
        if not ready:
            return ("#EXTM3U\n#EXT-X-VERSION:3\n#EXT-X-TARGETDURATION:14\n"
                    "#EXT-X-MEDIA-SEQUENCE:0\n#EXT-X-PLAYLIST-TYPE:EVENT\n")
        ready = ready[-WINDOW:]
        first = ready[0][0]
        out = ["#EXTM3U", "#EXT-X-VERSION:3", "#EXT-X-TARGETDURATION:14",
               f"#EXT-X-MEDIA-SEQUENCE:{first}", "#EXT-X-PLAYLIST-TYPE:EVENT"]
        prev = None
        for s, i in ready:
            if prev is not None and s != prev + 1:
                out.append("#EXT-X-DISCONTINUITY")
            out.append(f"#EXTINF:{i['dur']:.3f},")
            out.append(f"/ch/{self.idx}/seg/{s}.ts")
            prev = s
        return "\n".join(out) + "\n"


# ---------------------------------------------------------------- 管理
CHANS = {}
IDLE_SEC = 90
SEG_FAIL_MAX = 5
LOCK = threading.Lock()
TRIM_LOCK = threading.Lock()


def _mode_text():
    if SINGLE_ACTIVE:
        return "只缓存当前频道(--single)"
    if MAX_CHANNELS > 0:
        return f"多台设备同时缓存(上限{MAX_CHANNELS}个频道)"
    return "多台设备同时缓存(不限制频道数)"


def _stop_others(keep_idx):
    now = time.time()
    with LOCK:
        items = list(CHANS.items())
    n = 0
    for i, c in items:
        if i != keep_idx and c.running and not c.stop_at:
            c.stop_at = now + SWITCH_GRACE
            n += 1
    if n:
        log(f"切台：{n} 个其它频道将在 {SWITCH_GRACE:.0f} 秒后停止并清理缓存")


def _trim_channels(keep_idx):
    if MAX_CHANNELS <= 0:
        return
    with TRIM_LOCK:
        with LOCK:
            running = [(i, c) for i, c in CHANS.items() if c.running and i != keep_idx]
        over = len(running) + 1 - MAX_CHANNELS
        if over <= 0:
            return
        idle = [(i, c) for i, c in running if time.time() - c.last_touch > IDLE_GRACE]
        if not idle:
            return
        idle.sort(key=lambda kv: kv[1].last_touch)
        for i, c in idle[:over]:
            log(f"同时缓存超过上限 {MAX_CHANNELS}，停掉没人看的 #{i}{c.name}")
            c.stop()


def get_relay(idx, activate=True):
    """activate=True 表示播放器在播这个台（启动/续期）；False 只刷新空闲计时。"""
    with LOCK:
        ch = CHANS.get(idx)
    if not ch:
        return None
    ch.touch()
    if activate:
        ch.stop_at = 0.0
        if SINGLE_ACTIVE:
            _stop_others(idx)
        ch.start()
        if not SINGLE_ACTIVE:
            _trim_channels(idx)
    return ch


class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _send(self, body, ctype, headers=None):
        if isinstance(body, str):
            body = body.encode()
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def do_HEAD(self):
        path = self.path.split("?")[0]
        if path in ("/", "/playlist.m3u", "/playlist.m3u8"):
            self.send_response(200)
            self.send_header("Content-Type", "application/vnd.apple.mpegurl")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            return
        self.send_error(404)

    def do_GET(self):
        path = self.path.split("?")[0]
        # 总播放列表
        if path in ("/", "/playlist.m3u", "/playlist.m3u8"):
            with LOCK:
                snapshot = list(CHANS.items())
            lines = ["#EXTM3U"]
            host = self.headers.get("Host", "127.0.0.1")
            for idx, ch in snapshot:
                g = f' group-title="{ch.group}"' if ch.group else ""
                n = f' tvg-name="{ch.name}"' if ch.name else ""
                lines.append(f"#EXTINF:-1{n}{g},{ch.name}")
                lines.append(f"http://{host}/ch/{idx}/live.m3u8")
            return self._send("\n".join(lines) + "\n", "application/vnd.apple.mpegurl")
        # 单频道 m3u8
        m = re.match(r"^/ch/(\d+)/live\.m3u8$", path)
        if m:
            ch = get_relay(int(m.group(1)))
            if not ch:
                return self.send_error(404)
            if not ch.has_ready():
                ch.wait_first()
            return self._send(ch.build_m3u8(), "application/vnd.apple.mpegurl",
                              {"Cache-Control": "no-store, no-cache, must-revalidate"})
        # 切片
        m = re.match(r"^/ch/(\d+)/seg/(\d+)\.ts$", path)
        if m:
            idx, seq = int(m.group(1)), m.group(2)
            ch = get_relay(idx, activate=True)
            if ch is None:
                return self.send_error(404)
            p = os.path.join(SEG_ROOT, str(idx), f"{seq}.ts")
            if os.path.exists(p):
                with open(p, "rb") as f:
                    data = f.read()
                return self._send(data, "video/mp2t")
            return self.send_error(404)
        # 状态
        if path == "/status":
            with LOCK:
                snapshot = list(CHANS.items())
            running = [(i, c) for i, c in snapshot if c.running]
            total_mb = sum(c.cache_bytes() for _, c in running) / 1048576.0
            head = [f"频道总数: {len(snapshot)}   正在缓存: {len(running)}   "
                    f"缓存合计: {total_mb:.1f} MB   "
                    f"模式: {_mode_text()}"]
            rows = [f"#{i} {c.name} | 分组={c.group} | 切片池={len(c.segs)} | 失败={c.fail} | "
                    f"上次请求={int(time.time()-c.last_touch)}秒前 | "
                    f"缓存={c.cache_bytes()/1048576.0:.1f}MB"
                    for i, c in running]
            if not running:
                rows = [f"(当前没有频道在播放；播放器请求某个频道才会启动缓存，"
                        f"停看 {IDLE_SEC} 秒后自动删除缓存)"]
            return self._send("\n".join(head + [""] + rows), "text/plain; charset=utf-8")
        self.send_error(404)


def sanitize_args(ap):
    """兼容 Android App / 内嵌 Python 环境里不可靠的参数传递。"""
    raw = sys.argv[1:]
    if len(raw) == 1 and " " in raw[0]:
        log(f"参数被合并成一项 {raw[0]!r}，自动拆分")
        raw = raw[0].split()
    a = ap.parse_args(raw)

    if a.src and re.fullmatch(r"\d{2,5}", a.src.strip()):
        log(f"参数 {a.src!r} 是纯数字，判定为端口号（App 传参丢了 -p），按 -p {a.src} 处理")
        a.port = int(a.src)
        a.src = DEFAULT_PLAYLIST
    elif a.src and a.src.startswith("-"):
        log(f"参数 {a.src!r} 像选项而非列表来源，忽略并用内置列表")
        a.src = DEFAULT_PLAYLIST
    return a


def bind_server(port, handler):
    for p in range(port, port + 30):
        try:
            srv = socketserver.ThreadingTCPServer(("0.0.0.0", p), handler)
            if p != port:
                log(f"端口 {port} 被占用，改用 {p}")
            return srv, p
        except OSError:
            continue
    raise OSError(f"{port}~{port+29} 范围内端口全被占用")


def main():
    global IDLE_SEC, SEG_ROOT, WINDOW, SINGLE_ACTIVE, MAX_CHANNELS
    global PROXY, PROXY_HOSTS, PROXY_KW, PROXY_FALLBACK, DIRECT_TIMEOUT
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("src", nargs="?", default=DEFAULT_PLAYLIST,
                    help="m3u 来源：本地路径 / http(s) 地址 / - (stdin)；不填用内置远程列表")
    ap.add_argument("-p", "--port", type=int, default=8080)
    ap.add_argument("-o", "--out",
                    default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                         "local_playlist.m3u"),
                    help="生成的本地列表路径（默认脚本同目录）")
    ap.add_argument("-u", "--ua", default=MAG_UA)
    ap.add_argument("-i", "--idle", type=int, default=90,
                    help="每个频道停看多少秒后停缓存并删切片目录，默认 90")
    ap.add_argument("-f", "--filter", default="")
    ap.add_argument("-s", "--segdir", default=SEG_ROOT, help="切片缓存目录，注意留足空间")
    ap.add_argument("-w", "--window", type=int, default=WINDOW, help="保留切片数，每片约10秒")
    ap.add_argument("-r", "--reload", type=int, default=30,
                    help="每隔多少分钟重新拉取远程列表，0=只拉一次")
    ap.add_argument("--single", action="store_true",
                    help="只缓存当前在看的那个频道（默认关闭）")
    ap.add_argument("--max-channels", type=int, default=0,
                    help="同时缓存频道数上限，0=不限制（默认 0）")
    ap.add_argument("-x", "--proxy", default="",
                    help="HTTP 代理，如 http://127.0.0.1:7890")
    ap.add_argument("--proxy-hosts", default="",
                    help="逗号分隔 host 关键词，如 googlevideo.com,youtube.com")
    ap.add_argument("--proxy-keywords",
                    default="美国探险,HBO,美国剧场,海曼剧场,美国电影",
                    help="逗号分隔分类/频道关键词，命中直接走代理；"
                         "默认「美国探险,HBO,美国剧场,海曼剧场,美国电影」")
    ap.add_argument("--direct-timeout", type=int, default=18,
                    help="直连尝试超时秒数，超时自动切代理，默认 18")
    ap.add_argument("--no-proxy-fallback", action="store_true",
                    help="直连失败不自动回退代理")
    a = sanitize_args(ap)

    IDLE_SEC = a.idle
    SEG_ROOT = a.segdir
    WINDOW = a.window
    SINGLE_ACTIVE = bool(a.single)
    MAX_CHANNELS = max(0, int(a.max_channels or 0))
    PROXY = (a.proxy or "").strip() or None
    PROXY_HOSTS = [x.strip() for x in a.proxy_hosts.split(",") if x.strip()]
    PROXY_KW = [x.strip() for x in a.proxy_keywords.split(",") if x.strip()]
    PROXY_FALLBACK = not a.no_proxy_fallback
    DIRECT_TIMEOUT = max(1, int(a.direct_timeout or 18))

    os.makedirs(SEG_ROOT, exist_ok=True)
    try:
        for n in os.listdir(SEG_ROOT):
            d = os.path.join(SEG_ROOT, n)
            if os.path.isdir(d):
                shutil.rmtree(d, ignore_errors=True)
    except OSError:
        pass

    text = load_playlist(a.src, a.ua)
    chans = parse_m3u(text)
    if a.filter:
        chans = [c for c in chans if a.filter in c[0]]
    if not chans:
        log("没解析到任何频道，检查列表格式（要有 #EXTINF 行和地址行）")
        sys.exit(1)

    for i, (name, group, logo, url) in enumerate(chans, 1):
        CHANS[i] = ChannelRelay(i, name, group, logo, url, a.ua)
    log(f"解析到 {len(CHANS)} 个频道")
    log(f"模式: {_mode_text()}；每个频道单独计时，停看 {IDLE_SEC} 秒后删它的缓存")
    if PROXY:
        log(f"代理已启用：{PROXY}")
        if PROXY_KW:
            log(f"  直接走代理的分类/频道关键词：{','.join(PROXY_KW)}")
        if PROXY_HOSTS:
            log(f"  host 白名单：{','.join(PROXY_HOSTS)}")
        if PROXY_FALLBACK:
            log(f"  其余频道直连 {DIRECT_TIMEOUT}s 走不通自动切代理（记忆 host 10 分钟）")
        else:
            log(f"  其余频道直连 {DIRECT_TIMEOUT}s 走不通直接报错（未开启回退）")
    else:
        log("未配置代理（-x），所有频道直连")

    socketserver.ThreadingTCPServer.allow_reuse_address = True
    httpd, port = bind_server(a.port, Handler)
    httpd.daemon_threads = True

    write_local_playlist(a.out, port)
    log(f"本地播放列表已写出 → {a.out}")
    log(f"服务地址 → http://127.0.0.1:{port}/playlist.m3u")
    log(f"状态查看 → http://127.0.0.1:{port}/status")
    log(f"局域网访问 → http://<本机IP>:{port}/playlist.m3u")
    if a.src.startswith("http"):
        log(f"远程列表每 {a.reload} 分钟自动重拉（0=不重拉）")

    if a.reload > 0 and a.src.startswith("http"):
        threading.Thread(target=reload_loop,
                         args=(a.src, a.ua, a.reload, a.filter, a.out, port),
                         daemon=True).start()

    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        for c in CHANS.values():
            c.running = False
        log("已停止")


def write_local_playlist(path, port):
    with LOCK:
        snapshot = list(CHANS.items())
    with open(path, "w", encoding="utf-8") as f:
        f.write("#EXTM3U\n")
        for i, c in snapshot:
            g = f' group-title="{c.group}"' if c.group else ""
            lg = f' tvg-logo="{c.logo}"' if c.logo else ""
            f.write(f"#EXTINF:-1{lg}{g},{c.name}\n")
            f.write(f"http://127.0.0.1:{port}/ch/{i}/live.m3u8\n")


def reload_loop(src, ua, minutes, flt, out, port):
    """定时重拉远程列表：按 (name, group) 复用旧 idx，新增频道追加 idx，不删除旧频道。"""
    while True:
        time.sleep(minutes * 60)
        try:
            text = load_playlist(src, ua)
            chans = parse_m3u(text)
            if flt:
                chans = [c for c in chans if flt in c[0]]
            if not chans:
                log("重拉结果为空，跳过本次更新")
                continue
            added = updated = 0
            with LOCK:
                by_key = {}
                for idx, c in CHANS.items():
                    by_key.setdefault((c.name, c.group), []).append(idx)
                next_idx = max(CHANS.keys(), default=0) + 1

                for name, group, logo, url in chans:
                    key = (name, group)
                    pool = by_key.get(key)
                    if pool:
                        idx = pool.pop(0)
                        ch = CHANS[idx]
                        new_entry = ChannelRelay._to_m3u8(url)
                        changed = False
                        if ch.entry != new_entry:
                            ch.entry = new_entry
                            changed = True
                        if ch.logo != logo:
                            ch.logo = logo
                            changed = True
                        if changed:
                            updated += 1
                    else:
                        CHANS[next_idx] = ChannelRelay(next_idx, name, group, logo, url, ua)
                        next_idx += 1
                        added += 1
            write_local_playlist(out, port)
            log(f"列表已刷新：新增 {added}，更新 {updated}，总计 {len(CHANS)}")
        except Exception as e:
            log(f"列表重拉失败：{e}")


if __name__ == "__main__":
    main()