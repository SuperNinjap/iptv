# -*- coding: utf-8 -*-
import sys
import os
import re
import json
import gzip
import zlib
import ssl
import html as html_parser
import urllib.request
import urllib.parse

try:
    from base.spider import Spider
except ImportError:
    class Spider(object):
        pass

class Spider(Spider):
    def __init__(self):
        self.site_url = "https://4k-av.com"
        self.header = {
            "User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
            "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
            "Connection": "keep-alive"
        }

    def init(self, extend=""):
        pass

    def _fetch(self, url, headers=None, timeout=15):
        req_headers = dict(self.header)
        if headers:
            req_headers.update(headers)
        req = urllib.request.Request(url, headers=req_headers)
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE

        opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ctx))
        resp = opener.open(req, timeout=timeout)
        try:
            raw = resp.read()
        except Exception as e:
            raw = getattr(e, "partial", b"") or b""
            if not raw:
                raise
        final_url = resp.geturl()
        status_code = resp.getcode()
        resp_headers = dict(resp.headers)

        encoding = resp_headers.get("Content-Encoding", "").lower()
        if "gzip" in encoding:
            try:
                raw = gzip.decompress(raw)
            except Exception:
                pass
        elif "deflate" in encoding:
            try:
                raw = zlib.decompress(raw)
            except Exception:
                pass

        try:
            html_text = raw.decode("utf-8")
        except Exception:
            try:
                html_text = raw.decode("gbk", errors="ignore")
            except Exception:
                html_text = raw.decode("latin1", errors="ignore")

        return status_code, final_url, resp_headers, html_text

    def _clean_text(self, text):
        if not text:
            return ""
        text = html_parser.unescape(text)
        text = re.sub(r'<[^>]+>', '', text)
        return text.replace("\r", "").replace("\n", "").replace("\t", "").strip()

    def _extract_image(self, block_html, href=""):
        patterns = [
            r'data-src=["\']([^"\']+)["\']',
            r'data-original=["\']([^"\']+)["\']',
            r'data-lazy=["\']([^"\']+)["\']',
            r'<img[^>]*src=["\']([^"\']+)["\']',
            r'background(?:-image)?:\s*url\(["\']?([^"\'\)]+)["\']?\)'
        ]
        for pat in patterns:
            m = re.search(pat, block_html, re.I)
            if m:
                img_url = m.group(1).strip()
                if img_url and not img_url.startswith("data:image"):
                    if img_url.startswith("//"):
                        return "https:" + img_url
                    elif img_url.startswith("/"):
                        return self.site_url + img_url
                    return img_url
        if href and href.startswith(("/tv/", "/movie/")):
            clean_href = href.rstrip("/")
            return "%s%s/poster_nail.jpg" % (self.site_url, clean_href)
        return ""

    def _douban_cast(self, title, year, desc):
        """片名+年份匹配豆瓣，抓真实导演/主演；失败回退简介里的（xxx 饰）。返回 (director, actor)。"""
        cache = getattr(self, "_cast_cache", None)
        if cache is None:
            cache = self._cast_cache = {}
        key = (title, year)
        if key in cache:
            return cache[key]
        director, actor = "", ""
        clean = re.sub(r'第\s*\d+\s*集.*$', '', title)
        clean = re.sub(r'全\s*\d+\s*集.*$', '', clean)
        clean = re.sub(r'[\[【(（][^\]】)）]*[\]】)）]', '', clean).strip(" -·")
        try:
            if clean:
                q = urllib.parse.quote(clean)
                _c, _f, _h, body = self._fetch(
                    "https://movie.douban.com/j/subject_suggest?q=" + q,
                    headers={"Referer": "https://movie.douban.com/"}, timeout=6)
                items = json.loads(body)
                pick = None
                for it in items:
                    iy = str(it.get("year") or "")
                    if year and iy and abs(int(iy) - int(year)) <= 1:
                        pick = it
                        break
                if pick is None and items:
                    for it in items:
                        if str(it.get("title") or "") == clean:
                            pick = it
                            break
                    if pick is None and not year:
                        pick = items[0]
                if pick and pick.get("id"):
                    kind = "tv" if str(pick.get("type") or "") == "tv" else "movie"
                    _c, _f, _h, body2 = self._fetch(
                        "https://m.douban.com/rexxar/api/v2/%s/%s/celebrities" % (kind, pick["id"]),
                        headers={"Referer": "https://m.douban.com/%s/subject/%s/" % (kind, pick["id"])},
                        timeout=6)
                    data = json.loads(body2)
                    dirs = [d.get("name") for d in (data.get("directors") or []) if d.get("name")]
                    acts = [a.get("name") for a in (data.get("actors") or []) if a.get("name")]
                    if dirs:
                        director = "、".join(dirs[:3])[:60]
                    if acts:
                        actor = "、".join(acts[:6])[:90]
        except Exception:
            pass
        if not actor and desc:
            cast = []
            for name in re.findall(r'[（(]([^（()）]{2,12}?)\s*饰', desc):
                name = name.strip()
                if name and name not in cast:
                    cast.append(name)
            if cast:
                actor = "、".join(cast[:6])
        if director or actor:
            cache[key] = (director, actor)
        return director, actor

    def _extract_streams(self, html):
        """提取页面全部画质流（vlc 链接 + source + 裸 m3u8），按真实分辨率分线，不要 720。
        返回 [(line_name, url)]，顺序 4K HDR > 1080P高码 > 1080P高清 > 其他。"""
        candidates = []
        for u in re.findall(r'href=["\']vlc://([^"\']+)["\']', html, re.I):
            candidates.append("https://" + u.lstrip("/"))
        for u in re.findall(r'<source[^>]*src=["\']([^"\']+\.m3u8[^"\']*)["\']', html, re.I):
            candidates.append(u)
        for u in re.findall(r'https?://[^\s"\'<>\\]+?\.m3u8[^\s"\'<>\\]*', html, re.I):
            candidates.append(u)
        rank = {"4k": (0, "JZ-4K HDR 直连"), "1080hq": (1, "JZ-1080P高码"),
                "1080": (2, "JZ-1080P高清"), "other": (3, "JZ-高清备选")}
        found = {}
        for u in candidates:
            u = u.strip()
            if u.startswith("/"):
                u = self.site_url + u
            low = u.lower()
            segs = [s for s in low.split("/") if s]
            if any(s in ("4k", "2160", "2160p", "uhd") for s in segs):
                key = "4k"
            elif "1080phq" in low:
                key = "1080hq"
            elif any(s in ("1080", "1080p") for s in segs):
                key = "1080"
            elif any(s in ("720", "720p") for s in segs):
                continue
            else:
                key = "other"
            if key not in found:
                found[key] = u
        lines = [(rank[k][1], found[k]) for k in sorted(found, key=lambda k: rank[k][0])]
        return lines

    def _all_streams(self, url, html):
        """iPhone UA 页面只给最高画质一条流；再用安卓 UA 抓同一页合并，
        安卓页 vlc 链接是高画质、source 是 1080P，合起来才是多视轨。"""
        merged = dict((name, u) for name, u in self._extract_streams(html))
        try:
            _c, _f, _h, html2 = self._fetch(url, headers={
                "User-Agent": "Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Mobile Safari/537.36"}, timeout=8)
            for name, u in self._extract_streams(html2):
                if name not in merged:
                    merged[name] = u
        except Exception:
            pass
        order = ["JZ-4K HDR 直连", "JZ-1080P高码", "JZ-1080P高清", "JZ-高清备选"]
        return [(name, merged[name]) for name in order if name in merged]

    def _card_remarks(self, seg):
        m = re.search(r'title="分辨率"\s*>([^<]+)</label>', seg)
        if m:
            return self._clean_text(m.group(1)).split("/")[0].strip()[:18]
        tm = re.search(r'标签[:：]\s*([^<]+)', seg)
        if tm:
            return self._clean_text(tm.group(1)).replace(" ", ",")
        return ""

    def homeContent(self, filter):
        tag_list = [
            ("movie", "电影"),
            ("tv", "电视剧"),
            ("tag_guocanju", "国产剧"),
            ("tag_hanju", "韩剧"),
            ("tag_dongzuo", "动作"),
            ("tag_juqing", "剧情"),
            ("tag_maoxian", "冒险"),
            ("tag_xiju", "喜剧"),
            ("tag_zhanzheng", "战争"),
            ("tag_fanzui", "犯罪"),
            ("tag_kehuan", "科幻"),
            ("tag_donghua", "动画"),
            ("tag_jilupian", "纪录片"),
            ("tag_kongbu", "恐怖")
        ]

        import time as _time
        for _y in range(_time.localtime().tm_year, _time.localtime().tm_year - 10, -1):
            tag_list.append(("year_%d" % _y, "%d年" % _y))
        classes = []
        for tid, name in tag_list:
            classes.append({
                "type_id": tid,
                "type_name": name
            })

        return {
            "class": classes,
            "filters": {}
        }

    def homeVideoContent(self):
        try:
            code, final_url, headers, html = self._fetch(self.site_url + "/")
        except Exception:
            return {"list": []}
        card_dict = {}
        ordered_hrefs = []
        link_blocks = re.findall(r'(<a[^>]*href=["\']((?:/tv/|/movie/)[^"\']+)["\'][^>]*>(.*?)</a>)', html, re.S | re.I)
        for full_tag, href, inner in link_blocks:
            if href in ["/tv/", "/movie/", "/av/"] or re.search(r'page-\d+\.html', href):
                continue
            if re.search(r'/\d+/?$', href):
                continue
            if href not in card_dict:
                card_dict[href] = {"vod_id": href, "vod_name": "", "vod_pic": "", "vod_remarks": ""}
                ordered_hrefs.append(href)
            pic = self._extract_image(inner, href)
            if pic and not card_dict[href]["vod_pic"]:
                card_dict[href]["vod_pic"] = pic
            if not card_dict[href]["vod_name"]:
                m = re.search(r'<h2[^>]*>([^<]+)</h2>', inner) or re.search(r'<img[^>]*alt=["\']([^"\']+)["\']', inner)
                if m:
                    name = re.sub(r'\s*(?:电影海报|电视剧海报|海报)$', '', self._clean_text(m.group(1))).strip()
                    if name:
                        card_dict[href]["vod_name"] = name
        items = []
        for href in ordered_hrefs:
            item = card_dict[href]
            if not item["vod_name"]:
                continue
            if not item["vod_pic"]:
                item["vod_pic"] = "%s%s/poster_nail.jpg" % (self.site_url, href.rstrip("/"))
            seg_start = html.find(href)
            if seg_start != -1:
                seg = html[seg_start:seg_start + 3000]
                item["vod_remarks"] = self._card_remarks(seg)
            items.append(item)
        return {"list": items}

    def _get_target_path(self, tid):
        tag_map = {
            "tag_dongzuo": "/tag/%E5%8A%A8%E4%BD%9C/",
            "tag_juqing": "/tag/%E5%89%A7%E6%83%85/",
            "tag_maoxian": "/tag/%E5%86%92%E9%99%A9/",
            "tag_xiju": "/tag/%E5%96%9C%E5%89%A7/",
            "tag_guocanju": "/tag/%E5%9B%BD%E4%BA%A7%E5%89%A7/",
            "tag_kongbu": "/tag/%E6%81%90%E6%80%96/",
            "tag_zhanzheng": "/tag/%E6%88%98%E4%BA%89/",
            "tag_kehuan": "/tag/%E7%A7%91%E5%B9%BB/",
            "tag_donghua": "/tag/%E5%8A%A8%E7%94%BB/",
            "tag_hanju": "/tag/%E9%9F%A9%E5%89%A7/",
            "tag_fanzui": "/tag/%E7%8A%AF%E7%BD%AA/",
            "tag_jilupian": "/tag/%E7%BA%AA%E5%BD%95%E7%89%87/",
            "tv": "/tv/",
            "movie": "/movie/"
        }
        if tid in tag_map:
            return tag_map[tid]
        m = re.match(r'year_(\d{4})$', str(tid or ""))
        if m:
            return "/%s/" % m.group(1)
        return "/tv/"

    def categoryContent(self, tid, pg, filter, extend):
        p = int(pg)
        base_path = self._get_target_path(tid)

        if p <= 1:
            url = "%s%s" % (self.site_url, base_path)
        else:
            clean_base = base_path.rstrip("/")
            total = None
            try:
                _c, _f, _h, root_html = self._fetch("%s%s" % (self.site_url, base_path))
                m = re.search(r'页次\s*\d+\s*/\s*(\d+)', root_html)
                if m:
                    total = int(m.group(1))
                else:
                    nums = [int(x) for x in re.findall(r'page-(\d+)\.html', root_html)]
                    if nums:
                        total = max(nums)
            except Exception:
                total = None
            if total:
                target = total - p + 1
                if target < 1:
                    return {"list": [], "page": p, "pagecount": total, "limit": 20, "total": 0}
                url = "%s%s/page-%s.html" % (self.site_url, clean_base, target)
            else:
                url = "%s%s/page-%s.html" % (self.site_url, clean_base, p)

        try:
            code, final_url, headers, html = self._fetch(url)
        except Exception:
            return {"list": [], "page": p, "pagecount": p, "limit": 20, "total": 0}

        recomm_idx = html.find('id="recomm"')
        scope = html[recomm_idx:] if recomm_idx != -1 else html

        card_dict = {}
        ordered_hrefs = []

        link_blocks = re.findall(r'(<a[^>]*href=["\']((?:/tv/|/movie/)[^"\']+)["\'][^>]*>(.*?)</a>)', scope, re.S | re.I)

        for full_tag, href, inner in link_blocks:
            if href in ["/tv/", "/movie/", "/av/"] or re.search(r'page-\d+\.html', href):
                continue

            if href not in card_dict:
                card_dict[href] = {
                    "vod_id": href,
                    "vod_name": "",
                    "vod_pic": "",
                    "vod_remarks": ""
                }
                ordered_hrefs.append(href)

            pic = self._extract_image(inner, href)
            if pic and not card_dict[href]["vod_pic"]:
                card_dict[href]["vod_pic"] = pic

            title_match = re.search(r'<h2[^>]*>([^<]+)</h2>', inner)
            if not title_match:
                title_match = re.search(r'<img[^>]*alt=["\']([^"\']+)["\']', inner)
            if not title_match:
                title_match = re.search(r'title=["\']([^"\']+)["\']', full_tag)

            if title_match and not card_dict[href]["vod_name"]:
                candidate_name = self._clean_text(title_match.group(1))
                candidate_name = re.sub(r'\s*(?:电影海报|电视剧海报|海报)$', '', candidate_name).strip()
                if candidate_name:
                    card_dict[href]["vod_name"] = candidate_name

            h2_match = re.search(r'<h2[^>]*>(.*?)</h2>', inner, re.S | re.I)
            if h2_match and not card_dict[href]["vod_name"]:
                card_dict[href]["vod_name"] = self._clean_text(h2_match.group(1))

        items = []
        for href in ordered_hrefs:
            item = card_dict[href]
            if not item["vod_name"]:
                slug = href.strip("/").split("/")[-1]
                slug_parts = slug.split("-", 1)
                item["vod_name"] = slug_parts[1] if len(slug_parts) > 1 else slug

            if not item["vod_pic"]:
                item["vod_pic"] = "%s%s/poster_nail.jpg" % (self.site_url, href.rstrip("/"))

            seg_start = html.find(href)
            if seg_start != -1:
                seg = html[seg_start:seg_start + 3000]
                item["vod_remarks"] = self._card_remarks(seg)
            items.append(item)

        has_next = ("page-%s.html" % (p + 1)) in html
        pagecount = (p + 1) if has_next else p

        return {
            "list": items,
            "page": p,
            "pagecount": pagecount,
            "limit": len(items),
            "total": 9999
        }

    def detailContent(self, ids):
        vod_id = ids[0]
        url = self.site_url + vod_id if vod_id.startswith("/") else vod_id

        html = None
        for _attempt in range(2):
            try:
                code, final_url, headers, html = self._fetch(url)
                break
            except Exception:
                html = None
        if html is None:
            return {"list": []}

        tag_m = re.search(r'标签[:：]\s*([^<]+)', html)
        detail_remarks = self._clean_text(tag_m.group(1)).replace(" ", ",") if tag_m else "超清4K"

        h1_match = re.search(r'<h1[^>]*>(.*?)</h1>', html, re.S | re.I)
        vod_name = self._clean_text(h1_match.group(1)) if h1_match else ""

        img_match = re.search(r'<div[^>]*id=["\'](?:poster|cover|pic)["\'][^>]*>(.*?)</div>', html, re.S | re.I)
        vod_pic = self._extract_image(img_match.group(1) if img_match else html[:3000], vod_id)
        if not vod_pic:
            vod_pic = "%s%s/poster_nail.jpg" % (self.site_url, vod_id.rstrip("/"))

        desc_match = re.search(r'<meta[^>]*name=["\']description["\'][^>]*content=["\']([^"\']+)["\']', html, re.I)
        vod_content = html_parser.unescape(html_parser.unescape(desc_match.group(1).strip())) if desc_match else ""

        prefix_notice = ""
        vod_content = prefix_notice + (vod_content if vod_content else "暂无剧情介绍")

        series_path = vod_id.rstrip("/")
        series_path = re.sub(r'/\d+$', '', series_path)
        slug = series_path.strip("/").split("/")[-1]
        ep_map = {}
        for raw_href, ep_name in re.findall(r'<a[^>]*href=["\']([^"\']+)["\'][^>]*>(.*?)</a>', html, re.S | re.I):
            ep_href = raw_href.strip()
            ep_href = re.sub(r'^https?://[^/]+', '', ep_href)
            if not ep_href.startswith("/"):
                ep_href = series_path + "/" + ep_href.lstrip("./")
            m = re.search(re.escape(slug) + r'/(\d+)/?(?:\.html)?$', ep_href)
            if m:
                num = int(m.group(1))
                if 0 < num < 500 and num not in ep_map:
                    ep_map[num] = ep_href
                continue
            clean_name = self._clean_text(ep_name).replace("▶", "").strip()
            m2 = re.search(r'第\s*(\d+)\s*集', clean_name)
            if m2 and slug in ep_href:
                num = int(m2.group(1))
                if num not in ep_map:
                    ep_map[num] = ep_href
        if '/movie/' not in vod_id and len(ep_map) < 2:
            base_name = re.sub(r'第\s*\d+\s*集.*$', '', vod_name)
            base_name = re.sub(r'全\s*\d+\s*集.*$', '', base_name).strip()
            if base_name:
                try:
                    search_url = "%s/s?u=%s" % (self.site_url, urllib.parse.quote(base_name))
                    _c, _f, _h, search_html = self._fetch(search_url)
                    for href, inner in re.findall(r'<a[^>]*href=["\']((?:/tv/|/movie/)[^"\']+)["\'][^>]*>(.*?)</a>', search_html, re.S | re.I):
                        card_name = self._clean_text(inner)
                        if base_name not in card_name:
                            continue
                        em = re.search(r'第\s*(\d+)\s*集', card_name)
                        if em:
                            num = int(em.group(1))
                            if num not in ep_map:
                                ep_map[num] = href
                except Exception:
                    pass
        if '/movie/' in vod_id:
            ep_map = {}
        episodes = ["第%s集$%s" % (num, ep_map[num]) for num in sorted(ep_map)]
        if True:
            rt = re.search(r'<ul[^>]*id=["\']rtlist["\'][^>]*>(.*?)</ul>', html, re.S | re.I)
            if rt:
                rt_eps = []
                seen_href = set()
                for li in re.findall(r'<li[^>]*>(.*?)</li>', rt.group(1), re.S | re.I):
                    sp = re.search(r'<span[^>]*>(.*?)</span>', li, re.S | re.I)
                    lbl = self._clean_text(sp.group(1)).replace("$", " ").replace("#", " ").strip() if sp else ""
                    am = re.search(r'href=["\']([^"\']+)["\']', li, re.I)
                    href = re.sub(r'^https?://[^/]+', '', am.group(1).strip()) if am else vod_id
                    if not href.startswith("/"):
                        href = "/" + href.lstrip("./")
                    if href in seen_href:
                        continue
                    seen_href.add(href)
                    rt_eps.append("%s$%s" % (lbl or vod_name, href))
                if len(rt_eps) >= 2 and ('/movie/' in vod_id or len(rt_eps) > len(episodes) or any(re.search(r'S\d+E\d+', e, re.I) for e in rt_eps)):
                    episodes = rt_eps
        if not episodes:
            episodes.append("正片$%s" % vod_id)

        play_url = "#".join(episodes)
        streams = self._all_streams(url, html)
        line_names = [name for name, _u in streams] or ["JZ-4K HDR 直连"]

        year_m = re.search(r'年份[:：]\s*((?:19|20)\d{2})', html)
        vod_year = year_m.group(1) if year_m else ""
        director, actor = self._douban_cast(vod_name, vod_year, vod_content)

        vod = {
            "vod_id": vod_id,
            "vod_name": vod_name,
            "vod_pic": vod_pic,
            "type_name": "超清4K",
            "vod_year": vod_year,
            "vod_area": "",
            "vod_remarks": detail_remarks,
            "vod_actor": actor if actor else "JZ-4K HDR 直连",
            "vod_director": director if director else "JZ🍎🎄定制",
            "vod_content": vod_content,
            "vod_play_from": "$$$".join(line_names),
            "vod_play_url": "$$$".join([play_url] * len(line_names))
        }

        return {"list": [vod]}

    def playerContent(self, flag, id, vipFlags):
        base_id = id if id.startswith("/") else "/" + id.lstrip("/")
        variants = [base_id]
        stripped = base_id.rstrip("/")
        variants.append(stripped)
        variants.append(stripped + "/")
        m = re.search(r'/(\d+)$', stripped)
        if m:
            num = int(m.group(1))
            variants.append(stripped[:m.start()] + "/%d/" % num)
            variants.append(stripped[:m.start()] + "/%02d/" % num)
            variants.append(stripped[:m.start()] + "/%d" % num)
        seen = set()
        play_url = ""
        url = self.site_url + base_id
        for variant in variants:
            if variant in seen or play_url:
                continue
            seen.add(variant)
            url = self.site_url + variant
            html = ""
            for _attempt in range(2):
                try:
                    code, final_url, headers, html = self._fetch(url)
                    break
                except Exception:
                    html = ""
            if not html:
                continue
            streams = self._all_streams(url, html)
            if streams:
                flag_s = str(flag or "")
                for name, u in streams:
                    if name == flag_s:
                        play_url = u
                        break
                if not play_url:
                    for kw in ("4K", "1080P高码", "1080P高清", "高清备选"):
                        if kw in flag_s:
                            hit = [u for name, u in streams if kw in name]
                            if hit:
                                play_url = hit[0]
                            break
                if not play_url:
                    play_url = streams[0][1]
                break

        if play_url.startswith("/"):
            play_url = self.site_url + play_url

        play_headers = {
            "User-Agent": self.header["User-Agent"],
            "Referer": url
        }

        return {
            "parse": 0,
            "playUrl": "",
            "url": play_url,
            "header": play_headers
        }

    def searchContent(self, key, quick, pg="1"):
        p = int(pg)
        if p > 1:
            return {"list": []}

        encoded_key = urllib.parse.quote(key)
        url = "%s/s?u=%s" % (self.site_url, encoded_key)

        try:
            code, final_url, headers, html = self._fetch(url)
        except Exception:
            return {"list": []}

        card_dict = {}
        ordered_hrefs = []
        link_blocks = re.findall(r'(<a[^>]*href=["\']((?:/tv/|/movie/)[^"\']+)["\'][^>]*>(.*?)</a>)', html, re.S | re.I)

        for full_tag, href, inner in link_blocks:
            if href in ["/tv/", "/movie/", "/av/"]:
                continue

            if href not in card_dict:
                card_dict[href] = {
                    "vod_id": href,
                    "vod_name": "",
                    "vod_pic": "",
                    "vod_remarks": ""
                }
                ordered_hrefs.append(href)

            pic = self._extract_image(inner, href)
            if pic and not card_dict[href]["vod_pic"]:
                card_dict[href]["vod_pic"] = pic

            title_match = re.search(r'<h2[^>]*>([^<]+)</h2>', inner)
            if not title_match:
                title_match = re.search(r'<img[^>]*alt=["\']([^"\']+)["\']', inner)
            if not title_match:
                title_match = re.search(r'title=["\']([^"\']+)["\']', full_tag)

            if title_match and not card_dict[href]["vod_name"]:
                candidate_name = self._clean_text(title_match.group(1))
                candidate_name = re.sub(r'\s*(?:电影海报|电视剧海报|海报)$', '', candidate_name).strip()
                if candidate_name:
                    card_dict[href]["vod_name"] = candidate_name

            h2_match = re.search(r'<h2[^>]*>(.*?)</h2>', inner, re.S | re.I)
            if h2_match and not card_dict[href]["vod_name"]:
                card_dict[href]["vod_name"] = self._clean_text(h2_match.group(1))

        items = []
        for href in ordered_hrefs:
            item = card_dict[href]
            if not item["vod_name"]:
                slug = href.strip("/").split("/")[-1]
                slug_parts = slug.split("-", 1)
                item["vod_name"] = slug_parts[1] if len(slug_parts) > 1 else slug

            if not item["vod_pic"]:
                item["vod_pic"] = "%s%s/poster_nail.jpg" % (self.site_url, href.rstrip("/"))

            seg_start = html.find(href)
            if seg_start != -1:
                seg = html[seg_start:seg_start + 3000]
                item["vod_remarks"] = self._card_remarks(seg)
            items.append(item)

        return {"list": items}

    def action(self, action):
        return None

    def liveContent(self):
        return ""

    def localProxy(self, params):
        return None

    def manualVideoCheck(self):
        return False

    def isVideoFormat(self, url):
        return False

    def destroy(self):
        pass