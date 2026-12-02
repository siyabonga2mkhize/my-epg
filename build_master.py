#!/usr/bin/env python3
"""
IPTV master pipeline (stdlib only, Python 3.8+).

  python build_master.py fetch    # iptv-org categories -> English only -> append to tivimate_master_english.m3u
  python build_master.py check    # test streams in english.m3u -> merge live ones into tivimate_master_working.m3u
  python build_master.py epg      # match EPG ids -> tivimate_master_epg_ready.m3u
  python build_master.py customepg  # trim EPG to your channels -> my_custom_epg.xml.gz (upload to GitHub)
  python build_master.py epg --url https://raw.githubusercontent.com/<you>/<repo>/main/my_custom_epg.xml.gz
  python build_master.py add FILE_OR_URL [--group NAME] [--english]   # add your own channels to english list, then run `check`
  python build_master.py all      # fetch + check + epg + customepg

Run it from the folder holding your m3u files. Run `check` from the network you
actually watch on (home connection / your country): geo-blocked streams will
show as dead from anywhere else.
"""
import argparse, concurrent.futures as cf, difflib, gzip, io, os, re, ssl, sys, time
import collections, urllib.error, urllib.request, xml.etree.ElementTree as ET

ENGLISH_M3U = "tivimate_master_english.m3u"
WORKING_M3U = "tivimate_master_working.m3u"
EPG_READY_M3U = "tivimate_master_epg_ready.m3u"
EPG_REPORT = "epg_unmatched.txt"
DEAD_REPORT = "dead_channels.txt"

BASE = "https://iptv-org.github.io/iptv"
CATEGORIES = ["series", "sports", "family", "music", "education", "entertainment"]
ENGLISH_LIST = f"{BASE}/languages/eng.m3u"  # iptv-org's own English list (categories files carry no language tag)

EPG_SOURCES = [
    "https://epgshare01.online/epgshare01/epg_ripper_ALL_SOURCES1.xml.gz",
    "https://epgshare01.online/epgshare01/epg_ripper_ZA1.xml.gz",
    "my_custom_epg.xml.gz",  # local file, used if present
]
CUSTOM_EPG_URL = "https://raw.githubusercontent.com/siyabonga2mkhize/my-epg/main/my_custom_epg.xml.gz"
WANTED_IDS = "wanted_ids.txt"  # list of EPG ids the playlist uses (lets GitHub Actions rebuild the EPG without your stream URLs)
KEEP_HOURS = 12  # drop programmes that ended more than this long ago
HEADER_TVG = ",".join(u for u in EPG_SOURCES if u.startswith("http"))

UA = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/124 Safari/537.36"}
CTX = ssl.create_default_context()


# ---------------------------------------------------------------- m3u helpers
def split_extinf(line):
    """(meta, name) - split on the first comma that is NOT inside quotes (user-agents contain commas)."""
    if line.count('"') % 2 == 0:
        q = False
        for i, ch in enumerate(line):
            if ch == '"':
                q = not q
            elif ch == "," and not q:
                return line[:i], line[i + 1:].strip()
        return line, ""
    return (line.split(",", 1) + [""])[:2] if "," in line else (line, "")


class Entry:
    __slots__ = ("extinf", "opts", "url")

    def __init__(self, extinf, opts, url):
        self.extinf, self.opts, self.url = extinf, opts, url

    @property
    def name(self):
        return split_extinf(self.extinf)[1]

    def attr(self, key):
        m = re.search(rf'{key}="([^"]*)"', self.extinf)
        return m.group(1) if m else ""

    def set_attr(self, key, val):
        if re.search(rf'{key}="[^"]*"', self.extinf):
            self.extinf = re.sub(rf'{key}="[^"]*"', lambda _m: f'{key}="{val}"', self.extinf, count=1)
        else:
            self.extinf = self.extinf.replace("#EXTINF:-1", f'#EXTINF:-1 {key}="{val}"', 1)

    def render(self):
        return "\n".join([self.extinf, *self.opts, self.url]) + "\n"


def parse_m3u(text):
    out, extinf, opts = [], None, []
    for raw in text.splitlines():
        s = raw.strip()
        if not s or s.startswith("#EXTM3U"):
            continue
        if s.startswith("#EXTINF"):
            extinf, opts = s, []
        elif s.startswith("#"):
            opts.append(s)  # #EXTVLCOPT, #KODIPROP etc. stay attached to the channel
        elif extinf:
            out.append(Entry(extinf, opts, s))
            extinf, opts = None, []
    return out


def read_m3u(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8", errors="ignore") as f:
        return parse_m3u(f.read())


def write_m3u(path, entries, header=None):
    with open(path, "w", encoding="utf-8") as f:
        f.write(f'#EXTM3U x-tvg-url="{header or HEADER_TVG}"\n')
        for e in entries:
            f.write(e.render())


def url_key(u):
    return u.split("#")[0].strip().rstrip("/")


def http_get(url, timeout=60):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout, context=CTX) as r:
        return r.read()


def merge(base, new):
    seen = {url_key(e.url) for e in base}
    added = []
    for e in new:
        k = url_key(e.url)
        if k not in seen:
            seen.add(k)
            added.append(e)
    return base + added, len(added)


# ---------------------------------------------------------------------- fetch
def cmd_fetch(_args):
    print("Downloading English channel list ...")
    eng = parse_m3u(http_get(ENGLISH_LIST, 120).decode("utf-8", "ignore"))
    eng_urls = {url_key(e.url) for e in eng}
    eng_ids = {e.attr("tvg-id") for e in eng if e.attr("tvg-id")}
    print(f"  {len(eng)} English streams in iptv-org list")

    collected = []
    for cat in CATEGORIES:
        try:
            ents = parse_m3u(http_get(f"{BASE}/categories/{cat}.m3u", 120).decode("utf-8", "ignore"))
        except Exception as ex:
            print(f"  [{cat}] FAILED: {ex}")
            continue
        # English if the exact stream URL is in the English list (strict, per-stream)
        keep = [e for e in ents if url_key(e.url) in eng_urls]
        print(f"  [{cat}] {len(ents)} total -> {len(keep)} English")
        for e in keep:
            if not e.attr("group-title"):
                e.set_attr("group-title", cat.title())
        collected += keep

    master = read_m3u(ENGLISH_M3U)
    merged, n = merge(master, collected)
    write_m3u(ENGLISH_M3U, merged)
    print(f"Added {n} new channels (dupes by URL skipped). {ENGLISH_M3U} now has {len(merged)}.")


# ---------------------------------------------------------------------- check
def probe(entry, timeout):
    url = entry.url
    scheme = url.split(":", 1)[0].lower()
    if scheme not in ("http", "https"):
        return False, f"untestable ({scheme}://)"
    hdrs = dict(UA)
    if entry.attr("http-user-agent"):
        hdrs["User-Agent"] = entry.attr("http-user-agent")
    if entry.attr("http-referrer"):
        hdrs["Referer"] = entry.attr("http-referrer")
    if entry.attr("http-origin"):
        hdrs["Origin"] = entry.attr("http-origin")
    for o in entry.opts:  # #EXTVLCOPT:http-user-agent / http-referrer
        m = re.match(r"#EXTVLCOPT:http-(user-agent|referrer)=(.*)", o, re.I)
        if m:
            hdrs["User-Agent" if m.group(1).lower() == "user-agent" else "Referer"] = m.group(2)
    last = "unknown"
    for attempt in (1, 2):  # one retry for timeouts / resets only
        try:
            req = urllib.request.Request(url, headers=hdrs)
            with urllib.request.urlopen(req, timeout=timeout * attempt, context=CTX) as r:
                head = r.read(4096)
            low = url.lower().split("?")[0]
            if low.endswith(".m3u8") or b"#EXTM3U" in head[:64]:
                if b"#EXTM3U" not in head[:200]:
                    return False, "not an HLS playlist"
                if b"#EXT-X-" not in head and b"#EXTINF" not in head:
                    return False, "empty playlist"
            elif low.endswith(".mpd"):
                if b"<MPD" not in head:
                    return False, "not a DASH manifest"
            elif head[:15].lower().startswith((b"<!doctype", b"<html")):
                return False, "html page"
            return True, "ok"
        except urllib.error.HTTPError as ex:
            return False, f"HTTP {ex.code}"  # server answered: retrying will not help
        except Exception as ex:
            reason = getattr(ex, "reason", ex)
            last = type(reason).__name__ + (f": {reason}" if str(reason) else "")
    return False, last


def cmd_check(args):
    english = read_m3u(ENGLISH_M3U)
    if not english:
        sys.exit(f"{ENGLISH_M3U} is empty or missing - run `fetch` first.")
    working = read_m3u(WORKING_M3U)
    known_good = {url_key(e.url) for e in working}
    todo = [e for e in english if url_key(e.url) not in known_good]
    print(f"{len(english)} in english list, {len(working)} already in working, testing {len(todo)} ...")

    live, dead, t0 = [], [], time.time()
    with cf.ThreadPoolExecutor(args.workers) as ex:
        futs = {ex.submit(probe, e, args.timeout): e for e in todo}
        for i, fu in enumerate(cf.as_completed(futs), 1):
            e = futs[fu]
            ok, why = fu.result()
            (live if ok else dead).append((e, why))
            if i % 50 == 0 or i == len(todo):
                print(f"  {i}/{len(todo)}  live={len(live)} dead={len(dead)}  ({time.time()-t0:.0f}s)")

    order = {url_key(e.url): i for i, e in enumerate(english)}
    live_entries = sorted((e for e, _ in live), key=lambda e: order[url_key(e.url)])
    merged, n = merge(working, live_entries)
    write_m3u(WORKING_M3U, merged)
    with open(DEAD_REPORT, "w", encoding="utf-8") as f:
        for e, why in sorted(dead, key=lambda x: x[0].name.lower()):
            f.write(f"{e.name}\t{why}\t{e.url}\n")
    print(f"Added {n} working channels -> {WORKING_M3U} ({len(merged)} total). Dead list: {DEAD_REPORT}")
    if dead:
        print("Why the rest failed:")
        for why, c in collections.Counter(re.sub(r"[:(].*", "", w).strip() if not w.startswith("HTTP") else w for _, w in dead).most_common(8):
            print(f"  {c:4d}  {why}")


# ------------------------------------------------------------------------ add
def cmd_add(args):
    src = args.source
    text = http_get(src, 120).decode("utf-8", "ignore") if src.startswith("http") else open(src, encoding="utf-8", errors="ignore").read()
    ents = parse_m3u(text)
    if args.english:  # keep only streams iptv-org lists as English (matched by stream URL or tvg-id)
        eng = parse_m3u(http_get(ENGLISH_LIST, 120).decode("utf-8", "ignore"))
        eu, ei = {url_key(x.url) for x in eng}, {x.attr("tvg-id") for x in eng if x.attr("tvg-id")}
        kept = [e for e in ents if url_key(e.url) in eu or (e.attr("tvg-id") and e.attr("tvg-id") in ei)]
        print(f"English filter: {len(kept)} of {len(ents)} kept")
        ents = kept
    out = []
    for e in ents:
        name = e.name
        if not name or e.extinf.count('"') % 2:  # broken EXTINF line: rebuild a clean one
            if not name:
                host = re.sub(r"^\w+://", "", e.url).split("/")
                name = host[0] + (" " + host[-1] if len(host) > 1 and host[-1] else "")
            grp = e.attr("group-title") or e.attr("grouptitle") or args.group
            e.extinf = f'#EXTINF:-1 group-title="{grp}",{name}'
        elif args.group and not e.attr("group-title"):
            e.set_attr("group-title", args.group)
        out.append(e)
    merged, n = merge(read_m3u(ENGLISH_M3U), out)
    write_m3u(ENGLISH_M3U, merged)
    web = sum(1 for e in out if e.url.lower().startswith("http"))
    print(f"Read {len(ents)} channels ({web} http/https, testable). Added {n} new to {ENGLISH_M3U}. Now run: python build_master.py check")


# ------------------------------------------------------------------------ epg
def norm(name):
    name = re.sub(r"\[[^\]]*\]|\([^)]*\)", "", name)
    name = name.replace("&amp;", "and").replace("&", "and")
    name = re.sub(r"\b(HD|SD|FHD|UHD|4K|1080p|720p|576p|540p|480p|432p|360p|240p)\b", "", name, flags=re.I)
    return re.sub(r"[^a-z0-9]", "", name.lower())


def load_epg_channels(src):
    """Stream <channel id=..><display-name> out of an (optionally gzipped) XMLTV file."""
    out = []
    try:
        if src.startswith("http"):
            print(f"  downloading {src} ...")
            raw = http_get(src, 600)
        elif os.path.exists(src):
            with open(src, "rb") as fh:
                raw = fh.read()
        else:
            return []
        data = io.BytesIO(raw)
        stream = gzip.GzipFile(fileobj=data) if raw[:2] == b"\x1f\x8b" else data
        for _, el in ET.iterparse(stream, events=("end",)):
            if el.tag == "channel":
                cid = el.get("id")
                names = [d.text for d in el.findall("display-name") if d.text]
                if cid:
                    out.append((cid, names))
                el.clear()
            elif el.tag == "programme":
                break  # channels always precede programmes; skip the huge part
    except Exception as ex:
        print(f"  could not read {src}: {ex}")
    print(f"  {src}: {len(out)} channels")
    return out


def cmd_epg(args):
    src = read_m3u(WORKING_M3U)
    if not src:
        sys.exit(f"{WORKING_M3U} is empty or missing - run `check` first.")
    chans = []
    for s in EPG_SOURCES:
        chans += load_epg_channels(s)
    if not chans:
        sys.exit("No EPG channels loaded.")

    ids = {cid for cid, _ in chans}
    by_idbase, by_name = {}, {}
    for cid, names in chans:
        base = cid.split("@")[0]
        by_idbase.setdefault(norm(base), cid)
        by_idbase.setdefault(norm(re.sub(r"\d+$", "", base)), cid)  # CNN.us2 -> cnnus
        for n in names:
            by_name.setdefault(norm(n), cid)
    name_keys = [k for k in by_name if len(k) >= 4]

    stats = dict(kept=0, urlid=0, idbase=0, name=0, fuzzy=0, miss=0)
    misses = []
    for e in src:
        cur = e.attr("tvg-id")
        if cur in ids:
            stats["kept"] += 1
            continue
        new, suggestion = None, None
        uid = next((x for x in re.findall(r"[0-9a-f]{24}", e.url) if x in ids), None)  # Pluto channel id inside the stream URL
        if uid:
            new, how = uid, "urlid"
        elif cur and norm(cur.split("@")[0]) in by_idbase:
            new, how = by_idbase[norm(cur.split("@")[0])], "idbase"
        else:
            k = norm(e.name)
            if k in by_name:
                new, how = by_name[k], "name"
            elif len(k) >= 4:
                m = difflib.get_close_matches(k, name_keys, n=1, cutoff=args.cutoff)
                if m and args.fuzzy:
                    new, how = by_name[m[0]], "fuzzy"
                    print(f"[FUZZY] {e.name} -> {new}")
                elif m:
                    suggestion = by_name[m[0]]
        if new:
            stats[how] += 1
            e.set_attr("tvg-id", new)
        else:
            stats["miss"] += 1
            misses.append(f"{e.name}\t{cur}\tsuggestion(unverified): {suggestion}" if suggestion else f"{e.name}\t{cur}")
    write_m3u(EPG_READY_M3U, src, args.url)
    with open(EPG_REPORT, "w", encoding="utf-8") as f:
        f.write("\n".join(misses) + "\n")
    print(f"\n{len(src)} channels -> {EPG_READY_M3U}")
    print("  already valid id:", stats["kept"], "| stream-url id:", stats["urlid"], "| id-base match:", stats["idbase"],
          "| name match:", stats["name"], "| fuzzy:", stats["fuzzy"], "| no EPG:", stats["miss"])
    print(f"  channels without EPG listed in {EPG_REPORT}")


def cmd_customepg(args):
    """Trim the big EPG sources down to just the channels used in epg_ready -> my_custom_epg.xml.gz"""
    ready = read_m3u(EPG_READY_M3U)
    if ready:
        wanted = {e.attr("tvg-id") for e in ready if e.attr("tvg-id")}
        with open(WANTED_IDS, "w", encoding="utf-8") as f:
            f.write("\n".join(sorted(wanted)) + "\n")
    elif os.path.exists(WANTED_IDS):
        wanted = {l.strip() for l in open(WANTED_IDS, encoding="utf-8") if l.strip()}
    else:
        sys.exit(f"{EPG_READY_M3U} missing - run `epg` first.")
    out_path = "my_custom_epg.xml.gz"
    sources = [s for s in EPG_SOURCES if s != out_path]
    if os.path.exists(out_path):  # old custom file = last-resort source (read fully before we overwrite it)
        os.replace(out_path, "my_custom_epg.old.xml.gz")
        sources.append("my_custom_epg.old.xml.gz")
    chan_xml, prog_xml, owner = {}, [], {}
    cutoff = time.strftime("%Y%m%d%H%M%S", time.gmtime(time.time() - KEEP_HOURS * 3600))
    for i, srcpath in enumerate(sources):
        try:
            if srcpath.startswith("http"):
                print(f"  downloading {srcpath} ...")
                raw = http_get(srcpath, 900)
            elif os.path.exists(srcpath):
                raw = open(srcpath, "rb").read()
            else:
                continue
            data = io.BytesIO(raw)
            stream = gzip.GzipFile(fileobj=data) if raw[:2] == b"\x1f\x8b" else data
            root = None
            for ev, el in ET.iterparse(stream, events=("start", "end")):
                if root is None:
                    root = el
                    continue
                if ev != "end":
                    continue
                if el.tag == "channel":
                    cid = el.get("id")
                    if cid in wanted and cid not in owner:
                        owner[cid] = i
                        chan_xml[cid] = ET.tostring(el, encoding="unicode")
                    root.clear()
                elif el.tag == "programme":
                    cid = el.get("channel")
                    if owner.get(cid) == i and el.get("stop", "9") >= cutoff:
                        prog_xml.append((cid, el.get("start", ""), ET.tostring(el, encoding="unicode")))
                    root.clear()
        except Exception as ex:
            print(f"  could not read {srcpath}: {ex}")
        print(f"  after {srcpath}: {len(chan_xml)} of {len(wanted)} wanted channels found, {len(prog_xml)} programmes")
    prog_xml.sort(key=lambda x: (x[0], x[1]))
    with gzip.open(out_path, "wt", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="utf-8"?>\n<tv generator-info-name="CustomTiviMateEPG">\n')
        f.writelines(x.strip() + "\n" for x in chan_xml.values())
        f.writelines(x[2].strip() + "\n" for x in prog_xml)
        f.write("</tv>\n")
    if os.path.exists("my_custom_epg.old.xml.gz"):
        os.remove("my_custom_epg.old.xml.gz")
    print(f"Wrote {out_path}: {len(chan_xml)} of {len(wanted)} wanted channels / {len(prog_xml)} programmes "
          f"({os.path.getsize(out_path)//1024} KB).")
    print("Push my_custom_epg.xml.gz to your GitHub repo (or let the Action do it).")


# ----------------------------------------------------------------------- main
if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("step", choices=["fetch", "check", "epg", "customepg", "add", "all"])
    ap.add_argument("source", nargs="?", help="for `add`: m3u file path or URL")
    ap.add_argument("--group", default="Added", help="for `add`: group-title for channels that have none")
    ap.add_argument("--english", action="store_true", help="for `add`: keep only channels iptv-org lists as English")
    ap.add_argument("--workers", type=int, default=40)
    ap.add_argument("--timeout", type=float, default=10)
    ap.add_argument("--url", default=CUSTOM_EPG_URL, help="x-tvg-url written into tivimate_master_epg_ready.m3u (default: your GitHub raw my_custom_epg.xml.gz)")
    ap.add_argument("--fuzzy", action="store_true", help="accept fuzzy name matches (off by default - they are often wrong-country)")
    ap.add_argument("--cutoff", type=float, default=0.92, help="fuzzy name match strictness (0-1); fuzzy hits are printed for review")
    a = ap.parse_args()
    if a.step == "add":
        if not a.source:
            sys.exit("usage: build_master.py add FILE_OR_URL [--group NAME]")
        cmd_add(a)
    if a.step in ("fetch", "all"):
        cmd_fetch(a)
    if a.step in ("check", "all"):
        cmd_check(a)
    if a.step in ("epg", "all"):
        cmd_epg(a)
    if a.step in ("customepg", "all"):
        cmd_customepg(a)
