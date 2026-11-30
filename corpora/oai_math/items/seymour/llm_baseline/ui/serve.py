#!/usr/bin/env python3
"""Serve the NAIVE-baseline findings in the real inspector UI.

Run:  python3 ui/serve.py [port] [--level N]   (from the llm_baseline/ dir, or anywhere)

Serves the llm_baseline/ dir (so ../paper.pdf, ../schema.json, ../core.js, ../lean/
are reachable) and synthesizes GET /tree.json from findings/tree.level{N}.json, so
the unmodified inspector renders each finding as a highlighted box over the PDF.
Switch levels by restarting with a different --level. /save writes human review
(verdicts/edits) back to findings/tree.level{N}.json."""
import glob
import http.server
import json
import os
import re
import socketserver
import sys
import urllib.parse

args = [a for a in sys.argv[1:]]
default_level = 0
if "--level" in args:
    i = args.index("--level"); default_level = int(args[i + 1]); del args[i:i + 2]
PORT = int(args[0]) if args else 8790
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # llm_baseline/


def tree_path(level):
    return os.path.join(ROOT, "findings", f"tree.level{level}.json")


def available_levels():
    out = []
    for p in glob.glob(os.path.join(ROOT, "findings", "tree.level*.json")):
        m = re.search(r"tree\.level(\d+)\.json$", p)
        if m:
            out.append(int(m.group(1)))
    return sorted(out)


SEG_RE = re.compile(r"\d+_segment_seg_d(\d+)_(b\d+)(?:_(pc\d+))?(_retry\d*|_relocate\d*|_disambig|_refind)?\.json$")


def enrich_transcripts(tree, txdir, level):
    """Attach transcript paths (relative to this dir) from the run's transcripts/ dir:
      - box["transcript"]      = its JUDGE call (`*_judge_<id>.json`, primary preferred)
      - box["seg_transcripts"] = the SEGMENT call(s) that split it into its children
      - tree["_segment_transcripts"] = every segment call that built THIS level.
    A run's transcripts/ holds calls for ALL its levels; `seg_d<D>_<id>` splits a depth-D
    box to form level D+1, so level L is built by exactly the calls with D < L (level 0:
    none — the root box is judged as-is). Deeper calls belong to later levels → omitted."""
    if not txdir or not os.path.isdir(txdir):
        return
    idx = {}
    segs = []
    for f in sorted(os.listdir(txdir)):
        rel = os.path.relpath(os.path.join(txdir, f), ROOT).replace(os.sep, "/")
        mj = re.match(r"\d+_judge_(b\d+)(_retry\d*|_relocate\d*)?\.json$", f)
        if mj:
            bid, extra = mj.group(1), mj.group(2)
            if bid not in idx or not extra:   # prefer the primary (non-retry/relocate) file
                idx[bid] = rel
            continue
        ms = SEG_RE.match(f)
        if ms and int(ms.group(1)) < level:
            variant = " ".join(x.strip("_") for x in (ms.group(3), ms.group(4)) if x)
            segs.append({"depth": int(ms.group(1)), "box": ms.group(2), "variant": variant, "path": rel})
    segs.sort(key=lambda s: (s["depth"], int(s["box"][1:]), s["path"]))
    by_box = {}
    for s in segs:
        by_box.setdefault(s["box"], []).append(s)

    def walk(n):
        if not n.get("transcript") and n.get("id") in idx:
            n["transcript"] = idx[n["id"]]
        if n.get("id") in by_box:
            n["seg_transcripts"] = by_box[n["id"]]
        for c in n.get("children", []):
            walk(c)
    walk(tree)
    tree["_segment_transcripts"] = segs


def strip_enrichment(tree):
    """Inverse of enrich_transcripts + the GET-time meta: remove fields the server adds
    for display so a /save never writes them into the run's level file."""
    for k in ("_segment_transcripts", "_basedir", "_run"):
        tree.pop(k, None)

    def walk(n):
        n.pop("seg_transcripts", None)   # (box["transcript"] is written by run.js — keep it)
        for c in n.get("children", []):
            walk(c)
    walk(tree)


def runs_dir():
    return os.path.join(ROOT, "findings", "runs")


def runs_list():
    """Every run folder + its state.json metadata (model, mode, leanBuild, levels),
    newest first — the UI's run picker reads this."""
    out = []
    for d in sorted(glob.glob(os.path.join(runs_dir(), "*")), reverse=True):
        if not os.path.isdir(d):
            continue
        meta = {}
        try:
            with open(os.path.join(d, "state.json")) as f:
                meta = json.load(f)
        except Exception:
            pass
        levels = sorted(int(m.group(1)) for p in glob.glob(os.path.join(d, "level*.json"))
                        if (m := re.search(r"level(\d+)\.json$", p)))
        built = meta.get("builtLevel")
        out.append({
            "id": os.path.basename(d),
            "model": meta.get("model"), "mode": meta.get("mode"),
            "leanBuild": bool(meta.get("leanBuild")),
            "when": meta.get("updated") or meta.get("runTs"),
            "builtLevel": built,
            "levels": levels or ([built] if isinstance(built, int) and built >= 0 else []),
            "levelStats": meta.get("levels") or {},
            "seed": meta.get("seed"),   # focused run: {fromRun, box, fromCommit, fromLabel, asLabel}
        })
    return out


def safe_run_dir(run):
    """Resolve a run id to its folder, rejecting path traversal."""
    if not run:
        return None
    d = os.path.join(runs_dir(), os.path.basename(run))
    return d if os.path.isdir(d) else None


class Handler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *a, **k):
        super().__init__(*a, directory=ROOT, **k)

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def _json(self, obj, code=200):
        body = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _q(self, name, default=None):
        q = urllib.parse.urlparse(self.path).query
        return urllib.parse.parse_qs(q).get(name, [default])[0]

    def _level(self):
        try:
            return int(self._q("level", str(default_level)) or default_level)
        except (TypeError, ValueError):
            return default_level

    def do_GET(self):
        route = urllib.parse.urlparse(self.path).path
        if route in ("/", "/index.html"):
            self.path = "/ui/index.html"
        elif route in ("/app.js", "/style.css"):
            self.path = "/ui" + route
        elif route == "/levels":
            return self._json(available_levels())
        elif route == "/runs":
            return self._json(runs_list())
        elif route == "/tree.json":
            level = self._level()
            rd = safe_run_dir(self._q("run"))
            # a chosen run → that run's level<N>.json + its own transcripts; no run → the
            # top-level convenience copy (legacy / "latest").
            path = os.path.join(rd, f"level{level}.json") if rd else tree_path(level)
            txdir = os.path.join(rd, "transcripts") if rd else None
            try:
                with open(path) as f:
                    tree = json.load(f)
                enrich_transcripts(tree, txdir, level)
                tree["_basedir"] = ROOT   # absolute dir, so the UI can build a cwd-independent view command
                if rd:
                    try:
                        with open(os.path.join(rd, "state.json")) as f:
                            st = json.load(f)
                        tree["_run"] = {"id": os.path.basename(rd), "model": st.get("model"),
                                        "mode": st.get("mode"), "leanBuild": bool(st.get("leanBuild"))}
                    except Exception:
                        pass
                return self._json(tree)
            except FileNotFoundError:
                return self._json({"id": "root", "pieces": [], "children": [],
                                   "_note": f"no level{level}.json in {os.path.basename(rd) if rd else 'findings/'}"})
        elif route == "/lean-files":
            base = os.path.join(ROOT, "lean"); files = []
            for dp, _, fn in os.walk(base):
                for f in fn:
                    if f.endswith(".lean"):
                        files.append(os.path.relpath(os.path.join(dp, f), ROOT).replace(os.sep, "/"))
            files.sort(); return self._json(files)
        return super().do_GET()

    def do_POST(self):
        route = urllib.parse.urlparse(self.path).path
        if route != "/save":
            self.send_error(404); return
        level = self._level()
        rd = safe_run_dir(self._q("run"))
        target = os.path.join(rd, f"level{level}.json") if rd else tree_path(level)
        n = int(self.headers.get("Content-Length", 0))
        try:
            data = json.loads(self.rfile.read(n) or b"{}")
            strip_enrichment(data)   # don't bake server-attached display fields into the run
            with open(target, "w") as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
            self._json({"ok": True})
        except Exception as e:
            self._json({"ok": False, "error": str(e)}, 500)


class Server(socketserver.TCPServer):
    allow_reuse_address = True


if __name__ == "__main__":
    os.chdir(ROOT)
    try:
        httpd = Server(("127.0.0.1", PORT), Handler)
    except OSError:
        PORT += 1; httpd = Server(("127.0.0.1", PORT), Handler)
    with httpd:
        print(f"serving {ROOT} (default level {default_level}, available {available_levels()})\nopen  http://127.0.0.1:{PORT}/")
        httpd.serve_forever()
