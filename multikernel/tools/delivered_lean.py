#!/usr/bin/env python3
"""List the .lean (and lakefile/manifest/toolchain) artifacts of each delivered HaPPY order's
latest delivery record, with sha256, and check the file on disk still matches."""
import json, glob, hashlib, os, sys
D = "/home/openclaw/.openclaw/shared/cadre-ops/flow/deliveries"
ORDERS = sys.argv[1:] or ["20261125-einstein-25508675","20261125-einstein-288f7234","20261125-einstein-5b4fd229",
  "20261126-einstein-aa67a1c7-r2","20261126-einstein-bf4d88d6-r4","20261126-einstein-40aeb8dc-a","20261126-einstein-40aeb8dc-b"]
def sha(p):
    h=hashlib.sha256(); h.update(open(p,'rb').read()); return h.hexdigest()
for o in ORDERS:
    recs = sorted(f for f in glob.glob(f"{D}/{o}/*.json") if not os.path.basename(f).startswith("completion"))
    r = json.load(open(recs[-1]))
    print(f"## {o} record={os.path.basename(recs[-1])} at={r['at']} judged_pass={r.get('judged_pass')}")
    n=ok=0
    for a in r["artifacts"]:
        p=a["path"]
        if not (p.endswith(".lean") or p.endswith(".txt") and "Data" in p or os.path.basename(p) in ("lakefile.toml","lake-manifest.json","lean-toolchain")):
            continue
        n+=1
        cur = sha(p) if os.path.exists(p) else "MISSING"
        m = cur==a["sha256"]; ok+=m
        print(f"{'OK ' if m else 'BAD'} {a['sha256'][:16]} {a['bytes']:>8} {p.replace('/home/openclaw/.openclaw/workspace-einstein/','')}")
    print(f"# {o}: {ok}/{n} lean-related artifacts match on disk\n")
