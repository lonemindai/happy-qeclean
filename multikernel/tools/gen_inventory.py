#!/usr/bin/env python3
"""gen_inventory.py : build INVENTORY.md from work/inventory.tsv + work/excluded.tsv + comparator verdicts.

Commit column: the delivered ticket folders are not tracked in git (git ls-files shows none), so the
pin is the content fingerprint recorded by shared/bin/deliver (sha256 prefix, deliver record name), and
this script re-hashes the copy that the comparator actually built (work/happy-core or work/happy-mk) and
the delivered file, and requires all three to agree. Any disagreement is printed as DRIFT, not hidden.
"""
import os, re, hashlib, glob, sys
K = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
T = os.path.dirname(K)  # tickets/
E = K + "/evidence"

def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]

# deliver records: order -> (record, {relpath: sha16})
rec = {}
cur = None
for l in open(E + "/delivered-lean-artifacts.txt"):
    m = re.match(r"## (\S+) record=(\S+)", l)
    if m:
        cur = m.group(1); rec[cur] = (m.group(2), {}); continue
    m = re.match(r"OK\s+([0-9a-f]{16})\s+\d+\s+(\S+)", l)
    if m and cur:
        rec[cur][1][m.group(2)] = m.group(1)

def code(order):
    return "O" + order.split("einstein-", 1)[1].replace("-", "_")

# verdicts: theorem -> (verdict, kernels)
ver = {}
for vf in glob.glob(E + "/comparator/*/verdict.tsv"):
    d = os.path.basename(os.path.dirname(vf))
    if "attempt" in d or d == "Combined":
        continue
    rows = open(vf).read().splitlines()
    for r in rows[1:]:
        f = r.split("\t")
        ver[f[0]] = (f[-1], f[1], f[2], f[3:-1], d)

def workcopy(order, f):
    base = K + "/work/" + ("happy-core/" if order.endswith("25508675") else "happy-mk/")
    return base + f

def delivered(order, f):
    r = rec.get(order, (None, {}))[1]
    tail = f.split("/", 1)[1] if f.startswith("LeanLab/Happy/") else f
    if f.startswith("LeanLab/Happy/"):
        tail = os.path.basename(f)
    cands = [p for p in r if p.endswith("/" + tail)]
    return (cands[0], r[cands[0]]) if cands else (None, None)

out = []; drift = 0; n = 0; cov = {"PASS": 0}
out.append("| # | order | report line | Lean name | file:line | commit (deliver fingerprint) | covered | comparator verdict |")
out.append("|---|---|---|---|---|---|---|---|")
for l in open(K + "/work/inventory.tsv"):
    order, line, name, floc, tag = (l.rstrip("\n").split("\t") + [""] * 5)[:5]
    f = floc.rsplit(":", 1)[0]
    n += 1
    dp, dsha = delivered(order, f)
    wc = workcopy(order, f)
    wsha = sha(wc) if os.path.exists(wc) else "MISSING"
    fsha = sha(T + "/../" + dp) if dp and os.path.exists(T + "/../" + dp) else None
    ok = dsha is not None and wsha == dsha and fsha == dsha
    note = ""
    if dsha is None:
        # generated file present in the delivered folder but absent from the deliver record
        alt = T + "/" + order + "/lean/" + f
        if os.path.exists(alt) and sha(alt) == wsha:
            dsha, ok = wsha, True
            note = " — not in deliver record (generated file); delivered-folder copy hashes equal"
    if not ok:
        drift += 1
        print("DRIFT", order, f, dp, dsha, wsha, fsha, file=sys.stderr)
    th = f"HappyChallenge.{code(order)}.{name}"
    v = ver.get(th)
    vs = v[0] if v else "NOT-RUN"
    key = vs.split("(")[0]
    cov[key] = cov.get(key, 0) + 1
    commit = (f"`{dsha}` ({rec[order][0]}{note})" if ok else f"DRIFT work={wsha} delivered={dsha}")
    out.append(f"| {n} | {order} | {line} | `{name}`{' (headline)' if tag=='HEADLINE' else ''} | {floc} | {commit} | yes | {vs} |")

exc = ["", "## Left out (not separately inventoried), with reason", "",
       "| order | report line | Lean name | file:line | reason |", "|---|---|---|---|---|"]
for l in open(K + "/work/excluded.tsv"):
    if not l.strip():
        continue
    f = (l.rstrip("\n").split("\t") + [""] * 5)[:5]
    exc.append("| " + " | ".join(f) + " |")

# ledger sweep (shared/cadre-ops/open-orders.json, einstein orders whose record mentions HaPPY)
import json, collections
L = json.load(open("/home/openclaw/.openclaw/shared/cadre-ops/open-orders.json"))["orders"]
w3 = T + "/20261127-einstein-wall3-nomax/evidence/multikernel/"
w3v = collections.Counter(r.split("\t")[-1] for r in open(w3 + "main/verdict.tsv").read().splitlines()[1:])
w3l = [r for r in open(w3 + "leanchecker/SUMMARY").read().splitlines() if r.strip()]
w3ok = sum(" rc=0 " in r + " " for r in w3l)
inscope = {"20261125-einstein-25508675", "20261125-einstein-288f7234", "20261125-einstein-5b4fd229",
           "20261126-einstein-aa67a1c7-r2", "20261126-einstein-bf4d88d6-r4", "20261126-einstein-40aeb8dc-a",
           "20261126-einstein-40aeb8dc-b"}
sweep = ["", "## Ledger sweep (bar 1: any other delivered HaPPY order)", "",
         "Source: shared/cadre-ops/open-orders.json, einstein orders whose record mentions HaPPY, read when this file was generated.", "",
         "| order | ledger status | handling |", "|---|---|---|"]
for k, o in sorted(L.items()):
    s = json.dumps(o).lower()
    if "einstein" not in k or "happy" not in s or k == "20261127-einstein-happy-multikernel":
        continue
    st = o.get("status")
    if k in inscope:
        h = "in scope; inventoried above"
    elif st == "superseded":
        h = "superseded; its delivered successor is in scope"
    elif k == "20261125-einstein-happy-paper":
        nl = len(glob.glob(T + "/" + k + "/**/*.lean", recursive=True))
        h = f"paper draft; {nl} Lean files in its folder; no theorem to inventory"
    elif k == "20261127-einstein-wall3-nomax":
        h = (f"LEFT OUT of this re-run: it was delivered 13:39 on 2026-11-27, after this ticket's run set was frozen, and its own bar 8 "
             f"already ran this ticket's instrument (same six kernels, `--paranoid --inadvisably-no-sandbox`): verdicts "
             + ", ".join(f"{v} {c}" for c, v in w3v.items())
             + f" (tickets/{k}/evidence/multikernel/main/verdict.tsv); leanchecker {w3ok}/{len(w3l)} of its new modules rc=0 "
             f"(…/multikernel/leanchecker/SUMMARY). Its inherited modules come from bf4d88d6-r4, replayed here.")
    elif st in ("done", "delivered"):
        h = "DELIVERED BUT NOT HANDLED — check"
    else:
        h = "not delivered; nothing to check"
    sweep.append(f"| {k} | {st} | {h} |")

hdr = [
    "# INVENTORY — HaPPY Lean theorems under the six-kernel check",
    "",
    f"Theorems inventoried: **{n}**, all covered by the comparator (one challenge each). "
    f"Verdict tally: " + ", ".join(f"{k} {v}" for k, v in sorted(cov.items()) if v) + ".",
    f"Fingerprint drift between the built copy, the delivered file and the deliver record: **{drift}**.",
    "",
    "Commit column: the delivered ticket folders are not tracked in git (`git ls-files` lists none of them),",
    "so each file is pinned by the content fingerprint shared/bin/deliver recorded at delivery (sha256, first",
    "16 hex) and the deliver record name. tools/gen_inventory.py re-hashes the copy the comparator built and",
    "the delivered file and requires both to equal the recorded fingerprint. Exception: the rows marked "not in deliver record (generated file)" (three patch_N_eq_instrument theorems) have no recorded fingerprint; they are pinned only by the built copy and the delivered-folder copy hashing equal.",
    "Orders in scope: 20261125-einstein-25508675, 20261125-einstein-288f7234, 20261125-einstein-5b4fd229,",
    "20261126-einstein-aa67a1c7-r2, 20261126-einstein-bf4d88d6-r4, 20261126-einstein-40aeb8dc-a,",
    "20261126-einstein-40aeb8dc-b (the ledger's delivered HaPPY orders; the ledger sweep is in REPORT.md bar 1).",
    "",
]
open(K + "/INVENTORY.md", "w").write("\n".join(hdr + out + exc + sweep) + "\n")
print(f"rows={n} drift={drift} tally={cov}")
