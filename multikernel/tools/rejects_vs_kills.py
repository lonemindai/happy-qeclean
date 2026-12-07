#!/usr/bin/env python3
"""rejects_vs_kills.py : every "<kernel> kernel rejected the solution" (or "Error while interacting with") line in every
saved comparator.log, matched to a memguard KILL of that kernel's process at most 10 s before it. Exit 1 if any is unmatched."""
import os, re, json, glob, datetime, sys
K = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMM = {"Lean default": "leanchecker", "Lean paranoid": "leanchecker-paranoid", "lean4lean": "lean4lean", "nanoda": "nanoda_bin", "con-leche": "con-leche", "con-ron": "con-ron"}
raw, matched = {}, []   # the matched memguard records themselves, saved so the match can be checked from the delivery
kills = []
for l in open("/home/openclaw/.openclaw/workspace-toolsmith/memguard/kills.jsonl"):
    r = json.loads(l)
    if r.get("action") == "KILL":
        kills.append((datetime.datetime.strptime(r["t"], "%Y-%m-%dT%H:%M:%S%z"), r["victim"]["comm"], r["victim"]["tot_mb"], r["victim"]["pid"]))
        raw[(r["victim"]["pid"], kills[-1][0])] = {k: r[k] for k in ("t", "action", "victim", "before")}
n = bad = 0
for f in sorted(glob.glob(K + "/evidence/comparator/*/comparator.log")):
    txt = open(f).read()
    day = datetime.datetime.fromisoformat(re.search(r"# multikernel-check (\S+)", txt).group(1)); prev = day.time()
    date = day.date()
    for line in txt.split("\n"):
        m = re.match(r"(\d\d:\d\d:\d\d) (.*)", line)
        if not m: continue
        t = datetime.time.fromisoformat(m.group(1))
        if t < prev and prev.hour - t.hour > 12: date += datetime.timedelta(days=1)
        prev = t
        k = re.match(r"(Lean default|Lean paranoid|lean4lean|nanoda|con-leche|con-ron) kernel rejected the solution|Error while interacting with (\S+)", m.group(2))
        if not k: continue
        n += 1; name = k.group(1) or k.group(2)
        when = datetime.datetime.combine(date, t, day.tzinfo)
        hit = [x for x in kills if x[1] == COMM.get(name, name)[:15] and 0 <= (when - x[0]).total_seconds() <= 10]
        bad += not hit
        if hit: matched.append(raw[(hit[0][3], hit[0][0])])
        print(f"{os.path.relpath(f, K)} {when.isoformat()} {name}: " + (f"memguard KILL pid {hit[0][3]} {hit[0][2]} MB at {hit[0][0].isoformat()}" if hit else "NO MATCHING KILL"))
open(K + "/evidence/memguard-kills-matched.jsonl", "w").write("".join(json.dumps(r) + "\n" for r in matched))
print(f"rejection lines {n}; matched to a memguard kill {n - bad}; unmatched {bad}")
sys.exit(1 if bad else 0)
