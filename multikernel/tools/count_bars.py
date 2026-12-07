#!/usr/bin/env python3
"""count_bars.py BAR : the denominator check for an every/all/each bar of order 20261127-einstein-happy-multikernel.
  1  every theorem cited in a headline/statement section (work/candidates.tsv) is inventoried or excluded with a reason
  2  every inventoried theorem has a challenge block (sorry), a report quote and a one-line why in CHALLENGE-FIDELITY.md
  3  every order's comparator run has a verdict row for each of its theorems, with all six kernel cells
  4  every module of every delivered Lean project has a leanchecker line (rc, replayed count)
  5  every inventoried theorem has a `#print axioms` line, and no axiom beyond propext, Classical.choice, Quot.sound
Prints one line per item and a final tally; exit 1 if anything is missing."""
import os, re, sys, json
K = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = K + "/work/"
bar = sys.argv[1]
def code(o): return "O" + o.split("einstein-")[1].replace("-", "_")
def proj(o): return W + ("happy-core" if o == "20261125-einstein-25508675" else "happy-mk")
inv = [l.rstrip("\n").split("\t") for l in open(W + "inventory.tsv")]
bad = 0
if bar == "1":
    cand = [l.rstrip("\n").split("\t") for l in open(W + "candidates.tsv")]
    exc = {(r[0], r[2]) for r in (l.rstrip("\n").split("\t") for l in open(W + "excluded.tsv"))}
    incl = {(r[0], r[2]) for r in inv}
    for c in cand:
        k = (c[0], c[2]); st = "inventoried" if k in incl else ("excluded-with-reason" if k in exc else "MISSING")
        bad += st == "MISSING"; print(f"{c[0]} line {c[1]} {c[2]}: {st}")
    extra = incl - {(c[0], c[2]) for c in cand}
    for e in sorted(extra): print(f"{e[0]} {e[1]}: inventoried (named by pattern in the report)")
    print(f"cited {len(cand)}; inventoried {len(incl)}; excluded {len(exc)}; missing {bad}")
elif bar == "2":
    fid = open(K + "/CHALLENGE-FIDELITY.md").read()
    for o, line, full, loc, mark in inv:
        ch = open(f"{proj(o)}/Challenge/{code(o)}.lean").read()
        has_ch = re.search(r"_root_\.HappyChallenge\." + re.escape(code(o)) + r"\." + re.escape(full) + r"(?![\w'.])[\s\S]*?:=\n  sorry", ch) is not None
        sec = re.search(r"### \d+\. `" + re.escape(full) + r"`[\s\S]*?(?=\n### |\n## |\Z)", fid[fid.index(f"## {o}"):])
        has_q = bool(sec) and "\n> " in sec.group(0) and "(no quote)" not in sec.group(0)
        has_w = bool(sec) and "Why it matches: " in sec.group(0) and "**MISSING**" not in sec.group(0)
        m = re.search(r"(?:theorem|lemma) _root_\.HappyChallenge\." + re.escape(code(o) + "." + full) + r"(?![\w'.])(.*?):=\n  sorry", ch, re.S)
        sq = lambda t: re.sub(r"\s+", "", t)
        has_st = bool(sec and m) and sq(f"theorem HappyChallenge.{code(o)}.{full}{m.group(1)}```") in sq(sec.group(0))
        ok = has_ch and has_q and has_w and has_st; bad += not ok
        print(f"{code(o)} {full}: challenge={'yes' if has_ch else 'NO'} quote={'yes' if has_q else 'NO'} why={'yes' if has_w else 'NO'} same_statement={'yes' if has_st else 'NO'}")
    print(f"theorems {len(inv)}; complete {len(inv) - bad}; incomplete {bad}")
elif bar == "3":
    orders = list(dict.fromkeys(r[0] for r in inv))
    for o in orders:
        names = [f"HappyChallenge.{code(o)}.{r[2]}" for r in inv if r[0] == o]
        p = f"{K}/evidence/comparator/{code(o)}/verdict.tsv"
        rows = {l.split("\t")[0]: l.rstrip("\n").split("\t") for l in open(p)} if os.path.exists(p) else {}
        for n in names:
            r = rows.get(n); ok = r is not None and len(r) == 10
            bad += not ok
            print(f"{code(o)} {n.split('.', 2)[2]}: " + ("verdict " + r[-1] + " | statement " + r[1] + " | axioms " + r[2] + " | kernels " + " ".join(r[3:9]) if ok else "NO VERDICT ROW"))
    print(f"orders {len(orders)}; theorems {len(inv)}; with a verdict row {len(inv) - bad}; without {bad}")
elif bar == "4":
    for proj_, mods, logd in (("happy-mk", "modules.txt", "leanchecker"), ("happy-core", "modules-core.txt", "leanchecker-core")):
        S = {}
        sp = f"{K}/evidence/{logd}/SUMMARY"
        if os.path.exists(sp):
            for l in open(sp): S[l.split()[0]] = l.strip()
        # HappyQEC.Boundary: the prefix call (parent + 10 submodules) died with SIGSEGV (rc=139); each Boundary module
        # was then replayed on its own (tools/boundary_replay.sh): leanchecker per submodule, tools/replay-one.lean per module.
        B = {}
        bp = f"{K}/evidence/leanchecker-boundary/SUMMARY"
        if proj_ == "happy-mk" and os.path.exists(bp):
            for l in open(bp): B.setdefault(l.split()[1], []).append(l.strip())
        allm = [l.strip() for l in open(W + mods) if l.strip()]
        for m in allm:
            if m in B: print(f"{proj_} {m}: " + (S[m] + " | " if m in S else "") + " | ".join(B[m]))
            elif m.startswith("HappyQEC.Boundary.") and "HappyQEC.Boundary" in S: bad += 1; print(f"{proj_} {m}: NO OWN REPLAY LINE (only inside the failed prefix call: {S['HappyQEC.Boundary'].split()[1]})")
            elif m in S: print(f"{proj_} {m}: {S[m]}")
            elif m in ("HappyQEC", "LeanLab"): print(f"{proj_} {m}: index module, imports only, no declarations to replay")
            else: bad += 1; print(f"{proj_} {m}: NO REPLAY LINE")
    print(f"missing {bad}")
elif bar == "5":
    STD = {"propext", "Classical.choice", "Quot.sound"}
    txt = ""
    for f in ("axioms-happy-mk.log", "axioms-happy-core.log"):
        p = f"{K}/evidence/axioms/{f}"
        if os.path.exists(p): txt += open(p).read()
    for o, line, full, loc, mark in inv:
        m = re.search(r"'" + re.escape(full) + r"' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", txt)
        if not m: bad += 1; print(f"{full}: NO AXIOM LINE"); continue
        ax = set(a.strip() for a in (m.group(2) or "").split(",") if a.strip())
        extra = ax - STD; bad += bool(extra)
        print(f"{full}: [{', '.join(sorted(ax))}]" + (f" EXTRA {sorted(extra)}" if extra else ""))
    print(f"theorems {len(inv)}; standard three or fewer {len(inv) - bad}; problems {bad}")
sys.exit(1 if bad else 0)
