#!/usr/bin/env python3
"""report_tables.py : print the summary tables REPORT.md quotes, from the evidence files only.
  - per order: theorems, statement match, axioms, each kernel's verdict, overall verdict, wall time and peak RSS
  - totals: theorems that passed all six kernels + statement match; partial; refused
  - leanchecker replay totals per project; axiom totals; negative fixtures"""
import os, re, json, collections
K = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); E = K + "/evidence/"; W = K + "/work/"
def code(o): return "O" + o.split("einstein-")[1].replace("-", "_")
inv = [l.rstrip("\n").split("\t") for l in open(W + "inventory.tsv")]
orders = list(dict.fromkeys(r[0] for r in inv))
KN = ["Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]
print("| order | theorems | statement match | axioms | " + " | ".join(KN) + " | verdict | wall | peak RSS |")
print("|---|---|---|---|" + "---|" * len(KN) + "---|---|---|")
tot = collections.Counter()
for o in orders:
    n = sum(1 for r in inv if r[0] == o); d = E + f"comparator/{code(o)}/"
    if not os.path.exists(d + "verdict.tsv"):
        print(f"| {o} | {n} | not run | | " + " | ".join("" for _ in KN) + " | NOT RUN | | |"); tot["not run"] += n; continue
    rows = [l.rstrip("\n").split("\t") for l in open(d + "verdict.tsv")][1:]
    st = collections.Counter(r[1] for r in rows); ax = collections.Counter(r[2] for r in rows)
    kc = [rows[0][3 + i] for i in range(6)]
    v = collections.Counter(r[9] for r in rows)
    tm = open(d + "time.txt").read() if os.path.exists(d + "time.txt") else ""
    wall = (re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)", tm) or [None, "?"])[1]
    rss = (re.search(r"Maximum resident set size \(kbytes\): (\d+)", tm) or [None, "0"])[1]
    print(f"| {o} | {n} | " + ", ".join(f"{k} {c}" for k, c in st.items()) + " | " + ", ".join(f"{k} {c}" for k, c in ax.items()) +
          " | " + " | ".join(kc) + " | " + ", ".join(f"{k} ({c})" for k, c in v.items()) + f" | {wall} | {int(rss)/1e6:.1f} GB |")
    for k, c in v.items(): tot["PASS" if k == "PASS" else k.split("(")[0]] += c
print()
print("Totals over", len(inv), "theorems:", dict(tot))
for proj, d in (("happy-mk", "leanchecker"), ("happy-core", "leanchecker-core")):
    p = E + d + "/SUMMARY"
    if not os.path.exists(p): print(f"leanchecker {proj}: not run"); continue
    L = [l.split() for l in open(p)]
    ok = sum(1 for l in L if l[1] == "rc=0"); rep = sum(int(l[2].split("=")[1]) for l in L)
    print(f"leanchecker {proj}: {len(L)} calls, {ok} rc=0, {len(L) - ok} rc!=0, {rep} modules replayed")
txt = "".join(open(E + "axioms/" + f).read() for f in os.listdir(E + "axioms") if f.endswith(".log")) if os.path.isdir(E + "axioms") else ""
lines = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", txt)
sets = collections.Counter(a or "(none)" for _, a in lines)
print("axiom lines:", len(lines), dict(sets))
for n in ("neg-const", "neg-ineq", "neg-axiom"):
    p = E + f"negative/{n}/verdict.tsv"
    if os.path.exists(p):
        r = [l.rstrip("\n").split("\t") for l in open(p)][1]
        lg = open(E + f"negative/{n}/comparator.log").read()
        msg = re.search(r"(Challenge and solution theorem statement do not match: '[^']+'|Illegal axiom detected: '[^']+'|Const does not match[^\n]*)", lg)
        print(f"negative {n}: rc={open(E + f'negative/{n}/rc.txt').read().strip()} verdict={r[-1]} message={msg.group(1) if msg else '-'}")
