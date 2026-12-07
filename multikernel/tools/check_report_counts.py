#!/usr/bin/env python3
"""check_report_counts.py [ROOT] : recount REPORT.md's per-order table and totals from evidence/delivery/verdict-*.tsv. Exit 1 on any mismatch."""
import sys, re, glob, pathlib, collections
R = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent)
rep = (R/'REPORT.md').read_text()
rows = re.findall(r'^\| ([0-9a-f]{8}(?:-r\d)?|40aeb8dc-[ab]|bf4d88d6-r4) \| (\d+) \|(.*)\|$', rep, re.M)
def code(o): return 'O' + o.replace('-', '_')
bad, tally = 0, collections.Counter()
for o, n, rest in rows:
    f = R/'evidence/delivery'/f'verdict-{code(o)}.tsv'
    V = [l.rstrip('\n').split('\t') for l in open(f)][1:]
    cells = [c.strip() for c in rest.split('|')]
    kern = cells[2:8]
    per = {sum(c == 'accept' for c in r[3:9]) for r in V}
    rk = sum(c == 'accept' for c in kern)
    ok = len(V) == int(n) and per == {rk} and all(r[1] == 'match' and r[2] == 'ok' for r in V) \
        and all((r[3+i] == 'accept') == (kern[i] == 'accept') for r in V for i in range(6))
    bad += not ok
    for r in V: tally[sum(c == 'accept' for c in r[3:9])] += 1
    print(f'{o}: report n={n} accepts={rk} | verdict rows n={len(V)} accepts={sorted(per)} : {"ok" if ok else "MISMATCH"}')
for k, want in ((6, f'only **{tally[6]} of {sum(tally.values())}**'), (5, f'{tally[5]} theorems: 5 of 6'), (4, f'{tally[4]} theorems: 4 of 6'), (3, f'{tally[3]} theorems: 3 of 6')):
    ok = want in rep; bad += not ok; print(f'total {k}/6 = {tally[k]}: {"stated in report" if ok else "NOT STATED / MISMATCH"}')
print(f'orders {len(rows)}; mismatches {bad}')
sys.exit(1 if bad or len(rows) != 7 else 0)
