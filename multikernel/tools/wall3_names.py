#!/usr/bin/env python3
"""wall3_names.py [--write] : every theorem of 20261127-einstein-wall3-nomax named in its delivered REPORT.md
(anywhere in the file), with report line, file:line, delivery sha256 and its row in that order's verdict.tsv."""
import re,json,sys,glob,hashlib
T="/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-wall3-nomax/"
rec=open("/home/openclaw/.openclaw/shared/cadre-ops/flow/deliveries/20261127-einstein-wall3-nomax/sub1-pass1-1.json").read()
d=json.loads(rec); shas={}
def walk(x):
    if isinstance(x,dict):
        if 'path' in x and 'sha256' in x: shas[x['path']]=x['sha256']
        for v in x.values(): walk(v)
    elif isinstance(x,list):
        for v in x: walk(v)
walk(d)
decl={}
for f in sorted(glob.glob(T+"lean/HappyQEC/Tiling/*.lean")):
    for i,l in enumerate(open(f),1):
        m=re.match(r"(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:theorem|lemma)\s+([\w.']+)",l)
        if m: decl[m.group(1).split('.')[-1]]=(m.group(1),f,i)
ver={l.split('\t')[0].split('.')[-1]:l.rstrip('\n').split('\t')[-1] for l in open(T+"evidence/multikernel/main/verdict.tsv")}
seen={}
for n,l in enumerate(open(T+"REPORT.md"),1):
    for tok in re.findall(r"`([^`]+)`",l):
        for w in re.findall(r"[A-Za-z_][\w.']*",tok):
            s=w.split('.')[-1]
            if s in decl and s not in seen: seen[s]=n
assert hashlib.sha256(open(T+"REPORT.md",'rb').read()).hexdigest()==shas[T+"REPORT.md"]
out=["| report line | Lean name | file:line | delivery sha256 (file) | covered by this check | that order's own six-kernel row |","|---|---|---|---|---|---|"]
for s,n in sorted(seen.items(),key=lambda x:(x[1],x[0])):
    full,f,i=decl[s]; h=shas.get(f); assert h==hashlib.sha256(open(f,'rb').read()).hexdigest(),f
    out.append(f"| {n} | `HappyQEC.Tiling.{full}` | {f.split('/lean/')[1]}:{i} | {h[:16]} | no, left out | {ver.get(s,'NOT IN verdict.tsv')} |")
rsha=shas[T+"REPORT.md"][:16]
sec=f"""## Left out by name: 20261127-einstein-wall3-nomax headline theorems

Order 20261127-einstein-wall3-nomax was delivered on 2026-11-27 at 13:39, after this ticket's run set was frozen. None of its theorems is part of this ticket's 143 or of its comparator, axiom or leanchecker runs. Reason for leaving each one out: delivered after the freeze, and checked by that order's own bar 8 with this ticket's instrument (last column, read from its evidence/multikernel/main/verdict.tsv; not re-run here). The list is every theorem of that order named anywhere in its delivered REPORT.md (sha256 {rsha}), made by tools/wall3_names.py. Paths are relative to that order's folder, lean/. The commit column of the main table is replaced, as there, by the delivery sha256.

"""+"\n".join(out)+f"""

Names listed: {len(seen)}. That report's main claim, `NoInteriorMax r` for every r, is proved on paper only (its PROOF.md); there is no Lean theorem of that statement for every r to inventory. The Lean theorem for r = 1 is in the table.
"""
if '--write' in sys.argv:
    p=T.replace('wall3-nomax','happy-multikernel')+"INVENTORY.md"; t=open(p).read()
    t=t.split("\n## Left out by name: 20261127")[0].rstrip()+"\n\n"+sec
    open(p,'w').write(t)
print(sec)
