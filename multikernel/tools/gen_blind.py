#!/usr/bin/env python3
"""gen_blind.py : turn the frozen blind statements (work/blind/out-v1-frozen, or work/blind/out if a writer fixed a
type error) into Challenge/<code>.lean, and build Solution/<code>.lean with the SAME statement text, each proved from
the delivered theorem of that name. Default proof: `by exact @_root_.<full>`; a hand-written proof in
work/blind/bridges/<code>/<full>.lean (the term or `by` block only) replaces it. Prints the theorem count and which
names use a hand-written bridge. Writes into work/blind/gen/<project>/ ; nothing in the lake projects is touched."""
import os,re,glob,sys
K="/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/"; B=K+"work/blind/"
mod={l.split("\t")[1]:l.split("\t")[2] for l in open(K+"work/deps.tsv") if l.startswith("DEPS\t")}
inv=[l.split("\t") for l in open(K+"work/inventory.tsv")]
total=0;hand=[]
for f in sorted(glob.glob(B+"out/*.lean")):
    code=os.path.basename(f)[:-5]; src=open(f).read()
    proj="happy-core" if code=="O25508675" else "happy-mk"
    names=[r[2] for r in inv if "O"+r[0].split("einstein-")[1].replace("-","_")==code]
    found=re.findall(r"^theorem HappyChallenge\.%s\.(\S+)"%code,src,re.M)
    if found!=names: sys.exit(f"{code}: theorem list differs from the inventory")
    total+=len(found)
    parts=re.split(r"(?m)^(?=theorem HappyChallenge\.)",src)
    sol=[parts[0]]
    for p in parts[1:]:
        name=re.match(r"theorem HappyChallenge\.%s\.(\S+)"%code,p).group(1)
        m=list(re.finditer(r":=\s*sorry\b",p))
        if len(m)!=1: sys.exit(f"{code} {name}: expected exactly one `:= sorry`, got {len(m)}")
        b=B+f"bridges/{code}/{name}.lean"
        if os.path.exists(b): proof=open(b).read().strip(); hand.append(f"{code} {name}")
        else: proof=f"by exact @_root_.{name}"
        sol.append(p[:m[0].start()]+":= "+proof+p[m[0].end():])
    head=sol[0]
    extra=sorted({f"import {mod[n]}" for n in names}-set(re.findall(r"^import .*$",head,re.M)))
    sol[0]="\n".join(extra)+("\n" if extra else "")+head
    for kind,text in (("Challenge",src),("Solution","".join(sol))):
        d=B+f"gen/{proj}/{kind}"; os.makedirs(d,exist_ok=True); open(f"{d}/{code}.lean","w").write(text)
print(f"statements: {total}; hand-written bridges: {len(hand)}"); print("\n".join(hand))
