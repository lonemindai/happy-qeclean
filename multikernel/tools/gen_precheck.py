#!/usr/bin/env python3
"""gen_precheck.py PROJECT CODE OUT : a pre-check file = Challenge/<CODE>.lean + the delivered theorems' modules +
`#same_type` for every challenge/delivered pair (tools/lean/SameType.lean)."""
import sys,re,json,os
K=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
proj,code,out=sys.argv[1:4]
ch=open(f"{proj}/Challenge/{code}.lean").read(); so=open(f"{proj}/Solution/{code}.lean").read()
imps=[l for l in ch.split("\n") if l.startswith("import ")]+[l for l in so.split("\n") if l.startswith("import ")]
imps=list(dict.fromkeys(imps))
body="\n".join(l for l in ch.split("\n") if not l.startswith("import "))
cfg=json.load(open(f"{proj}/comparator-{code}.json"))
chk="\n".join(f"#same_type {n} {n.split('.',2)[2]}" for n in cfg["theorem_names"])
open(out,"w").write("import Lean\n"+"\n".join(imps)+"\n"+body+"\n"+open(f"{K}/tools/lean/SameType.lean").read()+"\n"+chk+"\n")
