#!/usr/bin/env python3
"""show_order.py CODE : print, per challenge theorem of Challenge/<CODE>.lean, the report quote and the statement."""
import re,sys,os
K=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ch=open(f"{K}/work/happy-mk/Challenge/{sys.argv[1]}.lean").read() if os.path.exists(f"{K}/work/happy-mk/Challenge/{sys.argv[1]}.lean") else open(f"{K}/work/happy-core/Challenge/{sys.argv[1]}.lean").read()
q={l.split("\t")[2]:l.rstrip("\n").split("\t")[3] for l in open(f"{K}/work/quotes.tsv")}
for b in re.split(r"\n(?=-- \[\d+\])",ch)[1:]:
    name=re.match(r"-- \[\d+\] (\S+)",b).group(1)
    sig=b[b.index("theorem _root_") if "theorem _root_" in b else b.index("lemma _root_"):b.index(":=\n  sorry")]
    sig=re.sub(r"(theorem|lemma) _root_\.\S+","",sig); sig=re.sub(r"\s+"," ",sig)
    print("##",name,"\nQ:",q[name][:int(sys.argv[2]) if len(sys.argv)>2 else 350],"\nS:",sig[:450],"\n")
