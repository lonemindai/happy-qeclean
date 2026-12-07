#!/usr/bin/env python3
"""split_combined.py : copy the combined run's verdict rows into evidence/comparator/<code>/verdict.tsv per order,
with a COMBINED-RUN note file pointing at the one log (evidence/comparator/Combined/)."""
import os
K=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); E=K+"/evidence/comparator/"
rows=[l for l in open(E+"Combined/verdict.tsv")]; hdr=rows[0]
for c in ("O5b4fd229","Oaa67a1c7_r2","O40aeb8dc_a","O40aeb8dc_b"):
    os.makedirs(E+c,exist_ok=True)
    mine=[r for r in rows[1:] if r.startswith(f"HappyChallenge.{c}.")]
    open(E+c+"/verdict.tsv","w").write(hdr+"".join(mine))
    for f in ("rc.txt","time.txt"):
        if os.path.exists(E+"Combined/"+f): open(E+c+"/"+f,"w").write(open(E+"Combined/"+f).read())
    open(E+c+"/COMBINED-RUN.txt","w").write("These verdict rows come from the combined comparator run, evidence/comparator/Combined/comparator.log\n(config work/happy-mk/comparator-Combined.json: challenge Challenge.Combined imports this order's Challenge module; solution Solution.Combined imports its Solution module).\n")
    print(c,len(mine),"rows")
