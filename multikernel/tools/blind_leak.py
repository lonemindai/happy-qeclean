#!/usr/bin/env python3
"""blind_leak.py : does any delivered theorem signature (or a >=40-character run of one) appear in what the blind writers could read?"""
import json,re,subprocess,glob
K="/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/"
norm=lambda s:re.sub(r"\s+","",s.replace("`","").replace("\\|","|"))
seen={p:norm(open(p).read()) for p in glob.glob(K+"work/blind/words/*.md")+glob.glob(K+"work/blind/defs/**/*.lean",recursive=True)}
n=0;hits=[]
for l in open(K+"work/inventory.tsv"):
    o,line,full,loc,mark=l.rstrip("\n").split("\t"); f,L=loc.rsplit(":",1)
    root=K+"work/"+("happy-core" if o.endswith("25508675") else "happy-mk")
    sig=json.loads(subprocess.check_output(["python3",K+"tools/extract_sigs.py",root,f,L]))["sig"]
    s=norm(sig);n+=1
    for p,t in seen.items():
        m=next((s[i:i+40] for i in range(0,max(1,len(s)-39)) if len(s)>=40 and s[i:i+40] in t),None)
        if len(s)<40 and len(s)>=20 and s in t: m=s
        if m: hits.append((full,p.split("blind/")[1],m))
print(f"signatures checked: {n}; theorem/file hits: {len(hits)}; theorems with a hit: {len({h[0] for h in hits})}")
for h in hits: print("\t".join(h))
