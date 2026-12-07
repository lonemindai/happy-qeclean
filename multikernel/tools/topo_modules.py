#!/usr/bin/env python3
"""topo_modules.py ROOT LIB : print the modules of lean_lib LIB under ROOT in dependency order (deps first)."""
import os,re,sys
root,lib=sys.argv[1],sys.argv[2]
mods={}
for r,_,fs in os.walk(os.path.join(root,lib)):
    for f in fs:
        if f.endswith(".lean"):
            p=os.path.join(r,f); m=os.path.relpath(p,root)[:-5].replace("/",".")
            mods[m]=[l.split()[1] for l in open(p) if l.startswith("import ")]
mods[lib]=[l.split()[1] for l in open(os.path.join(root,lib+".lean")) if l.startswith("import ")]
out=[];seen=set()
def visit(m):
    if m in seen or m not in mods: return
    seen.add(m)
    for d in mods[m]: visit(d)
    out.append(m)
for m in sorted(mods): visit(m)
print("\n".join(out))
