#!/usr/bin/env python3
"""lean_decls.py FILE... : print 'kind fullname file:line' for every theorem/lemma/def/abbrev/instance/structure,
tracking `namespace X` / `end X` / `section` so the full name is resolved."""
import re,sys
DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)')
for f in sys.argv[1:]:
    ns=[]
    for i,l in enumerate(open(f),1):
        m=re.match(r'^namespace\s+(\S+)',l)
        if m: ns.append(('n',m.group(1))); continue
        m=re.match(r'^section\b\s*(\S*)',l)
        if m: ns.append(('s',m.group(1))); continue
        m=re.match(r'^end\b\s*(\S*)',l)
        if m and ns: ns.pop(); continue
        m=DECL.match(l)
        if m:
            k,n=m.groups(); pre=".".join(x for t,x in ns if t=='n')
            full=n[1:] if n.startswith('_root_.') else (pre+"."+n if pre else n)
            print(k,full,f"{f}:{i}")
