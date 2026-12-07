#!/usr/bin/env python3
"""blind_bundle.py : build the input for blind challenge-statement writers (bar 2 drill).
defs/  = delivered Lean sources with every theorem/lemma/example, every comment and #-command removed and long data elided.
words/ = per order: each theorem's name and plain-words quote from the report, plus the report's prose (no code blocks, no tables)."""
import os,re,glob,hashlib
T="/home/openclaw/.openclaw/workspace-einstein/tickets/"; K=T+"20261127-einstein-happy-multikernel/"; B=K+"work/blind/"
def uncomment(s):
    out=[];i=0;d=0;n=len(s)
    while i<n:
        if s.startswith("/-",i): d+=1;i+=2;continue
        if d:
            if s.startswith("-/",i): d-=1;i+=2;continue
            if s[i]=="\n": out.append("\n")
            i+=1;continue
        if s.startswith("--",i):
            while i<n and s[i]!="\n": i+=1
            continue
        if s[i]=='"':
            j=i+1
            while j<n and s[j]!='"': j+=2 if s[j]=="\\" else 1
            out.append(s[i:j+1]);i=j+1;continue
        out.append(s[i]);i+=1
    return "".join(out)
START=re.compile(r'^(theorem|lemma|example|def|abbrev|structure|inductive|class|instance|namespace|section|end|open|variable|set_option|import|universe|attribute|local|noncomputable|private|protected|nonrec|unsafe|partial|notation|macro|macro_rules|syntax|elab|scoped|mutual|initialize|opaque|axiom|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|#\w+|@\[)(?=$|[\s\[\(\{]|(?<=\[))')
def blocks(s):
    bs=[]
    for l in s.split("\n"):
        if START.match(l) or not bs: bs.append([l])
        else: bs[-1].append(l)
    # attributes and `... in` prefixes belong to the following command
    out=[];pend=[]
    for b in bs:
        t="\n".join(b).rstrip()
        if re.fullmatch(r'\s*@\[[^\n]*\]',t) or (re.match(r'^(open|set_option|omit|include)\b',t) and t.endswith(" in")): pend.append(t);continue
        out.append("\n".join(pend+[t]));pend=[]
    return out+pend
def kind(b):
    t=b
    while True:
        u=re.sub(r'^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]|(?:private|protected|noncomputable|nonrec|unsafe|partial|local|scoped)\b|(?:open|set_option|omit|include)\b[^\n]*?\bin\b)\s*','',t)
        if u==t: break
        t=u
    return t.split(None,1)[0] if t.split() else ""
man=[];stats=[0,0]
for proj,sub in (("happy-mk","HappyQEC"),("happy-core","LeanLab/Happy")):
    root=K+"work/"+proj+"/"
    for f in sorted(glob.glob(root+sub+"/**/*.lean",recursive=True)+glob.glob(root+sub+".lean")):
        rel=f[len(root):]; keep=[]
        for b in blocks(uncomment(open(f).read())):
            k=kind(b)
            if k in("theorem","lemma","example") or k.startswith("#"): stats[0]+=1;continue
            if not b.strip(): continue
            if len(b)>2500: b=b[:1200].rsplit(" ",1)[0]+f"\n  ... <{len(b)-1200} characters of literal data or body elided>"
            keep.append(b);stats[1]+=1
        dst=B+"defs/"+proj+"/"+rel; os.makedirs(os.path.dirname(dst),exist_ok=True)
        txt="\n\n".join(keep)+"\n"; open(dst,"w").write(txt); man.append(dst)
TK={"20261126-einstein-aa67a1c7-r2":"20261126-einstein-aa67a1c7"}
rows={}
for l in open(K+"work/quotes.tsv"):
    o,line,full,q=l.rstrip("\n").split("\t",3); rows.setdefault(o,[]).append((int(line),full,q))
for o,rs in rows.items():
    code="O"+o.split("einstein-")[1].replace("-","_")
    L=open(T+TK.get(o,o)+"/REPORT.md").read().split("\n")
    prose=[];fence=False
    for l in L:
        if l.lstrip().startswith("```"): fence=not fence;continue
        if fence or l.lstrip().startswith("|"): continue
        prose.append(re.sub(r'`[^`]*(?: : |theorem |lemma |∀|↔)[^`]*`','`[code removed]`',l))
    heads={}
    h=""
    for i,l in enumerate(L,1):
        if l.startswith("#"): h=l.lstrip("# ")
        heads[i]=h
    md=[f"# Order {o}   (namespace code: {code}; {len(rs)} theorems)","","## Theorems to restate (name, report section, the report's plain words)",""]
    for n,(line,full,q) in enumerate(rs,1):
        md+=[f"{n}. `{full}`",f"   - section: {heads[line]}",f"   - plain words: {q}",""]
    md+=["## The report's prose, for context (code blocks and tables removed)",""]+prose
    p=B+f"words/{code}.md"; open(p,"w").write("\n".join(md)+"\n"); man.append(p)
open(B+"MANIFEST.sha256","w").write("".join(f"{hashlib.sha256(open(p,'rb').read()).hexdigest()}  {p[len(B):]}\n" for p in man))
print("theorem/command blocks removed",stats[0],"kept",stats[1],"files",len(man))
