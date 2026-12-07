#!/usr/bin/env python3
"""extract_sigs.py ROOT FILE LINE : print the elaboration context (namespace/section chain with their open,
variable, set_option and local-attribute commands) in force at FILE:LINE, then the declaration's signature text
up to its top-level `:=`, as JSON {ctx:[[kind,arg,[cmds]]...], head, sig}."""
import json,re,sys
CTX=re.compile(r'^(open|variable|set_option|attribute \[local|local instance|universe)\b')
def scopes_at(lines,L):
    st=[["root","",[]]]; i=0
    while i < L-1:
        l=lines[i]
        m=re.match(r'^(noncomputable\s+)?(namespace|section)\b\s*(\S*)',l)
        if m: st.append([m.group(2),m.group(3),[]]); i+=1; continue
        if re.match(r'^end\b',l) and len(st)>1: st.pop(); i+=1; continue
        if CTX.match(l):
            cmd=[l.rstrip()]; j=i+1
            while j < L-1 and lines[j].startswith((" ","\t")) and lines[j].strip(): cmd.append(lines[j].rstrip()); j+=1
            st[-1][2].append("\n".join(cmd)); i=j; continue
        i+=1
    return st
def signature(lines,L):
    txt="\n".join(lines[L-1:L+80])
    m=re.match(r'^(?:@\[[^\]]*\]\s*)?((?:theorem|lemma)\s+\S+)',txt)
    head=m.group(1); rest=txt[m.end():]
    depth=0; k=0
    while k < len(rest)-1:
        c=rest[k]
        if c in "([{⟨": depth+=1
        elif c in ")]}⟩": depth-=1
        elif rest.startswith(":=",k) and depth==0: return head, rest[:k].rstrip()
        k+=1
    raise SystemExit(f"no := for {head}")
root,f,L=sys.argv[1],sys.argv[2],int(sys.argv[3])
lines=open(f"{root}/{f}").read().split("\n")
head,sig=signature(lines,L)
print(json.dumps({"ctx":scopes_at(lines,L),"head":head,"sig":sig}))
