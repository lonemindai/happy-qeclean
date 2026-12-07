#!/usr/bin/env python3
"""blind_audit.py TRANSCRIPT_DIR OUT.tsv : list every tool call of each blind writer and flag any that names a path
outside the allowed set (blind/words own file, blind/defs, own output, third-party packages, ~/.elan, own tool-results)."""
import json,sys,re,glob,os
D,OUT=sys.argv[1],sys.argv[2]
B="/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/work/blind"
rows=[];summary=[]
for f in sorted(glob.glob(D+"/agent-*.jsonl")):
    code=None;calls=[]
    for l in open(f):
        r=json.loads(l)
        c=r.get("message",{}).get("content")
        if code is None and r.get("type")=="user":
            m=re.search(r"Your order code: (\S+)",json.dumps(c).replace("\\n"," "))
            if m: code=m.group(1)
        if isinstance(c,list):
            for x in c:
                if isinstance(x,dict) and x.get("type")=="tool_use": calls.append((x["name"],x["input"]))
    if code is None: continue
    flagged=0
    for n,i in calls:
        s=json.dumps({k:v for k,v in i.items() if k not in("content","new_string","old_string","description")})
        bad=[]
        for p in re.findall(r"(?:/home/openclaw|~)/[\w./*{}-]+",s):
            ok=(p.startswith(B+"/defs") or p==B+f"/words/{code}.md" or p==B+f"/out/{code}.lean" or p.rstrip("/") in (B,B+"/out",B+"/words")
                or "/happy-mk/.lake/packages" in p or p.startswith("~/.elan") or "/.elan/" in p or "/tool-results/" in p)
            if not ok: bad.append(p)
        if re.search(r"(?<!Happy)Challenge/|(?<!Happy)Challenge\.lean|comparator-|Solution/|FIDELITY|REPORT\.md|INVENTORY|quotes\.tsv|/work/happy-(mk|core)/(HappyQEC|LeanLab)",s): bad.append("forbidden-name")
        flagged+=bool(bad)
        rows.append(f"{code}\t{os.path.basename(f)}\t{n}\t{'FLAG '+','.join(bad) if bad else 'ok'}\t{s[:600]}")
    summary.append(f"{code}: {len(calls)} tool calls, {flagged} flagged")
open(OUT,"w").write("\n".join(rows)+"\n")
print("\n".join(summary))
