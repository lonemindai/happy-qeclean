#!/usr/bin/env python3
"""scan_headlines.py : for each delivered HaPPY order, list every theorem name cited (in backticks) in the report's
headline/statement/result sections, resolved against the declarations of that order's delivered Lean files.
Output TSV: order  report_line  lean_fullname  file:line  kind  marker(HEADLINE if the cited row is labelled headline/bold)."""
import re,json,glob,os,collections
T="/home/openclaw/.openclaw/workspace-einstein/tickets/"; K=T+"20261127-einstein-happy-multikernel/"
SECT={ # order: (report, [(first,last) line ranges of headline/statement/result sections], decl file, path prefix in decls)
 "20261125-einstein-25508675":("20261125-einstein-25508675",[(5,17),(39,81)],"decls-core.txt"),
 "20261125-einstein-288f7234":("20261125-einstein-288f7234",[(8,55),(175,205)],"decls-mk.txt"),
 "20261125-einstein-5b4fd229":("20261125-einstein-5b4fd229",[(14,30),(75,92)],"decls-mk.txt"),
 "20261126-einstein-aa67a1c7-r2":("20261126-einstein-aa67a1c7",[(1,69)],"decls-mk.txt"),
 "20261126-einstein-bf4d88d6-r4":("20261126-einstein-bf4d88d6-r4",[(3,44),(78,92),(159,180)],"decls-mk.txt"),
 "20261126-einstein-40aeb8dc-a":("20261126-einstein-40aeb8dc-a",[(3,16),(77,144)],"decls-mk.txt"),
 "20261126-einstein-40aeb8dc-b":("20261126-einstein-40aeb8dc-b",[(3,22),(34,104)],"decls-mk.txt"),
}
# delivered files per order
deliv=collections.defaultdict(set); cur=None
for l in open(K+"evidence/delivered-lean-artifacts.txt"):
    if l.startswith("## "): cur=l.split()[1]
    elif l.startswith("OK"):
        p=l.split()[3]; m=re.match(r"tickets/[^/]+/lean/(.*\.lean)$",p)
        if m: deliv[cur].add(m.group(1))
deliv["20261126-einstein-bf4d88d6-r4"].add("HappyQEC/Tiling/InstrumentMatch.lean")  # cited, mtime predates delivery; not in record
deliv["20261125-einstein-25508675"]={"LeanLab/Happy/"+x for x in ("Perfect.lean","RT.lean","Data.lean")}
for o,(tk,ranges,df) in SECT.items():
    decls=collections.defaultdict(list)
    for l in open(K+"work/"+df):
        k,full,loc=l.split(); f=loc.rsplit(":",1)[0]
        if k in("theorem","lemma") and (f in deliv[o] or f.replace("LeanLab/Happy/","") in deliv[o]):
            decls[full.split(".")[-1]].append((full,loc,k)); decls[full].append((full,loc,k))
    lines=open(T+tk+"/REPORT.md").read().split("\n"); seen={}
    for a,b in ranges:
        for i in range(a,min(b,len(lines))+1):
            L=lines[i-1]
            for tok in re.findall(r"`([^`]+)`",L):
                for w in re.findall(r"[A-Za-z_][A-Za-z0-9_.']*",tok.split(":")[0].split("(")[0]):
                    for cand in (w, w.split(".")[-1]):
                        for full,loc,k in decls.get(cand,[]):
                            if not (full.endswith("."+cand) or full==cand): continue
                            mark="HEADLINE" if re.search(r"headline|\*\*",L,re.I) else ""
                            short=full.split(".")[-1]
                            defrow=L.lstrip().startswith("|") and re.search(r"`(?:[\w.']+\.)?"+re.escape(short)+r"(?:[ `:]|$)",L) is not None
                            cellstart=re.search(r"\|\s*(?:\*\*)?`(?:[\w.']+\.)?"+re.escape(short)+r"(?:[ `:]|$)",L) is not None
                            score=3 if cellstart else (2 if defrow else 1)
                            if full in seen and seen[full][4]>=score: continue
                            seen[full]=(i,loc,k,mark,score)
    for full,(i,loc,k,mark,_) in sorted(seen.items(),key=lambda x:x[1][0]):
        print(f"{o}\t{i}\t{full}\t{loc}\t{k}\t{mark}")
