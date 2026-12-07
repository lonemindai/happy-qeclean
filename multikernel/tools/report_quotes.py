#!/usr/bin/env python3
"""report_quotes.py : for each work/inventory.tsv row, quote the report's plain-language text at the cited line.
Table rows: the cell with the most prose outside backticks (the "Plain words" cell); other lines: the whole line.
Output TSV: order  line  theorem  quote"""
import re,os
T="/home/openclaw/.openclaw/workspace-einstein/tickets/"; K=T+"20261127-einstein-happy-multikernel/"
TK={"20261126-einstein-aa67a1c7-r2":"20261126-einstein-aa67a1c7"}
for l in open(K+"work/inventory.tsv"):
    o,line,full,loc,mark=l.rstrip("\n").split("\t")
    L=open(T+TK.get(o,o)+"/REPORT.md").read().split("\n")[int(line)-1]
    if L.lstrip().startswith("|"):
        cells=[]; cur=""; code=False; prev=""
        for ch in L.strip().strip("|"):
            if ch=="`": code=not code
            if ch=="|" and not code and prev!="\\": cells.append(cur.strip()); cur=""
            else: cur+=ch
            prev=ch
        cells.append(cur.strip())
        # rejoin cells split on escaped \|
        prose=lambda c: len(re.sub(r"`[^`]*`","",c))
        keep=[c for c in cells if c and not re.fullmatch(r"\s*(?:(?:lean/)?[\w/.]+\.lean:\d+[,\s]*)+",c)
              and not re.search(r"`(?:[\w.']+\.)?"+re.escape(full.split(".")[-1])+r"(?:[ `:(]|$)",c)]
        q="|".join(keep) if keep else max(cells,key=prose)
    else: q=L.strip()
    print(f"{o}\t{line}\t{full}\t{q}")
