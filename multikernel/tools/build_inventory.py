#!/usr/bin/env python3
"""build_inventory.py : work/candidates.tsv (tools/scan_headlines.py) -> work/inventory.tsv + work/excluded.tsv.
Exclusions are listed with their reason; two theorems the report names by pattern (legsPartition_0/1/2) are added."""
import os
K=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+"/work/"
EXCL={"Happy.RT.rt_row0":"one of 42 generated per-start row certificates rt_row0..rt_row41 (report line 77 names the range); assembled into the headline rt_all_contiguous, so checked transitively by every kernel, and replayed by leanchecker",
      "Happy.RT.rt_row41":"same as Happy.RT.rt_row0",
      "HappyQEC.GreedyHappy.g00_01":"one of 1722 generated per-region certificates g00_01..g41_41 (report line 74 names the range); assembled into the headline greedy_eq_mincut, so checked transitively by every kernel, and replayed by leanchecker",
      "HappyQEC.GreedyHappy.g41_41":"same as HappyQEC.GreedyHappy.g00_01",
      "HappyQEC.GreedyHappy.grow00":"one of 42 generated per-row assemblers grow00..grow41 (report line 74); assembled into greedy_rows, so checked transitively, and replayed by leanchecker",
      "HappyQEC.GreedyHappy.grow41":"same as HappyQEC.GreedyHappy.grow00"}
DUP={("20261125-einstein-5b4fd229","HappyQEC.rt_all_contiguous"):"the 5b4fd229 report cites the parent's theorem (RTAll.lean re-delivered byte-identical); inventoried once, under 20261125-einstein-288f7234"}
inc=[];exc=[]
for l in open(K+"candidates.tsv"):
    o,line,full,loc,kind,mark=l.rstrip("\n").split("\t")
    if full in EXCL: exc.append([o,line,full,loc,EXCL[full]])
    elif (o,full) in DUP: exc.append([o,line,full,loc,DUP[(o,full)]])
    else: inc.append([o,line,full,loc,mark])
for n,L in (("HappyQEC.Tiling.legsPartition_1",270),("HappyQEC.Tiling.legsPartition_2",271)):
    inc.append(["20261126-einstein-bf4d88d6-r4","169",n,f"HappyQEC/Tiling/Patch.lean:{L}",""])
open(K+"inventory.tsv","w").write("".join("\t".join(r)+"\n" for r in inc))
open(K+"excluded.tsv","w").write("".join("\t".join(r)+"\n" for r in exc))
print(len(inc),"inventoried,",len(exc),"excluded")
