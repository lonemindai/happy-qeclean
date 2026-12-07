#!/usr/bin/env python3
"""mk_verdict.py CONFIG COMPARATOR_LOG RC OUT_TSV T0 T1 : per-theorem verdict table from a `lake comparator --paranoid` log
(used by multikernel-check.sh; can be re-run on a saved log). T0/T1 = run start/end epoch, for the memguard-kill lookup."""
import json,os,sys,re,datetime
cfg,log,rc,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4]
t0,t1=int(sys.argv[5]),int(sys.argv[6])
names=json.load(open(cfg))["theorem_names"]
txt=open(log).read()
K=["Lean default","Lean paranoid","lean4lean","nanoda","con-leche","con-ron"]
kv={}
for k in K:
    if re.search(re.escape(k)+r" kernel accepts the solution",txt): kv[k]="accept"
    elif re.search(re.escape(k)+r" kernel rejected the solution|Error while interacting with "+re.escape(k),txt): kv[k]="REJECT"
    else: kv[k]="not-reached"
# a host-guard kill is not a kernel verdict: memguard SIGKILLs the largest process when the host runs out of memory,
# and comparator then prints "<kernel> kernel rejected the solution". Read memguard's log for kills inside this run.
COMM={"leanchecker":"Lean default","leanchecker-paranoid":"Lean paranoid","lean4lean":"lean4lean","nanoda_bin":"nanoda","con-leche":"con-leche","con-ron":"con-ron"}
killed=[]
try:
    for l in open(os.environ.get("MEMGUARD_LOG","/home/openclaw/.openclaw/workspace-toolsmith/memguard/kills.jsonl")):
        r=json.loads(l)
        t=datetime.datetime.strptime(r["t"],"%Y-%m-%dT%H:%M:%S%z").timestamp()
        if t0-5<=t<=t1+5 and r.get("action")=="KILL":
            c=r["victim"]["comm"]; killed.append(f'{c} pid {r["victim"]["pid"]} {r["victim"]["tot_mb"]} MB at {r["t"]}')
            k15={n[:15]:k for n,k in COMM.items()}  # Linux cuts comm to 15 characters
            if c in k15: kv[k15[c]]=f'KILLED(memguard {r["victim"]["tot_mb"]}MB)'
except FileNotFoundError: pass
if killed: print("memguard kills during this run: "+"; ".join(killed))
mism=re.findall(r"theorem statement do not match: '([^']+)'|Const does not match between challenge and target '([^']+)'|Const not found in (?:challenge|solution):? '([^']+)'",txt)
mism=[a or b or c for a,b,c in mism]
axbad=re.findall(r"Illegal axiom detected: '([^']+)'",txt)
kernels_started=re.search(r"Running .* kernel on solution",txt) is not None
okline="Your solution is okay!" in txt
rows=[]
for n in names:
    if mism: st="MISMATCH("+",".join(mism)+")"
    elif kernels_started or okline: st="match"
    else: st="not-reached"
    if axbad: ax="FORBIDDEN("+",".join(axbad)+")"
    elif kernels_started or okline: ax="ok"
    else: ax="not-reached"
    cells=[kv[k] for k in K]
    v="PASS"
    done=sum(c in ("accept","REJECT") for c in cells)
    if rc==0 and okline and all(c=="accept" for c in cells): pass
    elif rc in (137,-9,124) or rc>128 or any(c.startswith("KILLED") for c in cells):
        v=f"PARTIAL(rc={rc}; kernels completed {done}/6"+("; killed: "+",".join(k for k,c in zip(K,cells) if c.startswith("KILLED")) if any(c.startswith("KILLED") for c in cells) else "")+")"
    elif mism or axbad or "REJECT" in cells: v="REFUSED"
    elif not kernels_started: v=f"NOT-RUN(rc={rc}; build/export did not finish: see comparator.log)"
    else: v=f"PARTIAL(rc={rc}; kernels completed {done}/6)"
    rows.append([n,st,ax]+cells+[v])
with open(out,"w") as f:
    f.write("\t".join(["theorem","statement","axioms"]+K+["verdict"])+"\n")
    for r in rows: f.write("\t".join(r)+"\n")
print(f"{out}: {len(rows)} theorems; verdicts: "+", ".join(sorted(set(r[-1] for r in rows))))
