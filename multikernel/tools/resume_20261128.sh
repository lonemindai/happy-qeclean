#!/bin/bash
# resume_20261128.sh : resume after the host restart of 2026-11-28 ~04:00 (uptime 04:36 = 36 min).
# State at restart:
#   - Combined comparator attempt 2: Lean paranoid accepts (00:54:29), lean4lean accepts (03:02:35); nanoda,
#     con-leche, con-ron killed by memguard (03:25:29 9291 MB, 03:26:50 12495 MB, 03:28:02 12564 MB; host avail
#     850-1531 MB); Lean default kernel started 03:28:04 and died with the host. Archived as Combined-attempt2.
#   - Boundary replay: leanchecker 10/10 submodules rc=0, replay-one Base + Certs rc=0, Chunks0 stopped.
# Order (serial: one heavy process at a time):
#   1. replay-one HappyQEC.Boundary (the parent: the one module no other call replayed)
#   2. Combined attempt 3 (timeout so it ends by 15:30 CST)
#   3. replay-one Boundary.Chunks0..7 (duplicates of the per-module leanchecker calls) while before 16:30 CST
K=/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel
P=$K/work/happy-mk; D=$K/evidence/leanchecker-boundary
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH
log(){ echo "$(date -Is) $*" >> $K/evidence/PIPELINE.log; }
wake(){ /home/openclaw/.openclaw/workspace-toolsmith/bin/wake-enqueue agent:einstein:ticket-happy-multikernel "[happy-multikernel pipeline] $*" 5 happy-multikernel >> $K/evidence/PIPELINE.log 2>&1; log "wake rc=$? : $*"; }
trap 'rc=$?; [ -f $K/evidence/RESUME28_DONE ] || wake "resume_20261128.sh EXITED rc=$rc before finishing; see evidence/PIPELINE.log"' EXIT
log "resume_20261128 start (host up since $(uptime -s))"
cd $P || exit 99
LP=$(lake env printenv LEAN_PATH)
run(){ # tool module cmd...   (same body as boundary_replay.sh run())
  local tool=$1 m=$2; shift 2
  local f=$D/$tool.$m.log
  grep -q "^$tool $m " $D/SUMMARY 2>/dev/null && return
  local t0=$(date +%s)
  { echo "# $(date -Is) cmd: LEAN_NUM_THREADS=1 $*   (cwd $P, LEAN_PATH from lake env)"
    LEAN_PATH=$LP LEAN_NUM_THREADS=1 systemd-run --user --scope --quiet -p MemoryMax=9500M -p MemorySwapMax=1G \
      /usr/bin/time -v "$@"; echo "# exit $?"; } > $f 2>&1
  local rc=$(grep '^# exit' $f | tail -1 | awk '{print $3}')
  local pk=$(grep 'Maximum resident' $f | awk '{print $NF}')
  local ok=$(grep -c -E '^replaying |^replay-one OK' $f)
  echo "$tool $m rc=$rc ok_lines=$ok wall=$(( $(date +%s) - t0 ))s maxrss_kb=${pk:-?} at=$(date -Is)" >> $D/SUMMARY
}
# 1. parent module
run replay-one HappyQEC.Boundary lean --run $K/tools/replay-one.lean HappyQEC.Boundary
log "replay-one HappyQEC.Boundary: $(grep '^replay-one HappyQEC.Boundary ' $D/SUMMARY)"
# 2. Combined attempt 3
c=Combined
[ -d $K/evidence/comparator/Combined-attempt2 ] || mv $K/evidence/comparator/$c $K/evidence/comparator/Combined-attempt2
end=$(date -d 'today 15:30' +%s); to=$(( end - $(date +%s) ))
if [ $to -gt 3600 ]; then
  log "combined attempt 3 start, timeout ${to}s"
  $K/tools/multikernel-check.sh $P $P/comparator-$c.json $K/evidence/comparator/$c 12G $to
  log "comparator $c (attempt 3) rc=$(cat $K/evidence/comparator/$c/rc.txt) verdicts: $(cut -f10 $K/evidence/comparator/$c/verdict.tsv | tail -n +2 | sort | uniq -c | tr '\n' ' ')"
  python3 $K/tools/split_combined.py >> $K/evidence/PIPELINE.log 2>&1
  wake "Combined attempt 3 finished rc=$(cat $K/evidence/comparator/$c/rc.txt); Chunks replay-one continues until 16:30"
fi
# 3. remaining Boundary replay-one calls while time remains
stop=$(date -d 'today 16:30' +%s)
for s in Chunks0 Chunks1 Chunks2 Chunks3 Chunks4 Chunks5 Chunks6 Chunks7; do
  [ $(date +%s) -lt $stop ] || { log "replay-one Boundary.$s skipped: past 16:30 cutoff"; continue; }
  run replay-one HappyQEC.Boundary.$s lean --run $K/tools/replay-one.lean HappyQEC.Boundary.$s
done
date -Is > $K/evidence/RESUME28_DONE
log "resume_20261128 done: SUMMARY $(grep -c ' rc=0 ' $D/SUMMARY)/$(wc -l < $D/SUMMARY) rc=0"
wake "resume_20261128 DONE: read evidence/PIPELINE.log and evidence/leanchecker-boundary/SUMMARY"
