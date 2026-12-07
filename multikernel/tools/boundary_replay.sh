#!/bin/bash
# boundary_replay.sh : follow-up to the leanchecker replay. The prefix call `leanchecker -v HappyQEC.Boundary`
# (11 modules: the parent + 10 Boundary.* submodules) ended with SIGSEGV (rc=139, 35 min, 6.98 GB peak, no
# memguard kill). This replays each of the 11 modules ALONE, one process each, so a crash or a kernel
# rejection is tied to one module:
#   - the 10 submodules: `leanchecker -v M` (no module has M as a proper name-prefix, so exactly one module)
#   - all 11 (including the parent, which leanchecker cannot select alone): tools/replay-one.lean, a verbatim
#     copy of leanchecker's replayFromImports restricted to exactly one module.
# Waits for mk-after (comparators, up to 12G) to finish first, so the two never compete for memory.
K=/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel
P=$K/work/happy-mk; D=$K/evidence/leanchecker-boundary; mkdir -p $D
log(){ echo "$(date -Is) $*" >> $K/evidence/PIPELINE.log; }
wake(){ /home/openclaw/.openclaw/workspace-toolsmith/bin/wake-enqueue agent:einstein:ticket-happy-multikernel "[happy-multikernel pipeline] $*" 5 happy-multikernel >> $K/evidence/PIPELINE.log 2>&1; log "wake rc=$? : $*"; }
trap 'rc=$?; [ -f $D/DONE ] || wake "boundary_replay.sh EXITED rc=$rc before finishing"' EXIT
while systemctl --user is-active -q mk-after; do sleep 60; done
log "boundary_replay start"
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH
cd $P || exit 99
LP=$(lake env printenv LEAN_PATH)
SUBS="Base Certs Chunks0 Chunks1 Chunks2 Chunks3 Chunks4 Chunks5 Chunks6 Chunks7"
run(){ # tool module cmd...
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
for s in $SUBS; do run leanchecker HappyQEC.Boundary.$s leanchecker -v HappyQEC.Boundary.$s; done
for s in $SUBS; do run replay-one HappyQEC.Boundary.$s lean --run $K/tools/replay-one.lean HappyQEC.Boundary.$s; done
run replay-one HappyQEC.Boundary lean --run $K/tools/replay-one.lean HappyQEC.Boundary
date -Is > $D/DONE
log "boundary_replay done: $(grep -c ' rc=0 ' $D/SUMMARY)/$(wc -l < $D/SUMMARY) rc=0"
wake "boundary_replay finished: $(grep -c ' rc=0 ' $D/SUMMARY)/$(wc -l < $D/SUMMARY) calls rc=0; see evidence/leanchecker-boundary/SUMMARY"
