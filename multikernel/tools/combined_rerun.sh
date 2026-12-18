#!/bin/bash
# combined_rerun.sh : second run of the Combined comparator (batches O5b4fd229, Oaa67a1c7_r2, O40aeb8dc_a, O40aeb8dc_b).
# Attempt 1 (evidence/comparator/Combined-attempt1) never reached a kernel: lake could not build Solution.O40aeb8dc_a,
# a stale 11:55 copy written before gen_challenge.py line 46 gained `_root_.` (each theorem resolved to itself).
# That file alone was patched to the generator's form; Challenge files and comparator JSON are unchanged.
# Waits for mk-boundary (one heavy step at a time), then runs, splits per order, logs and wakes.
K=/path/to/orders/multi-kernel-check
P=$K/work/happy-mk
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH
log(){ echo "$(date -Is) $*" >> $K/evidence/PIPELINE.log; }
wake(){ /path/to/host-tools/bin/wake-enqueue session:multi-kernel-check "[multi-kernel-check pipeline] $*" 5 multi-kernel-check >> $K/evidence/PIPELINE.log 2>&1; log "wake rc=$? : $*"; }
trap 'rc=$?; [ -f $K/evidence/COMBINED2_DONE ] || wake "combined_rerun.sh EXITED rc=$rc before finishing; see evidence/PIPELINE.log"' EXIT
while systemctl --user is-active -q mk-boundary; do sleep 60; done
log "combined_rerun start"
c=Combined
$K/tools/multikernel-check.sh $P $P/comparator-$c.json $K/evidence/comparator/$c 12G 43200
log "comparator $c (attempt 2) rc=$(cat $K/evidence/comparator/$c/rc.txt) verdicts: $(cut -f10 $K/evidence/comparator/$c/verdict.tsv | tail -n +2 | sort | uniq -c | tr '\n' ' ')"
python3 $K/tools/split_combined.py >> $K/evidence/PIPELINE.log 2>&1
date -Is > $K/evidence/COMBINED2_DONE
wake "combined_rerun DONE: Combined attempt 2 rc=$(cat $K/evidence/comparator/$c/rc.txt); read evidence/PIPELINE.log"
