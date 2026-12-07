#!/bin/bash
# after_build.sh : everything that needs the built work copy, in order, one heavy step at a time.
# Run inside fleet-run (its own cgroup); each step logs to evidence/ and appends a line to evidence/PIPELINE.log.
K=/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel
P=$K/work/happy-mk
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH
log(){ echo "$(date -Is) $*" >> $K/evidence/PIPELINE.log; }
# wake the owning ticket session at each milestone (K-24 queue; positional KEY MESSAGE, lesson einstein#466)
wake(){ /home/openclaw/.openclaw/workspace-toolsmith/bin/wake-enqueue agent:einstein:ticket-happy-multikernel "[happy-multikernel pipeline] $*" 5 happy-multikernel >> $K/evidence/PIPELINE.log 2>&1; log "wake rc=$? : $*"; }
trap 'rc=$?; [ -f $K/evidence/AFTER_BUILD_DONE ] || wake "after_build.sh EXITED rc=$rc before finishing; see evidence/PIPELINE.log"' EXIT
log "after_build start"
wake "build DONE ($(grep -c 'rc=0' $K/evidence/build/SUMMARY)/$(wc -l < $K/evidence/build/SUMMARY) modules rc=0); after_build.sh started"
# 1. Tiling statements: dependency probe, challenge, pre-check (needs the Tiling oleans)
cd $K/work
{ echo "import Lean"; echo "import HappyQEC"; sed -n '/^open Lean/,$p' $K/tools/lean/StmtDeps.lean; echo; echo -n "#stmt_deps"; grep bf4d88d6 inventory.tsv | cut -f3 | tr '\n' ' '; echo; } > draft/Deps_tiling.lean
$K/tools/lean_ro.sh $P $K/work/draft/Deps_tiling.lean $K/work/draft/Deps_tiling.log
PK=/home/openclaw/.openclaw/workspace-einstein/happy-qec/.lake/packages
grep -v 'HappyQEC.Tiling' deps.tsv > deps.tmp; python3 $K/tools/min_imports.py $P $(ls -d $PK/*) $HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/src/lean < draft/Deps_tiling.log >> deps.tmp; mv deps.tmp deps.tsv
python3 $K/tools/gen_challenge.py $P 20261126-einstein-bf4d88d6-r4 >> $K/evidence/PIPELINE.log 2>&1
for c in Obf4d88d6_r4 O288f7234 O40aeb8dc_b; do
  python3 $K/tools/gen_precheck.py $P $c draft/Pre2_$c.lean
  $K/tools/lean_ro.sh $P $K/work/draft/Pre2_$c.lean $K/work/draft/Pre2_$c.log
  log "precheck $c: SAME $(grep -c ^SAME draft/Pre2_$c.log) DIFF $(grep -c ^DIFF draft/Pre2_$c.log) $(grep EXIT= draft/Pre2_$c.log)"
done
# 2. bar-3 negative fixtures (refused before any kernel runs)
for n in neg-const neg-ineq neg-axiom; do
  $K/tools/multikernel-check.sh $P $P/comparator-$n.json $K/evidence/negative/$n 12G 7200
  log "negative $n rc=$(cat $K/evidence/negative/$n/rc.txt) $(tail -1 $K/evidence/negative/$n/verdict.tsv | awk -F'\t' '{print $NF}')"
done
# 2b. core order 20261125-einstein-25508675 at its pin v4.35.0: comparator (re-run after the solution-name fix) + axioms
if [ "$(cat $K/evidence/comparator/O25508675/rc.txt 2>/dev/null)" != 0 ]; then
[ -d $K/evidence/comparator/O25508675 ] && mv $K/evidence/comparator/O25508675 $K/evidence/comparator/O25508675.attempt-$(date +%H%M)
TOOLCHAIN=leanprover--lean4---v4.35.0 $K/tools/multikernel-check.sh $K/work/happy-core $K/work/happy-core/comparator-O25508675.json $K/evidence/comparator/O25508675 12G 21600
wake "core comparator O25508675 finished rc=$(cat $K/evidence/comparator/O25508675/rc.txt)"
log "comparator O25508675 rc=$(cat $K/evidence/comparator/O25508675/rc.txt) verdicts: $(cut -f10 $K/evidence/comparator/O25508675/verdict.tsv | tail -n +2 | sort | uniq -c | tr '\n' ' ')"
fi
TOOLCHAIN=leanprover--lean4---v4.35.0 $K/tools/lean_ro.sh $K/work/happy-core $K/work/happy-core/AxiomsInventory.lean $K/evidence/axioms/axioms-happy-core.log
# 3. the six-kernel comparator run for the lightest order first
for c in Obf4d88d6_r4; do
  [ -f $K/evidence/comparator/$c/rc.txt ] && [ "$(cat $K/evidence/comparator/$c/rc.txt)" = 0 ] && continue
  $K/tools/multikernel-check.sh $P $P/comparator-$c.json $K/evidence/comparator/$c 12G 28800
  log "comparator $c rc=$(cat $K/evidence/comparator/$c/rc.txt) verdicts: $(cut -f10 $K/evidence/comparator/$c/verdict.tsv | tail -n +2 | sort | uniq -c | tr '\n' ' ')"
  wake "comparator $c finished rc=$(cat $K/evidence/comparator/$c/rc.txt)"
done
# 4. leanchecker replay of every module
$K/tools/leanchecker-replay.sh $P $K/work/replay-modules.txt $K/evidence/leanchecker
wake "leanchecker replay finished: $(grep -c 'rc=0' $K/evidence/leanchecker/SUMMARY)/$(wc -l < $K/evidence/leanchecker/SUMMARY) calls rc=0"
log "leanchecker done: $(grep -c 'rc=0' $K/evidence/leanchecker/SUMMARY) calls rc=0 of $(wc -l < $K/evidence/leanchecker/SUMMARY)"
# 5. #print axioms for every inventoried theorem (bar 5)
$K/tools/lean_ro.sh $P $P/AxiomsInventory.lean $K/evidence/axioms/axioms-happy-mk.log
log "axioms printed: $(grep -c 'depends on axioms\|does not depend on any axioms' $K/evidence/axioms/axioms-happy-mk.log) lines"
date -Is > $K/evidence/AXIOMS_DONE
# 6. the remaining comparator runs, lighter orders first
#    288f7234 on its own; the four orders resting on the 2^18-term chunk certificates in ONE combined run
#    (Challenge.Combined / Solution.Combined import their unchanged per-order modules), so the kernels re-check the
#    chunks once instead of four times. Per-theorem rows are split back per order afterwards.
for c in O288f7234 Combined; do
  [ -f $K/evidence/comparator/$c/rc.txt ] && [ "$(cat $K/evidence/comparator/$c/rc.txt)" = 0 ] && continue
  $K/tools/multikernel-check.sh $P $P/comparator-$c.json $K/evidence/comparator/$c 12G 43200
  log "comparator $c rc=$(cat $K/evidence/comparator/$c/rc.txt) verdicts: $(cut -f10 $K/evidence/comparator/$c/verdict.tsv | tail -n +2 | sort | uniq -c | tr '\n' ' ')"
  wake "comparator $c finished rc=$(cat $K/evidence/comparator/$c/rc.txt)"
done
python3 $K/tools/split_combined.py >> $K/evidence/PIPELINE.log 2>&1
log "after_build done"
date -Is > $K/evidence/AFTER_BUILD_DONE
wake "after_build.sh DONE: all steps finished; read evidence/PIPELINE.log"
