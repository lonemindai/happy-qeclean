#!/bin/bash
# boundary_fresh.sh : `leanchecker --fresh HappyQEC.Boundary`. With --fresh leanchecker selects exactly that one module
# (no prefix matching) and replays it together with everything it imports into an empty environment.
K=/path/to/orders/multi-kernel-check
D=$K/evidence/leanchecker-boundary-fresh; mkdir -p $D
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH
cd $K/work/happy-mk || exit 99
LP=$(lake env printenv LEAN_PATH); f=$D/HappyQEC.Boundary.log; t0=$(date +%s)
to=$(( $(date -d 'today 17:05' +%s) - t0 ))
{ echo "# $(date -Is) cmd: LEAN_NUM_THREADS=1 leanchecker --fresh -v HappyQEC.Boundary   (timeout ${to}s, cwd $PWD, LEAN_PATH from lake env)"
  LEAN_PATH=$LP LEAN_NUM_THREADS=1 timeout $to /usr/bin/time -v leanchecker --fresh -v HappyQEC.Boundary; echo "# exit $?"; } > $f 2>&1
rc=$(grep '^# exit' $f | tail -1 | awk '{print $3}')
pk=$(grep 'Maximum resident' $f | awk '{print $NF}')
echo "leanchecker --fresh HappyQEC.Boundary rc=$rc replayed=$(grep -c '^replaying ' $f) wall=$(( $(date +%s) - t0 ))s maxrss_kb=${pk:-?} at=$(date -Is)" > $D/SUMMARY
/path/to/host-tools/bin/wake-enqueue session:multi-kernel-check "[multi-kernel-check pipeline] Boundary leanchecker --fresh finished rc=$rc; update bar 4, presubmit, deliver before 18:00" 5 multi-kernel-check >> $K/evidence/PIPELINE.log 2>&1
