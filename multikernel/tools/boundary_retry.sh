#!/bin/bash
# boundary_retry.sh : second try at the one leanchecker call that crashed (SIGSEGV), now with an unlimited
# stack, so that leanchecker itself (not only replay-one) gives a verdict on the parent HappyQEC.Boundary.
K=/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel
D=$K/evidence/leanchecker-boundary-retry; mkdir -p $D
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH
cd $K/work/happy-mk || exit 99
LP=$(lake env printenv LEAN_PATH); f=$D/HappyQEC.Boundary.log; t0=$(date +%s)
ulimit -s unlimited
{ echo "# $(date -Is) cmd: ulimit -s unlimited; LEAN_NUM_THREADS=1 leanchecker -v HappyQEC.Boundary   (cwd $PWD, LEAN_PATH from lake env)"
  LEAN_PATH=$LP LEAN_NUM_THREADS=1 timeout 5400 /usr/bin/time -v leanchecker -v HappyQEC.Boundary; echo "# exit $?"; } > $f 2>&1
rc=$(grep '^# exit' $f | tail -1 | awk '{print $3}')
pk=$(grep 'Maximum resident' $f | awk '{print $NF}')
echo "leanchecker HappyQEC.Boundary(prefix,ulimit-s-unlimited) rc=$rc replayed=$(grep -c '^replaying ' $f) wall=$(( $(date +%s) - t0 ))s maxrss_kb=${pk:-?} at=$(date -Is)" > $D/SUMMARY
/home/openclaw/.openclaw/workspace-toolsmith/bin/wake-enqueue agent:einstein:ticket-happy-multikernel "[happy-multikernel pipeline] Boundary leanchecker retry finished rc=$rc; update bar 4, presubmit, deliver before 18:00" 5 happy-multikernel >> $K/evidence/PIPELINE.log 2>&1
