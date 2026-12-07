#!/bin/bash
# leanchecker-replay.sh PROJECT MODLIST LOGDIR : replay every module of a built lake project through `leanchecker`
# (Lean's kernel re-checks each module's new declarations against the environment of its imports).
#   MODLIST: one module per line. leanchecker selects a module AND every module it is a name-prefix of, and runs
#   them as parallel tasks; LEAN_NUM_THREADS=1 makes those tasks run one at a time (bounded memory).
#   Each call: `LEAN_NUM_THREADS=1 leanchecker -v M` inside a 9500M cgroup, logged to LOGDIR/M.log, one line per
#   call in LOGDIR/SUMMARY: module, exit code, modules replayed (the "replaying X" lines), wall time, peak RSS.
#   Resumable: modules already in SUMMARY are skipped.  Env: TOOLCHAIN (default leanprover--lean4---v4.36.0-rc2).
P=$1; L=$2; D=$3; mkdir -p "$D"
export PATH=$HOME/.elan/toolchains/${TOOLCHAIN:-leanprover--lean4---v4.36.0-rc2}/bin:$PATH
cd "$P" || exit 99
LP=$(lake env printenv LEAN_PATH)
date -Is > "$D/START"
while read -r m; do
  [ -z "$m" ] && continue
  grep -q "^$m " "$D/SUMMARY" 2>/dev/null && continue
  t0=$(date +%s)
  { echo "# $(date -Is) cmd: LEAN_NUM_THREADS=1 leanchecker -v $m   (cwd $P, LEAN_PATH from lake env)";
    LEAN_PATH=$LP LEAN_NUM_THREADS=1 systemd-run --user --scope --quiet -p MemoryMax=9500M -p MemorySwapMax=1G \
      /usr/bin/time -v leanchecker -v "$m"; echo "# exit $?"; } > "$D/$m.log" 2>&1
  rc=$(grep '^# exit' "$D/$m.log" | tail -1 | awk '{print $3}')
  n=$(grep -c '^replaying ' "$D/$m.log")
  pk=$(grep -m1 'Maximum resident' "$D/$m.log" | awk '{print $NF}')
  echo "$m rc=$rc replayed=$n wall=$(( $(date +%s) - t0 ))s maxrss_kb=${pk:-?} at=$(date -Is)" >> "$D/SUMMARY"
done < "$L"
date -Is > "$D/DONE"
