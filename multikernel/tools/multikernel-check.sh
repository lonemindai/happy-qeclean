#!/bin/bash
# multikernel-check.sh — one-command six-kernel check of a Lean solution against its challenge.
#
# Usage:
#   multikernel-check.sh PROJECT CONFIG LOGDIR [MEMMAX] [TIMEOUT_S]
#     PROJECT  lake project holding the challenge and solution modules (needs lake-manifest.json, built once)
#     CONFIG   comparator JSON (challenge_module, solution_module, theorem_names, permitted_axioms)
#     LOGDIR   where comparator.log (every output line time-stamped), time.txt, rc.txt and verdict.tsv go
#     MEMMAX   cgroup memory cap for the whole run (default 12G; lake + exporter + every kernel)
#     TIMEOUT_S  wall-clock cap (default 21600 = 6 h)
#   Env: TOOLCHAIN (default leanprover--lean4---v4.36.0-rc2)
#        DEFAULT_ONLY=1 drops --paranoid (Lean default kernel only; the other five cells stay not-reached, so
#        the verdict is PARTIAL 1/6 at best, never PASS).
#
# What it runs: `lake comparator --config CONFIG --paranoid --inadvisably-no-sandbox`.
#   --paranoid adds leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron to Lean's default kernel
#   (six kernels).  --inadvisably-no-sandbox because bwrap is not installed on Abraham (no sudo); this is a
#   disclosed weakening: the project's build and export run unsandboxed, as the invoking user.
#
# What it writes (verdict.tsv, one row per theorem in CONFIG):
#   theorem  statement  axioms  Lean-default  Lean-paranoid  lean4lean  nanoda  con-leche  con-ron  verdict
#   statement/axioms: match/MISMATCH, ok/FORBIDDEN, or not-reached.  kernel cells: accept / REJECT / not-reached.
#   verdict: PASS only when comparator exited 0 and all six kernels printed "accepts".  A run that was killed
#   (signal, OOM, timeout, host freeze; memguard kills are read from workspace-toolsmith/memguard/kills.jsonl)
#   or that stopped early is PARTIAL with the kernels completed so far;
#   it is never written as PASS.
# Kernel verdicts are per export: comparator exports all CONFIG theorems (with their dependency closure) into
# one file and each kernel checks that file, so a kernel's "accepts" covers every theorem in CONFIG.  A rejection
# is localised by re-running with a one-theorem CONFIG.
set -u
PROJECT=$1; CONFIG=$2; LOGDIR=$3; MEMMAX=${4:-12G}; TO=${5:-21600}
TC=${TOOLCHAIN:-leanprover--lean4---v4.36.0-rc2}
export PATH=$HOME/.elan/toolchains/$TC/bin:$PATH
mkdir -p "$LOGDIR"; LOG=$LOGDIR/comparator.log
CMD=(lake comparator --config "$CONFIG" --paranoid --inadvisably-no-sandbox)
[ -n "${DEFAULT_ONLY:-}" ] && CMD=(lake comparator --config "$CONFIG" --inadvisably-no-sandbox)
{ echo "# multikernel-check $(date -Is)"; echo "# project $PROJECT"; echo "# config $CONFIG sha256 $(sha256sum "$CONFIG" | cut -c1-64)";
  echo "# toolchain $TC ($(lean --version))"; echo "# cmd ${CMD[*]}"; echo "# memmax $MEMMAX timeout ${TO}s"; } > "$LOG"
cd "$PROJECT" || exit 99
start=$(date +%s)
systemd-run --user --scope --quiet -p MemoryMax=$MEMMAX -p MemorySwapMax=1G \
  /usr/bin/time -v -o "$LOGDIR/time.txt" timeout -s KILL "$TO" "${CMD[@]}" 2>&1 \
  | while IFS= read -r line; do printf '%s %s\n' "$(date +%H:%M:%S)" "$line"; done >> "$LOG"
rc=${PIPESTATUS[0]}
echo "$rc" > "$LOGDIR/rc.txt"
echo "# exit $rc after $(( $(date +%s) - start )) s, $(date -Is)" >> "$LOG"
python3 "$(dirname "$(readlink -f "$0")")/mk_verdict.py" "$CONFIG" "$LOG" "$rc" "$LOGDIR/verdict.tsv" "$start" "$(date +%s)"
exit $rc
