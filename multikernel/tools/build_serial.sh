#!/bin/bash
# build_serial.sh PROJECT MODLIST LOGDIR : `lake build M` one module at a time in the order of MODLIST,
# each inside a cgroup capped at 9500M (lake + its lean children), logging exit code, wall time, peak RSS.
P=$1; L=$2; D=$3; mkdir -p $D
export PATH=$HOME/.elan/toolchains/${TOOLCHAIN:-leanprover--lean4---v4.36.0-rc2}/bin:$PATH
cd $P; date -Is > $D/START
while read -r m; do
  [ -z "$m" ] && continue
  if grep -q "^$m " $D/SUMMARY 2>/dev/null; then continue; fi   # resumable
  t0=$(date +%s)
  systemd-run --user --scope --quiet -p MemoryMax=9500M -p MemorySwapMax=1G \
    /usr/bin/time -v lake build "$m" > $D/$m.log 2>&1
  rc=$?; t1=$(date +%s)
  pk=$(grep -m1 'Maximum resident' $D/$m.log | awk '{print $NF}')
  echo "$m rc=$rc wall=$((t1-t0))s lake_maxrss_kb=${pk:-?} at=$(date -Is)" >> $D/SUMMARY
done < $L
date -Is > $D/DONE
