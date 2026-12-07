#!/bin/bash
# combined_default.sh : Lean default kernel ONLY on the Combined export (2026-11-28). The three --paranoid attempts never
# reached it. Separate run, separate log dir; its result is not merged into any six-kernel verdict.
K=/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel; P=$K/work/happy-mk
log(){ echo "$(date -Is) $*" >> $K/evidence/PIPELINE.log; }
wake(){ /home/openclaw/.openclaw/workspace-toolsmith/bin/wake-enqueue agent:einstein:ticket-happy-multikernel "[happy-multikernel pipeline] $*" 5 happy-multikernel >> $K/evidence/PIPELINE.log 2>&1; log "wake rc=$? : $*"; }
D=$K/evidence/comparator/Combined-default-only
to=$(( $(date -d 'today 16:30' +%s) - $(date +%s) ))
log "combined default-only start, timeout ${to}s"
DEFAULT_ONLY=1 $K/tools/multikernel-check.sh $P $P/comparator-Combined.json $D 12G $to
log "combined default-only rc=$(cat $D/rc.txt) verdicts: $(cut -f4,10 $D/verdict.tsv | tail -n +2 | sort | uniq -c | tr '\n' ' ')"
wake "Combined default-only finished rc=$(cat $D/rc.txt); finish REPORT.md and deliver before 18:00"
