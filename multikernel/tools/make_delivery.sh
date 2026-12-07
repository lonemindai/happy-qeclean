#!/bin/bash
# make_delivery.sh : rebuild evidence/delivery/ (small, uniquely named extracts) from the saved evidence.
cd "$(dirname "$0")/.." || exit 1
O=evidence/delivery; rm -rf $O; mkdir -p $O
for d in O25508675 O288f7234 Obf4d88d6_r4 O5b4fd229 Oaa67a1c7_r2 O40aeb8dc_a O40aeb8dc_b; do cp evidence/comparator/$d/verdict.tsv $O/verdict-$d.tsv; done
for d in evidence/negative/*/; do n=$(basename $d); cp $d/verdict.tsv $O/verdict-$n.tsv; done
{ echo "Key lines of every saved comparator log (statement/axiom errors, kernel start/verdict, exit). Full logs stay in evidence/."
  for f in evidence/comparator/*/comparator.log evidence/negative/*/comparator.log; do
    echo; echo "== $f"
    grep -E 'Sandbox disabled|Running .*kernel|accepts|rejected|do not match|Illegal axiom|Your solution|^# |exit' $f | grep -v 'Exporting\|warning: .*imports' | cut -c1-220
  done; } > $O/comparator-digest.txt
cp evidence/leanchecker/SUMMARY $O/leanchecker-happy-mk-SUMMARY.txt
cp evidence/leanchecker-core/SUMMARY $O/leanchecker-happy-core-SUMMARY.txt
cp evidence/leanchecker-boundary/SUMMARY $O/leanchecker-boundary-SUMMARY.txt
{ echo "Line 1 of every saved replay log (the saved command); the ticket folder is written as K."; for d in evidence/leanchecker evidence/leanchecker-core evidence/leanchecker-boundary evidence/leanchecker-boundary-retry evidence/leanchecker-boundary-fresh; do echo "== $d"; for f in $d/*.log; do printf "%s: " "$(basename $f .log)"; head -1 $f | sed "s|$PWD|K|g; s|^# [^ ]* cmd: ||; s|  *(cwd.*||; s|  *(timeout \([0-9]*s\), cwd.*| (timeout \1)|"; done; done; } > $O/leanchecker-commands.txt
cp evidence/rejects-vs-kills.txt evidence/memguard-kills-matched.jsonl $O/
cp evidence/comparator/Combined-default-only/verdict.tsv $O/default-only-Combined.tsv
[ -f evidence/leanchecker-boundary-retry/SUMMARY ] && cp evidence/leanchecker-boundary-retry/SUMMARY $O/leanchecker-retry-SUMMARY.txt
[ -f evidence/leanchecker-boundary-fresh/SUMMARY ] && cp evidence/leanchecker-boundary-fresh/SUMMARY $O/leanchecker-fresh-SUMMARY.txt
cp evidence/axioms/axioms-happy-mk.log evidence/axioms/axioms-happy-core.log $O/
n=$(cat work/lesson.num); awk -v h="## einstein#$n." 'index($0,h)==1{p=1;print;next} p&&/^## /{exit} p' ../../memory/LESSONS.md > $O/LESSONS-excerpt.md
awk 'index($0,"## einstein#632.")==1{p=1;print;next} p&&/^## /{exit} p' ../../memory/LESSONS.md >> $O/LESSONS-excerpt.md
cp NOTES-MAIN.md $O/host-notes.md
cp evidence/leanchecker-boundary-fresh/HappyQEC.Boundary.log $O/leanchecker-fresh.log
cp evidence/leanchecker-boundary/STOPPED-deliberately-replay-one.Chunks3.log $O/replay-one-Chunks3.log
for f in work/happy-core/Challenge/O25508675.lean work/happy-mk/Challenge/O*.lean work/happy-mk/Challenge/Neg*.lean; do cp $f $O/Challenge-$(basename $f); done
# failure-case tests of the checkers (bar 8 reads REPORT.md, so build the report first)
python3 tools/neg_tests.py >/dev/null || exit 1
