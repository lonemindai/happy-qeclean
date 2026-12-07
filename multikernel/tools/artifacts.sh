# the delivery set, in checker-cap order (big unchanged files last); source me from the ticket dir
D=evidence/delivery
ART=(REPORT.md INVENTORY.md tools/multikernel-check.sh tools/mk_verdict.py tools/count_bars.py tools/gen_challenge.py tools/split_combined.py tools/check_report_counts.py tools/neg_tests.py tools/rejects_vs_kills.py tools/leanchecker-replay.sh tools/replay-one.lean
 $D/comparator-digest.txt $D/verdict-*.tsv $D/rejects-vs-kills.txt $D/memguard-kills-matched.jsonl $D/host-notes.md $D/leanchecker-fresh.log $D/replay-one-Chunks3.log $D/default-only-Combined.tsv tools/boundary_fresh.sh tools/combined_default.sh $D/negative-*.txt $D/LESSONS-excerpt.md $D/leanchecker-*.txt $D/axioms-*.log CHALLENGE-FIDELITY.md $D/Challenge-*.lean)
