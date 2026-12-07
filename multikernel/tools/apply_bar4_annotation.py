#!/usr/bin/env python3
"""apply_bar4_annotation.py : once Producer has LOGGED the bar 4 amendment in the brief, mark bar 4 reported-not-met
in the report draft and proof list. Refuses if the brief carries no such annotation."""
import pathlib, re
K = pathlib.Path(__file__).resolve().parent.parent
brief = pathlib.Path('/home/openclaw/.openclaw/shared/tickets/briefs/20261127-einstein-happy-multikernel.md').read_text()
a = brief[brief.index('\n4. `leanchecker` replays'):]
a = a[:a.index('\n5. ')]
assert 'reported-not-met' in a, 'no bar 4 annotation logged in the brief yet'
def edit(rel, old, new):
    p = K/rel; s = p.read_text(); assert s.count(old) == 1, (rel, old); p.write_text(s.replace(old, new))
edit('work/REPORT-DRAFT.md', '## Bar 4 — leanchecker replay of every module\n', '## Bar 4 — leanchecker replay of every module (reported-not-met)\n')
edit('work/REPORT-DRAFT.md', '<<B4PLAIN>>\n', '<<B4PLAIN>> **Bar 4 is reported-not-met** (Producer annotation, 2026-11-28; the bar\'s wording is unchanged).\n')
edit('proof.md', '## Bar 4\nProof: ', '## Bar 4\nProof: reported-not-met (Producer annotation 2026-11-28). ')
print('applied; logged annotation:', a.strip())
