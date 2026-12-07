#!/usr/bin/env python3
"""finalize_report.py PLAIN_TAIL RUN_TEXT : fill work/REPORT-DRAFT.md placeholders and write REPORT.md."""
import sys, pathlib
K = pathlib.Path(__file__).resolve().parent.parent
n = (K/'work/lesson.num').read_text().strip()
s = (K/'work/REPORT-DRAFT.md').read_text()
fill = {'<<DEFAULTPLAIN>>': sys.argv[1], '<<DEFAULTRUN>>': sys.argv[2], '<<N>>': n,
        '<<LESSONS>>': f'einstein#{n}, einstein#632 (excerpt of both: evidence/delivery/LESSONS-excerpt.md). uses: einstein#424, einstein#589. '
        'Pre-flight on the 11-28 resume: core lessons file read, context-pack --tags lean,verification,memguard, '
        "grep of the lessons archive for 'comparator|multikernel'."}
def summary(d):
    p = K/'evidence'/d/'SUMMARY'
    return p.read_text().strip() if p.exists() else ''
def rc(line):
    return line.split(' rc=')[1].split()[0]
retry, fresh = summary('leanchecker-boundary-retry'), summary('leanchecker-boundary-fresh')
assert retry and rc(retry) != '0', 'retry state changed: rewrite the bar-4 texts'
import os
assert fresh or os.environ.get('ALLOW_PENDING'), 'the --fresh run has not finished: no report yet'
fill['<<B4RETRY>>'] = (f'the same prefix call with an unlimited stack did not accept either (exit {rc(retry)}, '
                       'evidence/delivery/leanchecker-retry-SUMMARY.txt); a crash is not a kernel rejection.')
cmd = ('`leanchecker --fresh -v HappyQEC.Boundary` (tools/boundary_fresh.sh) selects exactly that one module and replays it '
       'together with everything it imports into an empty environment')
if not fresh:
    fill['<<B4PLAIN>>'] = ("leanchecker itself accepted 135 of 136 modules in one project and 3 of 3 in the other. The last one "
                           "(HappyQEC.Boundary) has so far been accepted only by a one-module copy of leanchecker's replay code. No module was rejected.")
    fill['<<B4FRESH>>'] = cmd + ': still running when this interim report was built.'
    fill['<<B4TOTAL>>'] = 'happy-mk 135 of 136 modules with declarations accepted by leanchecker itself and 1 (the parent HappyQEC.Boundary) so far only by replay-one, happy-core 3 of 3;'
elif rc(fresh) == '0':
    fill['<<B4PLAIN>>'] = ("every module was replayed through Lean's own kernel with leanchecker: all accepted. The last one "
                           "(HappyQEC.Boundary) needed leanchecker's single-module mode, after the normal call covering it crashed twice.")
    fill['<<B4FRESH>>'] = cmd + ': rc=0, accepted (evidence/delivery/leanchecker-fresh-SUMMARY.txt). So the parent has a verdict from leanchecker itself.'
    fill['<<B4TOTAL>>'] = 'happy-mk 136 of 136 modules with declarations accepted by leanchecker itself, happy-core 3 of 3;'
else:
    fill['<<B4PLAIN>>'] = ("leanchecker itself accepted 135 of 136 modules in one project and 3 of 3 in the other. It gave no verdict on the "
                           "last one (HappyQEC.Boundary), which was accepted only by a one-module copy of leanchecker's replay code. No module was rejected.")
    why = ('124 is the code `timeout` gives when its limit (7,743 s) fires, and the /usr/bin/time summary inside it is missing too. '
           'The file stamps give 7,612 s for the run; that 131 s gap is unexplained. The memory guard records no kill after 12:01 that day. '
           'The run printed no rejection, no error and no progress lines, so how far it got is not known (evidence/delivery/leanchecker-fresh.log). ') if rc(fresh) == '124' else ''
    fill['<<B4FRESH>>'] = (cmd + f': it ended with exit {rc(fresh)} and did not accept (evidence/delivery/leanchecker-fresh-SUMMARY.txt). '
                           + why + 'Bar 4 is short by this one module.')
    fill['<<B4TOTAL>>'] = 'happy-mk 135 of 136 modules with declarations accepted by leanchecker itself and 1 (the parent HappyQEC.Boundary) only by replay-one, happy-core 3 of 3;'
for k, v in fill.items():
    assert k in s, k
    s = s.replace(k, v)
assert '<<' not in s
(K/'REPORT.md').write_text(s)
