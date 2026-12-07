#!/usr/bin/env python3
"""neg_tests.py : prove the bar checkers can fail. Copies the inputs to a temp dir, breaks one thing, runs the checker there.
Writes evidence/delivery/negative-BAR.txt (exit code + last output lines)."""
import shutil, subprocess, tempfile, pathlib, re
K = pathlib.Path(__file__).resolve().parent.parent
def tree():
    T = pathlib.Path(tempfile.mkdtemp(prefix='hmk-neg-'))
    for d in ('tools', 'evidence/delivery', 'evidence/axioms', 'evidence/leanchecker', 'evidence/leanchecker-core', 'evidence/leanchecker-boundary',
              'work/happy-mk/Challenge', 'work/happy-core/Challenge'):
        shutil.copytree(K/d, T/d, ignore=shutil.ignore_patterns('*.log') if 'leanchecker' in d else None)
    for f in list((K/'work').glob('*.tsv')) + list((K/'work').glob('*.txt')): shutil.copy(f, T/'work'/f.name)
    for f in ('CHALLENGE-FIDELITY.md', 'REPORT.md'): shutil.copy(K/f, T/f)
    return T
def edit(p, fn):
    s = p.read_text(); t = fn(s); assert t != s, p; p.write_text(t)
def run(name, what, cmd, mutate):
    out = []
    for label, m in (('unbroken copy', None), ('broken copy: ' + what, mutate)):
        T = tree()
        if m: m(T)
        r = subprocess.run(['python3', str(T/'tools'/cmd[0])] + cmd[1:], capture_output=True, text=True)
        bad = [l for l in r.stdout.splitlines() if re.search(r'MISSING|=NO|EXTRA|MISMATCH|NO REPLAY', l)]
        out.append(f'== {label}\n$ {" ".join(cmd)}  -> exit {r.returncode}\n' + '\n'.join(bad[:4] + r.stdout.splitlines()[-1:]))
        shutil.rmtree(T)
    (K/'evidence/delivery'/f'negative-{name}.txt').write_text('\n'.join(out) + '\n')
    print(name, '\n' + '\n'.join(out))
inv0 = (K/'work/inventory.tsv').read_text().splitlines()[0]
run('bar1', 'first inventory row removed', ['count_bars.py', '1'], lambda T: edit(T/'work/inventory.tsv', lambda s: s.split('\n', 1)[1]))
run('bar2', 'one "Why it matches" line removed', ['count_bars.py', '2'], lambda T: edit(T/'CHALLENGE-FIDELITY.md', lambda s: s.replace('Why it matches: ', 'x: ', 1)))
def blank_statement(T):
    edit(T/'CHALLENGE-FIDELITY.md', lambda s: re.sub(r'(theorem HappyChallenge\.Obf4d88d6_r4\.HappyQEC\.Tiling\.happyRTAt_zero)[^\n]*', r'\1 (challenge not generated yet)', s))
run('bar2-statement', 'one quoted challenge statement replaced by the placeholder', ['count_bars.py', '2'], blank_statement)
run('bar4', 'replay line of HappyQEC.MinCut removed', ['count_bars.py', '4'], lambda T: edit(T/'evidence/leanchecker/SUMMARY', lambda s: re.sub(r'(?m)^HappyQEC\.MinCut .*\n', '', s)))
run('bar5', 'sorryAx added to one axiom line', ['count_bars.py', '5'], lambda T: edit(T/'evidence/axioms/axioms-happy-mk.log', lambda s: s.replace('depends on axioms: [', 'depends on axioms: [sorryAx, ', 1)))
run('bar8', 'one con-leche cell in the report table changed from killed to accept', ['check_report_counts.py'], lambda T: edit(T/'REPORT.md', lambda s: s.replace('| killed | killed | partial 4/6 |', '| accept | killed | partial 4/6 |')))
