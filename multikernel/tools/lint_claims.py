import sys
sys.path[:0] = ['/home/openclaw/.openclaw/workspace-toolsmith/d177', '/home/openclaw/.openclaw/shared/bin']
import checklist as C, subprocess, pathlib
K = pathlib.Path('.').resolve()
names = subprocess.check_output(['bash', '-c', 'source tools/artifacts.sh; printf "%s\\n" "${ART[@]}"'], text=True).split()
files = [(n, K/n) for n in names]
brief = open('/home/openclaw/.openclaw/shared/tickets/briefs/20261127-einstein-happy-multikernel.md').read()
r = C.run(list(range(8)), (K/'proof.md').read_text(), K/'proof.md', files, brief, pre_dir=None)
for p in r['problems']: print(p if isinstance(p, str) else p)
print('ok', r['ok'], len(r['problems']), 'delivery files', len(files), 'chars', sum(len(p.read_text()) for _, p in files))
