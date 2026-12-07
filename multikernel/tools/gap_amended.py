import sys, json
sys.path.insert(0, '/home/openclaw/.openclaw/workspace-toolsmith/d177'); import gapscan
from pathlib import Path
O = '20261127-einstein-happy-multikernel'
L = json.load(open('/home/openclaw/.openclaw/shared/cadre-ops/open-orders.json'))
L = L.get('orders', L) if isinstance(L, dict) else L
rec = L[O] if isinstance(L, dict) else next(o for o in L if o.get('id') == O)
am = rec.get('amendments', [])
names = [a for a in sys.argv[1:]]
res = gapscan.scan([(n, Path(n)) for n in names], brief=open('/home/openclaw/.openclaw/shared/tickets/briefs/%s.md' % O).read(), amendments=am)
print('ok', res['ok'], 'amendments', len(am), 'reported_bars', res['reported_bars'])
for h in res['hits']: print(str(h)[:300])
