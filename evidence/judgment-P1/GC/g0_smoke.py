"""GC g0: smoke tests of gcx.py (ground-relation counter) against vtbnd.py (VTb's cover and brute
counters) on R_c+ (unlabelled) and on labelled unions.  Evidence only."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import bridge as BR
from gcx import V, inl, inr, pair, STAR, A_, B_, ONE, TWO, T22

x, y, v, w = V('x', TWO), V('y', TWO), V('v', TWO), V('w', TWO)
TYpq = {'p': TWO, 'q': TWO}
idB = [(((+1, 'p', x), (-1, 'q', x)), None)]
etaB = [(((+1, 'p', A_), (-1, 'q', A_)), None), (((+1, 'p', B_), (-1, 'q', B_)), None)]
etaB_l = [(st, 'e') for st, _ in etaB]
tests = {
    'gen+eps': [(((-1, 'p', v),), None), (((+1, 'q', w),), None)],
    'gen+[a]': [(((-1, 'p', v),), None), (((+1, 'q', A_),), None)],
    'a+[a]': [(((-1, 'p', A_),), None), (((+1, 'q', A_),), None)],
    'a+[b]': [(((-1, 'p', A_),), None), (((+1, 'q', B_),), None)],
    'a+[b]+[]': [(((-1, 'p', A_),), None), (((+1, 'q', B_),), None), ((), None)],
    'relay[-p(u),+q(a)]': [(((-1, 'p', v), (+1, 'q', A_)), None)],
    'relay[-p(u),+q(u)]': [(((-1, 'p', v), (+1, 'q', v)), None)],
    'relay[-p(u),+q(u)]+[]': [(((-1, 'p', v), (+1, 'q', v)), None), ((), None)],
    'empty': [],
    'gen+split': [(((-1, 'p', v),), None), (((+1, 'q', A_),), None), (((+1, 'q', B_),), None)],
    'gen+labcover': [(((-1, 'p', v),), None), (((+1, 'q', w),), 'c'), (((+1, 'q', A_),), 'c')],
}
n = agree = 0
for name, T in tests.items():
    for mname, M in [('id', idB), ('eta', etaB), ('eta_lab', etaB_l)]:
        g, gi = G.verdict(M, T, TYpq, detail=True)
        wc, wi = BR.wverdict(M, T, TYpq, method='cover')
        wb, wbi = BR.wverdict(M, T, TYpq, method='brute', VB=8)
        n += 1
        ok = (g == wc == wb) or (g == wc and wbi.get('overflow'))
        agree += ok
        print('%-22s %-8s gcx=%-5s %-28s cover=%-5s %-34s brute=%-5s %s' % (
            name, mname, g, gi, wc, {k: wi[k] for k in wi if k in ('classes', 'why', 'exact')},
            wb, {k: wbi[k] for k in wbi if k in ('classes', 'overflow', 'why')}))
print('agreement (brute overflow tolerated):', agree, '/', n)
