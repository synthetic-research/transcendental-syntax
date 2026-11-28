"""VTb c06: the sorting facts (i) and (iv) of R1, and the two executors' sort checks.
(1) Does a mis-sorted variable, without junk and without a two-sort name, separate an eta pair?
    Regime: shapes checked at every nested position, variable sorts unchecked ('nosort').
(2) The two-sort witness of R16 on copies of the agents' executors: gvh (every occurrence) and
    tfsorts (VH's one-sort-per-name-per-payload check)."""
import os
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
import bridge as Bg  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD, A_, B_  # noqa: E402

T21 = PRD(TWO, ONE)
idm = R.ident(T21)[2]
gsp = [[ray(+1, 'p', c), ray(-1, 'q', c)] for c in V.values(T21)]
TY = {'p': T21, 'q': T21}
u1 = V.V('u', ONE)
T = [[ray(-1, 'p', pair(u1, u1))], [ray(+1, 'q', R.fv(T21, 'z'))]]
print('(1) test', V.cstr(T), ': u has ONE declared sort (1) but sits at a 2-position and a 1-position')
print('    full typing:', V.verdict(idm, T, TY, method='brute', detail=True)[1])
for nm, M in (('id_{2x1}', idm), ('its ground split', gsp)):
    print('    nosort regime, %-17s %s' % (nm, V.verdict(M, T, TY, method='brute', typing='nosort', detail=True)))
T2 = [[ray(-1, 'p', pair(V.V('u', ONE), R.fv(ONE, 'k')))], [ray(+1, 'q', R.fv(T21, 'z'))]]
print('    control, a mis-sorted variable used once:', V.cstr(T2))
for nm, M in (('id_{2x1}', idm), ('its ground split', gsp)):
    print('    nosort regime, %-17s %s' % (nm, V.verdict(M, T2, TY, method='brute', typing='nosort', detail=True)))
# random search: mis-sorted variables used once each (no junk, no reuse across sorts)
rng = random.Random(3)
T22 = PRD(TWO, TWO)
id22 = R.ident(T22)[2]
g22 = [[ray(+1, 'p', c), ray(-1, 'q', c)] for c in V.values(T22)]
sep = dec = 0
for _ in range(1500):
    Tt = R.rand_test({'p': (+1, T22), 'q': (-1, T22)}, rng)
    # re-sort every variable occurrence to a random wrong sort, with a fresh name each time
    def mis(t):
        if t[0] == 'V':
            return V.V('m%d' % rng.randrange(10 ** 9), rng.choice([ONE, TWO, T22, SUM(ONE, ONE)]))
        return ('F', t[1], tuple(mis(x) for x in t[2]))
    Tt = [[('ray', r[1], r[2], mis(r[3])) if r[0] == 'ray' else r for r in st] for st in Tt]
    r1, i1 = V.verdict(id22, Tt, {'p': T22, 'q': T22}, method='brute', VB=8, typing='nosort', detail=True)
    r2, i2 = V.verdict(g22, Tt, {'p': T22, 'q': T22}, method='brute', VB=8, typing='nosort', detail=True)
    if i1.get('overflow') or i2.get('overflow'):
        continue
    dec += 1
    sep += r1 != r2
print('    random tests with every variable mis-sorted and used once: %d decided, %d separate id_{2x2} from its '
      'ground split' % (dec, sep))

print('(2) R16 two-sort witness on the agents\' executors (copies)')
T21b = PRD(TWO, PRD(ONE, ONE))
idb = R.ident(T21b)[2]
gb = [[ray(+1, 'p', c), ray(-1, 'q', c)] for c in V.values(T21b)]
Tw = [[ray(-1, 'p', pair(V.V('v', TWO), V.V('v', PRD(ONE, ONE))))], [ray(+1, 'q', R.fv(T21b, 'z'))]]
TYb = {'p': T21b, 'q': T21b}
for nm, M in (('id', idb), ('ground split', gb)):
    print('    %-13s mine %-5s | gvh %s | tfsorts %s' % (nm, V.verdict(M, Tw, TYb, method='brute'),
                                                     Bg.gvh_verdict(M, Tw, TYb), Bg.tfa_verdict(M, Tw, TYb)))
