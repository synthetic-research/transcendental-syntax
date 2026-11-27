"""VH t6: the necessity claims (H section 1.8): dropping one ingredient of P_sh gives a test that
separates id_B from eta_B. Each regime is P_sh with exactly one ingredient changed. For H3_c two
weakenings: (a) no partner condition at all; (b) R00's at-most-one-partner kept for the rays of
non-alternative stars, with partners in one split counted once, and no condition on bundles.
Evidence only."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from vh import Var, hat, ray, cstr, verdict, L, Rr, dot, partners, splits, skel  # noqa: E402

a_, b_ = hat('a'), hat('b')
x = Var('x', 'B')
idB = [[ray(+1, 'i', x), ray(-1, 'o', x)]]
etaB = [[ray(+1, 'i', a_), ray(-1, 'o', a_)], [ray(+1, 'i', b_), ray(-1, 'o', b_)]]
TB = {'i': 'B', 'o': 'B'}
uB, wB = Var('u', 'B'), Var('w', 'B')


def show(nm, T, **kw):
    r1 = verdict(idB, T, TB, detail=True, **kw)
    r2 = verdict(etaB, T, TB, detail=True, **kw)
    print('  %-58s id_B %-5s eta_B %-5s %s | %s' % (nm + ' ' + cstr(T), r1[0], r2[0], r1[1], r2[1]))


print('== P_sh itself on the necessity tests ==')
for T in ([[ray(-1, 'i', L)], [ray(+1, 'o', wB)]], [[ray(-1, 'i', a_), ray(-1, 'i', b_)], [ray(+1, 'o', wB)]],
          [[ray(-1, 'i', a_)], [ray(+1, 'o', wB)]], [[ray(-1, 'i', uB)], [ray(+1, 'o', wB)]],
          [[ray(-1, 'i', uB), ray(+1, 'o', a_)]]):
    show('P_sh', T)
print('== typed universe dropped (typing none) ==')
show('untyped', [[ray(-1, 'i', L)], [ray(+1, 'o', wB)]], typing='none')
print('== sortedness dropped (typing nosort), at id_B par id_Y vs eta_B par id_Y ==')
y = Var('y')
idY = [[ray(+1, 'qi', y), ray(-1, 'qo', y)]]
u0 = Var('u')                      # unsorted: used at a B position and at an R00 position
Ts = [[ray(-1, 'i', u0), ray(-1, 'qi', dot(Rr, u0))], [ray(+1, 'o', wB)], [ray(+1, 'qo', dot(Rr, L))]]
for mode in ('nosort', 'full'):
    print('  %s typing=%s: id %s, eta %s' % (cstr(Ts), mode, verdict(idB + idY, Ts, TB, typing=mode, detail=True),
                                              verdict(etaB + idY, Ts, TB, typing=mode, detail=True)))
print('== typed duality dropped (ES2022 duality inside P_sh) ==')
show('D', [[ray(-1, 'i', a_)], [ray(+1, 'o', wB)]], duality='D')
show('D', [[ray(-1, 'i', uB), ray(+1, 'o', a_)]], duality='D')
print('== counting up to alternatives dropped (exact classes) ==')
show('exact', [[ray(-1, 'i', uB)], [ray(+1, 'o', wB)]], counting='exact')

print('== H3_c dropped, reading (a): no partner condition ==')
show('none', [[ray(-1, 'i', a_), ray(-1, 'i', b_)], [ray(+1, 'o', wB)]], partner='none')
# search for any separating test under reading (a)
pool = [ray(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in (a_, b_, uB, wB)]
stars = [[r] for r in pool] + [list(c) for c in itertools.combinations(pool, 2)]
rng = random.Random(9)
tests = [[]] + [[s] for s in stars] + [list(c) for c in itertools.combinations(stars, 2)] + \
        [rng.sample(stars, 3) for _ in range(1000)]
sep = [T for T in tests if verdict(idB, T, TB, VB=7, partner='none') != verdict(etaB, T, TB, VB=7, partner='none')]
print('  exhaustive search, VB=7, %d tests (<= 2 stars of <= 2 rays, both signs; + 1000 random 3-star): %d separate'
      % (len(tests), len(sep)))
for T in sep[:3]:
    print('    SEPARATING', cstr(T))


def verdict_h3_nonalt(M, T, TY):
    """reading (b): H3 for the rays of non-alternative stars (partners in one split count once)."""
    X = list(M) + list(T)
    side = [0] * len(M) + [1] * len(T)
    if not vh.typed(X, TY):
        return False
    P = partners(X, TY, 'Dc')
    alt, ok = splits(X, side, TY)
    if not ok:
        return False
    for (i, p), ps in P.items():
        if i in alt:
            continue
        if len({skel(alt, X, j, q) for (j, q) in ps}) > 1:
            return False
        if len({j for (j, q) in ps}) != len(ps):
            return False
    return verdict(M, T, TY, partner='none')


T = [[ray(-1, 'i', a_), ray(-1, 'i', b_)], [ray(+1, 'o', wB)]]
print('== H3_c dropped, reading (b): copycat %s: id_B %s, eta_B %s ==' % (cstr(T), verdict_h3_nonalt(idB, T, TB),
                                                                       verdict_h3_nonalt(etaB, T, TB)))
