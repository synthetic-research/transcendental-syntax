"""VH t7: the common fragment (H section 1.11) and ~E-invariance. (a) On R00 placements, P_sh
against R00's pole, on random R00 members and tests. (b) ~E-equivalent typed members (renaming,
ray order, plain rays) against random tests with alternatives. (c) Two edge cases: a plain ray
carrying a case-sorted variable; alternatives with two rays at one R00 site, presented in two
ray orders (position-based shadows). Evidence only."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, Fn, hat, ray, pad, cstr, verdict, r00, L, Rr, dot, canon_E  # noqa: E402

rng = random.Random(17)


def r00term(rng, k, depth=2):
    c = rng.random()
    if depth == 0 or c < 0.4:
        return rng.choice([L, Rr, Var('x%d' % k), Var('y%d' % k)])
    if c < 0.8:
        return dot(r00term(rng, k, depth - 1), r00term(rng, k, depth - 1))
    return Fn('h', r00term(rng, k, depth - 1))


print('== (a) R00 placements: P_sh versus R00 pole ==')
sites = ['a', 'b', 'c']
dis = n = 0
npass = 0
for _ in range(3000):
    M = []
    for k in range(rng.randint(1, 3)):
        M.append([ray(rng.choice([+1, -1]), rng.choice(sites), r00term(rng, k)) for _ in range(rng.randint(1, 2))]
                 + ([pad(r00term(rng, k))] if rng.random() < 0.2 else []))
    T = []
    for k in range(rng.randint(0, 3)):
        T.append([ray(rng.choice([+1, -1]), rng.choice(sites), r00term(rng, k + 5)) for _ in range(rng.randint(1, 2))])
    n += 1
    v1, v2 = verdict(M, T, {}, VB=8), r00(M, T, VB=8)
    npass += v2
    if v1 != v2:
        dis += 1
        print('  DISAGREE', cstr(M), '|', cstr(T), v1, v2)
print('  %d random R00 member/test pairs (sites a, b, c; payloads over l, r, ., h, variables): R00 passes %d;'
      ' %d disagreements' % (n, npass, dis))

print('== (b) ~E-equivalent typed members against tests with alternatives ==')
a_, b_ = hat('a'), hat('b')
TY = {'i': 'B', 'o': 'B', 'o2': 'B'}
base = [[ray(+1, 'i', Var('x', 'B')), ray(-1, 'o', Var('x', 'B')), ray(-1, 'o2', a_)]]
variants = [
    [[ray(-1, 'o2', a_), ray(+1, 'i', Var('q', 'B')), ray(-1, 'o', Var('q', 'B'))]],      # renaming, ray order
    [[ray(+1, 'i', Var('x', 'B')), pad(L), ray(-1, 'o', Var('x', 'B')), ray(-1, 'o2', a_)]],  # a plain ray
    [[ray(+1, 'i', Var('x', 'B')), ray(-1, 'o', Var('x', 'B')), ray(-1, 'o2', a_), pad(Var('t'))]],
]
pool = [ray(-1, 'i', a_), ray(-1, 'i', b_), ray(-1, 'i', Var('v', 'B')), ray(+1, 'o', a_), ray(+1, 'o', b_),
        ray(+1, 'o', Var('w', 'B')), ray(+1, 'o2', a_), ray(+1, 'o2', b_), ray(+1, 'o2', Var('z', 'B'))]
sep = tot = 0
for _ in range(2500):
    T = [rng.sample(pool, rng.randint(1, 2)) for _ in range(rng.randint(1, 4))]
    v0 = verdict(base, T, TY)
    for V_ in variants:
        assert canon_E(V_) == canon_E(base)
        tot += 1
        if verdict(V_, T, TY) != v0:
            sep += 1
print('  %d (member variant, test) checks, tests with consumer splits at o, o2: %d separations' % (tot, sep))

print('== (c1) a plain ray carrying a case-sorted variable ==')
withpad = [[ray(+1, 'i', Var('x', 'B')), ray(-1, 'o', Var('x', 'B')), pad(Var('x', 'B'))]]
nopad = [[ray(+1, 'i', Var('x', 'B')), ray(-1, 'o', Var('x', 'B'))]]
T = [[ray(-1, 'i', Var('v', 'B'))], [ray(+1, 'o', Var('w', 'B'))]]
print('  ~E-equivalent: %s; generic test: with pad %s, without %s; with pads exempt from sorting: %s'
      % (canon_E(withpad) == canon_E(nopad), verdict(withpad, T, {'i': 'B', 'o': 'B'}, detail=True),
         verdict(nopad, T, {'i': 'B', 'o': 'B'}), verdict(withpad, T, {'i': 'B', 'o': 'B'}, pads_are_r00=False)))

print('== (c2) two rays of each alternative at one R00 site, two ray orders ==')
TY = {'i': 'B'}
A1 = [ray(+1, 'i', a_), ray(-1, 'y', L), ray(-1, 'y', Rr)]
A2 = [ray(+1, 'i', b_), ray(-1, 'y', L), ray(-1, 'y', Rr)]
A2r = [ray(+1, 'i', b_), ray(-1, 'y', Rr), ray(-1, 'y', L)]
T = [[ray(-1, 'i', Var('v', 'B'))], [ray(+1, 'y', L)]]
print('  ~E-equivalent members: %s' % (canon_E([A1, A2]) == canon_E([A1, A2r])))
print('  aligned order   : %s' % (verdict([A1, A2], T, TY, detail=True),))
print('  misaligned order: %s' % (verdict([A1, A2r], T, TY, detail=True),))
