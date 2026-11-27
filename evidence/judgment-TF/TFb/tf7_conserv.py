"""TFb tf7: conservativity for arrows. Evidence only.
1. R00 fragment: random pairs with no case-typed site; gvh's P_sh (TY = {}) vs VH's R00 pole
   (ref/vh.py r00), with and without the new constructors occurring as R00 terms.
2. B4's case types: VH's eta campaign id_B vs eta_B rerun on gvh; the B4 isomorphisms
   B = 2 (= 1+1), E = 3 (= 1+2), U = 1 as mixed arrows, whose composites are ~c identities.
3. A mixed placement: id_2 par id_Y vs eta_2 par id_Y, Y an R00 leaf.
Bounds printed."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, 'ref'))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
import vh as V  # noqa: E402
from gvh import Var, ray, cstr, verdict, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, gen_closed, hat, L, Rr, dot  # noqa: E402

t0 = time.time()
print('== 1. the R00 fragment ==')
rng = random.Random(71)


def r00_term(rng, new):
    pool = [L, Rr, Var('x'), Var('y'), dot(L, Var('x')), dot(Var('y'), Rr)]
    if new:
        pool += [STAR, INL(Var('x')), PAIR(L, Var('y')), INR(dot(L, L))]
    return rng.choice(pool)


def r00_con(rng, new, sign_bias):
    out = []
    for _ in range(rng.randint(1, 3)):
        st = []
        for _ in range(rng.randint(1, 3)):
            st.append(ray(rng.choice([+1, -1]) if rng.random() < sign_bias else +1, rng.choice(['i', 'o']), r00_term(rng, new)))
        out.append(st)
    return out


for new in (False, True):
    agree = tot = 0
    for _ in range(1500):
        M = r00_con(rng, new, 0.5)
        T = r00_con(rng, new, 0.5)
        a = V.r00(M, T, VB=8)
        b = G.verdict(M, T, {}, VB=8, duality='D', typing='none', partner='r00', counting='exact')
        c = G.verdict(M, T, {}, VB=8)          # P_sh with no case-typed site
        tot += 1
        agree += a == b == c
    print('  %s: 1500 random R00 pairs: VH r00 = gvh r00 = gvh P_sh in %d' %
          ('new constructors as R00 terms' if new else 'R00 symbols only', agree))

print()
print('== 2. B4 case types ==')
a_, b_ = hat('a'), hat('b')
x = Var('x', 'B')
idB = [[ray(+1, 'i', x), ray(-1, 'o', x)]]
etaB = [[ray(+1, 'i', a_), ray(-1, 'o', a_)], [ray(+1, 'i', b_), ray(-1, 'o', b_)]]
TB = {'i': 'B', 'o': 'B'}
rng = random.Random(72)
pool = [ray(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in (a_, b_, Var('u', 'B'), Var('w', 'B'))]
sep = 0
for _ in range(1500):
    T = [rng.sample(pool, rng.randint(1, 2)) for _ in range(rng.randint(1, 3))]
    sep += G.verdict(idB, T, TB, VB=8) != G.verdict(etaB, T, TB, VB=8)
print('  id_B vs eta_B on gvh, 1500 random typed tests (both signs): %d separate' % sep)
for nm, b4, gen, consts in (('B = 2', 'B', TWO, ['a', 'b']), ('E = 3', 'E', SUM(ONE, TWO), ['x', 'y', 'z']),
                            ('U = 1', 'U', ONE, ['u'])):
    cl = gen_closed(gen)
    i_ = ([b4], [gen], [[ray(+1, 'p0', hat(c)), ray(-1, 'q0', g)] for c, g in zip(consts, cl)])
    j_ = ([gen], [b4], [[ray(+1, 'p0', g), ray(-1, 'q0', hat(c))] for c, g in zip(consts, cl)])
    ji = R.comp(j_, i_)
    ij = R.comp(i_, j_)
    res = []
    for comp_, ty in ((ji, b4), (ij, gen)):
        TY = {'p0': ty, 'q0': ty}
        idt = [[ray(+1, 'p0', Var('x', ty)), ray(-1, 'q0', Var('x', ty))]]
        rng = random.Random(73)
        s = d = o = 0
        for _ in range(400):
            T = R.struct_test({'p0': (+1, ty), 'q0': (-1, ty)}, rng) if not isinstance(ty, str) else \
                [[ray(-1, 'p0', rng.choice([hat(c) for c in consts] + [Var('u', ty)]))],
                 [ray(+1, 'q0', rng.choice([hat(c) for c in consts] + [Var('w', ty)]))]]
            r1 = G.verdict(comp_[2], T, TY, VB=8, detail=True)
            r2 = G.verdict(idt, T, TY, VB=8, detail=True)
            if r1[1].get('overflow') or r2[1].get('overflow'):
                o += 1
                continue
            d += 1
            s += r1[0] != r2[0]
        res.append('%d decided, %d overflow, %d separate' % (d, o, s))
    print('  %s: j o i = %s vs id: %s; i o j = %s vs id: %s' % (nm, cstr(ji[2]), res[0], cstr(ij[2]), res[1]))

print()
print('== 3. a mixed placement: id_2 par id_Y vs eta_2 par id_Y ==')
xr = Var('xr')
x2 = Var('x', TWO)
mixed = [[ray(+1, 'p0', x2), ray(-1, 'q0', x2)], [ray(+1, 'qi', xr), ray(-1, 'qo', xr)]]
mixed_r = [[ray(+1, 'p0', c), ray(-1, 'q0', c)] for c in gen_closed(TWO)] + [mixed[1]]
TYm = {'p0': TWO, 'q0': TWO}
rng = random.Random(74)
d = o = s = 0
for _ in range(1500):
    T = R.struct_test({'p0': (+1, TWO), 'q0': (-1, TWO)}, rng)
    if rng.random() < 0.6:
        T.append([ray(-1, 'qi', rng.choice([L, Rr, Var('h')]))])
    if rng.random() < 0.6:
        T.append([ray(+1, 'qo', rng.choice([L, Rr, Var('g')]))])
    if rng.random() < 0.3 and T and T[0]:
        T[0] = T[0] + [ray(-1, 'qi', rng.choice([L, Var('h2')]))]
    r1 = G.verdict(mixed, T, TYm, VB=8, detail=True)
    r2 = G.verdict(mixed_r, T, TYm, VB=8, detail=True)
    if r1[1].get('overflow') or r2[1].get('overflow'):
        o += 1
        continue
    d += 1
    s += r1[0] != r2[0]
print('  1500 random tests with R00 rays at qi/qo: %d decided, %d overflow, %d separate' % (d, o, s))
print('  (%.0fs)' % (time.time() - t0))
