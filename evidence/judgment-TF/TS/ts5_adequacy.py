"""TS5 (gate 5): adequacy against the FinSet oracle (fsoracle.py, independent code). Evidence only.
Agreement: section counts, pullback sizes and their point sets, sums and products (sizes and
universal-property bijections), hom-set sizes, the 16 maps BxB -> B. Differences: presentations,
isomorphic non-identical objects, no empty object, absolute partial and correlated points.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fsoracle as FS  # noqa: E402
import vh  # noqa: E402
from tsgen import (ONE, SUM, PROD, B, E, AA, AB, BB, STAR, INL, INR, PAIR, A_PT, B_PT, fv,  # noqa: E402
                   ground, tystr, astr, arr, alts, admissible, exhaustive, fun, compose, branchwise,
                   eq_ps, ident, const, family_p, full_split, verdict, battery, rand_arrow,
                   all_full_splits, evaluate, key, pullback, mediator, pairing, size, copair,
                   inl_arrow, inr_arrow, proj1, proj2, tpoint, tcons)

t0 = time.time()
rng = random.Random(5005)
p = family_p()


def idx(ty):
    return {key(c): i for i, c in enumerate(ground(ty))}


def bar(A):
    """The function of A as integers (oracle encoding)."""
    o = idx(A[1])
    return tuple(o[key(evaluate(A, c))] for c in ground(A[0]))


print('TS5: adequacy, FinSet as an independent oracle')
print('(0) encodings agree: |ground(ty)| = card(ty) and p\'s function = the oracle\'s p')
TYS = [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB, PROD(B, ONE), PROD(ONE, E), SUM(BB, ONE), PROD(E, B)]
print('   types %s: sizes agree: %s; p-bar = %s, oracle %s'
      % (', '.join(tystr(t) for t in TYS), all(size(t) == FS.card(t) for t in TYS), list(bar(p)), FS.P_BAR))

print('(1) section counts through executed cuts vs the oracle, at every sigma of stages up to size 4')
n1 = bad1 = 0
for Th in [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB, PROD(B, ONE), PROD(ONE, B)]:
    us = list(all_full_splits(Th, E))
    for sigma in all_full_splits(Th, B):
        cnt = sum(1 for u in us if fun(compose(p, u)[0]) == fun(sigma))
        n1 += 1
        bad1 += cnt != FS.sections(bar(sigma))
print('   %d (stage, sigma) cases, stages 1, B, E, 1+(1+1), BxB, Bx1, 1xB: mismatches %d' % (n1, bad1))

print('(2) pullbacks: |P_sigma| and the point set via the legs vs the oracle pullback set')
n2 = bad2 = 0
for Th in [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB, PROD(E, B)]:
    pres = list(all_full_splits(Th, B)) + [rand_arrow(rng, Th, B) for _ in range(10)]
    for sigma in pres:
        PB = pullback(sigma, p)
        pts = sorted((idx(Th)[key(evaluate(PB['pi1'], c))], idx(E)[key(evaluate(PB['pi2'], c))])
                     for c in ground(PB['P']))
        n2 += 1
        bad2 += pts != sorted(FS.pullback_set(bar(sigma)))
print('   %d presentations of sigma (all full splits and random ones; stages up to ExB, size 6): mismatches %d'
      % (n2, bad2))

print('(3) sums and products: sizes and universal-property bijections (executed compositions)')
n3 = bad3 = 0
for X, Y, Z in [(ONE, ONE, B), (B, ONE, B), (AA, AB, B), (ONE, B, E), (B, B, ONE)]:
    S = SUM(X, Y)
    i1, i2 = inl_arrow(X, Y), inr_arrow(X, Y)
    homS = list(all_full_splits(S, Z))
    img = {(fun(compose(h, i1)[0]), fun(compose(h, i2)[0])) for h in homS}
    n3 += 1
    bad3 += not (size(S) == FS.card(X) + FS.card(Y) and len(homS) == FS.homs(FS.card(S), FS.card(Z)) and
                 len(img) == len(homS) == FS.homs(FS.card(X), FS.card(Z)) * FS.homs(FS.card(Y), FS.card(Z)))
for X, Y, Z in [(B, B, ONE), (B, ONE, B), (AA, AB, B), (ONE, B, E), (B, B, B)]:
    P_ = PROD(X, Y)
    q1, q2 = proj1(X, Y), proj2(X, Y)
    homP = list(all_full_splits(Z, P_))
    img = {(fun(compose(q1, h)[0]), fun(compose(q2, h)[0])) for h in homP}
    pairs_ok = all(fun(pairing(compose(q1, h)[0], compose(q2, h)[0])) == fun(h) for h in homP[:20])
    n3 += 1
    bad3 += not (size(P_) == FS.card(X) * FS.card(Y) and len(img) == len(homP) and pairs_ok)
print('   %d cases (X+Y with copairing; XxY with pairing): mismatches %d' % (n3, bad3))
fs16 = {fun(a) for a in all_full_splits(BB, B)}
extra = [rand_arrow(rng, BB, B) for _ in range(200)]
print('   |C(BxB, B)| = %d classes (oracle %d); 200 random presentations land in %d of them'
      % (len(fs16), FS.homs(4, 2), len({fun(a) for a in extra})))

print('(4) where the calculus differs from FinSet')
pool = [rand_arrow(rng, B, B) for _ in range(300)] + list(all_full_splits(B, B))
classes = {}
for a in pool:
    classes.setdefault(fun(a), set()).add(vh.canon_ps(a[2]))
print('   presentations: among %d arrows B -> B, %d ~=_c classes with %s ~ps-distinct presentations'
      % (len(pool), len(classes), sorted(len(v) for v in classes.values())))
pairs = [(SUM(SUM(ONE, ONE), ONE), SUM(ONE, SUM(ONE, ONE))),
         (PROD(B, B), SUM(B, B)), (PROD(B, ONE), B), (PROD(ONE, E), E),
         (SUM(ONE, SUM(ONE, SUM(ONE, ONE))), PROD(B, B))]
for X, Y in pairs:
    f = arr(X, Y, list(zip(ground(X), ground(Y))))
    g = arr(Y, X, list(zip(ground(Y), ground(X))))
    iso = fun(compose(g, f)[0]) == fun(ident(X)) and fun(compose(f, g)[0]) == fun(ident(Y))
    print('   objects: %-14s and %-14s are distinct type expressions, isomorphic in M_c^gen: %s' % (tystr(X), tystr(Y), iso))
x1 = fv(ONE, 'x')
q_inl = arr(ONE, B, [(x1, A_PT)])          # a non-surjective map 1 -> B (const a)
PBe = pullback(const(ONE, B, B_PT), q_inl)
oracle_empty = [(d, e) for d in range(1) for e in range(1) if 1 == 0]   # {(d, e) : b = a}
print('   no empty object: pullback of const a : 1 -> B along const b : 1 -> B: oracle set %s (empty); '
      'construction gives %s (no pieces); no cone exists from any stage, since every generated type is inhabited'
      % (oracle_empty, 'None' if PBe is None else tystr(PBe['P'])))
v, w = fv(B, 'v'), fv(B, 'w')
T = [tcons(PAIR(A_PT, B_PT)), tcons(PAIR(B_PT, A_PT)), []]
TY = {'q0': BB}
r1 = vh.verdict([[vh.ray(-1, 'q0', PAIR(v, v))]], T, TY, VB=8, detail=True)
r2 = vh.verdict([[vh.ray(-1, 'q0', PAIR(v, w))]], T, TY, VB=8, detail=True)
print('   absolute points of BxB at the location {q0 : BxB}: the interface test %s gives pair(v,v): %s, '
      'pair(v,w): %s (correlated and uncorrelated partial points are separated; FinSet has neither)'
      % (vh.cstr(T), r1, r2))
print('   as generalised points they are arrows: delta = [x |-> pair(x,x)] : B -> BxB is the function x |-> (x,x); '
      'its class has %d closed-point function' % len({fun(arr(B, BB, [(v, PAIR(v, v))]))}))
print('TS5 done in %.1fs' % (time.time() - t0))
