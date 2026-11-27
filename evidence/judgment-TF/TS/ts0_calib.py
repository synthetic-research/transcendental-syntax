"""TS0: calibration of the nested-sort executor (tsgen.py over VH's vh.py). Evidence only.

(a) typing with nested sorts;
(b) execution (T3) with nested sorts: wired cut vs the independent branchwise formula, on random
    admissible exhaustive arrows; frozen rays; typing, determinacy, exhaustiveness of composites;
    the composite computes the composite function; associativity up to ~ps;
(c) eta instances used later, against typed tests at the location (sequent tests S plus a random
    battery): expected 0 separations; passes reported so that a vacuous run would show;
(d) separation by probe tests between distinct functions;
(e) spot checks that the regime's ingredients matter (VH's witnesses, with nested sorts).
Bounds are printed with each line. Overflow (a solvable partial diagram needing a vertex beyond
VB) is counted separately and never compared.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tsgen import (ONE, SUM, PROD, B, E, AA, BB, STAR, INL, INR, PAIR, A_PT, B_PT, fv, ground,  # noqa: E402
                   in_T, tystr, astr, arr, alts, admissible, exhaustive, fun, compose, branchwise,
                   eq_ps, ident, const, family_p, full_split, verdict, tpoint, tcons, battery,
                   sequent_tests, random_test, partial_points, correlated_points, rand_arrow,
                   key, probe, all_full_splits, evaluate)

t0 = time.time()
print('TS0: calibration of the nested-sort executor')
print('(a) typing')
x1, xB, xAA = fv(ONE), fv(B), fv(AA)
cases = [('* in T_1', STAR, ONE, True), ('inl(*) in T_B', INL(STAR), B, True),
         ('inl(inl(*)) in T_E', INL(INL(STAR)), E, True), ('inl(*) in T_E', INL(STAR), E, False),
         ('inr(*) in T_E', INR(STAR), E, True), ('inr(inl(*)) in T_E', INR(INL(STAR)), E, False),
         ('x:1 in T_B', x1, B, False), ('inl(x:1) in T_B', INL(x1), B, True),
         ('inl(x:1+1) in T_E', INL(xAA), E, True), ('inl(x:B) in T_E (B = A(a) = 1+1)', INL(xB), E, True),
         ('pair(x:B,x:B) in T_BxB', PAIR(xB, xB), BB, True), ('pair(x:1,*) in T_BxB', PAIR(x1, STAR), BB, False)]
bad = 0
for name, t, ty, exp in cases:
    got = in_T(t, ty)
    bad += got != exp
    print('   %-40s %s %s' % (name, got, '' if got == exp else '  <-- MISMATCH'))
print('   typing mismatches: %d of %d' % (bad, len(cases)))

print('(b) execution with nested sorts (wired cut vs branchwise formula)')
rng = random.Random(58001)
TYPES = [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB, PROD(B, ONE)]
npairs = mism = frozen_tot = notadm = notexh = funbad = 0
diag_tot = 0
for _ in range(250):
    X, Y, Z = rng.choice(TYPES), rng.choice(TYPES), rng.choice(TYPES)
    f = rand_arrow(rng, X, Y)
    g = rand_arrow(rng, Y, Z)
    assert admissible(f)[0] and admissible(g)[0] and exhaustive(f) and exhaustive(g)
    c, ncorr, fr = compose(g, f)
    bw = branchwise(g, f)
    npairs += 1
    diag_tot += ncorr
    frozen_tot += fr
    if not eq_ps(c, bw):
        mism += 1
    ok, why = admissible(c)
    if not ok:
        notadm += 1
    if not exhaustive(c):
        notexh += 1
    # the composite computes the composite function
    for pt in ground(X):
        if key(evaluate(c, pt)) != key(evaluate(g, evaluate(f, pt))):
            funbad += 1
            break
print('   %d random pairs over %s: %d correct saturated diagrams; wired cut != branchwise: %d; '
      'frozen rays: %d; composite not admissible: %d; not exhaustive: %d; wrong function: %d'
      % (npairs, ', '.join(tystr(t) for t in TYPES), diag_tot, mism, frozen_tot, notadm, notexh, funbad))
ntrip = assoc_bad = 0
for _ in range(120):
    W, X, Y, Z = (rng.choice(TYPES) for _ in range(4))
    f, g, h = rand_arrow(rng, W, X), rand_arrow(rng, X, Y), rand_arrow(rng, Y, Z)
    l1 = compose(h, compose(g, f)[0])[0]
    r1 = compose(compose(h, g)[0], f)[0]
    ntrip += 1
    assoc_bad += not eq_ps(l1, r1)
print('   associativity up to ~ps: %d triples, %d mismatches' % (ntrip, assoc_bad))
units_bad = 0
for _ in range(100):
    X, Y = rng.choice(TYPES), rng.choice(TYPES)
    f = rand_arrow(rng, X, Y)
    units_bad += not eq_ps(compose(f, ident(X))[0], f)
    units_bad += not eq_ps(compose(ident(Y), f)[0], f)
print('   units on the nose (~ps): 100 arrows, %d failures' % units_bad)


def run_battery(name, A1, A2, ntests, seed, VB=8):
    r = random.Random(seed)
    tin, tout = A1[0], A1[1]
    S = sequent_tests(tin, tout)
    pin = partial_points(tin) + correlated_points(tin) + ground(tin)
    pout = partial_points(tout) + ground(tout)
    R = [random_test(r, tin, tout, pin, pout) for _ in range(ntests)]
    res = battery(A1, A2, S + R, VB)
    print('   %-34s %5d tests (|S| = %d, random %d, VB %d): separating %d; passes %d / %d; '
          'overflow %d%s' % (name, res['n'], len(S), ntests, VB, res['sep'], res['pass1'],
                             res['pass2'], res['overflow'],
                             ('; e.g. ' + res['examples'][0]) if res['examples'] else ''))
    return res


print('(c) eta instances with nested sorts (expected: 0 separating tests)')
tc = time.time()
y, z = fv(ONE, 'y'), fv(ONE, 'z')
etaB = arr(B, B, [(INL(y), INL(y)), (INR(z), INR(z))])
run_battery('id_B vs eta_B', ident(B), etaB, 600, 1)
run_battery('id_B vs full split', ident(B), full_split(ident(B)), 600, 2)
run_battery('id_1 vs const * (non-vacuous)', ident(ONE), const(ONE, ONE, STAR), 400, 3)
p = family_p()
run_battery('p vs full split of p', p, full_split(p), 600, 4)
w = fv(AA, 'w')
w2 = fv(ONE, 'w')
etaE = arr(E, E, [(INL(w), INL(w)), (INR(w2), INR(w2))])
run_battery('id_E vs eta_E', ident(E), etaE, 600, 5)
u1, u2 = fv(B, 'u'), fv(B, 'v')
etaBB = arr(BB, BB, [(PAIR(u1, u2), PAIR(u1, u2))])
run_battery('id_BxB vs <pi1,pi2> = [pair(x,y)|->pair(x,y)]', ident(BB), etaBB, 500, 6)
run_battery('id_BxB vs full split', ident(BB), full_split(ident(BB)), 500, 7)
print('   (time %.1fs)' % (time.time() - tc))

print('(d) separation by probes [-p0(c)] + [+q0(f(c))] between distinct functions')
tot = sep = 0
for X, Y in [(B, B), (E, B), (ONE, E), (B, E), (BB, B)]:
    fs = list(all_full_splits(X, Y))
    if len(fs) > 16:
        fs = random.Random(9).sample(fs, 16)
    for f, g in itertools.permutations(fs, 2):
        if fun(f) == fun(g):
            continue
        c = next(pt for pt in ground(X) if key(evaluate(f, pt)) != key(evaluate(g, pt)))
        T = probe(c, evaluate(f, c))
        tot += 1
        vf, _ = verdict(f, T)
        vg, _ = verdict(g, T)
        sep += (vf and not vg)
print('   %d ordered pairs of distinct functions (full splits; B->B, E->B, 1->E, B->E, BxB->B, '
      'at most 16 arrows per hom): probe passes f and fails g in %d' % (tot, sep))

print('(e) the regime ingredients matter (spot checks, as VH; nested sorts)')
etaB_ = etaB
T = [tpoint(INL(STAR)), tcons(fv(B, 'w'))]
for duality in ('Dc', 'D'):
    v1 = vh.verdict(ident(B)[2], T, {'p0': B, 'q0': B}, VB=8, duality=duality, detail=True)
    v2 = vh.verdict(etaB_[2], T, {'p0': B, 'q0': B}, VB=8, duality=duality, detail=True)
    print('   duality %-2s test [-p0(a)] + [+q0(w)]: id_B %s, eta_B %s' % (duality, v1, v2))
T = [tpoint(fv(B, 'g')), tcons(fv(B, 'w'))]
for counting in ('shadow', 'exact'):
    v1 = vh.verdict(ident(B)[2], T, {'p0': B, 'q0': B}, VB=8, counting=counting, detail=True)
    v2 = vh.verdict(etaB_[2], T, {'p0': B, 'q0': B}, VB=8, counting=counting, detail=True)
    print('   counting %-6s generic test: id_B %s, eta_B %s' % (counting, v1[0], v2[0]))
T = [tpoint(STAR), tcons(fv(B, 'w'))]     # * is not in T_B
v1 = verdict(ident(B), T)
print('   ill-typed point [-p0(*)] (not in T_B): id_B %s (the typed universe rejects it)' % (v1[0],))
T = [[vh.ray(-1, 'p0', INL(STAR)), vh.ray(-1, 'p0', INR(STAR))], tcons(fv(B, 'w'))]
print('   copycat [-p0(a), -p0(b)] + [+q0(w)]: id_B %s, eta_B %s (H3_c)'
      % (verdict(ident(B), T)[0], verdict(etaB_, T)[0]))
print('TS0 done in %.1fs' % (time.time() - t0))
