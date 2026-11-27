"""TS7: membership of the constructed arrows against S; beta laws of mediators for randomly
presented cones up to ~=_c without the D2 shortcut (test batteries); and the construction for
general cospans sigma : Delta -> Gamma, q : X -> Gamma (all nonempty pullbacks). Evidence only.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tsgen import (ONE, SUM, PROD, B, E, AA, AB, BB, STAR, INL, INR, PAIR, A_PT, B_PT, fv,  # noqa: E402
                   ground, tystr, astr, arr, alts, admissible, exhaustive, fun, compose, branchwise,
                   eq_ps, ident, const, family_p, full_split, verdict, battery, sequent_tests,
                   random_test, partial_points, correlated_points, rand_arrow, all_full_splits,
                   evaluate, key, pullback, recogniser, mediator, pairing, size)

t0 = time.time()
rng = random.Random(7007)
p = family_p()
VB = 8


def S_capped(tin, tout, npts=30, ncons=12, seed=0):
    r = random.Random(seed)
    tests = sequent_tests(tin, tout)
    if len(tests) > npts * ncons:
        tests = r.sample(tests, npts * ncons)
    return tests


def members(A, tests):
    fails = ov = 0
    for T in tests:
        v, info = verdict(A, T, VB)
        if info.get('overflow'):
            ov += 1
        elif not v:
            fails += 1
    return fails, ov


print('TS7 (a): constructed arrows against the sequent tests S at their locations (capped samples)')
sig = []
y, z = fv(ONE, 'y'), fv(ONE, 'z')
x1, x2 = fv(B, 'x'), fv(B, 'y')
e_ = fv(B, 'e')
sig += [ident(B), arr(B, B, [(INL(y), INR(y)), (INR(z), INL(z))]), const(B, B, A_PT), const(B, B, B_PT),
        family_p(), arr(BB, B, [(PAIR(x1, x2), x1)]),
        arr(BB, B, [(PAIR(e_, e_), A_PT), (PAIR(A_PT, B_PT), B_PT), (PAIR(B_PT, A_PT), B_PT)])]
sig += [rand_arrow(rng, rng.choice([B, E, BB]), B) for _ in range(5)]
nt = nf = nov = 0
for s in sig:
    PB = pullback(s, p)
    for leg in (PB['pi1'], PB['pi2']):
        T = S_capped(leg[0], leg[1], seed=len(sig))
        f_, o_ = members(leg, T)
        nt += len(T)
        nf += f_
        nov += o_
print('   legs of %d pullbacks: %d tests, failures %d, overflow %d' % (len(sig), nt, nf, nov))
nt = nf = nov = nm = 0
for s in sig[:7]:
    PB = pullback(s, p)
    for Th in [ONE, B, E]:
        for _ in range(3):
            tau = rand_arrow(rng, Th, s[0])
            u = None
            for _ in range(200):
                cand = rand_arrow(rng, Th, E)
                if fun(compose(p, cand)[0]) == fun(compose(s, tau)[0]):
                    u = cand
                    break
            if u is None:
                continue
            m = mediator(tau, u, PB)
            T = S_capped(m[0], m[1], seed=nm)
            f_, o_ = members(m, T)
            nm += 1
            nt += len(T)
            nf += f_
            nov += o_
print('   %d mediators of randomly presented cones: %d tests, failures %d, overflow %d' % (nm, nt, nf, nov))

print('TS7 (b): beta laws pi1 o m ~=_c tau and pi2 o m ~=_c u for randomly presented cones, by test batteries')
nb = sep = tests_n = ov = 0
for s in sig[:7]:
    PB = pullback(s, p)
    for Th in [ONE, B, E]:
        tau = rand_arrow(rng, Th, s[0])
        u = None
        for _ in range(300):
            cand = rand_arrow(rng, Th, E)
            if fun(compose(p, cand)[0]) == fun(compose(s, tau)[0]):
                u = cand
                break
        if u is None:
            continue
        m = mediator(tau, u, PB)
        for leg, target in ((PB['pi1'], tau), (PB['pi2'], u)):
            c = compose(leg, m)[0]
            r = random.Random(nb)
            pin = partial_points(Th) + correlated_points(Th) + ground(Th)
            pout = partial_points(target[1]) + ground(target[1])
            T = S_capped(Th, target[1], 20, 8, nb) + [random_test(r, Th, target[1], pin, pout) for _ in range(60)]
            res = battery(c, target, T, VB)
            nb += 1
            sep += res['sep']
            tests_n += res['n']
            ov += res['overflow']
print('   %d (leg o m, target) pairs, %d tests: separating %d, overflow %d' % (nb, tests_n, sep, ov))

print('TS7 (c): the construction for general cospans sigma : Delta -> Gamma, q : X -> Gamma')
TYS = [ONE, B, E, BB, SUM(ONE, SUM(ONE, ONE)), PROD(B, ONE)]
ncs = nempty = n_ok = n_bad = 0
for _ in range(150):
    G = rng.choice([ONE, B, E, BB])
    D, X = rng.choice(TYS), rng.choice(TYS)
    s = rand_arrow(rng, D, G)
    q = rand_arrow(rng, X, G)
    ncs += 1
    fs_set = {(key(d), key(x)) for d in ground(D) for x in ground(X)
              if key(evaluate(s, d)) == key(evaluate(q, x))}
    PB = pullback(s, q)
    if not fs_set:
        nempty += 1
        n_bad += PB is not None
        continue
    if PB is None:
        n_bad += 1
        continue
    P = PB['P']
    img = [(key(evaluate(PB['pi1'], c)), key(evaluate(PB['pi2'], c))) for c in ground(P)]
    ok = len(set(img)) == len(img) and set(img) == fs_set
    ok = ok and eq_ps(compose(s, PB['pi1'])[0], compose(q, PB['pi2'])[0])
    for Th in [ONE, B]:
        if size(P) ** size(Th) > 3000:
            continue
        pairs = {}
        for mm in all_full_splits(Th, P):
            k1 = fun(branchwise(PB['pi1'], mm))
            k2 = fun(branchwise(PB['pi2'], mm))
            pairs.setdefault((k1, k2), 0)
            pairs[(k1, k2)] += 1
        cones = set()
        for tau in all_full_splits(Th, D):
            for u in all_full_splits(Th, X):
                if fun(compose(s, tau)[0]) == fun(compose(q, u)[0]):
                    cones.add((fun(tau), fun(u)))
                    m = mediator(tau, u, PB)
                    ok = ok and exhaustive(m) and eq_ps(branchwise(PB['pi1'], m), tau) and \
                        eq_ps(branchwise(PB['pi2'], m), u)
        ok = ok and set(pairs) == cones and all(v == 1 for v in pairs.values())
    n_ok += ok
    n_bad += not ok
print('   %d random cospans (Gamma in {1, B, E, BxB}; Delta, X in {1, B, E, BxB, 1+(1+1), Bx1}): '
      '%d with an empty FinSet pullback (construction returns no object: correct), %d constructed and universal '
      'at stages 1, B, failures %d' % (ncs, nempty, n_ok, n_bad))
print('TS7 done in %.1fs' % (time.time() - t0))
