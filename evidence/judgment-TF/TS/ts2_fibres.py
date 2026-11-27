"""TS2 (gate 2): dependency at single-leaf stages, through executed cuts. Evidence only.

For each stage Theta in {1, B, E} (and, as extra evidence, 1+(1+1) and BxB) and each generalised
point sigma : Theta -> B (every function as a full split, plus other presentations), every
candidate u : Theta -> E in a pool (all full splits plus random presentations) is composed with p
by the wired cut (VH's executor). The verdict "p o u ~=_c sigma" is taken observationally:
  * if the functions differ at a closed point d, the probe [-p0(d)] + [+q0(sigma(d))] is
    executed against both (it must pass sigma and fail p o u);
  * if they agree, a battery (S plus random typed tests at the location) must not separate them.
Sections are counted up to ~=_c; distinct classes are witnessed by executed probes.
Then the fibre presheaves on the slice, and VJ's attachment artefact at single-leaf stages.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tsgen import (ONE, SUM, PROD, B, E, AA, BB, STAR, INL, INR, PAIR, A_PT, B_PT, fv, ground,  # noqa: E402
                   tystr, astr, arr, alts, admissible, exhaustive, fun, compose, eq_ps, ident,
                   const, family_p, verdict, battery, sequent_tests, random_test, partial_points,
                   correlated_points, rand_arrow, all_full_splits, evaluate, key, probe)

t0 = time.time()
p = family_p()
rng = random.Random(2002)
VB = 8
stats = dict(cuts=0, diagrams=0, frozen=0, probes=0, probe_ok=0, batt_tests=0, batt_sep=0,
             batt_over=0, class_probes=0, class_probe_ok=0)


def small_battery(A1, A2, nrand, seed):
    r = random.Random(seed)
    tin, tout = A1[0], A1[1]
    pin = partial_points(tin) + correlated_points(tin) + ground(tin)
    pout = partial_points(tout) + ground(tout)
    tests = sequent_tests(tin, tout)[:40] + [random_test(r, tin, tout, pin, pout) for _ in range(nrand)]
    return battery(A1, A2, tests, VB)


def sections(Theta, sigma, pool, seed):
    """Classes of sections of p over sigma among the pool, decided observationally."""
    secs = []
    for u in pool:
        c, ncorr, fr = compose(p, u)
        stats['cuts'] += 1
        stats['diagrams'] += ncorr
        stats['frozen'] += fr
        fc, fs = fun(c), fun(sigma)
        if fc != fs:
            d = next(pt for pt in ground(Theta) if key(evaluate(c, pt)) != key(evaluate(sigma, pt)))
            T = probe(d, evaluate(sigma, d))
            stats['probes'] += 1
            vs, _ = verdict(sigma, T, VB)
            vc, _ = verdict(c, T, VB)
            stats['probe_ok'] += (vs and not vc)
            continue
        res = small_battery(c, sigma, 25, seed + len(secs))
        stats['batt_tests'] += res['n']
        stats['batt_sep'] += res['sep']
        stats['batt_over'] += res['overflow']
        secs.append(u)
    # classes up to ~=_c: same function (eta-ref, hand) / distinct functions separated by a probe
    classes = {}
    for u in secs:
        classes.setdefault(fun(u), u)
    for (f1, u1), (f2, u2) in itertools.combinations(classes.items(), 2):
        d = next(pt for pt in ground(Theta) if key(evaluate(u1, pt)) != key(evaluate(u2, pt)))
        T = probe(d, evaluate(u1, d))
        stats['class_probes'] += 1
        v1, _ = verdict(u1, T, VB)
        v2, _ = verdict(u2, T, VB)
        stats['class_probe_ok'] += (v1 and not v2)
    return len(secs), len(classes)


def pool_for(Theta, nrand):
    pool = list(all_full_splits(Theta, E))
    pool += [rand_arrow(rng, Theta, E) for _ in range(nrand)]
    # a few single rules with variables: inl : B -> E when Theta = A(a) = B, etc.
    if Theta == B:
        x = fv(B, 'x')
        pool.append(arr(B, E, [(x, INL(x))]))                       # inl_E, a section over const a
        y, z = fv(ONE, 'y'), fv(ONE, 'z')
        pool.append(arr(B, E, [(INL(y), INL(INL(y))), (INR(z), INR(z))]))   # a section over id
    if Theta == ONE:
        x = fv(ONE, 'x')
        pool.append(arr(ONE, E, [(x, INR(x))]))                     # the point inr(*) as a rule
    return pool


def sigmas_for(Theta):
    out = [(fun(s), 'full split', s) for s in all_full_splits(Theta, B)]
    if Theta == B:
        y, z = fv(ONE, 'y'), fv(ONE, 'z')
        out += [(None, 'id (one rule)', ident(B)),
                (None, 'swap (split with variables)', arr(B, B, [(INL(y), INR(y)), (INR(z), INL(z))])),
                (None, 'const a (one rule)', const(B, B, A_PT)),
                (None, 'const b (one rule)', const(B, B, B_PT))]
    if Theta == ONE:
        x = fv(ONE, 'x')
        out += [(None, 'inl : 1 -> B (one rule, x |-> inl(x))', arr(ONE, B, [(x, INL(x))]))]
    return out


def oracle_count(Theta, sigma):
    """FinSet reference: prod over closed d of |p^-1(sigma(d))| = 2 over a, 1 over b."""
    n = 1
    for d in ground(Theta):
        n *= 2 if key(evaluate(sigma, d)) == key(A_PT) else 1
    return n


print('TS2: fibres of p over generalised points, through executed cuts (VB %d)' % VB)
STAGES = [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB]
for Theta in STAGES:
    nr = 30 if Theta in (ONE, B, E) else 10
    pool = pool_for(Theta, nr)
    print('stage %s: pool of %d candidate u : %s -> E (%d full splits + others)'
          % (tystr(Theta), len(pool), tystr(Theta), len(list(all_full_splits(Theta, E)))))
    for _, name, s in sigmas_for(Theta):
        if Theta == BB and name != 'full split':
            continue
        nsec, ncls = sections(Theta, s, pool, 100)
        ref = oracle_count(Theta, s)
        print('   sigma = %-40s %-28s sections (presentations) %3d, classes %3d, FinSet reference %3d %s'
              % (name, ','.join(vh.tstr(evaluate(s, d)).replace('inl(*)', 'a').replace('inr(*)', 'b')
                                for d in ground(Theta)), nsec, ncls, ref, 'ok' if ncls == ref else 'MISMATCH'))
print('executed cuts p o u: %d (correct diagrams %d, frozen rays %d)' % (stats['cuts'], stats['diagrams'], stats['frozen']))
print('non-sections: %d probes executed, %d pass sigma and fail p o u' % (stats['probes'], stats['probe_ok']))
print('sections: %d battery tests p o u vs sigma, separating %d, overflow %d'
      % (stats['batt_tests'], stats['batt_sep'], stats['batt_over']))
print('distinct section classes: %d probes executed, %d separate' % (stats['class_probes'], stats['class_probe_ok']))

print()
print('fibre presheaves F_sigma(Theta\', tau) = #Tm_Theta\'(sigma o tau) on the slice over the stage')


def executed_fibre(Theta2, s):
    pool = list(all_full_splits(Theta2, E))
    n = 0
    for u in pool:
        c, _, _ = compose(p, u)
        if fun(c) == fun(s):
            n += 1
    return n


for Theta, names in [(ONE, None), (B, None)]:
    sig = sigmas_for(Theta)
    sig = [x for x in sig if x[1] == 'full split']
    print(' stage %s' % tystr(Theta))
    rows = []
    for Theta2 in [ONE, B, E]:
        for tau in all_full_splits(Theta2, Theta):
            row = []
            for _, _, s in sig:
                st, _, _ = compose(s, tau)
                row.append(executed_fibre(Theta2, st))
            rows.append((tystr(Theta2), ','.join(vh.tstr(evaluate(tau, d)) for d in ground(Theta2)), row))
    hdr = ['sigma=' + ','.join(vh.tstr(evaluate(s, d)).replace('inl(*)', 'a').replace('inr(*)', 'b')
                               for d in ground(Theta)) for _, _, s in sig]
    print('   %-10s %-40s %s' % ('Theta\'', 'tau', '  '.join('%-12s' % h for h in hdr)))
    for a, b_, row in rows[:14]:
        print('   %-10s %-40s %s' % (a, b_, '  '.join('%-12d' % x for x in row)))
    if len(rows) > 14:
        print('   ... (%d more rows)' % (len(rows) - 14))
    top = [r for r in rows if r[0] == tystr(Theta) and r[1] == ','.join(vh.tstr(d) for d in ground(Theta))]
    print('   at the terminal object (Theta, id): %s' % (top[0][2] if top else '?'))

print()
print('VJ\'s attachment artefact at single-leaf stages: ! : E -> 1 = [x |-> *]')
for Theta in [ONE, B, E, BB]:
    pool = [const(Theta, ONE, STAR), arr(Theta, ONE, [(c, STAR) for c in ground(Theta)])]
    if Theta == ONE:
        pool.append(ident(ONE))
    pool += [rand_arrow(rng, Theta, ONE) for _ in range(4)]
    funs = {fun(a) for a in pool}
    sep = over = n = 0
    for a1, a2 in itertools.combinations(pool[:3], 2):
        res = small_battery(a1, a2, 30, 77)
        sep += res['sep']
        over += res['overflow']
        n += res['n']
    print('   stage %-14s %d presentations of arrows into 1, %d function(s); battery %d tests between them, '
          'separating %d, overflow %d => one substitution into 1, fibre of ! = C(Theta, E): %d'
          % (tystr(Theta), len(pool), len(funs), n, sep, over, len(list(all_full_splits(Theta, E)))))
print('TS2 done in %.1fs' % (time.time() - t0))
