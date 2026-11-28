"""VTa v9: further checks, my executor.

(A) Co-points up to ~c: every listed co-point (non-linear guards included, pad variants) against
    eps = [+o(w)] over random typed observers at {o} (stars with rays of both signs at o, member-
    side splits, pads, blank stars), and the empty test against eps.
(B) Dropping blank stars: X^perpperp computed with tests without blank or pad-only stars equals
    {t : some [[x]] inside [[t]]}; and the empty basis still has an empty biorthogonal through the
    tests empty, [+l(x)], [-l(y)].
(C) Larger exhaustive co-point families: 2 with three stars of which at most one has two site
    rays; 1x1 with two-ray stars (at most one two-ray star and one one-ray star).
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair)
from v1_copoints import listed, one_ray_stars, two_ray_stars, PADS, Stats, check, report  # noqa: E402
from v2_points import wf_family, candidate_family  # noqa: E402
from v3_sequent import guard_families  # noqa: E402


def rand_obs(rng, s):
    X = []
    for _ in range(rng.randint(1, 4)):
        st = []
        for _r in range(rng.randint(0, 3)):
            t = rng.choice(terms(s))
            t = subst(t, {k: Vr('r%d%s' % (rng.randint(0, 1), k), so) for k, so in tvars(t).items()})
            st.append(ray(-1 if rng.random() < 0.65 else +1, 'o', t))
        if rng.random() < 0.15:
            st.append(pad(LCON))
        X.append(st)
    return X


def main():
    rng = random.Random(29)
    t00 = time.time()
    print('== (A) co-points versus eps over random typed observers at {o} ==')
    for s in [TWO, THREE, Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]:
        t0 = time.time()
        TY = {'o': s}
        cps = []
        for G in guard_families(s, 4 if len(values(s)) <= 3 else 3, True):
            cps.append([[ray(+1, 'o', g)] for g in G])
        nonlin = [C for C in cps if any(len(set(_occ(st[0][3]))) < len(_occ(st[0][3])) for st in C)]
        if len(cps) > 60:
            keep = rng.sample(nonlin, min(20, len(nonlin)))
            rest = [C for C in cps if C not in keep]
            cps = keep + rng.sample(rest, 60 - len(keep))
        if len(cps) > 60:
            cps = rng.sample(cps, 60)
        cps += [[st + [pad(RCON)] for st in C] for C in rng.sample(cps, min(5, len(cps)))]
        eps = [[ray(+1, 'o', Vr('w', s))]]
        obs = []
        while len(obs) < 400:
            X = rand_obs(rng, s)
            if typed(X, TY):
                obs.append(X)
        ve = [verdict(X, eps, TY) == 'pass' for X in obs]
        diff = 0
        ovf = 0
        for C in cps:
            for X, e in zip(obs, ve):
                v = verdict(X, C, TY)
                ovf += v == 'overflow'
                diff += (v == 'pass') != e
        sep = sum((verdict(X, [], TY) == 'pass') != e for X, e in zip(obs, ve))
        print('  %-10s %3d co-points (%d with a non-linear guard in the full list) x %d observers (eps passes %d): differences from eps %d;'
              ' overflow %d; the empty test separated from eps by %d observers; %.0f s'
              % (sname(s), len(cps), len(nonlin), len(obs), sum(ve), diff, ovf, sep, time.time() - t0))

    print('== (B) dropping blank stars ==')
    for s in [TWO, THREE, Prod(TWO, ONE), Prod(TWO, TWO)]:
        TY = {'l': s}
        F = [X for (G, k), X in wf_family(s) if k == 0 and not any(not [r for r in st if r[0] == 'S'] for st in X)]
        T = terms(s)
        tab = {repr(t): tuple(verdict([[ray(-1, 'l', t)]], X, TY) == 'pass' for X in F) for t in T}
        bad = 0
        for _ in range(30):
            Xs = rng.sample(T, rng.randint(1, min(3, len(T))))
            perp = [i for i in range(len(F)) if all(tab[repr(x)][i] for x in Xs)]
            for t in T:
                mem = all(tab[repr(t)][i] for i in perp)
                form = any(instances(x) <= instances(t) for x in Xs)
                bad += mem != form
        C = [X for X in candidate_family(s) if typed(X, TY)]
        trio = [[], [[ray(+1, 'l', Vr('x', s))]], [[ray(-1, 'l', Vr('y', s))]]]
        npass = sum(all(verdict(X, Y, TY) == 'pass' for Y in trio) for X in C)
        print('  %-10s %d blank-free tests; upward-closed formula mismatches %d (30 sets); candidates passing empty, [+l(x)], [-l(y)]: %d of %d'
              % (sname(s), len(F), bad, npass, len(C)))

    print('== (C) larger exhaustive co-point families ==')
    for s, padset in [(TWO, PADS[:2]), (Prod(ONE, ONE), PADS[:2])]:
        t0 = time.time()
        st = Stats()
        one = one_ray_stars(s, padset) + [[], [pad(LCON)]]
        two = two_ray_stars(s, padset)
        if s == TWO:
            for i, j in itertools.combinations_with_replacement(range(len(one)), 2):
                for k in range(len(two)):
                    check([list(one[i]), list(one[j]), list(two[k])], s, st)
        else:
            for i in range(len(one)):
                for k in range(len(two)):
                    check([list(one[i]), list(two[k])], s, st)
            for k in range(len(two)):
                check([list(two[k])], s, st)
        report('%s: %s' % (sname(s), 'two one-ray stars + one two-ray star' if s == TWO else
                           '<= one one-ray star + one two-ray star'), st, t0)
    print('total time %.0f s' % (time.time() - t00))


def _occ(t, acc=None):
    acc = [] if acc is None else acc
    if t[0] == 'V':
        acc.append(t[1])
    else:
        for a in t[2]:
            _occ(a, acc)
    return acc


if __name__ == '__main__':
    main()
