"""VTa v4: the case-typed par-stages at the root placement (claim 3, second half), my executor.

(a) Domains: the members of A1 par A2 at {i1, i2} (the orthogonal of the pairs of co-points) among
    par-points (correlated ones included) and non-point candidates.
(b) Codomains: which typed tests at {o1, o2} pass every typed par-point? Families: an exhaustive
    family (<= 2 stars, <= 2 site rays, pads) for B1 = B2 = 2, structured candidates (pairs,
    decorated variants with uniform and non-uniform decoration counts, two-site stars, - rays,
    blanks) and random tests. Compared with the classification: pairs of co-points, or one side
    empty and the other side's consumers decorated with - rays at the empty site.
(c) Arrows A -> B1 par B2 and A1 par A2 -> B: member iff exhaustive, against points x (every
    codomain test found in (b) for that codomain, decorated ones included); decorated tests versus
    their undecorated bases.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair)
from v3_sequent import guard_families, det_output  # noqa: E402


def par_points(A1, A2, s1, s2):
    out = []
    for pr in terms(Prod(A1, A2)):
        if pr[0] != 'F':
            continue
        out.append([[ray(-1, s1, pr[2][0]), ray(-1, s2, pr[2][1])]])
    return out


def correlated(X):
    st = X[0]
    v1 = set(tvars(st[0][3]))
    v2 = set(tvars(st[1][3]))
    return bool(v1 & v2)


def co(s, site, max_alts=3):
    out = [[]]
    for G in guard_families(s, max_alts, True):
        out.append([[ray(+1, site, g)] for g in G])
    return out


def predicted_par_test(T, sites, tys):
    """pairs of co-points, or decorated variants (one side empty, consumers of the other side carry
    - rays at the empty site), with even splits (equal (site, sign) multisets per split)."""
    if not T:
        return True
    plus = {r[2] for st in T for r in st if r[0] == 'S' and r[1] == +1}
    minus = {r[2] for st in T for r in st if r[0] == 'S' and r[1] == -1}
    if plus & minus:
        return False
    for st in T:
        if len([r for r in st if r[0] == 'S' and r[1] == +1]) != 1:
            return False
    for d in plus:
        stars = [st for st in T if any(r[0] == 'S' and r[1] == +1 and r[2] == d for r in st)]
        gs = [[r[3] for r in st if r[0] == 'S' and r[1] == +1][0] for st in stars]
        if any(unifiable(g, h) for g, h in itertools.combinations(gs, 2)):
            return False
        cov = set()
        for g in gs:
            cov |= instances(g)
        if cov != set(values(tys[d])):
            return False
        if len(stars) >= 2:
            profs = {tuple(sorted((r[2], r[1]) for r in st if r[0] == 'S')) for st in stars}
            if len(profs) != 1:
                return False
    return True


def main():
    rng = random.Random(11)
    t00 = time.time()
    print('== (a) members of A1 par A2 at {i1, i2} ==')
    for A1, A2 in [(TWO, TWO), (TWO, THREE), (Prod(ONE, ONE), TWO), (TWO, Prod(TWO, ONE))]:
        t0 = time.time()
        TY = {'i1': A1, 'i2': A2}
        tests = [C1 + C2 for C1 in co(A1, 'i1') for C2 in co(A2, 'i2')]
        pps = par_points(A1, A2, 'i1', 'i2')
        T1, T2 = terms(A1), terms(A2)
        others = []
        for _ in range(40):
            t1, t2 = rng.choice(T1), rng.choice(T2)
            others += [('separate points', [[ray(-1, 'i1', t1)], [ray(-1, 'i2', t2)]]),
                       ('one leaf only', [[ray(-1, 'i1', t1)]]),
                       ('two rays at i1', [[ray(-1, 'i1', t1), ray(-1, 'i1', t1), ray(-1, 'i2', t2)]]),
                       ('par-point + blank', [[ray(-1, 'i1', t1), ray(-1, 'i2', t2)], []]),
                       ('mixed signs', [[ray(-1, 'i1', t1), ray(+1, 'i2', t2)]]),
                       ('par-point + pad', [[ray(-1, 'i1', t1), ray(-1, 'i2', t2), pad(LCON)]])]
        res = {}
        ovf = 0
        for kind, X in [('par-point (correlated)' if correlated(X) else 'par-point', X) for X in pps] + others:
            if not typed(X, TY):
                res.setdefault(kind + ' (untyped)', [0, 0])[1] += 1
                continue
            mem = True
            for Y in tests:
                v = verdict(X, Y, TY)
                ovf += v == 'overflow'
                if v != 'pass':
                    mem = False
                    break
            res.setdefault(kind, [0, 0])[0 if mem else 1] += 1
        print('  %s par %s: %d tests (co-point pairs); [members, non-members] by kind %s; overflow %d; %.0f s'
              % (sname(A1), sname(A2), len(tests), res, ovf, time.time() - t0))

    print('== (b) tests of B1 par B2 at {o1, o2}: passed by every par-point ==')
    codomain_tests = {}
    for B1, B2 in [(TWO, TWO), (TWO, THREE)]:
        t0 = time.time()
        TY = {'o1': B1, 'o2': B2}
        pps = par_points(B1, B2, 'o1', 'o2')
        cands = {}

        def add(kind, X):
            if typed(X, TY):
                cands.setdefault(kind, []).append(X)
        C1s, C2s = co(B1, 'o1'), co(B2, 'o2')
        for C1 in C1s:
            for C2 in C2s:
                add('pair of co-points', C1 + C2)
                add('pair + blank', C1 + C2 + [[]])
        T1, T2 = terms(B1), terms(B2)
        for C1 in C1s[1:]:
            for _ in range(3):
                s2 = rng.choice(T2)
                add('decorated (uniform), other side empty', [st + [ray(-1, 'o2', s2)] for st in C1])
                add('decorated twice (uniform), other side empty',
                    [st + [ray(-1, 'o2', s2), ray(-1, 'o2', rng.choice(T2))] for st in C1])
                if len(C1) >= 2:
                    X = [list(st) for st in C1]
                    X[0] = X[0] + [ray(-1, 'o2', s2)]
                    add('decorated (non-uniform), other side empty', X)
                add('decorated, other side nonempty', [st + [ray(-1, 'o2', s2)] for st in C1] + rng.choice(C2s[1:]))
                add('- ray at o1 beside co-points', C1 + [[ray(-1, 'o1', rng.choice(T1))]])
        for C2 in C2s[1:]:
            for _ in range(2):
                add('decorated (uniform), other side empty', [st + [ray(-1, 'o1', rng.choice(T1))] for st in C2])
        for _ in range(60):
            g, h = rng.choice(T1), rng.choice(T2)
            add('one star at both sites', [[ray(+1, 'o1', g), ray(+1, 'o2', h)]])
            add('split reaching both sites', [[ray(+1, 'o1', x), ray(+1, 'o2', h)] for x in rng.choice(guard_families(B1, 3, True))])
        if (B1, B2) == (TWO, TWO):
            # exhaustive: <= 2 stars, each with 1 or 2 site rays among +-o1, +-o2, pad or not
            atoms = [(sg, si) for sg in (+1, -1) for si in ('o1', 'o2')]
            stars = []
            for sg, si in atoms:
                for t in T1:
                    stars.append([ray(sg, si, t)])
            for (a1, a2) in itertools.combinations_with_replacement(atoms, 2):
                for pr in terms(Prod(B1, B2)):
                    if pr[0] != 'F':
                        continue
                    stars.append([ray(a1[0], a1[1], pr[2][0]), ray(a2[0], a2[1], pr[2][1])])
            stars += [st + [pad(LCON)] for st in stars[:20]] + [[], [pad(LCON)]]
            for n in (1, 2):
                for combo in itertools.combinations_with_replacement(range(len(stars)), n):
                    add('exhaustive family', [list(stars[i]) for i in combo])
        for _ in range(1500):
            X = []
            for _k in range(rng.randint(1, 4)):
                st = []
                for _r in range(rng.randint(0, 3)):
                    si = rng.choice(['o1', 'o2'])
                    st.append(ray(+1 if rng.random() < 0.7 else -1, si, rng.choice(T1 if si == 'o1' else T2)))
                if rng.random() < 0.2:
                    st.append(pad(LCON))
                X.append(st)
            add('random', X)
        passing = []
        summary = {}
        mism = []
        ovf = 0
        for kind, Xs in cands.items():
            for X in Xs:
                ok = True
                for P in pps:
                    v = verdict(P, X, TY)
                    ovf += v == 'overflow'
                    if v != 'pass':
                        ok = False
                        break
                summary.setdefault(kind, [0, 0])[0 if ok else 1] += 1
                pred = predicted_par_test(X, ['o1', 'o2'], TY)
                if ok != pred:
                    mism.append((kind, cstr(X), ok, pred))
                if ok:
                    passing.append(X)
        codomain_tests[(B1, B2)] = passing
        print('  %s par %s: %d par-points; [passed by all, not] by kind: %s' % (sname(B1), sname(B2), len(pps), summary))
        print('     mismatches with the classification: %d; overflow verdicts %d; %.0f s' % (len(mism), ovf, time.time() - t0))
        for m in mism[:6]:
            print('     MISMATCH', m)

    print('== (c) arrows: member iff exhaustive ==')
    for A, (B1, B2) in [(TWO, (TWO, TWO)), (THREE, (TWO, THREE))]:
        t0 = time.time()
        TY = {'i': A, 'o1': B1, 'o2': B2}
        tests = [[[ray(-1, 'i', a)]] + T for a in terms(A) for T in codomain_tests[(B1, B2)]]
        bad = 0
        ovf = 0
        n = 0
        dec_diff = 0
        for kind, fams in [('exhaustive', guard_families(A, 3, True)), ('non-exhaustive', guard_families(A, 2, False))]:
            for _ in range(10):
                G = rng.choice(fams)
                f = [[ray(+1, 'i', g), ray(-1, 'o1', det_output(g, B1, rng)), ray(-1, 'o2', det_output(g, B2, rng))] for g in G]
                n += 1
                vs = [verdict(f, X, TY) for X in tests]
                ovf += sum(v == 'overflow' for v in vs)
                mem = all(v == 'pass' for v in vs)
                bad += mem != (kind == 'exhaustive')
                # decorated test vs its undecorated base
                for X, v in zip(tests, vs):
                    base = [[r for r in st if not (r[0] == 'S' and r[1] == -1 and r[2] in ('o1', 'o2'))] for st in X]
                    if base != X:
                        if (verdict(f, base, TY) == 'pass') != (v == 'pass'):
                            dec_diff += 1
        print('  %s -> %s par %s: %d sequent tests; %d arrows; member != exhaustive: %d; decorated vs base differences %d; overflow %d; %.0f s'
              % (sname(A), sname(B1), sname(B2), len(tests), n, bad, dec_diff, ovf, time.time() - t0))
    for (A1, A2), B in [((TWO, TWO), TWO), ((TWO, THREE), TWO)]:
        t0 = time.time()
        TY = {'i1': A1, 'i2': A2, 'o': B}
        pps = par_points(A1, A2, 'i1', 'i2')
        tests = [P + C for P in pps for C in co(B, 'o')]
        bad = 0
        n = 0
        ovf = 0
        for e1 in (True, False):
            for e2 in (True, False):
                for _ in range(4):
                    G1 = rng.choice(guard_families(A1, 3, e1) if e1 else guard_families(A1, 2, False))
                    G2 = rng.choice(guard_families(A2, 3, e2) if e2 else guard_families(A2, 2, False))
                    f = [[ray(+1, 'i1', g), ray(-1, 'o', det_output(g, B, rng))] for g in G1] + [[ray(+1, 'i2', h)] for h in G2]
                    n += 1
                    vs = [verdict(f, X, TY) for X in tests]
                    ovf += sum(v == 'overflow' for v in vs)
                    mem = all(v == 'pass' for v in vs)
                    bad += mem != (e1 and e2)
        print('  %s par %s -> %s: %d sequent tests; %d arrows; member != exhaustive: %d; overflow %d; %.0f s'
              % (sname(A1), sname(A2), sname(B), len(tests), n, bad, ovf, time.time() - t0))
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
