"""VTa v2: Theorem 1, Lemma C (root forcing), IC5, Theorem 2, IC3 and equality of points (claim 4),
with my executor vta.py, at the own location L = {l}, typed universe, nested sorts, Z2.

(a) Lemma C: every candidate constellation in an exhaustive family (<= 2 stars, <= 2 site rays of
    either sign at l, payloads from T_s with sharing, pads, blank and pad-only stars) that passes
    both the empty test and eps = [+l(w)] must be one star with exactly one - ray (plus pads).
(b) Theorem 1: every typed point against the family F of well-formed tests (G, k) (every
    nonempty set of closed values; every set of <= 3 pairwise non-unifiable patterns; k <= 2;
    pads in consumers; pad-only stars as k) agrees with the instance-set prediction.
(c) Theorem 2: for random sets X of points, X^perpperp (X^perp computed inside F, members among
    all points and the non-point candidates of (a)) equals the formula.
(d) IC3 for every X subset of Bas.
(e) Equality of points: same verdicts on F iff same instance set iff same value-side expansion.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, normal_names, UNIT, pair)

S = 'l'


def wf_family(s, max_pat=3):
    T = terms(s)
    V = list(values(s))
    Gs = set()
    for k in range(1, len(V) + 1):
        for G in itertools.combinations(V, k):
            Gs.add(G)
    for k in range(1, max_pat + 1):
        for G in itertools.combinations(T, k):
            if all(not unifiable(g, h) for g, h in itertools.combinations(G, 2)):
                Gs.add(G)
    Gs = sorted(Gs, key=repr)
    F = []
    for G in [()] + Gs:
        for k in range(3):
            F.append(((G, k), [[ray(+1, S, g)] for g in G] + [[] for _ in range(k)]))
    rng = random.Random(3)
    for G in rng.sample(Gs, min(30, len(Gs))):
        F.append(((G, 0), [[ray(+1, S, g), pad(RCON)] for g in G]))
        F.append(((G, 1), [[ray(+1, S, g)] for g in G] + [[pad(LCON)]]))
    return F


def predict(t, G, k):
    if not G:
        return k == 0
    meet = bool(instances(t) & set().union(*[instances(g) for g in G]))
    return (meet and k == 0) or ((not meet) and k == 1)


def candidate_family(s, cap_terms=6):
    rng = random.Random(4)
    T = terms(s)
    Ts = T if len(T) <= cap_terms else rng.sample(T, cap_terms)
    stars = []
    for sg in (+1, -1):
        for t in Ts:
            stars.append([ray(sg, S, t)])
            stars.append([ray(sg, S, t), pad(LCON)])
    pairs = [p for p in terms(Prod(s, s)) if p[0] == 'F' and p[2][0] in Ts and p[2][1] in Ts]
    for pr in pairs:
        for s1, s2 in [(+1, +1), (+1, -1), (-1, -1)]:
            stars.append([ray(s1, S, pr[2][0]), ray(s2, S, pr[2][1])])
    stars += [[], [pad(LCON)]]
    out = [[]]
    for i in range(len(stars)):
        out.append([list(stars[i])])
    for i, j in itertools.combinations_with_replacement(range(len(stars)), 2):
        out.append([list(stars[i]), list(stars[j])])
    return out


def is_point_shape(X):
    if len(X) != 1:
        return False
    rs = [r for r in X[0] if r[0] == 'S']
    return len(rs) == 1 and rs[0][1] == -1


def expand(t, s):
    """value-side expansion: product variables -> pair(x, y), unit variables -> *"""
    cnt = itertools.count()

    def ex(u, so, env):
        if u[0] == 'V':
            if so == ONE:
                return UNIT
            if so[0] == 'x':
                if u[1] not in env:
                    env[u[1]] = (Vr('e%d' % next(cnt), so[1]), Vr('e%d' % next(cnt), so[2]))
                a, b = env[u[1]]
                return pair(ex(a, so[1], env), ex(b, so[2], env))
            return u
        if u[1] == 'unit':
            return u
        if u[1] == 'pair':
            return pair(ex(u[2][0], so[1], env), ex(u[2][1], so[2], env))
        if u[1] == 'inl':
            return ('F', 'inl', (ex(u[2][0], so[1], env),))
        return ('F', 'inr', (ex(u[2][0], so[2], env),))
    return normal_names(ex(t, s, {}))


def main():
    t00 = time.time()
    rng = random.Random(5)
    sorts = [ONE, TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Sum(TWO, TWO),
             Prod(TWO, TWO)]
    for s in sorts:
        t0 = time.time()
        TY = {S: s}
        T = terms(s)
        V = list(values(s))
        F = wf_family(s)
        C = candidate_family(s)
        C = [X for X in C if typed(X, TY)]
        eps = [[ray(+1, S, Vr('w', s))]]
        # (a) Lemma C
        lc_bad = []
        lc_pass = 0
        ovf = 0
        for X in C:
            v1 = verdict(X, [], TY)
            v2 = verdict(X, eps, TY)
            ovf += (v1 == 'overflow') + (v2 == 'overflow')
            if v1 == 'pass' and v2 == 'pass':
                lc_pass += 1
                if not is_point_shape(X):
                    lc_bad.append(cstr(X))
        # (b) Theorem 1, and the verdict table of points on F
        tab = {}
        t1_bad = []
        for t in T:
            row = []
            for (G, k), X in F:
                v = verdict([[ray(-1, S, t)]], X, TY)
                ovf += (v == 'overflow')
                row.append(v == 'pass')
                if (v == 'pass') != predict(t, G, k):
                    t1_bad.append((tstr(t), cstr(X), v))
            tab[repr(t)] = tuple(row)
        # (c) Theorem 2 on random sets of points, members among points + candidates of (a)
        cand_rows = {}

        def row_of(X):
            key = cstr(X)
            if key not in cand_rows:
                cand_rows[key] = tuple(verdict(X, Y, TY) == 'pass' for _, Y in F)
            return cand_rows[key]
        nonpts = [X for X in C if not is_point_shape(X)]
        nonpts = nonpts if len(nonpts) <= 60 else rng.sample(nonpts, 60)
        th2_bad = []
        nsets = 0
        for trial in range(40):
            X = rng.sample(T, rng.randint(1, min(4, len(T))))
            nsets += 1
            perp = [i for i in range(len(F)) if all(tab[repr(x)][i] for x in X)]
            insts = [instances(x) for x in X]
            union = set().union(*insts)
            for t in T:
                mem = all(tab[repr(t)][i] for i in perp)
                it = instances(t)
                form = any(ix <= it for ix in insts) and it <= union
                if mem != form:
                    th2_bad.append(([tstr(x) for x in X], tstr(t), mem, form))
            for Y in nonpts:
                r = row_of(Y)
                if all(r[i] for i in perp):
                    th2_bad.append(([tstr(x) for x in X], 'NON-POINT ' + cstr(Y), True, False))
        # (d) IC3 for every X subset of Bas
        ic3_bad = 0
        for k in range(0, len(V) + 1):
            for Xs in itertools.combinations(V, k):
                perp = [i for i in range(len(F)) if all(tab[repr(x)][i] for x in Xs)]
                for t in T:
                    mem = all(tab[repr(t)][i] for i in perp)
                    form = instances(t) <= set(Xs)
                    if mem != form:
                        ic3_bad += 1
        # (e) equality of points
        eq_bad = 0
        exp_bad = 0
        npairs = 0
        for t, u in itertools.combinations(T, 2):
            npairs += 1
            same_v = tab[repr(t)] == tab[repr(u)]
            same_i = instances(t) == instances(u)
            same_e = expand(t, s) == expand(u, s)
            eq_bad += same_v != same_i
            exp_bad += same_i != same_e
        print('%-10s |T|=%2d |F|=%4d candidates %4d | (a) pass empty & eps: %3d, not one star with one - ray: %d'
              ' | (b) Theorem 1 mismatches %d of %d | (c) Theorem 2 mismatches %d (%d sets) | (d) IC3 mismatches %d'
              ' | (e) verdicts vs instance sets %d, instance sets vs expansions %d of %d pairs | overflow %d | %.0f s'
              % (sname(s), len(T), len(F), len(C), lc_pass, len(lc_bad), len(t1_bad), len(T) * len(F),
                 len(th2_bad), nsets, ic3_bad, eq_bad, exp_bad, npairs, ovf, time.time() - t0))
        for x in lc_bad[:5]:
            print('    LEMMA C MISMATCH', x)
        for x in t1_bad[:5]:
            print('    THEOREM 1 MISMATCH', x)
        for x in th2_bad[:5]:
            print('    THEOREM 2 MISMATCH', x)
    # correlated points at 2x2
    s = Prod(TWO, TWO)
    TY = {S: s}
    v, w = Vr('v', TWO), Vr('w', TWO)
    a, b = ('F', 'inl', (UNIT,)), ('F', 'inr', (UNIT,))
    t1 = [[ray(+1, S, pair(a, b))]]
    t2 = [[ray(+1, S, pair(a, b))], []]
    for nm, t in [('pair(v,w)', pair(v, w)), ('pair(v,v)', pair(v, v))]:
        print('correlated, 2x2: %-10s vs [+l(pair(a,b))]: %-5s  vs [+l(pair(a,b))] + []: %s'
              % (nm, verdict([[ray(-1, S, t)]], t1, TY), verdict([[ray(-1, S, t)]], t2, TY)))
    # outside the grammar: a sum with an uninhabited summand (Z2): v : 1+0 and inl(*) have one
    # instance set but different expansions
    from vta import ZERO, inl as INL
    s10 = Sum(ONE, ZERO)
    TY = {S: s10}
    F = wf_family(s10)
    r1 = tuple(verdict([[ray(-1, S, Vr('v', s10))]], X, TY) == 'pass' for _, X in F)
    r2 = tuple(verdict([[ray(-1, S, INL(UNIT))]], X, TY) == 'pass' for _, X in F)
    print('1+0 (Z2): T =', [tstr(t) for t in terms(s10)], '; v and inl(*) same verdicts on %d tests: %s;'
          ' expansions %s / %s' % (len(F), r1 == r2, tstr(expand(Vr('v', s10), s10)), tstr(expand(INL(UNIT), s10))))
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
