"""VTa v6: the ludics routes (claim 5), my executor, with cross-runs on copies of TFa's and TFb's
executors for the (star) counterexample.

(S) (star) beyond the interface: S = [-l(a), +q(a)] + [-q(b)], l : A = 2, q : 2. Every point of A
    passes S. TFa's lift (map_guards: only + rays at l) leaves the - ray at l with an A-payload at
    a site of sort A x B, so S^up is untyped and every pair point fails it. The full lift (every
    ray at l, each with its own fresh y) restores (star). Then random tests at {l, q} with - rays
    at l and no + ray at l, under both lifts.
(I) (star) at the interface, both lifts, every test of the v2 family plus malformed ones.
(P) Locus Solum's superposition lemma at A + B, and superpositions with unequal blank counts.
(G) The general formulas for (inl G u inr H)^perpperp and pair(G, H)^perpperp, G and H random
    behaviours (G = Y^perpperp), checked against the executor (X^perp inside the family F).
(R) The BF route on correlated points: G = H = {v}^perpperp at 2.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair, A_, B_, inl, inr)
from v2_points import wf_family  # noqa: E402
import xadapt  # noqa: E402


def lift(X, B, mode, side='left'):
    """mode 'guards': TFa's lift (only + rays at l); 'all': every ray at l. Fresh y per ray."""
    c = itertools.count()
    out = []
    for st in X:
        s2 = []
        for r in st:
            if r[0] == 'S' and r[2] == 'l' and (mode == 'all' or r[1] == +1):
                y = Vr('yy%d' % next(c), B)
                s2.append(ray(r[1], 'l', pair(r[3], y) if side == 'left' else pair(y, r[3])))
            else:
                s2.append(r)
        out.append(s2)
    return out


def main():
    rng = random.Random(17)
    t00 = time.time()
    print('== (S) (star) beyond the interface ==')
    A, B = TWO, TWO
    S = [[ray(-1, 'l', A_), ray(+1, 'q', A_)], [ray(-1, 'q', B_)]]
    TYA = {'l': A, 'q': TWO}
    TYP = {'l': Prod(A, B), 'q': TWO}
    print('  S =', cstr(S))
    for nm, run in [('VTa', lambda M, T, TY: verdict(M, T, TY)), ('TFa', xadapt.tfa_verdict),
                    ('TFb', xadapt.tfb_verdict)]:
        rowA = [run([[ray(-1, 'l', t)]], S, TYA) for t in terms(A)]
        for mode in ('guards', 'all'):
            Su = lift(S, B, mode)
            rowP = [run([[ray(-1, 'l', t)]], Su, TYP) for t in terms(Prod(A, B)) if t[0] == 'F']
            print('  %s executor: points of A vs S: %s | pair points vs S^up (%s lift): %s'
                  % (nm, sorted(set(rowA)), mode, sorted(set(rowP))))
    # random tests at {l, q}: - rays at l, no + ray at l, case-typed q
    for qs in (TWO, THREE):
        TYA = {'l': A, 'q': qs}
        TYP = {'l': Prod(A, B), 'q': qs}
        cnt = {'tests': 0, 'passed by every point of A': 0, 'guards-lift mismatches': 0, 'all-lift mismatches': 0}
        for _ in range(400):
            X = []
            for _k in range(rng.randint(1, 3)):
                st = []
                if rng.random() < 0.6:
                    st.append(ray(-1, 'l', rng.choice(terms(A))))
                for _r in range(rng.randint(0, 2)):
                    st.append(ray(rng.choice([+1, -1]), 'q', rng.choice(terms(qs))))
                X.append(st)
            if not typed(X, TYA) or not any(r[0] == 'S' and r[2] == 'l' for st in X for r in st):
                continue
            cnt['tests'] += 1
            pts = [t for t in terms(Prod(A, B)) if t[0] == 'F']
            okA = all(verdict([[ray(-1, 'l', t)]], X, TYA) == 'pass' for t in terms(A))
            cnt['passed by every point of A'] += okA
            for mode, key in (('guards', 'guards-lift mismatches'), ('all', 'all-lift mismatches')):
                Xu = lift(X, B, mode)
                for t in rng.sample(pts, 6):
                    lhs = verdict([[ray(-1, 'l', t)]], Xu, TYP) == 'pass'
                    rhs = verdict([[ray(-1, 'l', t[2][0])]], X, TYA) == 'pass'
                    cnt[key] += lhs != rhs
        print('  random tests at {l, q:%s} with - rays at l: %s' % (sname(qs), cnt))

    print('== (I) (star) at the interface, both lifts ==')
    for A, B in [(TWO, TWO), (THREE, ONE), (TWO, Prod(ONE, ONE))]:
        TYA, TYP = {'l': A}, {'l': Prod(A, B)}
        F = [X for _, X in wf_family(A)]
        F += [[[ray(-1, 'l', g)]] for g in terms(A)] + [[[ray(-1, 'l', g)], [ray(+1, 'l', h)]]
                                                         for g in terms(A) for h in terms(A)]
        pts = [t for t in terms(Prod(A, B)) if t[0] == 'F']
        mism = {'guards': 0, 'all': 0}
        n = 0
        for X in F:
            for t in pts:
                rhs = verdict([[ray(-1, 'l', t[2][0])]], X, TYA) == 'pass'
                for mode in ('guards', 'all'):
                    lhs = verdict([[ray(-1, 'l', t)]], lift(X, B, mode), TYP) == 'pass'
                    mism[mode] += lhs != rhs
                n += 1
        print('  %s x %s: %d (test, pair point) pairs, %d tests; mismatches %s' % (sname(A), sname(B), n, len(F), mism))

    print('== (P) superposition at A + B ==')
    for A, B in [(TWO, ONE), (TWO, TWO), (THREE, Prod(ONE, ONE))]:
        S_ = Sum(A, B)
        TY, TYA = {'l': S_}, {'l': A}
        bad = 0
        unequal_ok = 0
        unequal_n = 0
        n = 0
        for (G, k), X in wf_family(A):
            if not G or k > 1 or any(len(st) != 1 for st in X if st):
                continue
            n += 1
            Sp = [[ray(+1, 'l', inl(g))] for g in G] + ([[ray(+1, 'l', inr(Vr('y', B)))]] if k == 0 else [[]])
            for s in terms(A):
                bad += (verdict([[ray(-1, 'l', inl(s))]], Sp, TY) == 'pass') != (verdict([[ray(-1, 'l', s)]], X, TYA) == 'pass')
            for u in terms(B):
                bad += verdict([[ray(-1, 'l', inr(u))]], Sp, TY) != 'pass'
            # a B-side test with the other blank count, superposed naively
            for (H, k2), Y in wf_family(B):
                if not H or k2 > 1 or k2 == k:
                    continue
                for kk in (k, k2):
                    unequal_n += 1
                    Sq = [[ray(+1, 'l', inl(g))] for g in G] + [[ray(+1, 'l', inr(h))] for h in H] + [[] for _ in range(kk)]
                    okl = all((verdict([[ray(-1, 'l', inl(s))]], Sq, TY) == 'pass') == (verdict([[ray(-1, 'l', s)]], X, TYA) == 'pass') for s in terms(A))
                    okr = all((verdict([[ray(-1, 'l', inr(u))]], Sq, TY) == 'pass') == (verdict([[ray(-1, 'l', u)]], Y, {'l': B}) == 'pass') for u in terms(B))
                    unequal_ok += okl and okr
        print('  %s + %s: %d tests (Q, k) of A: superposition lemma failures %d; unequal blank counts: %d naive superpositions, restricting correctly on both sides: %d'
              % (sname(A), sname(B), n, bad, unequal_n, unequal_ok))

    print('== (G) the general formulas, against the executor ==')

    def behaviour(Y, s):
        U = set().union(*[instances(y) for y in Y]) if Y else set()
        return [t for t in terms(s) if instances(t) <= U and any(instances(y) <= instances(t) for y in Y)]

    def biorth_exec(Xp, s):
        TY = {'l': s}
        F = [X for _, X in wf_family(s)]
        perp = [X for X in F if all(verdict([[ray(-1, 'l', x)]], X, TY) == 'pass' for x in Xp)]
        return [t for t in terms(s) if all(verdict([[ray(-1, 'l', t)]], X, TY) == 'pass' for X in perp)]

    for A, B in [(TWO, TWO), (TWO, ONE)]:
        S_ = Sum(A, B)
        bad = 0
        for _ in range(12):
            G = behaviour(rng.sample(terms(A), rng.randint(0, 2)), A)
            H = behaviour(rng.sample(terms(B), rng.randint(0, 2)), B)
            Xp = [inl(g) for g in G] + [inr(h) for h in H]
            got = {repr(t) for t in biorth_exec(Xp, S_)}
            exhaustive = (set().union(*[instances(g) for g in G]) if G else set()) == set(values(A)) and \
                         (set().union(*[instances(h) for h in H]) if H else set()) == set(values(B))
            exp = {repr(t) for t in Xp} | ({repr(Vr('x0', S_))} if exhaustive else set())
            bad += got != exp
        print('  (inl G u inr H)^perpperp at %s: 12 random behaviour pairs, formula mismatches %d' % (sname(S_), bad))
    A = B = TWO
    P_ = Prod(A, B)
    bad = 0
    for _ in range(20):
        G = behaviour(rng.sample(terms(A), rng.randint(1, 2)), A)
        H = behaviour(rng.sample(terms(B), rng.randint(1, 2)), B)
        Xp = []
        for g in G:
            for h in H:
                g2 = subst(g, {k: Vr('g' + k, so) for k, so in tvars(g).items()})
                h2 = subst(h, {k: Vr('h' + k, so) for k, so in tvars(h).items()})
                Xp.append(pair(g2, h2))
        got = {repr(t) for t in biorth_exec(Xp, P_)}
        uG = set().union(*[instances(g) for g in G])
        uH = set().union(*[instances(h) for h in H])
        exp = set()
        for t in terms(P_):
            it = instances(t)
            if t[0] == 'V':
                ok = uG == set(values(A)) and uH == set(values(B))
            else:
                ok = any({pair(a, b) for a in instances(g) for b in instances(h)} <= it for g in G for h in H) and \
                    all(x[2][0] in uG and x[2][1] in uH for x in it)
            if ok:
                exp.add(repr(t))
        bad += got != exp
    print('  pair(G, H)^perpperp at 2x2: 20 random behaviour pairs, formula (unshared, rectangle, Var) mismatches %d' % bad)

    print('== (R) BF route and correlated points, G = H = {v}^perpperp at 2 ==')
    v = Vr('v', TWO)
    TYA, TYP = {'l': TWO}, {'l': Prod(TWO, TWO)}
    F = [X for _, X in wf_family(TWO)]
    Gperp = [X for X in F if verdict([[ray(-1, 'l', v)]], X, TYA) == 'pass']
    lifted = [lift(X, TWO, 'all', 'left') for X in Gperp] + [lift(X, TWO, 'all', 'right') for X in Gperp]
    pvv = pair(v, v)
    print('  G^perp has %d tests; pair(v,v) passes all %d lifted tests: %s'
          % (len(Gperp), len(lifted), all(verdict([[ray(-1, 'l', pvv)]], X, TYP) == 'pass' for X in lifted)))
    anti = [[ray(+1, 'l', pair(A_, B_))], [ray(+1, 'l', pair(B_, A_))]]
    print('  anti-diagonal split: passed by pair(v,w): %s; by pair(v,v): %s'
          % (verdict([[ray(-1, 'l', pair(v, Vr('w', TWO)))]], anti, TYP), verdict([[ray(-1, 'l', pvv)]], anti, TYP)))
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
