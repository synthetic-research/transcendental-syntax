"""TFa tf2: test-side internal completeness (G2') and the sequent |- A^perp, B for single-leaf
generated types, in the typed universe with nested sorts, under P_sh. Evidence only.

(A) Co-points at the own location: every co-point other than the empty test gets the same verdicts
    as eps = [+l(w)] against a broad family of typed observers at {l} (tf1's candidates: points,
    two-star and two-ray constellations, mixed signs, blank and pad-only stars, member-side splits,
    the empty constellation); the empty test and eps are separated.
(B) R00's sequent convention: |- A^perp, B = (A (.) B^perp)^perp at {i, o}, with A = the points of A
    at i (all of T_A, tf1) and B^perp = the co-points of B at o (computed). For random R_c-admissible
    arrows A -> B (typed, determinate, one star per alternative, split at the input): member iff
    exhaustive.
(C) Non-determinate members: the generic output [+i(w), -o(v)] and mixed forms are members, and
    are separated from every determinate arrow by a graph test [-i(c)] + [+o(d)].
Bounds: tf1's test families (sets of <= 3 patterns plus all closed sets); arrows from random case
trees of <= 4 refinement steps; VB = 10; overflow counted.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, point, test,  # noqa: E402
                     run, cs, ray, parse, STAR, inl, inr, pair, tvars, substitute)
from tf1_points import families, candidates  # noqa: E402
from vh import Var, relabel  # noqa: E402

VB = 10


def copoints(s, site):
    """Bas^perp within tf1's family, at the given site (computed with the executor)."""
    T, V, wf, mal, padv = families(s)
    TY = {'l': s}
    allT = [test(G, k) for G, k in wf] + [X for _, X in mal] + [X for _, X in padv]
    bas = [point(c) for c in V]
    cps = [X for X in allT if all(run(b, X, TY, VB)[0] for b in bas)]
    return [relabel(X, {'l': site}) for X in cps]


def part_A(sorts):
    print('== (A) co-points versus eps at {l}, against tf1 candidate observers ==')
    for s in sorts:
        TY = {'l': s}
        cps = copoints(s, 'l')
        obs = candidates(s, terms(s))
        eps = [[ray(+1, 'l', Var('w', s))]]
        veps = [run(M, eps, TY, VB) for _, _, M in obs]
        over = sum(1 for r in veps if r[1].get('overflow'))
        mism, nonlin, n = 0, 0, 0
        for X in cps:
            if not X:
                continue
            n += 1
            gs = [r[3] for st in X for r in st if r[0] == 'ray']
            if any(len(tvars(g)) < sum(1 for _ in _occ(g)) for g in gs):
                nonlin += 1
            for (_, _, M), (r0, i0) in zip(obs, veps):
                r1, i1 = run(M, X, TY, VB)
                if i1.get('overflow'):
                    over += 1
                if r1 != r0:
                    mism += 1
        empty = [M for (_, _, M), (r0, _) in zip(obs, veps) if run(M, [], TY, VB)[0] != r0]
        print('  %-8s %d co-points (%d with a non-linear guard), %d observers: verdict differences from eps %d; '
              'overflow %d; empty test vs eps separated by %d observers, e.g. %s' %
              (sname(s), n, nonlin, len(obs), mism, over, len(empty), [cs(M) for M in empty[:3]]))


def _occ(t):
    if t[0] == 'v':
        yield t
    else:
        for a in t[2]:
            yield from _occ(a)

# ------------------------------------------------------------------ random case trees -------


class Fresh:
    def __init__(self):
        self.n = 0

    def __call__(self, s):
        self.n += 1
        return Var('x%d' % self.n, s)


def case_tree(s, steps, rng, fresh):
    """An exhaustive disjoint family of linear patterns, by <= steps one-step refinements."""
    fam = [fresh(s)]
    for _ in range(steps):
        cands = [(k, v) for k, p in enumerate(fam) for v in _occ(p) if parse(v[2]) is not None]
        if not cands:
            break
        k, v = rng.choice(cands)
        p = parse(v[2])
        if p == '1':
            imgs = [STAR]
        elif p == '0':
            imgs = []
        elif p[0] == '+':
            imgs = [inl(fresh(p[1])), inr(fresh(p[2]))]
        else:
            imgs = [pair(fresh(p[1]), fresh(p[2]))]
        pat = fam.pop(k)
        for im in imgs:
            fam.insert(k, substitute(pat, {v[1]: im}))
    return fam


def out_candidates(pi, B):
    pv = {}
    for n, s in tvars(pi).items():
        pv.setdefault(s, []).append(Var(n, s))
    outs = list(values(B))
    for t in terms(B):
        tv = sorted(tvars(t).items(), key=repr)
        if not tv:
            continue
        choices = [pv.get(s, []) for _, s in tv]
        for ch in itertools.product(*choices):
            outs.append(substitute(t, {n: c for (n, _), c in zip(tv, ch)}))
    return outs


def arrow(fam, outs):
    return [[ray(+1, 'i', p), ray(-1, 'o', t)] for p, t in zip(fam, outs)]


def exhaustive(fam, A):
    U = frozenset().union(*[inst(p) for p in fam]) if fam else frozenset()
    return U == frozenset(values(A))


def part_BC(pairs, n_arrows=40):
    print('== (B) |- A^perp, B = (A (.) B^perp)^perp at {i, o}: R_c-admissible arrows, member iff exhaustive ==')
    print('== (C) non-determinate members, separated from every determinate arrow ==')
    rng = random.Random(5)
    for A, B in pairs:
        TY = {'i': A, 'o': B}
        cpB = copoints(B, 'o')
        S = [point(a, 'i') + C for a in terms(A) for C in cpB]
        over = 0
        bad = 0
        n_ex = n_non = 0
        fns = []
        for _ in range(n_arrows):
            fresh = Fresh()
            fam = case_tree(A, rng.randint(0, 4), rng, fresh)
            if len(fam) > 1 and rng.random() < 0.35:
                fam.pop(rng.randrange(len(fam)))
            outs = [rng.choice(out_candidates(p, B)) for p in fam]
            f = arrow(fam, outs)
            ex = exhaustive(fam, A)
            n_ex += ex
            n_non += not ex
            vs = [run(f, T, TY, VB) for T in S]
            over += sum(1 for r in vs if r[1].get('overflow'))
            mem = all(r[0] for r in vs)
            if mem != ex:
                bad += 1
                print('    MISMATCH', cs(f), 'exhaustive', ex, 'member', mem)
            if ex:
                fns.append(f)
        # (C) non-determinate arrows
        gen = [[ray(+1, 'i', Var('w', A)), ray(-1, 'o', Var('v', B))]]
        fresh = Fresh()
        fam = case_tree(A, 2, rng, fresh)
        half = [[ray(+1, 'i', p), ray(-1, 'o', (Var('v%d' % k, B) if k == 0 else
                                                rng.choice(out_candidates(p, B))))] for k, p in enumerate(fam)]
        nd = []
        for nm, f in [('generic output', gen), ('one generic alternative', half)]:
            vs = [run(f, T, TY, VB) for T in S]
            over += sum(1 for r in vs if r[1].get('overflow'))
            graph = [point(c, 'i') + [[ray(+1, 'o', d)]] for c in values(A) for d in values(B)]
            gv = [run(f, T, TY, VB)[0] for T in graph]
            sep = 0
            for g in fns:
                gg = [run(g, T, TY, VB)[0] for T in graph]
                if gg != gv:
                    sep += 1
            nd.append('%s: member %s, passes %d of %d graph tests, separated from %d of %d determinate members'
                      % (nm, all(r[0] for r in vs), sum(gv), len(gv), sep, len(fns)))
        print('  %s -> %s: %d sequent tests; %d arrows (%d exhaustive, %d not); member != exhaustive: %d; '
              'overflow %d' % (sname(A), sname(B), len(S), n_ex + n_non, n_ex, n_non, bad, over))
        for line in nd:
            print('     ' + line)
        sys.stdout.flush()


if __name__ == '__main__':
    t0 = time.time()
    part_A([TWO, THREE, Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Sum(TWO, TWO), Prod(TWO, TWO)])
    part_BC([(TWO, TWO), (THREE, TWO), (TWO, THREE), (Prod(TWO, TWO), TWO), (TWO, Prod(TWO, TWO)),
             (Prod(ONE, ONE), THREE), (Sum(ONE, Prod(ONE, ONE)), TWO)])
    print('time %.1f s' % (time.time() - t0))
