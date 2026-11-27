"""TS6 (gate 6): Lemma U. Which hypotheses p breaks, and the invariant. Evidence only.
(U4) one rule per input: every single-rule display map X -> B (exhaustive single guard, any
     output term of T_B over the guard's variables) gives a proposition-times-constant family,
     for all small X; p has no single-rule presentation.
(U3) syntactic equality: many ~ps-distinct presentations per ~=_c class.
The invariant: fibre sizes over the closed points (stage 1). With the generated K of size k,
every family with equal inhabited fibre sizes k is isomorphic over B to a proposition times K.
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
                   ground, tystr, astr, arr, alts, admissible, exhaustive, fun, compose, eq_ps,
                   ident, const, family_p, full_split, rand_arrow, all_full_splits, evaluate, key,
                   size, partial_points, correlated_points, vars_in_order, nested_sum, nested_prod)

t0 = time.time()
rng = random.Random(6006)
p = family_p()


def fibres(q):
    return tuple(sum(1 for c in ground(q[0]) if key(evaluate(q, c)) == key(b)) for b in ground(B))


def outputs_over(vs):
    outs = [A_PT, B_PT]
    for v in vs:
        if v[2] == ONE:
            outs += [INL(v), INR(v)]
        if v[2] == B:
            outs.append(v)
    return outs


print('TS6: Lemma U for p in M_c^gen')
print('(U4) single-rule display maps X -> B')
XS = [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB, PROD(B, ONE), PROD(ONE, ONE), PROD(E, B),
      PROD(B, BB), SUM(BB, ONE), PROD(PROD(ONE, ONE), B)]
tot = nonpc = 0
for X in XS:
    guards = [g for g in partial_points(X) + correlated_points(X)
              if all(vh.mgu([(vh.scoped(g, 0), c)]) is not None for c in ground(X))]
    rules = []
    for g in guards:
        for t in outputs_over(vars_in_order(g)):
            q = arr(X, B, [(g, t)])
            if admissible(q)[0] and exhaustive(q):
                rules.append(q)
    fset = {fibres(q) for q in rules}
    bad = [f for f in fset if not FS.is_prop_times_const(f)]
    tot += len(rules)
    nonpc += len(bad)
    print('   X = %-22s exhaustive single guards %2d, single rules %3d, fibre sizes over (a, b): %s; '
          'not proposition x constant: %d' % (tystr(X), len(guards), len(rules), sorted(fset), len(bad)))
print('   total single rules %d; families not of the form proposition x constant: %d' % (tot, nonpc))
singleE = [q for q in [arr(E, B, [(g, t)]) for g in partial_points(E) for t in outputs_over(vars_in_order(g))]
           if admissible(q)[0] and exhaustive(q)]
print('   single rules E -> B: %s; p\'s function %s is among them: %s'
      % ([astr(q) for q in singleE], fun(p), any(fun(q) == fun(p) for q in singleE)))

print('(U3) syntactic equality versus ~=_c: presentations per class')
for X in [B, E, BB]:
    pool = [rand_arrow(rng, X, B) for _ in range(300)] + list(all_full_splits(X, B))
    cl = {}
    for a in pool:
        cl.setdefault(fun(a), set()).add(vh.canon_ps(a[2]))
    print('   %s -> B: %d arrows, %d classes, ~ps-distinct presentations per class: min %d, max %d'
          % (tystr(X), len(pool), len(cl), min(len(v) for v in cl.values()), max(len(v) for v in cl.values())))

print('(U2) composition: branchwise substitution (TS0 (b)); one rule per input gives plain substitution:')
x, y = fv(B, 'x'), fv(B, 'y')
sw = arr(BB, BB, [(PAIR(x, y), PAIR(y, x))])
f1 = arr(BB, B, [(PAIR(x, y), x)])
c = compose(f1, sw)[0]
print('   pi1 o swap = %s (one rule, the substitution pair(x,y) |-> y)' % astr(c))

print('the invariant: fibre sizes over closed points, and the iff in M_c^gen with generated K')
print('   p: fibres over (a, b) = %s: not a proposition times a constant' % (fibres(p),))
n_if = ok_if = n_not = 0
for X in [ONE, B, E, SUM(ONE, SUM(ONE, ONE)), BB, PROD(B, ONE)]:
    for q in all_full_splits(X, B):
        fs = fibres(q)
        if not FS.is_prop_times_const(fs):
            n_not += 1
            continue
        n_if += 1
        k = max(fs)
        K = nested_sum([ONE] * k) if k > 1 else ONE        # the generated type of size k
        if all(s for s in fs):
            M = PROD(B, K)
            xx, kk = fv(B, 'x'), fv(K, 'k')
            model = arr(M, B, [(PAIR(xx, kk), xx)])
        else:
            bpt = A_PT if fs[0] else B_PT
            M = K
            model = const(K, B, bpt)
        # a bijection X -> M over B, as a full split, matching points fibrewise in order
        pairs = []
        for b in ground(B):
            xs = [c for c in ground(X) if key(evaluate(q, c)) == key(b)]
            ms = [m for m in ground(M) if key(evaluate(model, m)) == key(b)]
            pairs += list(zip(xs, ms))
        if len(pairs) != size(X) or size(X) != size(M):
            continue
        iso = arr(X, M, pairs)
        inv = arr(M, X, [(m, c) for c, m in pairs])
        ok = (fun(compose(model, iso)[0]) == fun(q) and fun(compose(inv, iso)[0]) == fun(ident(X)) and
              fun(compose(iso, inv)[0]) == fun(ident(M)))
        ok_if += ok
print('   unary maps X -> B (all functions, X in {1, B, E, 1+(1+1), BxB, Bx1}): %d with equal inhabited fibres, '
      'all isomorphic over B to a proposition times the generated K: %d; %d with unequal fibres (not of that form)'
      % (n_if, ok_if, n_not))
print('TS6 done in %.1fs' % (time.time() - t0))
