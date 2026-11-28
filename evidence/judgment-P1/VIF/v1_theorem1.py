"""VIF v1: Theorem 1 (instance-set semantics) and Lemma A(ii) at infinite sorts, on my executor.
Part A: IF's c1 families (same points and guard pools, rebuilt in my term language) for N, N x N,
        N + N and L2, plus 2 x N and lists over N (LN), with malformed tests.
        Prediction: N exact symbolic semantics; other sorts closed values matched in a window.
Part B: Lemma A(ii): renamed-apart terms unify (my unifier) iff their instance sets meet (window),
        on random typed terms at N, N x N, N + N, 2 x N, L2, LN and TR (binary trees)."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vif  # noqa: E402
from vif import (num, V, F, pair, inl, inr, cons, node, NIL, LEAF, A, B, TWO, point, test,  # noqa
                 verdict, inst, instN, meetsN, unifiable, show)

T0 = time.time()
N, NN, NpN, TN, L2, LN, TR = 'N', ('x', 'N', 'N'), ('+', 'N', 'N'), ('x', TWO, 'N'), 'L2', 'LN', 'TR'


def fam_N():
    v, y = V('v', N), V('y', N)
    pts = [num(n) for n in range(6)] + [num(n, v) for n in range(4)]
    pool = [num(n) for n in range(6)] + [num(n, y) for n in range(5)]
    return pts, pool, 3, (0, 1, 2), None


def fam_NN():
    x, y, a, b = V('x', N), V('y', N), V('a', N), V('b', N)
    pts = [pair(num(i), num(j)) for i in range(3) for j in range(3)]
    pts += [pair(num(i), num(j, y)) for i in range(2) for j in range(2)]
    pts += [pair(num(i, x), num(j)) for i in range(2) for j in range(2)]
    pts += [pair(num(i, x), num(j, y)) for i in range(2) for j in range(2)]
    pts += [pair(num(i, x), num(j, x)) for i in range(3) for j in range(3)]
    pts += [V('w', NN)]
    pool = [pair(num(i), num(j)) for i in range(3) for j in range(3)]
    pool += [pair(num(i), num(j, b)) for i in range(2) for j in range(3)]
    pool += [pair(num(i, a), num(j)) for i in range(3) for j in range(2)]
    pool += [pair(num(i, a), num(j, b)) for i in range(2) for j in range(2)]
    pool += [pair(num(i, a), num(j, a)) for i in range(3) for j in range(3)]
    pool += [V('g', NN)]
    return pts, pool, 2, (0, 1), 14


def fam_NpN():
    v, y = V('v', N), V('y', N)
    pts = [inl(num(n)) for n in range(3)] + [inr(num(n)) for n in range(3)]
    pts += [inl(num(n, v)) for n in range(2)] + [inr(num(n, v)) for n in range(2)] + [V('w', NpN)]
    pool = [inl(num(n)) for n in range(3)] + [inr(num(n)) for n in range(3)]
    pool += [inl(num(n, y)) for n in range(3)] + [inr(num(n, y)) for n in range(3)] + [V('g', NpN)]
    return pts, pool, 3, (0, 1), 12


def fam_L2():
    x, w, c, u = V('x', TWO), V('w', L2), V('c', TWO), V('u', L2)
    pts = [NIL, cons(A, NIL), cons(x, NIL), cons(A, w), cons(x, w), w, cons(x, cons(x, NIL)),
           cons(x, cons(x, w)), cons(A, cons(B, NIL)), cons(B, cons(x, w))]
    pool = [NIL, cons(A, NIL), cons(B, NIL), cons(c, NIL), cons(A, u), cons(B, u), cons(c, u), u,
            cons(c, cons(c, NIL)), cons(c, cons(c, u)), cons(A, cons(B, u)), cons(B, cons(A, NIL))]
    return pts, pool, 2, (0, 1), 12


def fam_TN():
    x, v, c, y = V('x', TWO), V('v', N), V('c', TWO), V('y', N)
    pts = [pair(A, num(0)), pair(x, num(1)), pair(A, v), pair(x, num(1, v)), V('w', TN), pair(B, num(2, v))]
    pool = [pair(A, num(0)), pair(B, num(0)), pair(c, num(1)), pair(A, y), pair(B, num(1, y)),
            pair(c, num(2, y)), V('g', TN)]
    return pts, pool, 3, (0, 1), 12


def fam_LN():
    x, w, a, u = V('x', N), V('w', LN), V('a', N), V('u', LN)
    pts = [NIL, cons(num(0), NIL), cons(x, NIL), cons(x, cons(x, w)), cons(num(1), w), w,
           cons(x, cons(num(1, x), NIL))]
    pool = [NIL, cons(num(0), NIL), cons(num(1, a), NIL), cons(a, cons(a, u)), cons(num(0), u),
            cons(num(1), cons(a, u)), u]
    return pts, pool, 2, (0, 1), 8


def tests_of(pool, gmax, ks):
    Gs = [()]
    for m in range(1, gmax + 1):
        for G in itertools.combinations(pool, m):
            if all(not unifiable(g, h) for g, h in itertools.combinations(G, 2)):
                Gs.append(G)
    return [(G, k) for G in Gs for k in ks]


def malformed(pool):
    out = []
    smp = pool[:3] + pool[-3:]
    for g, h in itertools.product(smp, repeat=2):
        out.append([[(+1, 'l', g), (+1, 'l', h)]])
        out.append([[(-1, 'l', g)]])
        out.append([[(-1, 'l', g)], [(+1, 'l', h)]])
        out.append([[(+1, 'l', g), (-1, 'l', h)]])
        if g != h and unifiable(g, h):
            out.append([[(+1, 'l', g)], [(+1, 'l', h)]])
    out.append([[(+1, 'l', vif.U)]] if pool[0] != vif.U else [[(+1, 'l', num(0))]])
    return out


print('Part A: Theorem 1 (my executor, VB = 10)')
for name, so, fam in [('N', N, fam_N), ('N x N', NN, fam_NN), ('N + N', NpN, fam_NpN),
                      ('L2', L2, fam_L2), ('2 x N', TN, fam_TN), ('lists over N', LN, fam_LN)]:
    pts, pool, gmax, ks, W = fam()
    TS = tests_of(pool, gmax, ks)
    TY = {'l': so}
    pairs = mism = ovf = 0
    ex = []
    for t in pts:
        for (G, k) in TS:
            if so == N:
                meets = any(meetsN(instN(t), instN(g)) for g in G)
            else:
                it = inst(t, so, W)
                meets = any(it & inst(g, so, W) for g in G)
            pred = vif.predict_thm1(meets, not G, k)
            got = verdict(point(t), test(G, k), TY)
            pairs += 1
            ovf += got == 'overflow'
            if (got == 'pass') != pred:
                mism += 1
                if len(ex) < 5:
                    ex.append((show(t), [show(g) for g in G], k, got, pred))
    mal = malformed(pool)
    malpass = sum(verdict(point(t), T, TY) == 'pass' for t in pts for T in mal)
    print('== %-12s %2d points, %4d tests (<= %d guards, k in %s), %3d malformed: %6d pairs, '
          '%d mismatches, %d overflow; malformed passed %d' % (name, len(pts), len(TS), gmax, ks,
                                                               len(mal), pairs, mism, ovf, malpass))
    for e in ex:
        print('   mismatch', e)

print('Part B: Lemma A(ii) at seven sorts (random typed terms, renamed apart)')
rng = random.Random(58)


def rterm(so, d, varpool):
    if so == '1':
        return vif.U if rng.random() < 0.6 else V(rng.choice(varpool['1']), '1')
    if rng.random() < 0.25 or d == 0:
        if rng.random() < 0.5 or d == 0:
            return V(rng.choice(varpool[so]), so)
    cs = vif.ctors(so)
    sym, ar = rng.choice(cs)
    if d == 0:
        sym, ar = [c for c in cs if not c[1]][0] if any(not c[1] for c in cs) else (sym, ar)
    return F(sym, *[rterm(s, d - 1, varpool) for s in ar])


SORTS = [(N, 18), (NN, 12), (NpN, 14), (TN, 12), (L2, 10), (LN, 10), (TR, 4)]
for so, W in SORTS:
    pool = {s: ['p', 'q'] for s in ['N', '1', 'L2', 'LN', 'TR', TWO, NN, NpN, TN, ('+', '1', 'N')]}
    pool[so] = ['p', 'q']
    vals = vif.values(so, W)
    agree = dis = 0
    ex = []
    for _ in range(400):
        dd = 2 if so == TR else 3
        t = rterm(so, dd, pool)
        u = rterm(so, dd, pool)
        if not (vif.in_T(t, so) and vif.in_T(u, so)):
            continue
        # a variable name used at two sorts is ill-sorted (the executor rejects it); skip such terms
        if any(len(ss) > 1 for ss in vif.tvars(t).values()) or \
                any(len(ss) > 1 for ss in vif.tvars(u).values()):
            continue
        un = unifiable(t, u)
        ti = frozenset(x for x in vals if vif.match(t, x, {}))
        ui = frozenset(x for x in vals if vif.match(vif.rename(u, 9), x, {}))
        sem = bool(ti & ui)
        if un == sem:
            agree += 1
        else:
            dis += 1
            if len(ex) < 3:
                ex.append((show(t), show(u), un, sem))
    print('== %-18s %4d pairs agree, %d disagree (window %d, %d values)' % (str(so), agree, dis, W, len(vals)))
    for e in ex:
        print('   disagreement', e)
print('elapsed %.0f s' % (time.time() - T0))
