"""a3: gate A3, determinacy at N (DT's D2-D4 and D1-b with infinite sorts).  Evidence only.

Candidates: R_c-shaped f = {[+i(pi_k), -o(t_k)]} at {i: A, o: B}, with fresh output variables of
sort N, 2 or 1 allowed, exhaustive or not.
(a) Copy law: the executed composites delta_B o f and (f par f) o delta_A at {i, o0, o1}, on E1 and
    E2 (wired cuts), compared on the nose and by the shared/independent tests
    [-i(c)] + [+o0(d1)] + [+o1(d2)].  DT's prediction: equal up to ~c iff every fibre has <= 1
    element iff every fresh output variable has a one-value sort.
(b) Discard law: eps_B o f against eps_A at {i}; prediction: ~c iff f is exhaustive.
(c) D1-b: candidates with the same closed-point graph (a fresh output w against its refinement) are
    not separated; different graphs are separated by a graph probe.
(d) The fixed-point test [-i(x), +o(x)] + [] at {i: N, o: N}: a cyclic test whose verdict on an
    arrow is "pass iff its function has no periodic orbit" (hand).  Bounded executors cannot decide
    it on succ: E1 overflows (correct open chains never saturate), E2 finds no cover <= K sheets.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from iklib_vik import *  # noqa: F401,F403
import iklib_vik as L

T0 = time.time()
rng = random.Random(31)
N = NAT


def cut1(X, Y, pairs, TY, VB=14):
    comp, nc, _, frozen = vh.wired_cut(X, Y, pairs, VB=VB, TY=TY)
    return comp, frozen


def cut2(X, Y, pairs, TY, VB=14):
    K = []
    for a, b, s in pairs:
        z = ('v', 'zc_' + a, TY.get(a))
        K.append([ray(-s, a, z), ray(s, b, z)])
    Xs = const2(list(X) + K + list(Y))
    stars, ovf, n = vtb.execute(Xs, VB=VB, TY=None, duality='D')
    assert not ovf
    cut = {a for a, _, _ in pairs} | {b for _, b, _ in pairs}
    out, frozen = [], 0
    for st in stars:
        st1 = const1([st])[0]
        st2 = []
        for r in st1:
            if r[0] == 'ray' and r[2] in cut:
                frozen += 1
                st2.append(('pad', r[3]))
            else:
                st2.append(r)
        out.append(st2)
    return out, frozen


cut1 = cutv
cut2 = cutv


def delta(s, i="i", o0="o0", o1="o1"):
    x = var('dx', s)
    return [[ray(+1, i, x), ray(-1, o0, x), ray(-1, o1, x)]]


def copy_composites(f, A, B, cut):
    """delta_B o f, and (f par f) o delta_A, both at {i, o0, o1}."""
    F = arrow(f)
    d1, fr1 = cut(F, L.vh.relabel(delta(B), {'i': 'm'}), [('o', 'm', -1)], {'o': B, 'm': B})
    f0 = L.vh.relabel(F, {'i': 'm0', 'o': 'p0'})
    f1 = L.vh.relabel(F, {'i': 'm1', 'o': 'p1'})
    d2, fr2 = cut(delta(A), f0 + f1, [('o0', 'm0', -1), ('o1', 'm1', -1)],
                  {'o0': A, 'm0': A, 'o1': A, 'm1': A})
    d2 = L.vh.relabel(d2, {'p0': 'o0', 'p1': 'o1'})
    return d1, d2, fr1 + fr2


def fibre(f, c, d=3):
    out = set()
    for _, t in evalf(f, c):
        fv = list(tvars(t).items())
        import itertools as it
        for vals in it.product(*[values(s, d) for _, s in fv]):
            out.add(repr(subst(t, {n: v for (n, _), v in zip(fv, vals)})))
    return out


def rand_candidate(A, B, rng, fresh_sorts):
    f = random_arrow(A, B, rng, steps=rng.randint(1, 3), nat_depth=2)
    out = []
    fr = Fresh('w%d_' % rng.randint(0, 10 ** 6))
    for g, t in f:
        if rng.random() < 0.6 and fresh_sorts:
            s = rng.choice(fresh_sorts)
            w = fr(s)
            # put the fresh variable at a position of its sort in an output of sort B
            if s == B:
                t = w
            elif B == PROD(N, s):
                t = PAIR(t[2][0] if t[0] == 'f' and t[1] == 'pair' else Z, w)
            elif B == PROD(s, N):
                t = PAIR(w, t[2][1] if t[0] == 'f' and t[1] == 'pair' else Z)
            elif B == N and s == N:
                t = S(w, rng.randint(0, 2))
        out.append((g, t))
    return out


CASES = [(N, N, [N]), (TWO, N, [N]), (N, TWO, [TWO]), (N, PROD(N, ONE), [ONE]),
         (N, PROD(N, TWO), [TWO]), (N, PROD(N, N), [N]), (SUM(N, N), N, [N])]
VB, K = 10, 3
st = dict(cand=0, onnose_eq=0, onnose_pred_ok=0, sep_found=0, sep_pred=0, sep_mismatch=0,
          frozen=0, e1e2_ps_disagree=0, undecided=0)
for A, B, fs in CASES:
    for _ in range(6):
        f = rand_candidate(A, B, rng, fs)
        st['cand'] += 1
        d1a, d2a, fr_a = copy_composites(f, A, B, cut1)
        d1b, d2b, fr_b = copy_composites(f, A, B, cut2)
        st['frozen'] += fr_a + fr_b
        if canon(d1a) != canon(d1b) or canon(d2a) != canon(d2b):
            st['e1e2_ps_disagree'] += 1
        onnose = canon(d1a) == canon(d2a)
        literally_det = determinate(f)
        st['onnose_eq'] += onnose
        st['onnose_pred_ok'] += (onnose == literally_det)
        # prediction up to ~c: every fibre has <= 1 element
        # (window 8 for the input: the deepest guard constant of a random candidate is below 8)
        pred_eq = all(len(fibre(f, c)) <= 1 for c in values(A, 8))
        TY3 = {'i': A, 'o0': B, 'o1': B}
        found = False
        undec = 0
        for c in values(A, 8):
            fib = sorted(fibre(f, c, 2))
            if len(fib) <= 1:
                continue
            for d1 in values(B, 2):
                for d2 in values(B, 2):
                    if repr(d1) not in fib or repr(d2) not in fib:
                        continue
                    T = point(c) + [[ray(+1, 'o0', d1)], [ray(+1, 'o1', d2)]]
                    r1 = both(d1a, T, TY3, VB, K)[2]
                    r2 = both(d2a, T, TY3, VB, K)[2]
                    if r1 is None or r2 is None:
                        undec += 1
                        continue
                    if r1 != r2:
                        found = True
        if pred_eq:
            # fibres of <= 1 element: a battery at {i, o0, o1} should never separate the composites
            fr3 = Fresh('b3')
            for _ in range(40):
                vb = {s_: [fr3(s_) for _ in range(2)] for s_ in [N, ONE, A, B]}
                T = [[ray(-1, 'i', random_term(A, vb, rng, 2))]] if rng.random() < 0.85 else []
                for o_ in ('o0', 'o1'):
                    r_ = rng.random()
                    if r_ < 0.4:
                        T.append([ray(+1, o_, random_term(B, vb, rng, 2))])
                    elif r_ < 0.6:
                        T += consumers(random_split(B, rng, 2, Fresh('cs')), 0, o_)
                if rng.random() < 0.3:
                    T.append([])
                r1 = both(d1a, T, TY3, VB, K)[2]
                r2 = both(d2a, T, TY3, VB, K)[2]
                st['onevalue_tests'] = st.get('onevalue_tests', 0) + 1
                if r1 is None or r2 is None or 'DISAGREE' in (r1, r2):
                    undec += 1
                    continue
                if r1 != r2:
                    found = True
        st['undecided'] += undec
        st['sep_found'] += found
        st['sep_pred'] += (not pred_eq)
        if found == pred_eq:
            st['sep_mismatch'] += 1
            print('  COPY MISMATCH', sname(A), sname(B), arrow_str(f), 'pred_eq', pred_eq,
                  'sep found', found)
print('(a) copy law: %s' % st)

# (b) discard -------------------------------------------------------------------------------
db = dict(cand=0, exh=0, agree=0, mismatch=0, undecided=0)
for A, B, fs in CASES:
    for _ in range(5):
        f = rand_candidate(A, B, rng, fs)
        if rng.random() < 0.5 and len(f) > 1:
            f = f[:-1]
        exh = all(evalf(f, c) for c in values(A, 8))
        db['cand'] += 1
        db['exh'] += exh
        eps = [[ray(+1, 'm', var('we', B))]]
        e_f, _ = vh.wired_cut(arrow(f), eps, [('o', 'm', -1)], VB=12, TY={'o': B, 'm': B})[0:4:3]
        epsA = [[ray(+1, 'i', var('we', A))]]
        TYi = {'i': A}
        sep = False
        und = 0
        tests = [point(c) for c in values(A, 9)] + [point(var('v', A))] + \
                [point(c) + [[]] for c in values(A, 3)]
        for T in tests:
            r1 = both(e_f, T, TYi, VB, K)[2]
            r2 = both(epsA, T, TYi, VB, K)[2]
            if r1 is None or r2 is None:
                und += 1
                continue
            sep |= (r1 != r2)
        db['undecided'] += und
        if sep == (not exh):
            db['agree'] += 1
        else:
            db['mismatch'] += 1
            print('  DISCARD MISMATCH', arrow_str(f), exh, sep)
print('(b) discard law (eps o f ~c eps iff exhaustive): %s' % db)

# (c) D1-b ----------------------------------------------------------------------------------
dc = dict(pairs=0, tests=0, sep=0, undecided=0)
for A, B, fs in [(N, N, [N]), (TWO, N, [N]), (N, PROD(N, N), [N])]:
    TY = {'i': A, 'o': B}
    for _ in range(6):
        f = rand_candidate(A, B, rng, fs)
        # refine every fresh N variable w into {0, s(w')}: same graph, different presentation
        g = []
        for gd, t in f:
            fv = [(n, s) for n, s in tvars(t).items() if n not in tvars(gd) and s == N]
            if fv:
                n, s = fv[0]
                w2 = var(n + 'r', N)
                g.append((gd, subst(t, {n: Z})))
                g.append((gd, subst(t, {n: S(w2)})))
            else:
                g.append((gd, t))
        if len(g) == len(f):
            continue
        # g has two stars with the same guard: not a split (overlapping guards), so instead compare
        # f with the single-star variant whose fresh output is renamed: same graph
        g = [(gd, rename(t, 'ren')) if not set(tvars(t)) <= set(tvars(gd)) else (gd, t)
             for gd, t in f]
        g = [(rename(gd, 'q'), rename(t, 'q')) for gd, t in g]
        dc['pairs'] += 1
        for T in battery(A, B, rng, n=40, d=2):
            r1 = both(arrow(f), T, TY, VB, K)[2]
            r2 = both(arrow(g), T, TY, VB, K)[2]
            dc['tests'] += 1
            if r1 is None or r2 is None or 'DISAGREE' in (r1, r2):
                dc['undecided'] += 1
                continue
            dc['sep'] += (r1 != r2)
print('(c) renamed presentations with equal graphs: %s' % dc)

# an equal-graph pair with genuinely different syntax: [x -> pair(x, w)] vs [x -> pair(x, w)] with
# the guard refined: 0 -> pair(0, w), s(x) -> pair(s(x), w)
x, w = var('x', N), var('w', N)
f1 = [(x, PAIR(x, w))]
f2 = [(Z, PAIR(Z, w)), (S(x), PAIR(S(x), w))]
TY = {'i': N, 'o': PROD(N, N)}
sep = und = 0
for T in battery(N, PROD(N, N), rng, n=120, d=2):
    r1 = both(arrow(f1), T, TY, VB, K)[2]
    r2 = both(arrow(f2), T, TY, VB, K)[2]
    if r1 is None or r2 is None:
        und += 1
        continue
    sep += (r1 != r2)
print('(c\') [x -> (x, w)] vs its guard refinement, w : N fresh: 120 tests, %d separations, '
      '%d undecided' % (sep, und))

# (d) the fixed-point test ------------------------------------------------------------------
xN = var('x', N)
Tfix = [[ray(-1, 'i', var('tx', N)), ray(+1, 'o', var('tx', N))], []]
ARROWS = [('succ', [(xN, S(xN))], 'pass'), ('n+2', [(xN, S(xN, 2))], 'pass'),
          ('id', [(xN, xN)], 'fail'), ('pred', [(Z, Z), (S(xN), xN)], 'fail'),
          ('const 3', [(xN, num(3))], 'fail'),
          ('swap01', [(Z, num(1)), (num(1), Z), (S(xN, 2), S(xN, 3))], 'fail'),
          ('0->1,s(x)->s(s(x))', [(Z, num(1)), (S(xN), S(xN, 2))], 'pass')]
print('(d) fixed-point test [-i(x), +o(x)] + [] at {i: N, o: N} (hand: pass iff no periodic orbit)')
for nm, f, hand in ARROWS:
    for VBx in (8, 12):
        a = v1(arrow(f), Tfix, {'i': N, 'o': N}, VBx)
        print('    %-20s hand %-4s  E1(VB=%d) %-5s' % (nm, hand, VBx, a), end='')
        print('  E2(K=%d) %s' % (VBx // 4, v2(arrow(f), Tfix, {'i': N, 'o': N}, VBx // 4)))
print('time %.1fs' % (time.time() - T0))
