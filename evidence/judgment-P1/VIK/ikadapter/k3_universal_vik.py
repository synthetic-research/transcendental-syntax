"""k3: gate K3, universal properties with N components.  Evidence only; bounds printed.

(1) Products: <f, g> as the joint refinement (supplied syntax); pi_1 o <f,g>, pi_2 o <f,g> executed
    on E1 and E2; functions and batteries against f and g.
(2) Coproducts: [f, g] o inl ~ps f, [f, g] o inr ~ps g, executed on both.
(3) [z, s] : 1 + N -> N and u = [0 -> inl *, s(x) -> inr x]: both composites executed on both
    executors, compared with the identities (~ps to the one-level eta-splits; batteries).
(4) N x 2 ~= N + N: both composites against the identities.
(5) 1 is terminal: random arrows A -> 1 against !_A (batteries).
(6) The pairing obstruction at N (VTb's located form): random typed constellations located at
    {p0: N, p1: 2, o: N x 2}; those functional on closed par-points (window) are never jointly
    dependent.  And VTb's rectangle lemma on terms of N x N (window check).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib_vik import *  # noqa: F401,F403
import iklib_vik as L

T0 = time.time()
rng = random.Random(99)
N = NAT
VB, K = 8, 3


def joint(f, g):
    out = []
    for k, (p, t) in enumerate(f):
        for l, (q, uu) in enumerate(g):
            p_, t_ = rename(p, ('a', k)), rename(t, ('a', k))
            q_, u_ = rename(q, ('b', l)), rename(uu, ('b', l))
            r = mgu2(p_, q_)
            if r is not None:
                out.append((r(p_), PAIR(r(t_), r(u_))))
    return out


def proj(A, B, i):
    a, b = var('pa', A), var('pb', B)
    return [(PAIR(a, b), a if i == 1 else b)]


def sep_count(F, G, A, B, n, d=2):
    TY = {'i': A, 'o': B}
    s = u = 0
    for T in battery(A, B, rng, n=n, d=d):
        r1 = both(F, T, TY, VB, K)[2]
        r2 = both(G, T, TY, VB, K)[2]
        if r1 is None or r2 is None or 'DISAGREE' in (r1, r2):
            u += 1
            continue
        s += (r1 != r2)
    return s, u


# (1) products ------------------------------------------------------------------------------
pr = dict(cases=0, ps_e1e2_mismatch=0, fun_mismatch=0, tests=0, sep=0, undecided=0, nonmember_shape=0)
for _ in range(12):
    C = rng.choice([N, PROD(N, TWO), TWO, SUM(N, N)])
    X = rng.choice([TWO, N, SUM(N, N)])
    f = random_arrow(C, N, rng, steps=rng.randint(1, 3))
    g = random_arrow(C, X, rng, steps=rng.randint(1, 3))
    fg = joint(f, g)
    pr['cases'] += 1
    if not (determinate(fg) and disjoint(fg) and exhaustive_window(fg, C, 5)):
        pr['nonmember_shape'] += 1
    for i, h, Tgt in [(1, f, N), (2, g, X)]:
        c1, _ = compose1(arrow(fg), arrow(proj(N, X, i)), PROD(N, X))
        c2, _ = compose2(arrow(fg), arrow(proj(N, X, i)), PROD(N, X))
        pr['ps_e1e2_mismatch'] += canon(c1) != canon(c2)
        p = present(c1)
        pr['fun_mismatch'] += any(fun(p, c) != fun(h, c) for c in values(C, 5))
        s, u = sep_count(c1, arrow(h), C, Tgt, 20)
        pr['tests'] += 20
        pr['sep'] += s
        pr['undecided'] += u
print('(1) products C -> N x X, pi_i o <f,g> against f, g: %s' % pr)

# (2) coproducts ----------------------------------------------------------------------------
cp = dict(cases=0, beta_ps_fail=0)
for _ in range(12):
    A, B, Cc = rng.choice([N, TWO, PROD(N, TWO)]), rng.choice([N, ONE]), rng.choice([N, TWO, SUM(N, N)])
    f = random_arrow(A, Cc, rng, steps=rng.randint(1, 3))
    g = random_arrow(B, Cc, rng, steps=rng.randint(1, 3))
    cop = [(INL(p), t) for p, t in f] + [(INR(q), t) for q, t in g]
    inl_ = [(var('ia', A), INL(var('ia', A)))]
    inr_ = [(var('ib', B), INR(var('ib', B)))]
    for inj, h, D in [(inl_, f, A), (inr_, g, B)]:
        c1, _ = compose1(arrow(inj), arrow(cop), SUM(A, B))
        c2, _ = compose2(arrow(inj), arrow(cop), SUM(A, B))
        cp['cases'] += 1
        cp['beta_ps_fail'] += not (canon(c1) == canon(c2) == canon_f(h))
print('(2) coproducts, [f,g] o inl ~ps f and [f,g] o inr ~ps g on E1 and E2: %s' % cp)

# (3) [z, s] ---------------------------------------------------------------------------------
x, w1 = var('x', N), var('w', ONE)
ONEN = SUM(ONE, N)
zs = [(INL(w1), Z), (INR(x), S(x))]
un = [(Z, INL(STAR)), (S(x), INR(x))]
idN = [(var('ix', N), var('ix', N))]
id1N = [(var('iy', ONEN), var('iy', ONEN))]
etaN = [(Z, Z), (S(x), S(x))]
c_su_1, _ = compose1(arrow(un), arrow(zs), ONEN)      # [z,s] o u : N -> N
c_su_2, _ = compose2(arrow(un), arrow(zs), ONEN)
c_us_1, _ = compose1(arrow(zs), arrow(un), N)         # u o [z,s] : 1+N -> 1+N
c_us_2, _ = compose2(arrow(zs), arrow(un), N)
print('(3) [z,s] o u executed: E1 %s | E2 %s; ~ps eta_N: %s' % (
    arrow_str(present(c_su_1)), arrow_str(present(c_su_2)),
    canon(c_su_1) == canon(c_su_2) == canon_f(etaN)))
print('    u o [z,s] executed: E1 %s | E2 %s' % (arrow_str(present(c_us_1)), arrow_str(present(c_us_2))))
s1, u1 = sep_count(c_su_1, arrow(idN), N, N, 120, d=3)
s2, u2 = sep_count(c_us_1, arrow(id1N), ONEN, ONEN, 120, d=3)
print('    batteries: [z,s] o u vs id_N: 120 tests, %d separations, %d undecided; '
      'u o [z,s] vs id_(1+N): 120 tests, %d separations, %d undecided' % (s1, u1, s2, u2))
print('    membership of [z,s] and u (sequent tests, both executors): %s, %s' % (
    all(both(arrow(zs), point(a) + C, {'i': ONEN, 'o': N})[2] == 'pass'
        for a in points(ONEN, 3, rng, 3) for C in copoints(N, rng, 3)),
    all(both(arrow(un), point(a) + C, {'i': N, 'o': ONEN})[2] == 'pass'
        for a in points(N, 3, rng, 3) for C in copoints(ONEN, rng, 3))))

# (4) N x 2 ~= N + N --------------------------------------------------------------------------
N2, NN = PROD(N, TWO), SUM(N, N)
ii = [(PAIR(x, A_), INL(x)), (PAIR(x, B_), INR(x))]
jj = [(INL(x), PAIR(x, A_)), (INR(x), PAIR(x, B_))]
a1, _ = compose1(arrow(ii), arrow(jj), NN)
a2, _ = compose1(arrow(jj), arrow(ii), N2)
s1, u1 = sep_count(a1, arrow([(var('q', N2), var('q', N2))]), N2, N2, 100)
s2, u2 = sep_count(a2, arrow([(var('q', NN), var('q', NN))]), NN, NN, 100)
print('(4) j o i = %s ; i o j = %s ; vs identities: %d and %d separations (100 tests each; %d, %d '
      'undecided)' % (arrow_str(present(a1)), arrow_str(present(a2)), s1, s2, u1, u2))

# (5) terminal ------------------------------------------------------------------------------
tm = dict(cases=0, sep=0, undecided=0)
for _ in range(8):
    A = rng.choice([N, N2, NN, PROD(N, N)])
    f = random_arrow(A, ONE, rng, steps=rng.randint(1, 3))
    bang = [(var('bx', A), STAR)]
    s, u = sep_count(arrow(f), arrow(bang), A, ONE, 25)
    tm['cases'] += 1
    tm['sep'] += s
    tm['undecided'] += u
print('(5) arrows A -> 1 against !_A: %s' % tm)

# (6) pairing obstruction ---------------------------------------------------------------------
TYp = {'p0': N, 'p1': TWO, 'o': N2}
po = dict(P=0, functional=0, constant=0, on_p0=0, on_p1=0, joint=0, undecided=0)
SW, DW = 3, 3
dvals = values(N2, DW)
for trial in range(1500):
    P = []
    fr = Fresh('pp%d_' % trial)
    for _ in range(rng.randint(1, 3)):
        vb = {s_: [fr(s_) for _ in range(2)] for s_ in [N, TWO, ONE]}
        st = []
        if rng.random() < 0.7:
            st.append(ray(+1, 'p0', random_term(N, vb, rng, 2)))
        if rng.random() < 0.6:
            st.append(ray(+1, 'p1', random_term(TWO, vb, rng, 1)))
        if rng.random() < 0.8:
            st.append(ray(-1, 'o', random_term(N2, vb, rng, 2)))
        if st:
            P.append(st)
    if not P:
        continue
    po['P'] += 1
    table = {}
    ok = True
    for s_ in range(SW):
        for t_ in values(TWO, 0):
            passing = []
            for d in dvals:
                T = [[ray(-1, 'p0', num(s_)), ray(-1, 'p1', t_)], [ray(+1, 'o', d)]]
                r = both(P, T, TYp, 8, 3)[2]
                if r is None or r == 'DISAGREE':
                    ok = False
                    break
                if r == 'pass':
                    passing.append(repr(d))
            if not ok or len(passing) != 1:
                ok = False
                break
            table[(s_, repr(t_))] = passing[0]
        if not ok:
            break
    if not ok:
        continue
    po['functional'] += 1
    vals = set(table.values())
    dep0 = any(table[(s_, t)] != table[(s2, t)] for s_ in range(SW) for s2 in range(SW)
               for t in [repr(A_), repr(B_)])
    dep1 = any(table[(s_, repr(A_))] != table[(s_, repr(B_))] for s_ in range(SW))
    if len(vals) == 1:
        po['constant'] += 1
    elif dep0 and dep1:
        po['joint'] += 1
        print('  JOINTLY DEPENDENT', vh.cstr(P), table)
    elif dep0:
        po['on_p0'] += 1
    else:
        po['on_p1'] += 1
print('(6a) random located P at {p0: N, p1: 2, o: N x 2} (1-3 stars), functional on par-points '
      '(s <= %d) with outputs in the window (numerals <= %d): %s' % (SW - 1, DW, po))
# rectangle lemma on N x N terms
ENT = [Z, num(1), num(2), x, S(x), var('y', N), S(var('y', N))]
WIN = values(PROD(N, N), 5)
bad = 0
for a in ENT:
    for b in ENT:
        t = PAIR(a, b)
        miss = [c for c in WIN if match(t, c) is None]
        if len(miss) == 1:
            bad += 1
            print('  TERM MISSING EXACTLY ONE WINDOW POINT', ts(t), ts(miss[0]))
print('(6b) rectangle lemma: %d terms of N x N (entries 0, 1, 2, x, s(x), y, s(y)); missing exactly one '
      'point of [0,5]^2: %d' % (len(ENT) ** 2, bad))
print('time %.1fs' % (time.time() - T0))
