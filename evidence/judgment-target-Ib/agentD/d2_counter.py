"""Agent D, I(b1) task D2, beyond the admissible sector: members that no test separates.

(1) At |- X0^perp (one leaf l, member sign -): Phi_k = [-l(r.l), +l(l.l) x k].
    - membership: orthogonal to the tests of the placement, which are the members of X0 at l,
      [+l(t)] + pads with t in Gen(r.Y) = {X, Z.W, r.W} (agent P's Proposition A1; Lean main
      member_side_basis gives the one-star shape). Checked here against that family.
    - Phi_2 and Phi_3 are not ~E (their erased stars have 3 and 4 site rays).
    - pass/fail: every test gives Phi_2 and Phi_3 the same verdict (hand: the shadow lemma).
      Here: random constellations at l, and structured ones; Phi_1 is separated from Phi_2.
    - erased disputes against a generated test differ (the unique class carries the whole star).
(2) At |- X0 (x) X0, X0^perp: the same phenomenon for the grouping of a shadowed inert ray.
Evidence only.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M
import dlib as D
from dlib import V, L_, R_, dot, i_

rng = random.Random(7)
S = lambda sg, l, t: ('s', sg, l, t)
LL = dot(L_, L_)            # l.l: does not unify with r.l
RL = i_(L_)                 # r.l = 0.l: unifies with r.Y
GEN = [V('X'), dot(V('Z'), V('W')), i_(V('W'))]      # Gen(r.Y), up to renaming
PADS = [[], [('p', V('X'))], [('p', ('f', 'pad', (V('Q'),)))]]


def canon_full(X):
    """~E canonical form for arbitrary stars (several rays per leaf allowed): erase plain rays,
    sort the rays of each star by (leaf, sign, payload shape), rename variables in that order.
    Sufficient here: the constellations compared have ground or single-variable payloads."""
    out = []
    for st in X:
        rays = sorted([r for r in st if r[0] == 's'], key=lambda r: (repr(r[2]), r[1], repr(r[3])))
        ren = {}

        def ct(t):
            if t[0] == 'v':
                ren.setdefault(t[1], len(ren))
                return ('v', ren[t[1]])
            return ('f', t[1], tuple(ct(a) for a in t[2]))
        out.append(tuple((repr(r[2]), r[1], ct(r[3])) for r in rays))
    return tuple(sorted(out, key=repr))


def rand_term(depth):
    c = rng.random()
    if depth == 0 or c < 0.4:
        return rng.choice([V('u'), V('v'), L_, R_])
    if c < 0.9:
        return dot(rand_term(depth - 1), rand_term(depth - 1))
    return ('f', 'h', (rand_term(depth - 1),))


def rand_test(leaves, maxstars=3):
    T = []
    for _ in range(rng.randint(1, maxstars)):
        T.append([S(rng.choice([1, -1]), rng.choice(leaves), rand_term(2))
                  for _ in range(rng.randint(1, 3))])
    if rng.random() < 0.3:
        T.append([('p', V('blank'))])
    return T


def dispute_labels(X, T, Ls):
    """The stars of X in the unique class of X + T (erased labels), if X is orthogonal to T."""
    ok, Vd = M.orthogonal(Ls, T, X)
    if not ok:
        return None
    U = T + X
    edges, _ = M.links(U)
    comps = M.components(len(U), edges)
    lab = []
    for comp in comps:
        cs = set(comp)
        ce = [e for e in edges if e[0][0] in cs]
        if len(ce) == len(comp) - 1 and M.solvable(M.cover_equations(U, comp, ce, {v: v for v in comp})):
            lab = canon_full([U[k] for k in comp if k >= len(T)])
    return lab


def part1():
    out = []
    Ls = {'l'}
    Phi = {k: [[S(-1, 'l', RL)] + [S(1, 'l', LL)] * k] for k in (1, 2, 3)}
    # membership against the tests of |- X0^perp
    for k, X in Phi.items():
        ok = all(M.orthogonal(Ls, [[S(1, 'l', t)] + p], X)[0] for t in GEN for p in PADS)
        out.append(('Phi_%d member (against [+l(t)] + pads, t in Gen(r.Y))' % k, ok))
    out.append(('Phi_2 ~E Phi_3', canon_full(Phi[2]) == canon_full(Phi[3])))
    # pass/fail: Phi_2 and Phi_3 never separated
    same, sep12, inU = 0, 0, 0
    N = 20000
    for _ in range(N):
        T = rand_test(['l'])
        v1 = M.orthogonal(Ls, T, Phi[1])[0]
        v2 = M.orthogonal(Ls, T, Phi[2])[0]
        v3 = M.orthogonal(Ls, T, Phi[3])[0]
        same += (v2 == v3)
        sep12 += (v1 != v2)
        inU += M.in_universe(T, Ls)
    out.append(('random tests: Phi_2, Phi_3 same verdict', '%d/%d' % (same, N),
                'Phi_1 vs Phi_2 separated', sep12, 'tests in the universe', inU))
    T12 = [[S(1, 'l', RL)], [S(-1, 'l', LL)]]
    out.append(('T = [+l(r.l)] + [-l(l.l)]: Phi_1, Phi_2, Phi_3 orthogonal',
                [M.orthogonal(Ls, T12, Phi[k])[0] for k in (1, 2, 3)]))
    # erased disputes against a generated test [+l(X)]
    T0 = [[S(1, 'l', V('X'))]]
    d2, d3 = dispute_labels(Phi[2], T0, Ls), dispute_labels(Phi[3], T0, Ls)
    out.append(('erased disputes against [+l(X)] differ', d2 != d3, d2, d3))
    return out


def part2():
    out = []
    sg = {'q1': 1, 'q2': 1, 'o': -1}
    Ls = set(sg)
    A = [[S(1, 'q1', V('x')), S(-1, 'o', RL), S(1, 'o', LL), S(1, 'o', LL)], [S(1, 'q2', V('y'))]]
    B = [[S(1, 'q1', V('x')), S(-1, 'o', RL), S(1, 'o', LL)], [S(1, 'q2', V('y')), S(1, 'o', LL)]]
    # tests of the placement: T_in in [[X0^perp par X0^perp]] (one star, both negative rays, maybe
    # inert positive rays not unifying), T_out in [[X0]] at o.
    U = [i_(V('Y')), V('Y'), i_(L_), i_(i_(L_)), i_(R_)]
    tin = []
    for u1, u2 in itertools.product(U, repeat=2):
        tin.append([S(-1, 'q1', u1), S(-1, 'q2', u2)])
        tin.append([S(-1, 'q1', u1), S(-1, 'q2', u2), S(1, 'q1', LL)] if u1 != V('Y') else
                   [S(-1, 'q1', u1), S(-1, 'q2', u2)])
    gen = [[[S(1, 'o', t)] + p] for t in GEN for p in PADS]
    for name, X in (('A', A), ('B', B)):
        ok = all(M.orthogonal(Ls, [ti] + to, X)[0] for ti in tin for to in gen)
        out.append(('Psi_%s passes the test family of |- X0 (x) X0, X0^perp' % name, ok))
    out.append(('Psi_A ~E Psi_B', canon_full(A) == canon_full(B)))
    same, N = 0, 20000
    for _ in range(N):
        T = rand_test(['q1', 'q2', 'o'], 4)
        same += (M.orthogonal(Ls, T, A)[0] == M.orthogonal(Ls, T, B)[0])
    out.append(('random tests: same verdict', '%d/%d' % (same, N)))
    # structured: hub tests with negative rays at o of various payloads
    agree = True
    for s in [LL, V('w'), dot(L_, V('w')), RL, dot(V('a'), V('b'))]:
        for grouping in range(3):
            base = [[S(-1, 'q1', V('a1')), S(-1, 'q2', V('a2'))], [S(1, 'o', V('a3'))]]
            extra = [[S(-1, 'o', s)]] if grouping == 0 else \
                [[S(-1, 'q1', V('a1')), S(-1, 'q2', V('a2')), S(-1, 'o', s)], [S(1, 'o', V('a3'))]]
            T = base + extra if grouping != 1 else extra
            if grouping == 2:
                T = [[S(-1, 'q1', V('a1')), S(-1, 'o', s)], [S(-1, 'q2', V('a2'))], [S(1, 'o', V('a3'))]]
            agree &= (M.orthogonal(Ls, T, A)[0] == M.orthogonal(Ls, T, B)[0])
    out.append(('structured tests: same verdict', agree))
    T0 = [[S(-1, 'q1', V('a1')), S(-1, 'q2', V('a2'))], [S(1, 'o', V('X'))]]
    dA, dB = dispute_labels(A, T0, Ls), dispute_labels(B, T0, Ls)
    out.append(('erased disputes against a generated test differ', dA != dB))
    return out


if __name__ == '__main__':
    print('(1) |- X0^perp')
    for row in part1():
        print('  ', *row)
    print('(2) |- X0 (x) X0, X0^perp')
    for row in part2():
        print('  ', *row)
