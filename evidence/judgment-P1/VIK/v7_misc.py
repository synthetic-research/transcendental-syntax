"""v7: (a) distributivity and the isomorphisms 1+N ~ N, 3+N ~ N, N x 2 ~ N + N (executed both ways,
exact function equality, and random tests); (b) VTb's rectangle lemma at product sorts with N;
(c) Proposition K4.4's decomposition E ~ E_<K + N x F when the eventual fibre or the head is
empty; (d) (S-N2): the canonical depth-grid presentation depends only on the function."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from vikx import *
from vikgen import *
from v6_helpers import same_function_exact, expand_nonN

t0 = time.time()
rng = random.Random(1234)


def compose(f, g):
    return branchwise(f, g)


def iso_check(name, A, B, i, j):
    ji, ij = compose(i, j), compose(j, i)
    idA = [(V('ia', A), V('ia', A))]
    idB = [(V('ib', B), V('ib', B))]
    adm = all(exhaustive(h, S_) and disjoint(h) and determinate(h) for h, S_ in ((i, A), (j, B)))
    e1, e2 = same_function_exact(ji, idA), same_function_exact(ij, idB)
    sep = 0
    for _ in range(60):
        for h, idp, S_ in ((ji, idA, A), (ij, idB, B)):
            T = random_test(S_, S_, rng, max_stars=3, p_cyclic=0.3)
            a, b = verdict_cover(arrow(h), T, {'i': S_, 'o': S_}), verdict_cover(arrow(idp), T, {'i': S_, 'o': S_})
            if a in ('pass', 'fail') and b in ('pass', 'fail') and a != b:
                sep += 1
    print('  %-34s i, j admissible+exhaustive: %s;  j o i = id (exact): %s;  i o j = id (exact): %s;  '
          'separations in 120 random tests: %d' % (name, adm, e1, e2, sep))


print('== (a) isomorphisms and distributivity')
x, y, z, w = V('x', NAT), V('y', NAT), V('z', NAT), V('w', ONE)
one_N = Sum(ONE, NAT)
iso_check('[z,s] : 1+N -> N, u', one_N, NAT, [(INL(w), ZERO), (INR(x), S(x))], [(ZERO, INL(STAR)), (S(y), INR(y))])
iso_check('3+N -> N', Sum(THREE, NAT), NAT,
          [(INL(INL(INL(STAR))), ZERO), (INL(INL(INR(STAR))), num(1)), (INL(INR(STAR)), num(2)), (INR(x), S(x, 3))],
          [(ZERO, INL(INL(INL(STAR)))), (num(1), INL(INL(INR(STAR)))), (num(2), INL(INR(STAR))), (S(y, 3), INR(y))])
c = V('c', TWO)
iso_check('N x 2 -> N + N', Prod(NAT, TWO), Sum(NAT, NAT),
          [(PAIR(x, A_), INL(x)), (PAIR(x, B_), INR(x))], [(INL(y), PAIR(y, A_)), (INR(y), PAIR(y, B_))])
A, B, Cc = NAT, TWO, NAT
dist_inv = [(PAIR(x, INL(V('b', B))), INL(PAIR(x, V('b', B)))), (PAIR(x, INR(z)), INR(PAIR(x, z)))]
dist = [(INL(PAIR(x, V('b', B))), PAIR(x, INL(V('b', B)))), (INR(PAIR(x, z)), PAIR(x, INR(z)))]
iso_check('distributivity N x (2 + N)', Prod(A, Sum(B, Cc)), Sum(Prod(A, B), Prod(A, Cc)), dist_inv, dist)

print('== (b) rectangle lemma at product sorts with N: no term misses exactly one value')


def miss_count(r, s, W):
    return sum(1 for v in values(s, W) if match(r, v) is None)


tot = flagged = 0
xs = [x, S(x), S(x, 2), V('y', NAT), S(V('y', NAT))]
for s, comps in [(Prod(NAT, NAT), None), (Prod(NAT, TWO), None), (Prod(Sum(NAT, ONE), NAT), None)]:
    if s == Prod(NAT, NAT):
        terms = [PAIR(p, q) for p in [ZERO, num(1)] + xs for q in [ZERO, num(1)] + xs]
    elif s == Prod(NAT, TWO):
        terms = [PAIR(p, q) for p in [ZERO, num(1)] + xs for q in [A_, B_, c]]
    else:
        lefts = [INL(t) for t in [ZERO, num(1)] + xs] + [INR(STAR), V('u', Sum(NAT, ONE))]
        terms = [PAIR(p, q) for p in lefts for q in [ZERO, num(1)] + xs]
    terms.append(V('all', s))
    for r in terms:
        tot += 1
        W = exact_window([r], s) + 2
        if miss_count(r, s, W) == 1 and miss_count(r, s, W + 3) == 1:
            flagged += 1
            print('   misses exactly one value:', tstr(r))
print('  %d terms (sharing included); missing exactly one value: %d' % (tot, flagged))

print('== (c) Proposition K4.4 when a part is empty')
from v6_helpers import fibres_symbolic, fibre
for name, p in [('const 0 : N -> N', [(x, ZERO)]), ('n |-> n+5 : N -> N', [(x, S(x, 5))]),
                ('pi_1 : N x N -> N', [(PAIR(x, y), x)])]:
    E = NAT if 'N x N' not in name else Prod(NAT, NAT)
    cb = fibres_symbolic(p, E)
    seq = [fibre(cb, n) for n in range(10)]
    print('  %-20s fibre sizes n=0..9: %s' % (name, seq))
print('  -> const 0 has eventual fibre 0 (F would be the empty type); n+5 has empty head E_<5 (not a type)')

print('== (d) (S-N2): canonical depth-grid presentation of N -> N and N x N -> N maps')


def grid_cells(s, D, fresh):
    """depth-D grid of sort s: every N position a numeral < D or s^D(fresh)."""
    if s == NAT:
        return [num(k) for k in range(D)] + [S(fresh(NAT), D)]
    if s == ONE:
        return [STAR]
    if s[0] == '+':
        return [INL(t) for t in grid_cells(s[1], D, fresh)] + [INR(t) for t in grid_cells(s[2], D, fresh)]
    return [PAIR(a, b) for a in grid_cells(s[1], D, fresh) for b in grid_cells(s[2], D, fresh)]


def term_on_cell(f, G, s):
    """a term t over G's variables with f(G mu) = t mu for all mu, or None (exact)."""
    pieces = []
    for k, (p, t) in enumerate(f):
        pp, tt = rename(p, ('k', k)), rename(t, ('k', k))
        th = unify([(G, pp)])
        if th is not None:
            pieces.append((resolve(G, th), resolve(tt, th), th))
    # the generic piece: the one containing the point of G with all variable coordinates large
    big = {}
    for n, srt in var_occ(G):
        big.setdefault(n, num(50 + 7 * len(big)))
    pt = subst(G, big)
    gen = [pc for pc in pieces if match(pc[0], pt) is not None]
    if len(gen) != 1:
        return None
    Gk, tk, th = gen[0]
    # express tk over G's variables: G's variable v is bound by th to s^a(z) or z
    inv = {}
    for n, srt in var_occ(G):
        u = resolve(V(n, srt), th)
        a = 0
        while u[0] == 'C' and u[1] == 's':
            a, u = a + 1, u[2][0]
        if u[0] != 'V':
            return None
        inv[u[1]] = (n, a)

    def back(t):
        if t[0] == 'C' and t[1] == 's':
            k, u = 0, t
            while u[0] == 'C' and u[1] == 's':
                k, u = k + 1, u[2][0]
            if u[0] == 'V':
                n, a = inv.get(u[1], (None, None))
                if n is None or k < a:
                    raise ValueError
                return S(V(n, NAT), k - a)
            return t
        if t[0] == 'V':
            n, a = inv.get(t[1], (None, None))
            if n is None or a != 0:
                raise ValueError
            return V(n, NAT)
        return ('C', t[1], tuple(back(q) for q in t[2]))
    try:
        cand = back(tk)
    except ValueError:
        return None
    W = 3 * (2 + max([max_const(G), max_const(cand)] + [max_const(p) + max_const(t) for p, t in f]))
    for v in values(s, W):
        m = match(G, v)
        if m is not None and fun(f, v) != subst(cand, m):
            return None
    return cand


def canon_grid(f, s):
    for D in range(0, 12):
        fr = Fresh('y')
        cells = grid_cells(s, D, fr)
        terms = [term_on_cell(f, G, s) for G in cells]
        if all(t is not None for t in terms):
            return D, canon_pres(list(zip(cells, terms)))
    return None, None


st = {'pairs': 0, 'same_canon': 0, 'depths': {}}
for s, B in [(NAT, NAT), (NAT, TWO), (Prod(NAT, NAT), NAT)]:
    for _ in range(25):
        f = random_arrow(s, B, rng, steps=rng.randint(0, 3), nat_depth=2)
        g = eta_refine(f, rng, steps=rng.randint(1, 3), nat_depth=2)
        Df, cf = canon_grid(f, s)
        Dg, cg = canon_grid(g, s)
        st['pairs'] += 1
        st['same_canon'] += (cf is not None and cf == cg and Df == Dg)
        st['depths'][Df] = st['depths'].get(Df, 0) + 1
print('  ', st)
print('time %.1fs' % (time.time() - t0))
