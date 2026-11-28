"""v6: K4 (pullbacks with N; fibres of display maps into N; the folds) and K5 (parity), on VIK's
executor, with an exact function-equality test (common refinement + expansion of non-N
variables + syntactic comparison: the route of IK's Result S, which VIK re-derived)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from vikx import *
from vikgen import *

t0 = time.time()
rng = random.Random(99)


def expand_nonN(G, outs):
    """expand every non-N variable of guard G (and the outputs) fully; returns list of (G', outs')."""
    res = [(G, outs)]
    while True:
        new, changed = [], False
        for g, os_ in res:
            vs = [(n, s) for n, s in var_occ(g) if s != NAT]
            if not vs:
                new.append((g, os_))
                continue
            changed = True
            n, s = vs[0]
            if s == ONE:
                ims = [STAR]
            elif s[0] == '+':
                ims = [INL(V((n, 'l'), s[1])), INR(V((n, 'r'), s[2]))]
            else:
                ims = [PAIR(V((n, 'a'), s[1]), V((n, 'b'), s[2]))]
            for im in ims:
                new.append((subst(g, {n: im}), [subst(o, {n: im}) for o in os_]))
        res = new
        if not changed:
            return res


def same_function_exact(f, g):
    """f-bar = g-bar for exhaustive determinate presentations (exact, by the term lemma)."""
    for k, (p, t) in enumerate(f):
        for l, (q, s) in enumerate(g):
            pp, tt = rename(p, ('a', k)), rename(t, ('a', k))
            qq, ss = rename(q, ('b', l)), rename(s, ('b', l))
            th = unify([(pp, qq)])
            if th is None:
                continue
            G = resolve(pp, th)
            for G2, (o1, o2) in expand_nonN(G, [resolve(tt, th), resolve(ss, th)]):
                if o1 != o2:
                    return False
    return True


def compose(f, g):
    return branchwise(f, g)


# ------------------------------------------------------------------ (a) pullbacks
def pieces(sigma, q):
    out = []
    for k, (pk, tk) in enumerate(sigma):
        for l, (cl, sl) in enumerate(q):
            a, b = rename(tk, ('s', k)), rename(sl, ('q', l))
            th = unify([(a, b)])
            if th is None:
                continue
            out.append(resolve(PAIR(rename(pk, ('s', k)), rename(cl, ('q', l))), th))
    return out


def region(J):
    seen, vs = set(), []
    for n, s in var_occ(J):
        if n not in seen:
            seen.add(n)
            vs.append(V(n, s))
    if not vs:
        return ONE, STAR
    sort, rho = vs[-1][2], vs[-1]
    for v in reversed(vs[:-1]):
        sort, rho = Prod(v[2], sort), PAIR(v, rho)
    return sort, rho


def sum_obj(sorts):
    P = sorts[-1]
    for s in reversed(sorts[:-1]):
        P = Sum(s, P)
    return P


def inj(k, n, t):
    """k-th injection into R_1 + (R_2 + ... + R_n)."""
    if n == 1:
        return t
    if k == 0:
        return INL(t)
    return INR(inj(k - 1, n - 1, t))


def pullback(sigma, q, D, X):
    Js = pieces(sigma, q)
    if not Js:
        return None
    regs = [region(J) for J in Js]
    P = sum_obj([r[0] for r in regs])
    n = len(Js)
    pi1, pi2, rc = [], [], []
    for k, J in enumerate(Js):
        rho = regs[k][1]
        pi1.append((inj(k, n, rho), J[2][0]))
        pi2.append((inj(k, n, rho), J[2][1]))
        rc.append((J, inj(k, n, rho)))
    return P, pi1, pi2, rc, Js


E3 = Sum(TWO, ONE)
p_disp = [(INL(V('w', TWO)), A_), (INR(V('w2', ONE)), B_)]
x, y = V('x', NAT), V('y', NAT)
cospans = [
    ('const a  : N -> 2, p', [(x, A_)], p_disp, NAT, E3),
    ('0->b,1->a,s2x->a, p', [(ZERO, B_), (num(1), A_), (S(y, 2), A_)], p_disp, NAT, E3),
    ('is-zero, p', [(ZERO, A_), (S(y), B_)], p_disp, NAT, E3),
    ('const b, p', [(x, B_)], p_disp, NAT, E3),
    ('const 0 : N -> N, pred', [(x, ZERO)], [(ZERO, ZERO), (S(y), y)], NAT, NAT),
    ('pred, pred (kernel pair)', [(ZERO, ZERO), (S(y), y)], [(ZERO, ZERO), (S(V('v', NAT)), V('v', NAT))], NAT, NAT),
    ('pi1 : N x N -> N, succ', [(PAIR(x, y), x)], [(V('m', NAT), S(V('m', NAT)))], Prod(NAT, NAT), NAT),
]
print('== (a) pullbacks with N (pieces by unification; checks by execution and exact function equality)')
stages = [ONE, TWO, NAT, Sum(ONE, NAT)]
for name, sigma, q, D, X in cospans:
    pb = pullback(sigma, q, D, X)
    P, pi1, pi2, rc, Js = pb
    # pieces = guards of the executed D o (sigma x q)
    sxq = []
    for k, (pk, tk) in enumerate(sigma):
        for l, (cl, sl) in enumerate(q):
            a = PAIR(rename(pk, ('s', k)), rename(cl, ('q', l)))
            sxq.append((a, PAIR(rename(tk, ('s', k)), rename(sl, ('q', l)))))
    Gam = None
    # the codomain sort of sigma and q
    tk0 = sigma[0][1]
    for Gs in [TWO, NAT]:
        if wellsorted(tk0, Gs):
            Gam = Gs
    Dg = [(PAIR(V('zz', Gam), V('zz', Gam)), STAR)]
    exe = wired_cut(arrow(sxq), arrow(Dg), Prod(Gam, Gam))[0]
    guards_exec = sorted(repr(canon_term(r[2], {})) for st in exe for r in st if r[1] == 'i')
    guards_pb = sorted(repr(canon_term(J, {})) for J in Js)
    legs_ok = all(exhaustive(l, P) and disjoint(l) and determinate(l) for l in (pi1, pi2))
    sq = canon_pres(compose(pi1, sigma)) == canon_pres(compose(pi2, q))
    # cones from stages
    ncone = nmed_ok = nnon = nnon_ok = 0
    for Th in stages:
        for _ in range(60):
            tau = random_arrow(Th, D, rng, steps=rng.randint(0, 2), nat_depth=2)
            u = random_arrow(Th, X, rng, steps=rng.randint(0, 2), nat_depth=2)
            pair_tu = []
            for (a1, b1) in tau:
                for (a2, b2) in u:
                    aa, bb = rename(a1, 'L'), rename(b1, 'L')
                    cc, dd = rename(a2, 'R'), rename(b2, 'R')
                    th = unify([(aa, cc)])
                    if th is not None:
                        pair_tu.append((resolve(aa, th), PAIR(resolve(bb, th), resolve(dd, th))))
            m = compose(pair_tu, rc)
            iscone = same_function_exact(compose(tau, sigma), compose(u, q))
            tot = exhaustive(m, Th) if m else False
            if iscone:
                ncone += 1
                beta = tot and same_function_exact(compose(m, pi1), tau) and same_function_exact(compose(m, pi2), u)
                nmed_ok += beta
            else:
                nnon += 1
                nnon_ok += (not tot)
    print('  %-30s P = %-28s pieces exec==unif: %s  legs adm+exh: %s  square ~ps: %s  cones %d (mediator total + beta: %d)  '
          'non-cones %d (mediator not total: %d)'
          % (name, sstr(P), guards_exec == guards_pb, legs_ok, sq, ncone, nmed_ok, nnon, nnon_ok))

# ------------------------------------------------------------------ (b) display maps into N
print('== (b) display maps p : E -> N: fibre sizes (symbolic, from linear N-only cells), checked on windows')


def fibres_symbolic(p, E):
    """per linear N-only cell: constant output m feeds fibre m with |cell|; output s^j(y) feeds
    every fibre n >= j with the size of the cell's other coordinates.  Returns (head, tail)
    with fibre(n) = head.get(n, 0) + tail-part for n >= its start; sizes use 'inf'."""
    cells = []
    for g, t in p:
        for g2, (t2,) in expand_nonN(g, [t]):
            cells.append((g2, t2))
    INF = float('inf')
    contrib = []
    for g, t in cells:
        coords = []

        def walk_(u):
            if u[0] == 'C' and u[1] in ('0', 's'):
                k, w = 0, u
                while w[0] == 'C' and w[1] == 's':
                    k, w = k + 1, w[2][0]
                coords.append(('c', k) if w == ZERO else ('v', w[1], k))
            elif u[0] == 'V':
                coords.append(('v', u[1], 0))
            else:
                for a in u[2]:
                    walk_(a)
        walk_(g)
        k = nat_of(t)
        if k is not None:
            size = 1 if all(c[0] == 'c' for c in coords) else INF
            contrib.append(('const', k, size))
        else:
            j, w = 0, t
            while w[0] == 'C' and w[1] == 's':
                j, w = j + 1, w[2][0]
            yv = w[1]
            a = [c[2] for c in coords if c[0] == 'v' and c[1] == yv][0]
            others = [c for c in coords if not (c[0] == 'v' and c[1] == yv)]
            size = 1 if all(c[0] == 'c' for c in others) else INF
            contrib.append(('tr', j, a, size))
    return contrib


def fibre(contrib, n):
    tot = 0
    for c in contrib:
        if c[0] == 'const':
            tot += c[2] if c[1] == n else 0
        else:
            tot += c[3] if n >= c[1] else 0
    return tot


Es = [NAT, Prod(NAT, NAT), Sum(NAT, NAT), Prod(NAT, TWO), Sum(ONE, Prod(NAT, NAT)), Prod(Sum(NAT, ONE), NAT)]
st = {'maps': 0, 'eventually_constant_by_40': 0, 'window_agrees': 0, 'linear_cells': 0}
for _ in range(400):
    E = rng.choice(Es)
    p = random_arrow(E, NAT, rng, steps=rng.randint(0, 4), nat_depth=3, out_depth=3)
    st['maps'] += 1
    st['linear_cells'] += all(len(var_occ(g)) == len(tvars(g)) for g, _ in p)
    cb = fibres_symbolic(p, E)
    seq = [fibre(cb, n) for n in range(60)]
    st['eventually_constant_by_40'] += len(set(seq[40:])) == 1
    # window check: count closed e with p(e) = n among numerals <= W, for n <= 5; finite fibres
    # must match exactly, infinite ones must grow with W
    Cm = 1 + max(max_const(g) + max_const(t) for g, t in p)
    W1 = 6 + 2 * Cm
    W2 = W1 + 4
    ok = True
    for n in range(6):
        c1 = sum(1 for e in values(E, W1) if fun(p, e) == num(n))
        c2 = sum(1 for e in values(E, W2) if fun(p, e) == num(n))
        if seq[n] == float('inf'):
            ok &= c2 > c1
        else:
            ok &= (c1 == c2 == seq[n])
    st['window_agrees'] += ok
print('  ', st)

# the folds of IK's K4 corollary, and the log2 fold (VIK's own PM step)
def fold(alpha_z, step, n):
    out, v = [], alpha_z
    for _ in range(n):
        out.append(v)
        v = fun(step, v)
    return out


c, r = V('c', NAT), V('r', NAT)
tri_step = [(PAIR(S(c), r), PAIR(c, r)), (PAIR(ZERO, r), PAIR(S(r), S(r)))]
k_, cc, d = V('k', NAT), V('cc', NAT), V('d', NAT)
log_step = [(PAIR(k_, PAIR(S(cc), d)), PAIR(k_, PAIR(cc, S(d, 2)))),
            (PAIR(k_, PAIR(ZERO, S(d))), PAIR(S(k_), PAIR(d, num(2)))),
            (PAIR(k_, PAIR(ZERO, ZERO)), PAIR(k_, PAIR(ZERO, ZERO)))]
print('  tri step PM (exh, disj, det):', exhaustive(tri_step, Prod(NAT, NAT)), disjoint(tri_step), determinate(tri_step))
print('  log step PM (exh, disj, det):', exhaustive(log_step, Prod(NAT, Prod(NAT, NAT))), disjoint(log_step), determinate(log_step))
tri = [nat_of(v[2][1]) for v in fold(PAIR(ZERO, ZERO), tri_step, 301)]
lg = [nat_of(v[2][0]) for v in fold(PAIR(ZERO, PAIR(ZERO, num(2))), log_step, 301)]
import math
print('  triangular root correct on [0,300]:', all(tri[n] == int((math.isqrt(8 * n + 1) - 1) // 2) for n in range(301)))
print('  floor(log2(n+1)) correct on [0,300]:', all(lg[n] == (n + 1).bit_length() - 1 for n in range(301)))


def is_PM_on_window(seq, lo=100):
    """N -> N eventually constant or eventually translation on [lo, len)."""
    tail = seq[lo:]
    if len(set(tail)) == 1:
        return True
    d = tail[0] - lo
    return all(tail[k] == lo + k + d for k in range(len(tail)))


print('  folds PM on [100,300]? tri:', is_PM_on_window(tri), ' log2:', is_PM_on_window(lg),
      ' doubling:', is_PM_on_window([2 * n for n in range(301)]), ' halving:', is_PM_on_window([n // 2 for n in range(301)]))
from collections import Counter
print('  fibre sizes of tri root (first 8):', [Counter(tri)[k] for k in range(8)], ' of log2:', [Counter(lg)[k] for k in range(8)])

# ------------------------------------------------------------------ (c) K5: parity
print('== (c) K5: parity')
a_not = [(INL(V('w', ONE)), A_), (INR(A_), B_), (INR(B_), A_)]
zs = [(INL(V('w', ONE)), ZERO), (INR(x), S(x))]
cnt = sat = 0
for k in range(0, 10):
    for head in itertools.product([A_, B_], repeat=k):
        for tl in [A_, B_]:
            h = [(num(i), head[i]) for i in range(k)] + [(S(y, k), tl)]
            cnt += 1
            vals = [fun(h, num(n)) for n in range(26)]
            if vals[0] == A_ and all(vals[n + 1] == (B_ if vals[n] == A_ else A_) for n in range(25)):
                sat += 1
print('  presentations N -> 2 of depth <= 9: %d; satisfying h(0)=a, h(n+1)=not h(n) on [0,25]: %d' % (cnt, sat))
sep = 0
for _ in range(20):
    h = random_arrow(NAT, TWO, rng, steps=rng.randint(0, 3), nat_depth=3)
    lhs = compose(zs, h)                                              # h o [z,s]
    onep = [(INL(V('w3', ONE)), INL(STAR))] + [(INR(g), INR(t)) for g, t in h]   # 1 + h
    rhs = compose(onep, a_not)                                        # [a,not] o (1+h)
    diff = [c for c in values(Sum(ONE, NAT), 12) if fun(lhs, c) != fun(rhs, c)]
    c0 = diff[0]
    T = [((-1, 'i', c0),), ((+1, 'o', fun(lhs, c0)),)]
    TY = {'i': Sum(ONE, NAT), 'o': TWO}
    sep += verdict_cover(arrow(lhs), T, TY) == 'pass' and verdict_cover(arrow(rhs), T, TY) == 'fail'
print('  20 random h: h o [z,s] and [a,not] o (1+h) separated by a probe: %d' % sep)
print('time %.1fs' % (time.time() - t0))
