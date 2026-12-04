"""VIK: generators of arrows, refinements and typed interface tests (own code)."""
import random
from vikx import (V, S, num, ZERO, STAR, INL, INR, PAIR, ONE, NAT, TWO, Sum, Prod, tvars, var_occ,
                  subst, values, is_closed)


class Fresh:
    def __init__(self, p='x'):
        self.k, self.p = 0, p

    def __call__(self, s):
        self.k += 1
        return V('%s%d' % (self.p, self.k), s)


def vars_sorted(t):
    d = {}
    for n, s in var_occ(t):
        d.setdefault(n, s)
    return d


def expand_var(pat, n, s, fresh, nat_depth=1):
    """refine variable n (sort s) of pat exhaustively and disjointly."""
    if s == NAT:
        y = fresh(NAT)
        ims = [num(j) for j in range(nat_depth)] + [S(y, nat_depth)]
    elif s == ONE:
        ims = [STAR]
    elif s[0] == '+':
        ims = [INL(fresh(s[1])), INR(fresh(s[2]))]
    else:
        ims = [PAIR(fresh(s[1]), fresh(s[2]))]
    return [(n, im) for im in ims]


def random_split(s, rng, steps=3, fresh=None, nat_depth=2):
    """a random exhaustive disjoint linear case tree over sort s: list of patterns."""
    fresh = fresh or Fresh('g')
    pats = [fresh(s)]
    for _ in range(steps):
        cand = [i for i, p in enumerate(pats) if tvars(p)]
        if not cand:
            break
        i = rng.choice(cand)
        vs = list(vars_sorted(pats[i]).items())
        n, sv = rng.choice(vs)
        new = [subst(pats[i], {n: im}) for _, im in expand_var(pats[i], n, sv, fresh, rng.randint(1, nat_depth))]
        pats = pats[:i] + new + pats[i + 1:]
    return pats


def random_term(s, pool, rng, depth=2, pvar=0.4, closed_only=False):
    """random term of T_s with variables drawn from pool (dict sort -> list of variables)."""
    if not closed_only and pool.get(s) and rng.random() < pvar:
        return rng.choice(pool[s])
    if s == NAT:
        k = rng.randint(0, depth)
        if not closed_only and pool.get(NAT) and rng.random() < 0.5:
            return S(rng.choice(pool[NAT]), k)
        return num(k)
    if s == ONE:
        return STAR
    if s[0] == '+':
        if rng.random() < 0.5:
            return INL(random_term(s[1], pool, rng, depth, pvar, closed_only))
        return INR(random_term(s[2], pool, rng, depth, pvar, closed_only))
    return PAIR(random_term(s[1], pool, rng, depth, pvar, closed_only),
                random_term(s[2], pool, rng, depth, pvar, closed_only))


def pool_of(pat):
    d = {}
    for n, s in vars_sorted(pat).items():
        d.setdefault(s, []).append(V(n, s))
    return d


def random_arrow(A, B, rng, steps=3, nat_depth=2, out_depth=2, fresh_out=False):
    """random exhaustive determinate admissible presentation A -> B (list of (guard, output))."""
    pats = random_split(A, rng, steps=steps, nat_depth=nat_depth)
    f = []
    fr = Fresh('w')
    for p in pats:
        pool = pool_of(p)
        if fresh_out:
            for s in [B, NAT, ONE, TWO]:
                pool.setdefault(s, []).append(fr(s))
        f.append((p, random_term(B, pool, rng, depth=out_depth)))
    return f


def eta_refine(f, rng, fresh=None, steps=2, nat_depth=2):
    """an eta-refinement: refine guard variables of random stars (same function)."""
    fresh = fresh or Fresh('e')
    f = list(f)
    for _ in range(steps):
        cand = [k for k, (g, t) in enumerate(f) if tvars(g)]
        if not cand:
            break
        k = rng.choice(cand)
        g, t = f[k]
        n, sv = rng.choice(list(vars_sorted(g).items()))
        new = [(subst(g, {n: im}), subst(t, {n: im})) for _, im in expand_var(g, n, sv, fresh, rng.randint(1, nat_depth))]
        f = f[:k] + new + f[k + 1:]
    return f

# ------------------------------------------------------------------ tests ---------------------


def point(t, site='i'):
    return [((-1, site, t),)]


def consumers(G, k=0, site='o'):
    return [((+1, site, g),) for g in G] + [tuple() for _ in range(k)]


def random_test(A, B, rng, max_stars=3, p_cyclic=0.3, p_blank=0.25):
    """a random typed interface test at {i: A, o: B}: points (-i), consumers (+o), two-ray
    stars [-i(p), +o(q)] (possibly sharing variables), and blank stars."""
    fr = Fresh('t')
    T = []
    n = rng.randint(1, max_stars)
    for _ in range(n):
        u = rng.random()
        if u < p_cyclic:
            x = fr(A) if rng.random() < 0.5 else None
            pool = {}
            vN = fr(NAT)
            pool[NAT] = [vN]
            if x is not None:
                pool[A] = [x]
            p = random_term(A, pool, rng, depth=2)
            pool2 = dict(pool)
            if rng.random() < 0.3:
                pool2 = {B: [fr(B)], NAT: [fr(NAT)]}
            q = random_term(B, pool2, rng, depth=2)
            T.append(((-1, 'i', p), (+1, 'o', q)))
        elif u < 0.6:
            pool = {NAT: [fr(NAT)], A: [fr(A)]}
            T.append(((-1, 'i', random_term(A, pool, rng, depth=2)),))
        else:
            pool = {NAT: [fr(NAT)], B: [fr(B)]}
            T.append(((+1, 'o', random_term(B, pool, rng, depth=2)),))
    if rng.random() < p_blank:
        T.append(tuple())
    return T


def seq_tests(A, B, rng, nrand_pts=3, nrand_splits=3, d=2):
    """sequent tests S = points(A) (x) co-points(B): closed points with numerals <= d, the
    generic point, partial points, random points; co-points none, eps, random exhaustive
    splits."""
    fr = Fresh('q')
    pts = [c for c in values(A, d)]
    pts.append(fr(A))
    for _ in range(nrand_pts):
        pool = {NAT: [fr(NAT)], A: [fr(A)]}
        pts.append(random_term(A, pool, rng, depth=2))
    cps = [[], [((+1, 'o', fr(B)),)]]
    for _ in range(nrand_splits):
        sp = random_split(B, rng, steps=rng.randint(1, 3), nat_depth=2)
        cps.append([((+1, 'o', g),) for g in sp])
    return [point(p) + C for p in pts for C in cps]
