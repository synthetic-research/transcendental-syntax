"""DT: random typed interface tests and random R_c-shaped candidates (evidence only).

Tests are located at the given sites: every ray sits at a site of the location (or is a pad).
Shapes: points at inputs; consumers (none, single, split, partial split) at outputs; hub stars
reaching several sites with shared variables (double links, hence cycles, when they meet one
skeleton vertex twice); hub splits whose alternatives carry a consumer and a point; blank stars;
rarely an inert ray or a pad."""
import itertools
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
from dt import V, ray, pair, inl, inr, UNIT, ONE  # noqa: E402

_k = itertools.count()


def fv(s, pre='g'):
    return V('%s%d' % (pre, next(_k)), s)


def rand_term(s, rng, pool=('u', 'w'), depth=3, pvar=0.35):
    """a typed term of sort s; variables named pool-name + sort, so equal names share."""
    if rng.random() < pvar or depth <= 0:
        if depth <= 0 and rng.random() < 0.5:
            return rng.choice(dt.values(s))
        return V('%s_%s' % (rng.choice(pool), dt.tname(s)), s)
    if s == ONE:
        return UNIT
    if s[0] == '+':
        return inl(rand_term(s[1], rng, pool, depth - 1, pvar)) if rng.random() < 0.5 else \
            inr(rand_term(s[2], rng, pool, depth - 1, pvar))
    return pair(rand_term(s[1], rng, pool, depth - 1, pvar), rand_term(s[2], rng, pool, depth - 1, pvar))


def refine_once(pats, rng):
    """refine one variable of one pattern by the cases of its sort (exhaustive, disjoint)."""
    cands = [(i, n, s) for i, p in enumerate(pats) for n, s in dt.tvars(p).items()]
    if not cands:
        return pats
    i, n, s = rng.choice(cands)
    if s == ONE:
        ims = [UNIT]
    elif s[0] == '+':
        ims = [inl(fv(s[1])), inr(fv(s[2]))]
    else:
        ims = [pair(fv(s[1]), fv(s[2]))]
    return pats[:i] + [dt.subst(pats[i], {n: im}) for im in ims] + pats[i + 1:]


def rand_split(s, rng, steps=None, partial=0.0):
    pats = [fv(s)]
    steps = rng.randint(0, 3) if steps is None else steps
    for _ in range(steps):
        pats = refine_once(pats, rng)
    if len(pats) > 1 and rng.random() < partial:
        pats.pop(rng.randrange(len(pats)))
    return pats


def diag_split(s, rng):
    """for s = X x X: an exhaustive split with a non-linear guard pair(x, x) plus the
    off-diagonal closed pairs (when X has at most 3 values)."""
    if s[0] != 'x' or s[1] != s[2] or len(dt.values(s[1])) > 3:
        return None
    x = fv(s[1])
    out = [pair(x, x)]
    for a in dt.values(s[1]):
        for b in dt.values(s[1]):
            if a != b:
                out.append(pair(a, b))
    return out


def rand_consumer(site, s, rng):
    r = rng.random()
    if r < 0.15:
        return []
    if r < 0.30:
        return [[ray(+1, site, fv(s, 'e'))]]
    if r < 0.50:
        return [[ray(+1, site, rand_term(s, rng, ('c',)))]]
    if r < 0.56:
        d = diag_split(s, rng)
        if d:
            return [[ray(+1, site, p)] for p in d]
    pats = rand_split(s, rng, steps=rng.randint(1, 3), partial=0.25)
    return [[ray(+1, site, p)] for p in pats]


def rand_test(sites, rng, p_hub=0.35, p_hsplit=0.12):
    """sites: dict site -> (member sign, sort). Test rays carry the opposite sign."""
    names = sorted(sites)
    T = []
    covered = set()
    ins = [s for s in names if sites[s][0] > 0]
    outs_ = [s for s in names if sites[s][0] < 0]
    # a hub split: a split at one output whose alternatives also hold a point at one input
    if ins and outs_ and rng.random() < p_hsplit:
        o = rng.choice(outs_)
        i = rng.choice(ins)
        pats = rand_split(sites[o][1], rng, steps=rng.randint(1, 3), partial=0.2)
        alts = []
        for p in pats:
            # share variables between the consumer guard and the point where sorts allow
            pool = ('h',)
            a = rand_term(sites[i][1], rng, pool)
            alts.append([ray(+1, o, p), ray(-1, i, a)])
        T += alts
        covered |= {o, i}
    # a hub star over several sites
    free = [s for s in names if s not in covered]
    hub = [s for s in free if rng.random() < p_hub]
    if len(hub) >= 2:
        T.append([ray(-sites[s][0], s, rand_term(sites[s][1], rng, ('h',))) for s in hub])
        covered |= set(hub)
    for s in names:
        if s in covered or rng.random() < 0.12:
            continue
        ms, so = sites[s]
        if ms < 0:
            T += rand_consumer(s, so, rng)
        else:
            T.append([ray(-1, s, fv(so, 'p') if rng.random() < 0.3 else rand_term(so, rng, ('t',)))])
    # rare extras: a double query, an inert ray (member sign), a pad, blank stars
    if ins and rng.random() < 0.04:
        s = rng.choice(ins)
        T.append([ray(-1, s, rand_term(sites[s][1], rng)), ray(-1, s, rand_term(sites[s][1], rng))])
    if rng.random() < 0.04:
        s = rng.choice(names)
        T.append([ray(sites[s][0], s, rand_term(sites[s][1], rng, ('n',)))])
    if T and rng.random() < 0.05:
        j = rng.randrange(len(T))
        T[j] = T[j] + [dt.padr(('F', 'l', ()))]
    r = rng.random()
    if r < 0.30:
        T.append([])
    elif r < 0.36:
        T += [[], []]
    return T


# ------------------------------------------------------------------ random candidates ---------
def rand_out(s, rng, guard_vars, p_guard=0.5, p_fresh=0.3, depth=3):
    """an output term of sort s: variables from the guard (same sort) or fresh."""
    gv = [n for n, t in guard_vars.items() if t == s]
    r = rng.random()
    if gv and r < p_guard * 0.6:
        return V(rng.choice(gv), s)
    if r < p_guard * 0.6 + p_fresh * 0.5:
        return V('f%d_%s' % (rng.randrange(2), dt.tname(s)), s)   # fresh; two names per sort
    if depth <= 0:
        return rng.choice(dt.values(s))
    if s == ONE:
        return UNIT
    if s[0] == '+':
        return inl(rand_out(s[1], rng, guard_vars, p_guard, p_fresh, depth - 1)) if rng.random() < 0.5 else \
            inr(rand_out(s[2], rng, guard_vars, p_guard, p_fresh, depth - 1))
    return pair(rand_out(s[1], rng, guard_vars, p_guard, p_fresh, depth - 1),
                rand_out(s[2], rng, guard_vars, p_guard, p_fresh, depth - 1))


def rand_cand(A, B, rng, partial=0.25, p_fresh=0.3, steps=None):
    pats = rand_split(A, rng, steps=steps, partial=partial)
    if rng.random() < 0.1:
        d = diag_split(A, rng)
        if d:
            pats = d
            if rng.random() < partial and len(pats) > 1:
                pats.pop(rng.randrange(len(pats)))
    pairs_ = []
    for p in pats:
        gvars = dt.tvars(p)
        pairs_.append((p, rand_out(B, rng, gvars, p_fresh=p_fresh)))
    f = dt.cand(pairs_)
    return [dt.fresh_star(st, 'k') for st in f]


def rand_cand_par(A, B0, B1, rng, partial=0.25, p_fresh=0.3):
    """an R_c-par-shaped candidate A -> B0 par B1: stars [+i(pi), -o0(t), -o1(u)]."""
    pats = rand_split(A, rng, partial=partial)
    f = []
    for p in pats:
        gvars = dt.tvars(p)
        f.append([ray(+1, 'i', p), ray(-1, 'o0', rand_out(B0, rng, gvars, p_fresh=p_fresh)),
                  ray(-1, 'o1', rand_out(B1, rng, gvars, p_fresh=p_fresh))])
    return [dt.fresh_star(st, 'k') for st in f]
