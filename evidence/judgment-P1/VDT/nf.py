"""VDT: my own re-derivation of the D1-b verdict normal form, as a predictor, and my own random
generators of candidates and typed interface tests (independent of DT's dt_tests.py)."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, F, ray, pad, pair, inl, inr, UNIT, ONE, TWO, THREE, Prod, Sum  # noqa: E402

_k = itertools.count()


def fvar(s, pre='g'):
    return V('%s%d' % (pre, next(_k)), s)


# ---------------------------------------------------------------- random typed terms ----------
def rterm(s, rng, pool, depth=3, pvar=0.35, pclosed=0.3):
    """a typed term of sort s; variables drawn from pool (dict sort -> list of names) so that
    names can be shared (correlation); new names are added to the pool."""
    r = rng.random()
    if depth <= 0 or r < pvar:
        if depth <= 0 and rng.random() < pclosed:
            return rng.choice(vx.values(s))
        names = pool.setdefault(s, [])
        if names and rng.random() < 0.5:
            return V(rng.choice(names), s)
        n = 'n%d' % next(_k)
        names.append(n)
        return V(n, s)
    if s == ONE:
        return UNIT
    if s[0] == '+':
        return inl(rterm(s[1], rng, pool, depth - 1, pvar, pclosed)) if rng.random() < 0.5 else \
            inr(rterm(s[2], rng, pool, depth - 1, pvar, pclosed))
    return pair(rterm(s[1], rng, pool, depth - 1, pvar, pclosed),
                rterm(s[2], rng, pool, depth - 1, pvar, pclosed))


def rsplit(s, rng, steps, partial=0.0):
    """exhaustive disjoint patterns by random refinement; optionally drop some (partial)."""
    pats = [fvar(s)]
    for _ in range(steps):
        cands = [(i, n, next(iter(ss))) for i, p in enumerate(pats) for n, ss in vx.tvars(p).items()]
        if not cands:
            break
        i, n, so = rng.choice(cands)
        if so == ONE:
            ims = [UNIT]
        elif so[0] == '+':
            ims = [inl(fvar(so[1])), inr(fvar(so[2]))]
        else:
            ims = [pair(fvar(so[1]), fvar(so[2]))]
        pats = pats[:i] + [vx.subst(pats[i], {n: im}) for im in ims] + pats[i + 1:]
    if partial and len(pats) > 1:
        keep = [p for p in pats if rng.random() > partial]
        if keep:
            pats = keep
    return pats


def nonlinear_split(s, rng):
    """for s = X x X with |X| <= 3: pair(x, x) plus the off-diagonal closed pairs."""
    if s == ONE or s[0] != 'x' or s[1] != s[2] or len(vx.values(s[1])) > 3:
        return None
    x = fvar(s[1])
    out = [pair(x, x)]
    for a in vx.values(s[1]):
        for b in vx.values(s[1]):
            if a != b:
                out.append(pair(a, b))
    return out


def rpads(rng):
    k = rng.choice([0, 0, 0, 1, 1, 2])
    out = []
    for _ in range(k):
        if rng.random() < 0.5:
            out.append(vx.LJ)
        else:
            out.append(F('h', V('r%d' % rng.randrange(2), 'R')))
    return out


def rcand(A, Bs, rng, partial=0.3, p_fresh=0.35, p_pad=0.3, sites=None):
    """a random R_c-shaped candidate A -> B_0 par ... (one output per site), pads allowed."""
    if sites is None:
        sites = ['o'] if len(Bs) == 1 else ['o%d' % j for j in range(len(Bs))]
    if rng.random() < 0.12:
        pats = nonlinear_split(A, rng) or rsplit(A, rng, rng.randint(0, 3), partial)
        if partial and len(pats) > 1 and rng.random() < partial:
            pats.pop(rng.randrange(len(pats)))
    else:
        pats = rsplit(A, rng, rng.randint(0, 3), partial if rng.random() < 0.5 else 0.0)
    f = []
    for p in pats:
        gpool = {}
        for n, ss in vx.tvars(p).items():
            gpool.setdefault(next(iter(ss)), []).append(n)
        st = [ray(+1, 'i', p)]
        fresh_pool = {}
        for B, s in zip(Bs, sites):
            st.append(ray(-1, s, rout(B, rng, gpool, fresh_pool, p_fresh)))
        if rng.random() < p_pad:
            st += [pad(u) for u in rpads(rng)]
        f.append(st)
    return f


def rout(s, rng, gpool, fresh_pool, p_fresh, depth=3):
    r = rng.random()
    gv = gpool.get(s, [])
    if gv and r < 0.3:
        return V(rng.choice(gv), s)
    if r < 0.3 + p_fresh * 0.5:
        names = fresh_pool.setdefault(s, [])
        if names and rng.random() < 0.5:
            return V(rng.choice(names), s)
        n = 'f%d' % next(_k)
        names.append(n)
        return V(n, s)
    if depth <= 0:
        return rng.choice(vx.values(s))
    if s == ONE:
        return UNIT
    if s[0] == '+':
        return inl(rout(s[1], rng, gpool, fresh_pool, p_fresh, depth - 1)) if rng.random() < 0.5 else \
            inr(rout(s[2], rng, gpool, fresh_pool, p_fresh, depth - 1))
    return pair(rout(s[1], rng, gpool, fresh_pool, p_fresh, depth - 1),
                rout(s[2], rng, gpool, fresh_pool, p_fresh, depth - 1))


def rtest(sites, rng, p_hub=0.3, p_noise=0.08):
    """a random typed test located at the given sites (dict site -> (member sign, sort)).
    Parts: points at inputs, consumers or splits at outputs, hubs (a star or a split reaching an
    input and an output with shared variables, hence a double link), dead rays, pads, blank stars,
    and some noise (shapes that U_c rejects)."""
    names = sorted(sites)
    ins = [s for s in names if sites[s][0] > 0]
    outs = [s for s in names if sites[s][0] < 0]
    T = []
    used = set()
    pool = {}
    if ins and outs and rng.random() < p_hub:
        i = rng.choice(ins)
        o = rng.choice(outs)
        if rng.random() < 0.5:
            T.append([ray(-1, i, rterm(sites[i][1], rng, pool)), ray(+1, o, rterm(sites[o][1], rng, pool))])
        else:
            pats = rsplit(sites[o][1], rng, rng.randint(1, 3), 0.25)
            for p in pats:
                lp = {}
                for n, ss in vx.tvars(p).items():
                    lp.setdefault(next(iter(ss)), []).append(n)
                T.append([ray(+1, o, p), ray(-1, i, rterm(sites[i][1], rng, lp))])
        used |= {i, o}
    for s in names:
        if s in used or rng.random() < 0.15:
            continue
        ms, so = sites[s]
        if ms > 0:
            T.append([ray(-1, s, rterm(so, rng, {}))])
        else:
            r = rng.random()
            if r < 0.3:
                T.append([ray(+1, s, rterm(so, rng, {}))])
            elif r < 0.4:
                nl = nonlinear_split(so, rng)
                if nl:
                    T += [[ray(+1, s, p)] for p in nl]
            else:
                pats = rsplit(so, rng, rng.randint(1, 3), 0.3)
                T += [[ray(+1, s, p)] for p in pats]
            used.add(s)
    # dead rays: the member's own sign at a site where the test has no opposite ray
    if rng.random() < 0.15:
        s = rng.choice(names)
        ms, so = sites[s]
        has_opp = any(r[0] == 'S' and r[2] == s and r[1] == -ms for st in T for r in st)
        if not has_opp:
            st = [ray(ms, s, rterm(so, rng, {}))]
            if T and rng.random() < 0.5:
                j = rng.randrange(len(T))
                T[j] = T[j] + st
            else:
                T.append(st)
    if T and rng.random() < 0.15:
        j = rng.randrange(len(T))
        T[j] = T[j] + [pad(vx.LJ)]
    if rng.random() < 0.05:
        T.append([pad(F('h', V('r', 'R')))])
    if rng.random() < p_noise:
        s = rng.choice(names)
        ms, so = sites[s]
        kind = rng.randrange(3)
        if kind == 0:
            T.append([ray(-ms, s, rterm(so, rng, {})), ray(-ms, s, rterm(so, rng, {}))])
        elif kind == 1:
            T.append([ray(ms, s, rterm(so, rng, {}))])
        else:
            T.append([ray(-ms, s, rterm(so, rng, {}))])
    r = rng.random()
    if r < 0.3:
        T.append([])
    elif r < 0.36:
        T += [[], []]
    return T


# ---------------------------------------------------------------- the normal-form predictor ---
def predict(f, T, TY, A, outsites=('o',), in_site='i'):
    """my D1-b normal form for a non-empty R_c-shaped f (one output per site) against a test T.
    Returns 'pass' | 'fail' | None (structure outside the cases handled)."""
    ok, why, info = vx.universe_ok(f, T, TY)
    if not ok:
        return 'fail'
    sT, oT, _, _ = vx.find_splits(T, TY)
    # T's skeleton vertices
    verts = {}
    for j in range(len(T)):
        verts.setdefault(('S', oT[j]) if j in oT else ('*', j), []).append(j)

    def holds(v, site, sign):
        return any(r[0] == 'S' and r[2] == site and r[1] == sign for j in verts[v] for r in T[j])
    X = [v for v in verts if holds(v, in_site, -1)]
    Ys = [[v for v in verts if holds(v, o, +1)] for o in outsites]
    assert len(X) <= 1 and all(len(y) <= 1 for y in Ys)
    X = X[0] if X else None
    Ys = [y[0] if y else None for y in Ys]
    live = set([X] + Ys) - {None}
    k = len(verts) - len(live)
    G = vx.graph_rel(f, A, outsites, in_site)   # c -> set of output tuples
    tuples = [(c, d) for c, ds in G.items() for d in ds]

    def payloads(v, site, sign):
        return [r[3] for j in verts[v] for r in T[j] if r[0] == 'S' and r[2] == site and r[1] == sign]
    distinct = (len(live) == len([v for v in [X] + Ys if v is not None]))
    if distinct:
        # tree: one class iff some tuple meets every live vertex's instance set
        okX = set().union(*[vx.instances(p) for p in payloads(X, in_site, -1)]) if X else None
        okY = [set().union(*[vx.instances(p) for p in payloads(y, o, +1)]) if y else None
               for y, o in zip(Ys, outsites)]
        sat = any((okX is None or c in okX) and all(oy is None or d[n] in oy for n, oy in enumerate(okY))
                  for c, d in tuples)
        if not live:
            sat = True
        return 'pass' if (int(sat) + k) == 1 else 'fail'
    # cyclic, single output, X = Y: closed walks
    if len(outsites) == 1 and X is not None and X == Ys[0]:
        rel = set()
        for j in verts[X]:
            cs = [r[3] for r in T[j] if r[0] == 'S' and r[2] == in_site and r[1] == -1]
            ps = [r[3] for r in T[j] if r[0] == 'S' and r[2] == outsites[0] and r[1] == +1]
            assert len(cs) == 1 and len(ps) == 1
            for tup in vx.joint_instances([ps[0], cs[0]]):
                rel.add((tup[2][0], tup[2][1]))
        succ = {c: set() for c in vx.values(A)}
        for c, d in tuples:
            for (dd, c2) in rel:
                if dd == d[0]:
                    succ[c].add(c2)
        # cycle detection in the successor graph
        color = {}

        def has_cycle(u):
            color[u] = 1
            for w in succ[u]:
                if color.get(w) == 1:
                    return True
                if color.get(w) is None and has_cycle(w):
                    return True
            color[u] = 2
            return False
        cyc = any(color.get(c) is None and has_cycle(c) for c in vx.values(A))
        return 'pass' if (not cyc and k == 1) else 'fail'
    return None
