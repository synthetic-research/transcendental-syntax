"""VTb: single-leaf arrows over vtb.py. An arrow A -> B is (A, B, stars) with input site 'p'
(member sign +) and output site 'q' (member sign -). Composition is my own execution (vtb.execute,
ES2022 duality D) of f[q->c] + K + g[p->d], K = [+c(z), -d(z)] with z of the cut sort."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD  # noqa: E402

_c = itertools.count()


def fv(ty, pre='r'):
    return V.V('%s%d' % (pre, next(_c)), ty)


def relabel(stars, mp):
    return [[('ray', r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 'ray' else r for r in st]
            for st in stars]


def TY2(A, B):
    return {'p': A, 'q': B}

# ------------------------------------------------------------------ constructions -------------


def ident(A):
    x = fv(A, 'x')
    return (A, A, [[ray(+1, 'p', x), ray(-1, 'q', x)]])


def proj(A, B, i):
    x, y = fv(A, 'x'), fv(B, 'y')
    return (PRD(A, B), A if i == 1 else B, [[ray(+1, 'p', pair(x, y)), ray(-1, 'q', x if i == 1 else y)]])


def inj(A, B, i):
    x = fv(A if i == 1 else B, 'x')
    return (A if i == 1 else B, SUM(A, B), [[ray(+1, 'p', x), ray(-1, 'q', inl(x) if i == 1 else inr(x))]])


def bang(A):
    return (A, ONE, [[ray(+1, 'p', fv(A, 'x')), ray(-1, 'q', STAR)]])


def const(A, B, c):
    return (A, B, [[ray(+1, 'p', fv(A, 'x')), ray(-1, 'q', c)]])


def from_table(A, B, tab):
    return (A, B, [[ray(+1, 'p', a), ray(-1, 'q', tab[a])] for a in V.values(A) if a in tab])


def guard(st):
    g = [r[3] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] == 'p']
    assert len(g) == 1, st
    return g[0]


def output(st):
    o = [r[3] for r in st if r[0] == 'ray' and r[1] == -1 and r[2] == 'q']
    assert len(o) == 1, st
    return o[0]


def pairing(f, g):
    """<f, g>: the joint refinement of f: C -> A and g: C -> B."""
    C, A, fs = f
    C2, B, gs = g
    assert C == C2
    out = []
    for s in fs:
        for t in gs:
            phi, gam = V.scope(guard(s), 'F'), V.scope(guard(t), 'G')
            m = V.unify([(phi, gam)])
            if m is None:
                continue
            out.append([ray(+1, 'p', V.resolve(phi, m)),
                        ray(-1, 'q', pair(V.resolve(V.scope(output(s), 'F'), m),
                                          V.resolve(V.scope(output(t), 'G'), m)))])
    return (C, PRD(A, B), [V.fresh_star(st) for st in out])


def copair(f, g):
    A, C, fs = f
    B, C2, gs = g
    assert C == C2
    out = [[ray(+1, 'p', inl(r[3])) if (r[0] == 'ray' and r[2] == 'p') else r for r in s] for s in fs]
    out += [[ray(+1, 'p', inr(r[3])) if (r[0] == 'ray' and r[2] == 'p') else r for r in s] for s in gs]
    return (SUM(A, B), C, [V.fresh_star(st) for st in out])


def compose(g, f, VB=8):
    """g o f by execution. Returns (arrow, n_correct_diagrams, frozen_rays)."""
    A, B, fs = f
    B2, C, gs = g
    assert B == B2, (B, B2)
    z = fv(B, 'z')
    X = relabel(fs, {'q': 'c'}) + [[ray(+1, 'c', z), ray(-1, 'd', z)]] + relabel(gs, {'p': 'd'})
    stars, ovf, n = V.execute(X, VB=VB)
    assert not ovf
    frozen = 0
    out = []
    for st in stars:
        st2 = []
        for r in st:
            if r[0] == 'ray' and r[2] in ('c', 'd'):
                frozen += 1
                st2.append(('pad', r[3]))
            else:
                st2.append(r)
        out.append(st2)
    return (A, C, out), n, frozen

def cut(fst, gst, pairs, VB=10):
    """general wired cut: pairs = [(f's output site, g's input site, sort)]. f's site -> c_k,
    g's site -> d_k, K_k = [+c_k(z), -d_k(z)] (z of the sort). Execution under D. Returns
    (stars, n_correct, frozen)."""
    mf = {fs: 'c%d' % k for k, (fs, gs, _) in enumerate(pairs)}
    mg = {gs: 'd%d' % k for k, (fs, gs, _) in enumerate(pairs)}
    K = []
    for k, (_, _, ty) in enumerate(pairs):
        z = fv(ty, 'z')
        K.append([ray(+1, 'c%d' % k, z), ray(-1, 'd%d' % k, z)])
    X = relabel(fst, mf) + K + relabel(gst, mg)
    stars, ovf, n = V.execute(X, VB=VB)
    assert not ovf
    cutsites = set(mf.values()) | set(mg.values())
    frozen = 0
    out = []
    for st in stars:
        st2 = []
        for r in st:
            if r[0] == 'ray' and r[2] in cutsites:
                frozen += 1
                st2.append(('pad', r[3]))
            else:
                st2.append(r)
        out.append(st2)
    return out, n, frozen

# ------------------------------------------------------------------ semantics --------------------


def fn(f):
    """partial function on closed points: dict a -> output (closed term), or raises on conflict;
    entries with non-closed outputs map to ('open', term)."""
    A, B, fs = f
    tab = {}
    for a in V.values(A):
        hits = []
        for st in fs:
            m = V.match(guard(st), a)
            if m is not None:
                hits.append(V.subst(output(st), m))
        if len(hits) > 1:
            raise ValueError('conflict')
        if hits:
            o = hits[0]
            tab[a] = o if not V.occ(o) else ('open', o)
    return tab


def determinate(f):
    return all({n for n, _ in V.occ(output(st))} <= {n for n, _ in V.occ(guard(st))} for st in f[2])


def disjoint(f):
    return all(not V.unifiable(guard(s), guard(t)) for s, t in itertools.combinations(f[2], 2))


def exhaustive(f):
    cov = set()
    for st in f[2]:
        cov |= V.inst(guard(st))
    return cov == set(V.values(f[0]))

# ------------------------------------------------------------------ random arrows ----------------


def refine(pat, rng):
    vs = [(n, s) for n, s in V.occ(pat) if s is not None]
    if not vs:
        return None
    n, s = rng.choice(vs)
    if s == ONE:
        ims = [STAR]
    elif s[0] == 'E':
        ims = list(V.values(s))
    elif s[0] == '+':
        ims = [inl(fv(s[1])), inr(fv(s[2]))]
    else:
        ims = [pair(fv(s[1]), fv(s[2]))]
    return [V.subst(pat, {n: im}) for im in ims]


def rand_split(ty, rng, steps=None, partial=0.0):
    pats = [fv(ty)]
    steps = rng.randint(0, 3) if steps is None else steps
    for _ in range(steps):
        cands = [i for i, p in enumerate(pats) if any(s is not None for _, s in V.occ(p))]
        if not cands:
            break
        i = rng.choice(cands)
        pats = pats[:i] + refine(pats[i], rng) + pats[i + 1:]
    if len(pats) > 1 and rng.random() < partial:
        pats.pop(rng.randrange(len(pats)))
    return pats


def rand_out(ty, rng, vs, depth=2):
    if ty in vs and rng.random() < 0.45:
        return V.V(rng.choice(vs[ty]), ty)
    if depth <= 0 or ty[0] == 'E':
        return rng.choice(V.values(ty))
    if ty == ONE:
        return STAR
    if ty[0] == '+':
        return inl(rand_out(ty[1], rng, vs, depth - 1)) if rng.random() < 0.5 else \
            inr(rand_out(ty[2], rng, vs, depth - 1))
    return pair(rand_out(ty[1], rng, vs, depth - 1), rand_out(ty[2], rng, vs, depth - 1))


def rand_arrow(A, B, rng, fresh_out=0.0, partial=0.0, steps=None):
    stars = []
    for p in rand_split(A, rng, steps=steps, partial=partial):
        vs = {}
        for n, s in V.occ(p):
            vs.setdefault(s, []).append(n)
        o = fv(B, 'fo') if rng.random() < fresh_out else rand_out(B, rng, vs)
        stars.append([ray(+1, 'p', p), ray(-1, 'q', o)])
    return (A, B, stars)

# ------------------------------------------------------------------ random terms and tests -------


def rand_term(ty, rng, names, depth=2, pvar=0.35):
    if rng.random() < pvar or depth <= 0:
        if depth <= 0 and rng.random() < 0.5:
            return rng.choice(V.values(ty))
        return V.V('%s_%s' % (rng.choice(names), V.tyname(ty)), ty)
    if ty == ONE:
        return STAR
    if ty[0] == 'E':
        return rng.choice(V.values(ty))
    if ty[0] == '+':
        return inl(rand_term(ty[1], rng, names, depth - 1, pvar)) if rng.random() < 0.5 else \
            inr(rand_term(ty[2], rng, names, depth - 1, pvar))
    return pair(rand_term(ty[1], rng, names, depth - 1, pvar), rand_term(ty[2], rng, names, depth - 1, pvar))


def rand_consumer(site, ty, rng):
    r = rng.random()
    if r < 0.15:
        return []
    if r < 0.32:
        return [[ray(+1, site, fv(ty, 'e'))]]
    if r < 0.47:
        return [[ray(+1, site, rand_term(ty, rng, ['c']))]]
    pats = rand_split(ty, rng, steps=rng.randint(1, 3), partial=0.2)
    return [[ray(+1, site, p)] for p in pats]


def rand_test(sites, rng):
    """an interface-located typed test: rays only at the given sites, each with the TEST sign.
    sites: dict site -> (member sign, type). Shapes: a hub over several sites, points and
    consumers, a double query (two rays at one input), a star reaching an input and an output,
    a blank star."""
    names = sorted(sites)
    T = []
    hub = [s for s in names if rng.random() < 0.35]
    if len(hub) >= 2:
        T.append([ray(-sites[s][0], s, rand_term(sites[s][1], rng, ['h'])) for s in hub])
    else:
        hub = []
    for s in names:
        if s in hub or rng.random() < 0.12:
            continue
        ms, ty = sites[s]
        if ms < 0:
            T += rand_consumer(s, ty, rng)
        else:
            T.append([ray(-1, s, fv(ty, 'g') if rng.random() < 0.3 else rand_term(ty, rng, ['t']))])
    ins = [s for s in names if sites[s][0] > 0]
    if ins and rng.random() < 0.08:
        s = rng.choice(ins)
        T.append([ray(-1, s, rand_term(sites[s][1], rng, ['d'])), ray(-1, s, rand_term(sites[s][1], rng, ['d']))])
    if rng.random() < 0.08:
        T.append([])
    return T


def probe(a, d):
    return [[ray(-1, 'p', a)], [ray(+1, 'q', d)]]


EPS = None


def eps(site, ty):
    return [[ray(+1, site, fv(ty, 'e'))]]
