"""VGC: my own seeded generators (independent of GC's gcgen.py)."""
import itertools
import vgx as X
from vgx import var, UNIT, ONE, TWO, THREE, T22, S, P, inl, inr, pr

_c = itertools.count()


def fresh(prefix):
    return '%s%d' % (prefix, next(_c))


def rterm(ty, rng, scope, pvar=0.4, depth=3, prefix='v', allow_new=True):
    """a term of T_ty.  scope: dict sort -> list of variable names already available (shared)."""
    names = scope.setdefault(ty, [])
    if ty == ONE:
        if rng.random() < pvar * 0.5 and (names or allow_new):
            return _pick(ty, rng, names, prefix, allow_new)
        return UNIT
    if depth <= 0 or rng.random() < pvar:
        if names or allow_new:
            return _pick(ty, rng, names, prefix, allow_new)
    if ty[0] == 'S':
        if rng.random() < 0.5:
            return inl(rterm(ty[1], rng, scope, pvar, depth - 1, prefix, allow_new))
        return inr(rterm(ty[2], rng, scope, pvar, depth - 1, prefix, allow_new))
    return pr(rterm(ty[1], rng, scope, pvar, depth - 1, prefix, allow_new),
              rterm(ty[2], rng, scope, pvar, depth - 1, prefix, allow_new))


def _pick(ty, rng, names, prefix, allow_new):
    if names and (not allow_new or rng.random() < 0.55):
        return var(rng.choice(names), ty)
    n = fresh(prefix)
    names.append(n)
    return var(n, ty)


def candidate(A, B, rng, mode, exhaustive=True, nalt=None):
    """single-leaf candidate at {p: A, q: B}.  mode: 'free' (one star), 'rc' (R_c split or one star,
    non-unifiable guards), 'lab' (one labelled bundle, guards may overlap)."""
    nalt = 1 if mode == 'free' else (nalt or rng.randint(1, 3))
    alts, guards = [], []
    tries = 0
    while len(alts) < nalt and tries < 60:
        tries += 1
        sc = {}
        g = rterm(A, rng, sc, pvar=0.45, prefix='g')
        if mode == 'rc' and any(X.unifiable(g, h) for h in guards):
            continue
        osc = {k: list(v) for k, v in sc.items()} if rng.random() < 0.7 else {}
        t = rterm(B, rng, osc, pvar=0.45, prefix='o')
        guards.append(g)
        alts.append(((+1, 'p', g), (-1, 'q', t)))
    if exhaustive and mode != 'free':
        cov = set()
        for g in guards:
            cov |= X.instset(g)
        for c in X.vals(A):
            if c not in cov:
                if mode == 'rc' and any(X.unifiable(c, h) for h in guards):
                    continue
                t = rterm(B, rng, {}, pvar=0.45, prefix='o')
                alts.append(((+1, 'p', c), (-1, 'q', t)))
                guards.append(c)
                cov |= {c}
    if exhaustive and mode == 'free':
        if not all(any(c in X.instset(g) for g in guards) for c in X.vals(A)):
            alts = [((+1, 'p', var(fresh('g'), A)), alts[0][1])]
    lab = fresh('L') if (mode == 'lab' and len(alts) >= 2) else None
    return [(st, lab) for st in alts]


def ground_bundle(R):
    R = sorted(R, key=repr)
    lab = fresh('G') if len(R) >= 2 else None
    return [(((+1, 'p', c), (-1, 'q', d)), lab) for c, d in R]


def point(A, rng, site, bundle=0.3):
    if rng.random() < bundle:
        lab = fresh('P')
        return [(((-1, site, rterm(A, rng, {}, pvar=0.5, prefix='s')),), lab) for _ in range(rng.randint(2, 3))]
    return [(((-1, site, rterm(A, rng, {}, pvar=0.5, prefix='s')),), None)]


def consumer(B, rng, site):
    k = rng.random()
    if k < 0.15:
        return []
    if k < 0.45:
        return [(((+1, site, rterm(B, rng, {}, pvar=0.5, prefix='c')),), None)]
    if k < 0.75:
        gs = []
        for _ in range(rng.randint(2, 4)):
            g = rterm(B, rng, {}, pvar=0.35, prefix='c')
            if all(not X.unifiable(g, h) for h in gs):
                gs.append(g)
        return [(((+1, site, g),), None) for g in gs]
    lab = fresh('C')
    return [(((+1, site, rterm(B, rng, {}, pvar=0.45, prefix='c')),), lab) for _ in range(rng.randint(2, 3))]


def test_pq(A, B, rng, relay=0.25, blank=0.3):
    T = []
    if rng.random() < relay:
        sc = {}
        s = rterm(A, rng, sc, pvar=0.5, prefix='r')
        t = rterm(B, rng, sc if A == B else {}, pvar=0.5, prefix='r')
        T.append((((-1, 'p', s), (+1, 'q', t)), None))
        if rng.random() < 0.3:
            T += consumer(B, rng, 'q')[:0]
    else:
        if rng.random() < 0.85:
            T += point(A, rng, 'p')
        T += consumer(B, rng, 'q')
    if rng.random() < blank:
        T.append(((), None))
    return T


def test_q(B, rng, blank=0.3):
    T = consumer(B, rng, 'q')
    if rng.random() < blank:
        T.append(((), None))
    return T


TYPES = [ONE, TWO, THREE, T22, S(ONE, TWO)]
