"""GC: random generators for sliced single-leaf candidates, points and interface tests (gcx format).
Seeded explicitly by the caller (random.Random(seed)); no hash-seeded randomness."""
import itertools
import gcx as G
from gcx import V, inl, inr, pair, STAR, ONE, TWO, THREE, T22, SUM, PRD

TYPES = [TWO, THREE, T22, SUM(ONE, TWO), ONE]
_cnt = itertools.count()


def rand_term(ty, rng, pool, pvar=0.4, depth=3, fresh_tag='f'):
    """a term of T_ty; variables drawn from pool (dict sort -> list of names) or fresh."""
    if ty == ONE:
        if rng.random() < pvar * 0.5:
            return _var(ty, rng, pool, fresh_tag)
        return STAR
    if depth <= 0 or rng.random() < pvar:
        return _var(ty, rng, pool, fresh_tag)
    if ty[0] == '+':
        if rng.random() < 0.5:
            return inl(rand_term(ty[1], rng, pool, pvar, depth - 1, fresh_tag))
        return inr(rand_term(ty[2], rng, pool, pvar, depth - 1, fresh_tag))
    return pair(rand_term(ty[1], rng, pool, pvar, depth - 1, fresh_tag),
                rand_term(ty[2], rng, pool, pvar, depth - 1, fresh_tag))


def _var(ty, rng, pool, fresh_tag):
    names = pool.setdefault(ty, [])
    if names and rng.random() < 0.5:
        return V(rng.choice(names), ty)
    n = '%s%d' % (fresh_tag, next(_cnt))
    names.append(n)
    return V(n, ty)


def rand_candidate(A, B, rng, nalt=None, mode='mixed', exhaustive=True, fresh=0.5):
    """a single-leaf candidate at {p: A, q: B}: alternatives [+p(pi), -q(t)].
    mode 'rc': an R_c+ split (unlabelled, non-unifiable guards) or a single star;
    mode 'lab': one labelled bundle (guards may overlap);
    mode 'mixed': either."""
    if mode == 'mixed':
        mode = rng.choice(['rc', 'lab'])
    nalt = nalt or rng.randint(1, 3)
    alts = []
    guards = []
    tries = 0
    while len(alts) < nalt and tries < 50:
        tries += 1
        pool = {}
        pi = rand_term(A, rng, pool, pvar=0.45, fresh_tag='g')
        if mode == 'rc' and any(G.unifiable(pi, g) for g in guards):
            continue
        # output: reuse guard variables, or fresh ones with probability `fresh`
        opool = {k: list(v) for k, v in pool.items()} if rng.random() > fresh else {}
        for k, v in pool.items():
            if rng.random() < 0.7:
                opool.setdefault(k, []).extend(v)
        t = rand_term(B, rng, opool, pvar=0.45, fresh_tag='o')
        guards.append(pi)
        alts.append(((+1, 'p', pi), (-1, 'q', t)))
    if exhaustive:
        covered = set()
        for pi in guards:
            covered |= G.inst(pi)
        for c in G.values(A):
            if c not in covered:
                pool = {}
                t = rand_term(B, rng, pool, pvar=0.45, fresh_tag='o')
                alts.append(((+1, 'p', c), (-1, 'q', t)))
                guards.append(c)
    lab = None
    if mode == 'lab' and len(alts) >= 2:
        lab = 'B%d' % next(_cnt)
    return [(st, lab) for st in alts]


def ground_bundle(R, lab=None):
    """the ground labelled bundle of a relation R (set of closed (c, d))."""
    R = sorted(R, key=repr)
    lab = lab if lab is not None else ('G%d' % next(_cnt))
    if len(R) == 1:
        lab = None
    return [(((+1, 'p', c), (-1, 'q', d)), lab) for (c, d) in R]


def rand_point(A, rng, site='p', bundle=0.3):
    pool = {}
    if rng.random() < bundle:
        n = rng.randint(2, 3)
        lab = 'P%d' % next(_cnt)
        return [(((-1, site, rand_term(A, rng, {}, pvar=0.5, fresh_tag='s')),), lab) for _ in range(n)]
    return [(((-1, site, rand_term(A, rng, pool, pvar=0.5, fresh_tag='s')),), None)]


def rand_consumer(B, rng, site='q'):
    """None, a single consumer, an inferred split (non-unifiable guards), or a labelled bundle."""
    k = rng.random()
    if k < 0.15:
        return []
    if k < 0.5:
        return [(((+1, site, rand_term(B, rng, {}, pvar=0.5, fresh_tag='c')),), None)]
    if k < 0.75:
        gs = []
        for _ in range(rng.randint(2, 3)):
            g = rand_term(B, rng, {}, pvar=0.35, fresh_tag='c')
            if all(not G.unifiable(g, h) for h in gs):
                gs.append(g)
        return [(((+1, site, g),), None) for g in gs]
    lab = 'C%d' % next(_cnt)
    return [(((+1, site, rand_term(B, rng, {}, pvar=0.45, fresh_tag='c')),), lab)
            for _ in range(rng.randint(2, 3))]


def rand_test_pq(A, B, rng, relay=0.25, blank=0.3):
    """a typed interface test at {p (-), q (+)} for a single-leaf candidate."""
    T = []
    if rng.random() < relay:
        pool = {}
        s = rand_term(A, rng, pool, pvar=0.5, fresh_tag='r')
        opool = pool if A == B else {}
        t = rand_term(B, rng, opool, pvar=0.5, fresh_tag='r')
        T.append((((-1, 'p', s), (+1, 'q', t)), None))
    else:
        if rng.random() < 0.85:
            T += rand_point(A, rng, 'p')
        T += rand_consumer(B, rng, 'q')
    if rng.random() < blank:
        T.append(((), None))
    return T


def rand_test_q(B, rng, blank=0.3):
    T = rand_consumer(B, rng, 'q')
    if rng.random() < blank:
        T.append(((), None))
    return T
