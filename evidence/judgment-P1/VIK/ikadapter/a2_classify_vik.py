"""a2: gate A2 (J1.6 in R_c+): arrows N -> B up to equality.  Evidence only; bounds printed.

(1) Exact enumeration (no executor): every set of <= 4 pairwise non-unifiable N-patterns from
    {s^n(0) : n <= 5} u {s^n(y) : n <= 5} is tested for exhaustiveness on all of N (decided exactly
    from the instance sets {n} and [n, oo)).  Prediction (Lemma N1): exhaustive iff the set is
    split_k = {s^i(0) : i < k} u {s^k(y)}.
(2) Separation on both executors, for N -> 2, N -> N, N -> NxN, N -> N+N:
    (a) same function, different presentations (eta-refinements of the tail, and of a head value):
        random batteries of typed interface tests; prediction: no decided separation;
    (b) different functions: prediction: the graph probe at a differing argument separates.
(3) The tail law: on a window [0, 60], every random presentation's function is eventually constant or
    (into N) eventually n + d, from the last guard constant on.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib_vik import *  # noqa: F401,F403

T0 = time.time()
rng = random.Random(7)
N = NAT
y = var('y', N)

# (1) ------------------------------------------------------------------------------------
pool = [num(n) for n in range(6)] + [S(y, n) for n in range(6)]


def inst(p):
    k, u = 0, p
    while u[0] == 'f' and u[1] == 's':
        k, u = k + 1, u[2][0]
    return ('fin', k) if u == Z else ('up', k)


def covers(G):
    ins = [inst(p) for p in G]
    ups = [k for t, k in ins if t == 'up']
    if not ups:
        return False
    m = min(ups)
    fins = {k for t, k in ins if t == 'fin'}
    return all(k in fins for k in range(m))


def is_split(G):
    ins = sorted(inst(p) for p in G)
    ups = [k for t, k in ins if t == 'up']
    if len(ups) != 1:
        return False
    k = ups[0]
    return sorted(k2 for t, k2 in ins if t == 'fin') == list(range(k))


n_sets = n_exh = n_mism = 0
for r in range(1, 5):
    for G in itertools.combinations(pool, r):
        if any(unifiable(a, b) for a, b in itertools.combinations(G, 2)):
            continue
        n_sets += 1
        e = covers(G)
        n_exh += e
        if e != is_split(G):
            n_mism += 1
            print('  MISMATCH', [ts(p) for p in G])
print('(1) pairwise non-unifiable pattern sets (size <= 4, constants <= 5): %d; exhaustive: %d; '
      'exhaustive but not a split_k, or conversely: %d' % (n_sets, n_exh, n_mism))

# (2) ------------------------------------------------------------------------------------


def split_arrow(k, head, tail):
    """[s^i(0) -> head[i] (i < k)] + [s^k(x) -> tail(x)]"""
    x = var('x', N)
    return [(num(i), head[i]) for i in range(k)] + [(S(x, k), tail(x))]


def refine_tail(f, extra=1):
    """eta-refine the variable guard s^k(x) of a split_k presentation to depth k + extra."""
    out = []
    for g, t in f:
        vs = tvars(g)
        if not vs:
            out.append((g, t))
            continue
        (n, s), = vs.items()
        x2 = var(n + 'r', N)
        for j in range(extra):
            out.append((subst(g, {n: num(j)}), subst(t, {n: num(j)})))
        out.append((subst(g, {n: S(x2, extra)}), subst(t, {n: S(x2, extra)})))
    return out


def rand_N_arrow(B, rng):
    k = rng.randint(0, 3)
    head = [rng.choice(values(B, 3)) for _ in range(k)]
    p = parse(B)
    if p == 'N':
        tails = [lambda x, j=j: S(x, j) for j in range(3)] + [lambda x, c=c: num(c) for c in range(3)]
    elif B == PROD(N, N):
        tails = [lambda x: PAIR(x, x), lambda x: PAIR(S(x), x), lambda x: PAIR(num(1), S(x, 2)),
                 lambda x: PAIR(num(0), num(2))]
    elif B == SUM(N, N):
        tails = [lambda x: INL(x), lambda x: INR(S(x)), lambda x: INL(num(3))]
    else:
        tails = [lambda x, c=c: c for c in values(B, 0)]
    return split_arrow(k, head, rng.choice(tails))


VB, K = 8, 3
TARGETS = [TWO, N, PROD(N, N), SUM(N, N)]
same = dict(pairs=0, tests=0, sep=0, undecided=0, disagree=0)
diff = dict(pairs=0, probe_sep=0, notsep=0)
for B in TARGETS:
    TY = {'i': N, 'o': B}
    for _ in range(8):
        f = rand_N_arrow(B, rng)
        g = refine_tail(f, rng.randint(1, 2))
        # also refine a head value away and back: refine the whole presentation once more
        if rng.random() < 0.5:
            g = refine_tail(g, 1)
        assert all(fun(f, c) == fun(g, c) for c in values(N, 12))
        same['pairs'] += 1
        for T in battery(N, B, rng, n=40, d=3):
            a1_, b1_, ag1 = both(arrow(f), T, TY, VB, K)
            a2_, b2_, ag2 = both(arrow(g), T, TY, VB, K)
            same['tests'] += 1
            if 'DISAGREE' in (ag1, ag2):
                same['disagree'] += 1
            if ag1 is None or ag2 is None or 'DISAGREE' in (ag1, ag2):
                same['undecided'] += 1
                continue
            if ag1 != ag2:
                same['sep'] += 1
                print('  SEPARATED same function:', arrow_str(f), '|', arrow_str(g), vh.cstr(T))
    for _ in range(8):
        f, g = rand_N_arrow(B, rng), rand_N_arrow(B, rng)
        dif = [c for c in values(N, 12) if fun(f, c) != fun(g, c)]
        if not dif:
            continue
        diff['pairs'] += 1
        c = dif[0]
        T = point(c) + consumers([fun(f, c)])
        a1_, b1_, ag1 = both(arrow(f), T, TY, VB, K)
        a2_, b2_, ag2 = both(arrow(g), T, TY, VB, K)
        if ag1 == 'pass' and ag2 == 'fail':
            diff['probe_sep'] += 1
        else:
            diff['notsep'] += 1
            print('  NOT SEPARATED', arrow_str(f), '|', arrow_str(g), ts(c), ag1, ag2)
print('(2a) same function, different presentations: %s' % same)
print('(2b) different functions, graph probe at the first differing argument: %s' % diff)

# (3) ------------------------------------------------------------------------------------
bad = 0
ntot = 0
for _ in range(300):
    B = rng.choice([TWO, N])
    f = random_arrow(N, B, rng, steps=rng.randint(1, 5), nat_depth=2)
    vals = [fun(f, num(n)) for n in range(61)]
    # last constant in the guards
    kmax = 0
    for g, _ in f:
        k, u = 0, g
        while u[0] == 'f' and u[1] == 's':
            k, u = k + 1, u[2][0]
        kmax = max(kmax, k + 1)
    tail = vals[kmax:]
    ntot += 1
    if B == TWO:
        ok = len(set(map(repr, tail))) == 1
    else:
        nums = []
        for t in tail:
            k, u = 0, t
            while u[0] == 'f' and u[1] == 's':
                k, u = k + 1, u[2][0]
            nums.append(k)
        ok = len(set(nums)) == 1 or len({nums[i] - (i + kmax) for i in range(len(nums))}) == 1
    if not ok:
        bad += 1
        print('  TAIL LAW FAILS', arrow_str(f))
print('(3) random presentations N -> 2 and N -> N (case trees, <= 5 refinement steps): %d, '
      'tail law violated on [0, 60]: %d' % (ntot, bad))
print('bounds: E1 VB %d, E2 K %d; batteries of 40 tests (graph probes, probe+blank, point+co-point, '
      'random typed interface tests with two-ray stars); numerals <= 3 in tests' % (VB, K))
print('time %.1fs' % (time.time() - T0))
