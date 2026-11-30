# Sanity checks for the hand constructions in the diagonal-obstruction note.
# Pure Python, no imports beyond the standard library.
#
# 1. sigma_k, the finitely patterned "colex successor" on N^k, written as
#    k pattern clauses (first non-zero coordinate among 1..k-1, else the last
#    clause). Check: the orbit of (0,...,0) visits every tuple of N^k with
#    coordinate sum <= D exactly once, shell by shell.
# 2. The explicit fold constellation shape (entry, loop, exit stars at one
#    internal site k : N x C), run by first-order matching on closed values,
#    computes n |-> step^n(c0); exercised on parity (C = N + N) and on the
#    Cantor walk (C = N x N), and on the carried-counter fold for <e, id>.
# 3. The stabilisation lemma for finitely patterned ev : E x N -> 2 (used in
#    the PM remark): for random pattern families, ev(p, n) is constant in n
#    beyond the maximal N-depth of the second components.

from itertools import product
from math import comb
import random

# ---------- 1. sigma_k ----------

def sigma(x):
    k = len(x)
    for j in range(k - 1):          # clause j+1: x_1 = ... = x_j = 0, x_{j+1} = s(y)
        if x[j] > 0:
            y = list(x)
            v = y[j] - 1
            y[j] = 0
            y[0] = v                # (j = 0: y[0] = x_1 - 1)
            y[j + 1] = y[j + 1] + 1
            return tuple(y)
    # last clause: (0, ..., 0, z) |-> (s z, 0, ..., 0)
    return (x[-1] + 1,) + (0,) * (k - 1)

def check_sigma(k, D):
    x = (0,) * k
    seen = set()
    total = comb(D + k, k)          # number of tuples with sum <= D
    for _ in range(total):
        assert x not in seen, ("repeat", k, x)
        assert sum(x) <= D, ("left shells early", k, x)
        seen.add(x)
        x = sigma(x)
    assert sum(x) == D + 1, ("did not reach next shell", k, x)
    expected = {t for t in product(range(D + 1), repeat=k) if sum(t) <= D}
    assert seen == expected, ("missed tuples", k)
    return total

for k in range(1, 6):
    D = {1: 200, 2: 60, 3: 25, 4: 14, 5: 10}[k]
    n = check_sigma(k, D)
    print(f"sigma_{k}: orbit of 0 enumerates all {n} tuples of N^{k} with sum <= {D}, each once")

# ---------- 2. fold constellations by matching ----------
# Values: naturals as ints for N; ('inl', v), ('inr', v); ('pair', a, b); 'star'.
# Patterns: ('var', name), ('zero',), ('suc', pat), ('inl', pat), ('inr', pat),
#           ('pair', pat, pat), ('star',), ('const', value) for closed values.

def match(p, v, env):
    t = p[0]
    if t == 'var':
        if p[1] in env:
            return env[p[1]] == v
        env[p[1]] = v
        return True
    if t == 'zero':
        return v == 0
    if t == 'suc':
        return isinstance(v, int) and v > 0 and match(p[1], v - 1, env)
    if t in ('inl', 'inr'):
        return isinstance(v, tuple) and v[0] == t and match(p[1], v[1], env)
    if t == 'pair':
        return isinstance(v, tuple) and v[0] == 'pair' and match(p[1], v[1], env) and match(p[2], v[2], env)
    if t == 'star':
        return v == 'star'
    if t == 'const':
        return v == p[1]
    raise ValueError(p)

def build(p, env):
    t = p[0]
    if t == 'var':
        return env[p[1]]
    if t == 'zero':
        return 0
    if t == 'suc':
        return build(p[1], env) + 1
    if t in ('inl', 'inr'):
        return (t, build(p[1], env))
    if t == 'pair':
        return ('pair', build(p[1], env), build(p[2], env))
    if t == 'star':
        return 'star'
    if t == 'const':
        return p[1]
    raise ValueError(p)

def run(stars, value, max_steps=10**6):
    """Two-ray stars (head_site, head_pat, tail_site, tail_term); start at 'i', stop at 'o'.
    Deterministic: exactly one head must match at each step (checked)."""
    site = 'i'
    for _ in range(max_steps):
        hits = []
        for (hs, hp, ts, tt) in stars:
            if hs != site:
                continue
            env = {}
            if match(hp, value, env):
                hits.append((ts, tt, env))
        assert len(hits) == 1, ("not exactly one matching head", site, value, len(hits))
        ts, tt, env = hits[0]
        value = build(tt, env)
        site = ts
        if site == 'o':
            return value
    raise RuntimeError("no output")

V = lambda n: ('var', n)
Z = ('zero',)
S = lambda p: ('suc', p)
P = lambda a, b: ('pair', a, b)

def fold(c0, step_clauses):
    """Fold(C, c0, step) at {i : N, o : C; k : N x C}."""
    stars = [('i', V('x'), 'k', P(V('x'), ('const', c0))),       # entry
             ('k', P(Z, V('c')), 'o', V('c'))]                   # exit
    for (pat, out) in step_clauses:                              # loop, one per clause
        stars.append(('k', P(S(V('x')), pat), 'k', P(V('x'), out)))
    return stars

# parity fold: C = N + N, c0 = inl 0, step = [inl m -> inr m | inr m -> inl (s m)]
parity = fold(('inl', 0), [(('inl', V('m')), ('inr', V('m'))),
                           (('inr', V('m')), ('inl', S(V('m'))))])
for n in range(300):
    assert run(parity, n) == (('inl', n // 2) if n % 2 == 0 else ('inr', n // 2))
print("parity fold: n |-> inl(n/2) or inr((n-1)/2) for n < 300 (a bijection N -> N + N)")

# Cantor walk: C = N x N, c0 = (0,0), step = [(s y, z) -> (y, s z) | (0, z) -> (s z, 0)]
cantor = fold(('pair', 0, 0), [(P(S(V('y')), V('z')), P(V('y'), S(V('z')))),
                               (P(Z, V('z')), P(S(V('z')), Z))])
outs = [run(cantor, n) for n in range(comb(40 + 2, 2))]
assert len(set(outs)) == len(outs)
assert set(outs) == {('pair', a, b) for a in range(41) for b in range(41) if a + b <= 40}
print(f"Cantor fold: first {len(outs)} values are exactly the pairs with a + b <= 40, without repetition")

# <e, id_N> as ONE fold with a carried counter: C = (N x N) x N, c0 = ((0,0),0),
# step = sigma_2 x s ; then e = Cantor walk. Check n |-> ((e n), n).
carried = fold(('pair', ('pair', 0, 0), 0),
               [(P(P(S(V('y')), V('z')), V('w')), P(P(V('y'), S(V('z'))), S(V('w')))),
                (P(P(Z, V('z')), V('w')), P(P(S(V('z')), Z), S(V('w'))))])
for n in range(500):
    assert run(carried, n) == ('pair', run(cantor, n), n)
print("carried-counter fold: n |-> pair(e(n), n) with e the Cantor walk, for n < 500")

# Linear copy by recursion: Fold(N x N, (0,0), s x s) computes n |-> (n, n)
copy = fold(('pair', 0, 0), [(P(V('a'), V('b')), P(S(V('a')), S(V('b'))))])
for n in range(300):
    assert run(copy, n) == ('pair', n, n)
print("linear copy: Fold(N x N, (0,0), s x s) computes n |-> pair(n, n) for n < 300")

# ---------- 3. stabilisation for finitely patterned ev : E x N -> 2 ----------
# E = N x N here; patterns pair(P, Q), P a linear pattern of sort N x N, Q of sort N.
# We generate random exhaustive disjoint families by refining splits, then check
# ev(p, n) = ev(p, K) for all n >= K, K = 1 + max depth of the Q's.

random.seed(20261130)

def split_N(depth_cap):
    """A random exhaustive disjoint family of N-patterns: {s^i 0 : i < m} + {s^m y}."""
    m = random.randint(0, depth_cap)
    fam = [('n', i, False) for i in range(m)] + [('n', m, True)]
    return fam

def n_matches(q, n):
    _, c, open_ = q
    return n >= c if open_ else n == c

def random_ev():
    fa, fb, fq = split_N(3), split_N(3), split_N(5)
    clauses = []
    for a in fa:
        for b in fb:
            for q in fq:
                clauses.append(((a, b, q), random.choice('ab')))
    return clauses

def ev(clauses, pa, pb, n):
    hits = [o for ((a, b, q), o) in clauses if n_matches(a, pa) and n_matches(b, pb) and n_matches(q, n)]
    assert len(hits) == 1
    return hits[0]

for trial in range(200):
    cl = random_ev()
    K = 1 + max(q[1] for ((a, b, q), o) in cl)
    for pa in range(8):
        for pb in range(8):
            base = ev(cl, pa, pb, K)
            for n in range(K, K + 30):
                assert ev(cl, pa, pb, n) == base
print("stabilisation: 200 random finitely patterned ev : (N x N) x N -> 2, each ev(p, -) constant from K on")
print("all checks passed")
