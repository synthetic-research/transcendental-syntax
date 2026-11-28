"""VTb c03: R8 with internal sites. Random constellations built around the negative mechanism
(a relay star Y with an internal case-typed site k, partial splits at k, trees through k, blank
stars), on my cover counter (K = 2 sheets). For each P: is it functional on the probes (exactly one
d per (s,t)), how does c depend on (s,t), and does P pass [-p0(s),-p1(t)] + eps for all (s,t)?
Prediction (coordinator's corrected form): no functional P that passes the eps tests is jointly
dependent; without the eps hypothesis, jointly dependent ones exist."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, T22, PRD  # noqa: E402

rng = random.Random(20261127)
vals2 = V.values(TWO)
vals22 = V.values(T22)


def var(n, ty):
    return V.V(n, ty)


def rnd_pattern(ty, names, depth=2):
    r = rng.random()
    if depth == 0 or r < 0.3:
        if rng.random() < 0.6:
            return var(rng.choice(names) + V.tyname(ty).replace('(', '').replace(')', ''), ty)
        return rng.choice(V.values(ty))
    if ty == ONE:
        return STAR
    if ty[0] == '+':
        return inl(rnd_pattern(ty[1], names, depth - 1)) if rng.random() < 0.5 else \
            inr(rnd_pattern(ty[2], names, depth - 1))
    return pair(rnd_pattern(ty[1], names, depth - 1), rnd_pattern(ty[2], names, depth - 1))


def disjoint_family(ty, n):
    """up to n pairwise non-unifiable patterns of sort ty (random, from closed values and a few
    refinements)."""
    pool = list(V.values(ty))
    rng.shuffle(pool)
    fam = []
    for _ in range(3 * n):
        cand = rnd_pattern(ty, ['g'], depth=3) if rng.random() < 0.5 else rng.choice(pool)
        cand = V.subst(cand, {})
        if all(not V.unifiable(cand, f) for f in fam):
            fam.append(cand)
        if len(fam) >= n:
            break
    return fam


KT = PRD(T22, T22)


def build():
    x, y, u, v = var('x', TWO), var('y', TWO), var('u', TWO), var('v', TWO)
    shape = rng.random()
    P = []
    TY = {'p0': TWO, 'p1': TWO, 'o': T22}
    if shape < 0.5:
        # one relay star (cycle with the par-point), internal site k of sort (2x2)x(2x2)
        TY['k'] = KT
        out = pair(u, v) if rng.random() < 0.8 else rnd_pattern(T22, ['u', 'v'])
        kp = rng.choice([pair(pair(x, u), pair(y, v)), pair(pair(x, y), pair(u, v)),
                         pair(pair(x, u), pair(x, v)), pair(pair(u, x), pair(v, y))])
        Y = [ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'o', out), ray(-1, 'k', kp)]
        P.append(Y)
        fam = disjoint_family(KT, rng.randint(1, 12))
        P += [[ray(+1, 'k', g)] for g in fam]
    else:
        # a tree through two internal sites k0, k1 (no cycle with the par-point)
        TY['k0'] = TWO
        TY['k1'] = TWO
        P.append([ray(+1, 'p0', x), ray(-1, 'k0', x)])
        P.append([ray(+1, 'p1', y), ray(-1, 'k1', y)])
        if rng.random() < 0.5:
            P.append([ray(+1, 'k0', var('z', TWO)), ray(+1, 'k1', var('z2', TWO)),
                      ray(-1, 'o', pair(var('z', TWO), var('z2', TWO)))])
        else:
            fam = disjoint_family(TWO, 2)
            P += [[ray(+1, 'k0', g), ray(-1, 'o', pair(g if g[0] != 'V' else u, rnd_pattern(TWO, ['u'])))]
                  for g in fam]
            P.append([ray(+1, 'k1', var('z2', TWO))])
    if rng.random() < 0.6:
        P.append([])
    return P, TY


def probe(s, t, cons):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]] + cons


N = 3000
stats = {}
joint_eps = []
joint_noeps = []
for it in range(N):
    P, TY = build()
    if not V.typed(P, TY):
        continue
    table = {}
    for s in vals2:
        for t in vals2:
            table[(s, t)] = [d for d in vals22
                             if V.verdict(P, probe(s, t, [[ray(+1, 'o', d)]]), TY, K=2)]
    if not all(len(v) == 1 for v in table.values()):
        continue
    c = {k: v[0] for k, v in table.items()}
    dep_s = any(c[(s, t)] != c[(s2, t)] for s in vals2 for s2 in vals2 for t in vals2)
    dep_t = any(c[(s, t)] != c[(s, t2)] for s in vals2 for t in vals2 for t2 in vals2)
    kind = 'joint' if dep_s and dep_t else ('s' if dep_s else ('t' if dep_t else 'const'))
    eps = all(V.verdict(P, probe(s, t, [[ray(+1, 'o', var('e', T22))]]), TY, K=2)
              for s in vals2 for t in vals2)
    stats[(kind, eps)] = stats.get((kind, eps), 0) + 1
    if kind == 'joint':
        (joint_eps if eps else joint_noeps).append((P, c))
print('functional constellations by (dependence, passes all eps tests):')
for k in sorted(stats):
    print('  ', k, stats[k])
print('jointly dependent AND eps-passing:', len(joint_eps))
for P, c in joint_noeps[:2]:
    print('  example without eps:', V.cstr(P))
    print('     c =', {(V.tstr(a), V.tstr(b)): V.tstr(d) for (a, b), d in c.items()})
for P, c in joint_eps[:3]:
    print('  COUNTEREXAMPLE TO THE CORRECTED FORM:', V.cstr(P))
