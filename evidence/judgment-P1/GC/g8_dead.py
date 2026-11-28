"""GC g8 (gate C5, side result): the partiality obstruction and a repair.
Under Ex_sl the closure principle fails exactly at points meeting no guard (an unrealisable cut
component disappears, freeing the test's linked vertices).  Repair tested here: execute an
unrealisable component to a DEAD constellation with the same free ports, written in ordinary
syntax with one unsolvable link at a fresh internal typed site k:
      [ free ports with fresh variables, +k(a) ] + [ -k(b) ].
Checks, on gcx and vtbnd: (i) the dead constellation's component is never realisable;
(ii) with Ex_sl^dead the closure principle holds at every point of random PARTIAL candidates,
including points meeting no guard; (iii) composition of partial candidates with Ex_sl^dead is
relational composition, the empty relation being the dead arrow.  Evidence only."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import bridge as BR
from gcx import V, A_, B_, TWO, THREE, T22, ONE, SUM

_k = [0]


def dead(ports, TY):
    """dead constellation with the given free ports [(site, sign)], and its internal site."""
    _k[0] += 1
    k = 'k%d' % _k[0]
    TY[k] = TWO
    rays = [(sign, site, V('dv%d_%d' % (_k[0], i), TY[site])) for i, (site, sign) in enumerate(ports)]
    return [(tuple(rays) + ((+1, k, A_),), None), (((-1, k, B_),), None)]


def ex_dead(parts, TY, cut_sites):
    out, info = G.ex_sl(parts, TY, cut_sites=cut_sites)
    if out:
        return out
    # the (single, tree) component was unrealisable: its free ports
    U = G.Union(parts, TY)
    assert U.build()
    free = []
    for v, (idx, ports) in U.vertices.items():
        for p in ports:
            if not U.partner[(v, p)] and p[0] not in cut_sites:
                free.append((p[0], p[1]))
    return dead(free, TY)


dis = [0]


def verd(M, T, TY):
    g = G.verdict(M, T, TY)
    w, _ = BR.wverdict(M, T, TY)
    if g != w:
        dis[0] += 1
        print('EXECUTOR DISAGREEMENT', G.cstr(M), '|', G.cstr(T), g, w)
    return g


rng = random.Random(8)
TYS = [TWO, THREE, T22, SUM(ONE, TWO)]
# (i)
TY = {'q': TWO}
D = dead([('q', -1)], TY)
cnt = [0, 0]
for _ in range(200):
    T = R.rand_test_q(TWO, rng)
    blanks = sum(1 for st, _ in T if len(st) == 0)
    v_ = verd(D, T, dict(TY))
    cnt[0] += 1
    cnt[1] += (v_ == (blanks == 1))       # the dead component counts 0, each blank star 1
print('(i) dead point at {q}: verdict = [T has exactly one blank star] in %d / %d tests' % (cnt[1], cnt[0]))

# (ii)
tab = {}
for k in range(200):
    A, B = rng.choice(TYS), rng.choice(TYS)
    f = R.rand_candidate(A, B, rng, mode='mixed', exhaustive=False)
    for _ in range(3):
        a = R.rand_point(A, rng, site='pt', bundle=0.3)
        met = sum(1 for st, _ in f if any(G.unifiable([r[2] for r in st if r[1] == 'p'][0], s[0][2]) for s, _ in a))
        z = V('zz%d' % k, A)
        K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
        TYa = {'pt': A, 'p': A, 'q': B}
        res = ex_dead([(a, 'a'), (K, 'K'), (f, 'f')], TYa, ('pt', 'p'))
        plain_sl, _ = G.ex_sl([(a, 'a'), (K, 'K'), (f, 'f')], TYa, cut_sites=('pt', 'p'))
        for _ in range(5):
            T = R.rand_test_q(B, rng)
            left = verd(f, a + K + T, dict(TYa))
            TYr = {kk: t for kk, t in TYa.items() if kk.startswith('k') or kk == 'q'}
            right = verd(res, T, TYr)
            right_sl = verd(plain_sl, T, {'q': B})
            key = '0 guards' if met == 0 else '>=1 guard'
            c = tab.setdefault(key, [0, 0, 0])
            c[0] += 1
            c[1] += (left != right)
            c[2] += (left != right_sl)
print('(ii) partial candidates, closure principle [tests, disagreements with Ex_sl^dead, with Ex_sl]:', tab)

# (iii)
import relmodel as RM
ok = n = empty = 0
for k in range(150):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    f = R.rand_candidate(A, B, rng, mode='mixed', exhaustive=False, nalt=1)
    g = R.rand_candidate(B, C, rng, mode='mixed', exhaustive=False, nalt=1)
    fr = G.relabel_sites(f, {'q': 'c'})
    gr = G.relabel_sites(g, {'p': 'd'})
    z = V('zc%d' % k, B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TYc = {'p': A, 'c': B, 'd': B, 'q': C}
    res = ex_dead([(fr, 'f'), (K, 'K'), (gr, 'g')], TYc, ('c', 'd'))
    Rfg = RM.compose(BR.rel_str(G.arrow_rel(g, B, C)), BR.rel_str(G.arrow_rel(f, A, B)))
    TYo = {kk: t for kk, t in TYc.items() if kk in ('p', 'q') or kk.startswith('k')}
    # the relation realised by res, read off by closed probes
    seen = set()
    for c in G.values(A):
        for d in G.values(C):
            if verd(res, [(((-1, 'p', c),), None), (((+1, 'q', d),), None)], dict(TYo)):
                seen.add((BR.vstr(c), BR.vstr(d)))
    n += 1
    ok += (frozenset(seen) == Rfg)
    empty += (not Rfg)
print('(iii) partial composites read off by closed probes = relational composite: %d / %d (empty relations: %d)' % (ok, n, empty))
print('executor disagreements:', dis[0])
