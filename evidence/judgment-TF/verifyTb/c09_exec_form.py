"""VTb c09: R8's execution form, and pack.
(1) pack = [+p0(x), +p1(y), -o(pair(x,y))] against the sequent tests of |- (2 par 2)^perp, 2x2
    (typed par-points x co-points), and its execution against a closed par-point.
(2) Random constellations WITHOUT internal links (rays at p0, p1, o only, either sign; several
    stars per site allowed, since execution has no partner condition): for each closed (s,t),
    Ex(pi + K + P) under ES2022's duality, with K relaying c0 -> p0 and c1 -> p1. Is it ~=c a closed
    point [-o(e)] (decided against a battery at {o})? If so for every (s,t), how does e depend on
    (s,t)?
(3) The coordinator's constellation: its execution against a closed par-point."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD, A_, B_, T22  # noqa: E402

vals2 = V.values(TWO)
vals22 = V.values(T22)
TYo = {'o': T22}


def battery():
    T = [[], [[ray(+1, 'o', R.fv(T22, 'e'))]], [[]]]
    for c in vals22:
        T.append([[ray(+1, 'o', c)]])
        T.append([[ray(+1, 'o', c)], []])
    T.append([[ray(+1, 'o', c)] for c in vals22])
    return T


BAT = battery()
POINT_PROFILE = {}
for e in vals22:
    POINT_PROFILE[tuple(V.verdict([[ray(-1, 'o', e)]], T, TYo) for T in BAT)] = e


def par_exec(P, s, t, VB=9):
    z0, z1 = R.fv(TWO, 'z'), R.fv(TWO, 'z')
    X = [[ray(-1, 'c0', s), ray(-1, 'c1', t)], [ray(+1, 'c0', z0), ray(-1, 'p0', z0)],
         [ray(+1, 'c1', z1), ray(-1, 'p1', z1)]] + [list(st) for st in P]
    stars, ovf, n = V.execute(X, VB=VB)
    return stars, ovf


x, y = R.fv(TWO, 'x'), R.fv(TWO, 'y')
pack = [[ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'o', pair(x, y))]]
TYs = {'p0': TWO, 'p1': TWO, 'o': T22}
pts = [(s, t) for s in vals2 + [R.fv(TWO, 'g')] for t in vals2 + [R.fv(TWO, 'h')]]
cops = [[], [[ray(+1, 'o', R.fv(T22, 'e'))]], [[ray(+1, 'o', c)] for c in vals22]]
seq = [[[ray(-1, 'p0', s), ray(-1, 'p1', t)]] + C for (s, t) in pts for C in cops]
res = [V.verdict(pack, T, TYs, detail=True) for T in seq]
print('(1) pack passes %d of %d sequent tests; e.g. %s' % (sum(r for r, _ in res), len(seq), res[1][1]))
stars, ovf = par_exec(pack, A_, B_)
print('    Ex(pi(a,b) + K + pack): %d stars within VB 9, overflow %s' % (len(stars), ovf))

rng = random.Random(9)


def rterm(ty, names, depth=2):
    if rng.random() < 0.4 or depth == 0:
        if rng.random() < 0.55:
            return V.V(rng.choice(names) + V.tyname(ty).replace('(', '').replace(')', ''), ty)
        return rng.choice(V.values(ty))
    if ty == ONE:
        return STAR
    if ty[0] == '+':
        return inl(rterm(ty[1], names, depth - 1)) if rng.random() < 0.5 else inr(rterm(ty[2], names, depth - 1))
    return pair(rterm(ty[1], names, depth - 1), rterm(ty[2], names, depth - 1))


def rstar():
    st = []
    for site, ty, msign in (('p0', TWO, +1), ('p1', TWO, +1), ('o', T22, -1)):
        r = rng.random()
        if r < 0.5:
            st.append(ray(msign, site, rterm(ty, ['u', 'v'])))
        elif r < 0.56:
            st.append(ray(-msign, site, rterm(ty, ['u', 'v'])))
    if rng.random() < 0.15 and st and st[0][2] == 'p0':
        st.append(ray(+1, 'p0', rterm(TWO, ['u', 'v'])))
    return st


N = 4000
kinds = {}
nonpoint = 0
for it in range(N):
    P = [rstar() for _ in range(rng.randint(1, 4))]
    if not V.typed(P, TYs):
        continue
    # no internal links: no two rays of P are dual under D
    Pm = V.partner_map(P, {}, 'D')
    if any(Pm.values()):
        continue
    c = {}
    ok = True
    for s in vals2:
        for t in vals2:
            stars, ovf = par_exec(P, s, t)
            if ovf:
                ok = False
                break
            prof = tuple(V.verdict(stars, T, TYo) for T in BAT)
            if prof not in POINT_PROFILE:
                ok = False
                break
            c[(s, t)] = POINT_PROFILE[prof]
        if not ok:
            break
    if not ok:
        nonpoint += 1
        continue
    dep_s = any(c[(s, t)] != c[(s2, t)] for s in vals2 for s2 in vals2 for t in vals2)
    dep_t = any(c[(s, t)] != c[(s, t2)] for s in vals2 for t in vals2 for t2 in vals2)
    kind = 'joint' if dep_s and dep_t else ('s' if dep_s else ('t' if dep_t else 'const'))
    kinds[kind] = kinds.get(kind, 0) + 1
    if kind == 'joint':
        print('   JOINT:', V.cstr(P))
print('(2) %d random constellations without internal links: execution not ~=c a closed point at some (s,t): %d; '
      'point-valued by dependence: %s' % (N, nonpoint, kinds))

TYk = {'p0': TWO, 'p1': TWO, 'o': T22, 'k': PRD(T22, T22)}
u, v = R.fv(TWO, 'u'), R.fv(TWO, 'v')
w = R.fv(T22, 'w')
Y = [ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'o', pair(u, v)), ray(-1, 'k', pair(pair(x, u), pair(y, v)))]
guards = [pair(pair(A_, B_), w), pair(pair(B_, A_), w)] + \
    [pair(pair(c, c), pair(e, e2)) for c in (A_, B_) for e, e2 in ((A_, B_), (B_, A_))]
Pc = [Y] + [[ray(+1, 'k', g)] for g in guards] + [[]]
stars, ovf = par_exec(Pc, A_, B_)
print('(3) coordinator\'s P: Ex(pi(a,b) + K + P) has %d stars within VB 9, overflow %s' % (len(stars), ovf))
