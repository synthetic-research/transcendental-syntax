"""VTb c15: the OTHER reading of "R00's located universe": R00's own pole (no case-typed site,
ES2022 duality by unification, AtMostOnePartner, exact class count), constellations located at
{p0, p1, o} (rays only there, either sign, payloads may carry a junk tag h(.) that never unifies
with a closed value, which gives internal links). Closed values a = inl(*), b = inr(*) and
d = pair(d1, d2), as R00 terms. Random search for P with: for all s, t, exactly one d passes the
probe [-p0(s), -p1(t)] + [+o(d)], and c jointly dependent. Brute enumerator VB = 8, overflow = fail."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, A_, B_  # noqa: E402

rng = random.Random(15)
vals = [A_, B_]
d22 = [pair(x, y) for x in vals for y in vals]
names = ['x', 'y', 'u']


def val_pat(depth=1):
    r = rng.random()
    if r < 0.3:
        return V.V(rng.choice(names))
    if r < 0.6:
        return rng.choice(vals)
    return rng.choice([inl(V.V(rng.choice(names))), inr(V.V(rng.choice(names))), inl(STAR), inr(STAR)])


def pat(site):
    r = rng.random()
    if r < 0.2:
        return V.F('h', val_pat())                     # junk tag: an internal link at an interface site
    if site == 'o':
        if r < 0.35:
            return V.V(rng.choice(names))
        return pair(val_pat(), val_pat())
    return val_pat()


def star():
    st = []
    for site, ms in (('p0', +1), ('p1', +1), ('o', -1)):
        if rng.random() < 0.45:
            st.append(ray(ms if rng.random() < 0.8 else -ms, site, pat(site)))
    return st


N = 2500
kinds = {}
joint = []
for it in range(N):
    P = [star() for _ in range(rng.randint(1, 5))]
    if rng.random() < 0.4:
        P.append([])
    tab = {}
    for s in vals:
        for t in vals:
            tab[(s, t)] = [d for d in d22 if V.verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'o', d)]], {},
                                                     method='brute', VB=8, partner='r00', counting='exact')]
    if not all(len(v) == 1 for v in tab.values()):
        continue
    c = {k: v[0] for k, v in tab.items()}
    ds = any(c[(s, t)] != c[(s2, t)] for s in vals for s2 in vals for t in vals)
    dt = any(c[(s, t)] != c[(s, t2)] for s in vals for t in vals for t2 in vals)
    kind = 'joint' if ds and dt else ('s' if ds else ('t' if dt else 'const'))
    kinds[kind] = kinds.get(kind, 0) + 1
    if kind == 'joint':
        joint.append(P)
print('%d random located R00 constellations: functional on the probes by dependence: %s' % (N, kinds))
for P in joint[:3]:
    print('  JOINT:', V.cstr(P))
