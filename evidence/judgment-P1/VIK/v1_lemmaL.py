"""v1: Lemma L (no pattern of a finite exhaustive disjoint family repeats a variable of infinite
sort) and Lemma N1, by EXACT search.

Exactness rests on VIK's compression lemma: if every numeral constant and every offset s^a(.)
in a pattern family is < C, then membership of a closed value in any pattern of the family
depends only on atomic facts x_i = c, x_i >= a, x_i - x_j = e with |c|, |a|, |e| < C; compressing
every gap >= C between consecutive sorted N-coordinates (with 0 as anchor) to exactly C keeps all
of them, and lands in numerals <= d*C (d = number of N positions).  Hence coverage AND pairwise
disjointness of the family over V_s are decided on the window of numerals <= d*C.  Part (0)
re-checks the lemma itself against a larger window on random families.

An exact-cover search (Algorithm X on bitsets) over the window then lists exactly the
exhaustive disjoint families drawn from a pool; for every pattern of the pool that repeats a
variable of infinite sort we ask whether ANY exhaustive disjoint family contains it."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from vikx import *

t0 = time.time()


def infinite_repeat(p):
    occ = var_occ(p)
    cnt = {}
    for n, s in occ:
        cnt[(n, s)] = cnt.get((n, s), 0) + 1
    return any(c >= 2 and not finite_sort(s) for (n, s), c in cnt.items())


def dedup(pool):
    out, seen = [], set()
    for p in pool:
        k = canon_term(p, {})
        if k not in seen:
            seen.add(k)
            out.append(p)
    return out


class Cover:
    def __init__(self, pool, s, W=None):
        self.pool = pool
        self.W = exact_window(pool, s) if W is None else W
        self.pts = values(s, self.W)
        self.masks = []
        for p in pool:
            m = 0
            for k, c in enumerate(self.pts):
                if match(p, c) is not None:
                    m |= 1 << k
            self.masks.append(m)
        self.full = (1 << len(self.pts)) - 1
        self.by_pt = [[j for j, m in enumerate(self.masks) if m >> k & 1] for k in range(len(self.pts))]
        self.nodes = 0

    def solve(self, start_mask=0, first_only=True, cap=10 ** 6):
        sols = []
        unc0 = self.full & ~start_mask

        def rec(unc, chosen):
            self.nodes += 1
            if unc == 0:
                sols.append(list(chosen))
                return first_only or len(sols) >= cap
            covered = self.full & ~unc
            best, bc = None, None
            u = unc
            while u:
                low = u & -u
                k = low.bit_length() - 1
                u ^= low
                cand = [j for j in self.by_pt[k] if self.masks[j] & covered == 0 and self.masks[j] & ~unc == 0]
                if best is None or len(cand) < len(bc):
                    best, bc = k, cand
                    if not cand:
                        return False
            for j in bc:
                chosen.append(j)
                if rec(unc & ~self.masks[j], chosen):
                    return True
                chosen.pop()
            return False
        rec(unc0, [])
        return sols


def run_pool(name, s, pool, count_linear=True):
    pool = dedup(pool)
    cv = Cover(pool, s)
    nonlin = [j for j, p in enumerate(pool) if infinite_repeat(p)]
    found = []
    for j in nonlin:
        sols = cv.solve(start_mask=cv.masks[j], first_only=True)
        if sols:
            found.append((j, sols[0]))
    # control: some exhaustive family exists among the linear patterns of the pool
    lin_sol = cv.solve(first_only=True)
    print('%-34s sort %-14s pool %4d (non-linear inf-repeat %3d)  window <= %d (%d values)  '
          'families containing a non-linear pattern: %d   control family found: %s   nodes %d'
          % (name, sstr(s), len(pool), len(nonlin), cv.W, len(cv.pts), len(found),
             'yes' if lin_sol else 'NO', cv.nodes))
    for j, sol in found[:3]:
        print('   COUNTEREXAMPLE:', [tstr(pool[k]) for k in [j] + sol])
    return len(found)


def nat_terms(vs, cmax, vmax):
    out = [num(c) for c in range(cmax + 1)]
    for v in vs:
        out += [S(v, a) for a in range(vmax + 1)]
    return out


x, y, z = V('x', NAT), V('y', NAT), V('z', NAT)
N2 = Prod(NAT, NAT)

# ------------------------------------------------------------------ (0) the compression lemma
print('== (0) compression lemma: coverage on the exact window vs a larger window')
rng = random.Random(7)
agree = dis = 0
sorts0 = [N2, Prod(NAT, Prod(NAT, NAT)), Prod(Sum(NAT, NAT), NAT), Prod(NAT, Prod(TWO, NAT))]
for trial in range(400):
    s = rng.choice(sorts0)
    from vikgen import random_term, Fresh
    fr = Fresh('r')
    fam = []
    for _ in range(rng.randint(1, 5)):
        pool = {NAT: [fr(NAT), fr(NAT)], s: [fr(s)]}
        pool[NAT].append(pool[NAT][0])
        fam.append(random_term(s, pool, rng, depth=2, pvar=0.15))
    W = exact_window(fam, s)
    a = covers(fam, s, W)[0]
    b = covers(fam, s, W + 4)[0]
    # disjointness: unification vs window
    for p, q in itertools.combinations(fam, 2):
        u = unifiable(p, q)
        w = any(match(p, c) is not None and match(q, c) is not None for c in values(s, W))
        if u != w:
            dis += 1
    agree += (a == b)
print('  400 random families: coverage agrees on W and W+4 in %d; unifiable <-> common instance '
      'in the window: %d disagreements' % (agree, dis))

# ------------------------------------------------------------------ (1) Lemma N1 and IK's a2 (1)
print('== (1) Lemma N1, and IK a2 (1): sets of <= 4 pairwise non-unifiable patterns from {s^n(0), s^n(y) : n <= 5}')
pool = [num(n) for n in range(6)] + [S(y, n) for n in range(6)]
nsets = nexh = 0
exh = []
for r in range(1, 5):
    for fam in itertools.combinations(pool, r):
        if all(not unifiable(a, b) for a, b in itertools.combinations(fam, 2)):
            nsets += 1
            if covers(list(fam), NAT)[0]:
                nexh += 1
                exh.append(sorted(tstr(p) for p in fam))
print('  pairwise non-unifiable sets: %d; exhaustive: %d: %s' % (nsets, nexh, exh))
# all families (any size) from a larger pool: exhaustive ones are exactly split_k
pool = [num(n) for n in range(5)] + [S(y, n) for n in range(5)]
cv = Cover(pool, NAT)
sols = cv.solve(first_only=False)
print('  all exhaustive disjoint families from {s^n(0), s^n(y): n<=4} (exact cover, window %d): %d: %s'
      % (cv.W, len(sols), [sorted(tstr(pool[j]) for j in sol) for sol in sols]))

# ------------------------------------------------------------------ (2) Lemma L hunts
print('== (2) Lemma L: exact search for exhaustive disjoint families containing an inf-repeat pattern')
total = 0
# N x N
T = nat_terms([x, y], 2, 2)
pool = [PAIR(p, q) for p in T for q in T] + [V('w', N2)]
total += run_pool('N x N, consts/offsets <= 2', N2, pool)
T = nat_terms([x, y], 3, 3)
pool = [PAIR(p, q) for p in T for q in T] + [V('w', N2)]
total += run_pool('N x N, consts/offsets <= 3', N2, pool)
# N x (N x N)
N3 = Prod(NAT, N2)
T = nat_terms([x, y, z], 1, 1)
pool = [PAIR(p, PAIR(q, r)) for p in T for q in T for r in T]
pool += [PAIR(p, V('w', N2)) for p in T] + [V('u', N3)]
total += run_pool('N x (N x N), <= 1', N3, pool)
# (N + N) x N
SN = Sum(NAT, NAT)
T = nat_terms([x, y], 2, 2)
pool = [PAIR(INL(p), q) for p in T for q in T] + [PAIR(INR(p), q) for p in T for q in T]
pool += [PAIR(V('u', SN), q) for q in T] + [PAIR(V('u', SN), V('u2', NAT))]
total += run_pool('(N + N) x N, <= 2', Prod(SN, NAT), pool)
# N x (2 x N) and (N x 2) x N
T = nat_terms([x, y], 2, 2)
cs = [A_, B_, V('c', TWO)]
pool = [PAIR(p, PAIR(c, q)) for p in T for c in cs for q in T] + [PAIR(p, V('v', Prod(TWO, NAT))) for p in T]
total += run_pool('N x (2 x N), <= 2', Prod(NAT, Prod(TWO, NAT)), pool)
pool = [PAIR(PAIR(p, c), q) for p in T for c in cs for q in T] + [PAIR(V('v', Prod(NAT, TWO)), q) for q in T]
total += run_pool('(N x 2) x N, <= 2', Prod(Prod(NAT, TWO), NAT), pool)
# repeated compound variables: (N + 1) x (N + 1)
N1s = Sum(NAT, ONE)
T1 = [INL(t) for t in nat_terms([x, y], 2, 2)] + [INR(STAR), V('u', N1s), V('u2', N1s)]
pool = [PAIR(p, q) for p in T1 for q in T1]
total += run_pool('(N + 1) x (N + 1), <= 2', Prod(N1s, N1s), pool)
# nested: N + (N x N), and (N x N) x 2 with sharing across the finite component
T = nat_terms([x, y], 2, 2)
pool = [INL(t) for t in T] + [INR(PAIR(p, q)) for p in T for q in T] + [INL(V('a1', NAT)), INR(V('b1', N2)), V('u', Sum(NAT, N2))]
total += run_pool('N + (N x N), <= 2', Sum(NAT, N2), pool)
cvar = V('c', TWO)
pool = [PAIR(PAIR(p, q), c) for p in T for q in T for c in [A_, B_, cvar]] + [PAIR(V('w', N2), c) for c in [A_, B_, cvar]]
pool += [PAIR(PAIR(p, q), cvar) for p in T for q in T]
total += run_pool('(N x N) x 2, <= 2', Prod(N2, TWO), pool)
# finite repeats are allowed: (2 x 2) x N with pair(pair(c, c), n)
pool = [PAIR(PAIR(c1, c2), q) for c1 in cs for c2 in cs for q in nat_terms([x], 1, 1)]
pool = dedup(pool)
cvf = Cover(pool, Prod(Prod(TWO, TWO), NAT))
fin_rep = [j for j, p in enumerate(pool) if len(var_occ(p)) > len(tvars(p)) and not infinite_repeat(p)]
ok_fin = sum(1 for j in fin_rep if cvf.solve(start_mask=cvf.masks[j]))
print('  control: (2 x 2) x N, patterns repeating a FINITE-sort variable that occur in some exhaustive family: %d of %d'
      % (ok_fin, len(fin_rep)))
print('total families containing an inf-repeat pattern: %d' % total)
print('time %.1fs' % (time.time() - t0))
