"""VTa v1: hunt for co-points outside TFa's list (claim 1), with my executor vta.py.

At the own location L = {o} of a generated type s, in the typed universe with nested sorts:
  * exhaustive families of typed tests (every multiset of stars up to a size bound, stars with
    0-2 site rays of either sign, payloads from T_s with every sharing pattern inside a star,
    pads of three kinds, blank and pad-only stars);
  * a targeted mutation hunt from the listed co-points (add pads, add a ray of either sign to one
    alternative, add a blank or pad-only star, merge two alternatives, replace a guard by an
    overlapping non-linear one, duplicate a guard);
  * random tests.
For every test: does every CLOSED point pass it (Bas^perp)? does every typed point pass it (T^perp)?
is it in TFa's list (empty; total single consumer; exhaustive disjoint split; up to pads)?
Mismatches between the three are printed. Bounds are printed with each family.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, verdict, unifiable, cstr, typed)

SITE = 'o'
PADS = [None, pad(LCON), pad(Vr('pz')), pad(Fn('h', Vr('pz')))]


def listed(T, s):
    """TFa's list: empty, or every star = one + ray at o (plus pads), guards pairwise
    non-unifiable, covering V_s."""
    if not T:
        return True
    guards = []
    for st in T:
        rs = [r for r in st if r[0] == 'S']
        if len(rs) != 1 or rs[0][1] != +1:
            return False
        guards.append(rs[0][3])
    for g, h in itertools.combinations(guards, 2):
        if unifiable(g, h):
            return False
    cov = set()
    for g in guards:
        cov |= instances(g)
    return cov == set(values(s))


def one_ray_stars(s, padset):
    out = []
    for sg in (+1, -1):
        for t in terms(s):
            for p in padset:
                st = [ray(sg, SITE, t)]
                if p is not None:
                    st.append(p)
                out.append(st)
    return out


def two_ray_stars(s, padset):
    out = []
    for pr in [p for p in terms(Prod(s, s)) if p[0] == 'F']:
        t1, t2 = pr[2]
        for s1, s2 in [(+1, +1), (+1, -1), (-1, +1), (-1, -1)]:
            if (s1, s2) == (-1, +1):
                continue        # order inside a star is immaterial: (+,-) covers it
            for p in padset:
                st = [ray(s1, SITE, t1), ray(s2, SITE, t2)]
                if p is not None:
                    st.append(p)
                out.append(st)
    return out


class Stats:
    def __init__(self):
        self.n = 0
        self.typed = 0
        self.closed_pass = 0
        self.full_pass = 0
        self.listed = 0
        self.bad_step = []      # in Bas^perp but not in T^perp
        self.bad_list = []      # Bas^perp != listed
        self.overflow = 0


def check(T, s, st, VB=8):
    TY = {SITE: s}
    if not typed(T, TY):
        return
    st.typed += 1
    st.n += 1
    V = values(s)
    ok = True
    for c in V:
        v = verdict([[ray(-1, SITE, c)]], T, TY, VB)
        if v == 'overflow':
            st.overflow += 1
        if v != 'pass':
            ok = False
            break
    lst = listed(T, s)
    st.listed += lst
    if ok:
        st.closed_pass += 1
        full = True
        for t in terms(s):
            v = verdict([[ray(-1, SITE, t)]], T, TY, VB)
            if v == 'overflow':
                st.overflow += 1
            if v != 'pass':
                full = False
                break
        st.full_pass += full
        if not full:
            st.bad_step.append(cstr(T))
    if ok != lst:
        st.bad_list.append((cstr(T), ok, lst))


def report(name, st, t0):
    print('  %-46s typed tests %7d | Bas^perp %5d | T^perp %5d | listed %5d | Bas^perp != T^perp: %d | '
          'Bas^perp != list: %d | overflow verdicts %d | %.0f s'
          % (name, st.n, st.closed_pass, st.full_pass, st.listed, len(st.bad_step), len(st.bad_list),
             st.overflow, time.time() - t0))
    for x in st.bad_step[:5]:
        print('      STEP MISMATCH', x)
    for x in st.bad_list[:8]:
        print('      LIST MISMATCH', x)


def exhaustive(s, max_stars, two_ray, padset, extra_blank=True):
    stars = one_ray_stars(s, padset)
    if two_ray:
        stars += two_ray_stars(s, padset)
    blanks = [[], [pad(LCON)]] if extra_blank else []
    pool = stars + blanks
    for n in range(0, max_stars + 1):
        for combo in itertools.combinations_with_replacement(range(len(pool)), n):
            yield [list(pool[i]) for i in combo]


def listed_copoints(s, max_alts=4):
    T = terms(s)
    out = [[]]
    for k in range(1, max_alts + 1):
        for G in itertools.combinations(T, k):
            if all(not unifiable(g, h) for g, h in itertools.combinations(G, 2)):
                cov = set()
                for g in G:
                    cov |= instances(g)
                if cov == set(values(s)):
                    out.append([[ray(+1, SITE, g)] for g in G])
    return out


def mutations(C, s, rng):
    T = terms(s)
    out = []
    for i in range(len(C)):
        for p in PADS[1:]:
            X = [list(st) for st in C]
            X[i] = X[i] + [p]
            out.append(X)
        for sg in (+1, -1):
            for t in rng.sample(T, min(4, len(T))):
                X = [list(st) for st in C]
                X[i] = X[i] + [ray(sg, SITE, t)]
                out.append(X)
    out.append([list(st) for st in C] + [[]])
    out.append([list(st) for st in C] + [[pad(LCON)]])
    out.append([list(st) for st in C] + [[ray(-1, SITE, rng.choice(T))]])
    if len(C) >= 2:
        for i, j in itertools.combinations(range(len(C)), 2):
            X = [list(st) for k, st in enumerate(C) if k not in (i, j)]
            X.append(C[i] + C[j])
            out.append(X)
    for i in range(len(C)):
        for t in T:
            X = [list(st) for st in C]
            X[i] = [ray(+1, SITE, t)]
            out.append(X)
        X = [list(st) for st in C] + [list(C[i])]
        out.append(X)
    return out


def random_test(s, rng):
    T = terms(s)
    X = []
    for _ in range(rng.randint(1, 5)):
        r = rng.random()
        if r < 0.1:
            X.append([])
            continue
        n = rng.choice([1, 1, 1, 2, 2, 3])
        st = []
        for k in range(n):
            t = rng.choice(T)
            # share variables with the previous ray sometimes
            if st and rng.random() < 0.4 and st[-1][0] == 'S':
                t = st[-1][3]
            sg = +1 if rng.random() < 0.7 else -1
            st.append(ray(sg, SITE, t))
        if rng.random() < 0.3:
            st.append(rng.choice(PADS[1:]))
        X.append(st)
    return X


def main():
    rng = random.Random(58)
    t00 = time.time()
    print('== (E) exhaustive families ==')
    plan = [
        (ONE, 3, True, PADS[:3]),
        (TWO, 2, True, PADS[:2]),
        (Prod(ONE, ONE), 2, False, PADS[:2]),
        (THREE, 2, False, PADS[:2]),
    ]
    for s, ms, tr, ps in plan:
        t0 = time.time()
        st = Stats()
        for X in exhaustive(s, ms, tr, ps):
            check(X, s, st)
        report('%s: <= %d stars, %s, pads %d kinds' % (sname(s), ms, 'two-ray stars' if tr else
                                                     'one-ray stars', len(ps) - 1), st, t0)
    # three and four one-ray stars (consumers or values), one pad kind, plus blank and pad-only
    for s, ms in [(TWO, 4), (THREE, 3), (Prod(ONE, ONE), 3)]:
        t0 = time.time()
        st = Stats()
        stars = one_ray_stars(s, PADS[:2]) + [[], [pad(LCON)]]
        for n in range(3, ms + 1):
            for combo in itertools.combinations_with_replacement(range(len(stars)), n):
                check([list(stars[i]) for i in combo], s, st)
        report('%s: %d..%d one-ray stars' % (sname(s), 3, ms), st, t0)
    print('== (M) targeted mutations of the listed co-points ==')
    for s in [TWO, THREE, Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]:
        t0 = time.time()
        st = Stats()
        cps = listed_copoints(s, max_alts=4 if s != Prod(TWO, TWO) else 3)
        if len(cps) > 120:
            cps = [cps[0]] + rng.sample(cps[1:], 119)
        for C in cps:
            check(C, s, st)
            for X in mutations(C, s, rng):
                check(X, s, st)
        report('%s: %d listed co-points and their mutations' % (sname(s), len(cps)), st, t0)
    print('== (R) random tests ==')
    for s in [TWO, THREE, Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]:
        t0 = time.time()
        st = Stats()
        for _ in range(3000):
            check(random_test(s, rng), s, st)
        report('%s: 3000 random tests (1-5 stars, <= 3 rays)' % sname(s), st, t0)
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
