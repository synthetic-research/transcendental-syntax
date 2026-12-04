"""RE: the universe U_c^rec and the pole for members in B_rec, with the two shadow readings.
  (i)  trace shadows: every alternative (member's internal splits included) replaced by its
       split -- H's P_sh read literally on a union with internal sites;
  (ii) interface shadows: every maximal connected segment of the member replaced by one vertex
       with ports (site, sign) -- P_sh read on the member's unfolding.
Universe (both readings): member in B_rec; test typed, located at {i, o}, R_c+ split rules;
H3_c on the skeleton in which the member is ONE vertex with ports (i,+) and (o,-).
Convention (a): ground the test's - ray variables (H's inst) and require every instance to pass."""
import itertools
from rec_engine import *


def test_splits_ok(T, TY):
    """R_c+ per-side split rules on the test side; returns (ok, member-of-split map)."""
    sites = sorted({r[1] for st in T for r in st})
    alt = {}
    for site in sites:
        hs = [g for g, st in enumerate(T) if any(r[0] == +1 and r[1] == site for r in st)]
        if len(hs) < 2:
            continue
        for g in hs:
            if g in alt:
                return False, 'alternative of two splits', None
            alt[g] = site
        guards = []
        for g in hs:
            gs = [r[2] for r in T[g] if r[0] == +1 and r[1] == site]
            if len(gs) != 1:
                return False, 'two guards in one alternative', None
            guards.append(gs[0])
        for a, b in itertools.combinations(guards, 2):
            if unifiable(a, b):
                return False, 'unifiable guards', None
        profs = [sorted((r[1], r[0]) for r in T[g]) for g in hs]
        if any(p != profs[0] for p in profs):
            return False, 'uneven test split', None
    return True, 'ok', alt


def universe_rec(M, T, TY, i='i', o='o'):
    if shape_check(M, TY):
        return False, 'member not in B_rec'
    if not disjoint(M):
        return False, 'member split with unifiable guards (S4)'
    for st in T:
        sorts = {}
        for r in st:
            if r[1] not in (i, o):
                return False, 'test not located at the interface'
            if r[1] not in TY or not wellsorted(r[2], TY[r[1]]):
                return False, 'untyped'
            for n, s, _ in var_occ(r[2]):
                if sorts.setdefault(n, s) != s:
                    return False, 'two-sort name'
    ok, why, alt = test_splits_ok(T, TY)
    if not ok:
        return False, why
    ports = []      # (vertex, site, sign, multiplicity)
    if any(st[0][1] == i for st in M):
        ports.append(('M', i, +1, 1))
    if any(st[1][1] == o for st in M):
        ports.append(('M', o, -1, 1))
    done = set()
    for g, st in enumerate(T):
        if g in alt:
            key = ('Tsplit', alt[g])
            if key in done:
                continue
            done.add(key)
            prof = {}
            for r in st:
                prof[(r[1], r[0])] = prof.get((r[1], r[0]), 0) + 1
            for (site, sign), mlt in prof.items():
                ports.append((key, site, sign, mlt))
        else:
            for j, r in enumerate(st):
                ports.append((('Tstar', g, j), r[1], r[0], 1))
    for p in ports:
        partners = [q for q in ports if q is not p and q[1] == p[1] and q[2] == -p[2]]
        if len(partners) > 1:
            return False, 'H3_c: two partners'
        if partners and p[3] > 1:
            return False, 'H3_c: bundle met twice'
    return True, 'ok'


def ground_test(T, TY, depth):
    """H's inst: ground the variables of the test's - rays (all sites are case-typed)."""
    vs = {}
    for st in T:
        for r in st:
            if r[0] == -1:
                for n, s, _ in var_occ(r[2]):
                    vs[n] = s
    names = sorted(vs, key=repr)
    doms = [values(vs[n], depth) for n in names]
    for combo in itertools.product(*doms):
        m = dict(zip(names, combo))
        yield [tuple((r[0], r[1], subst(r[2], m)) for r in st) for st in T]


def verdict_once(M, T, TY, mode, VB):
    """'pass' | 'fail' exact, or 'pass?' / 'fail?' when a solvable partial diagram overflowed VB
    and the classes found so far are <= 1 (more classes could only appear beyond the bound)."""
    ok, why = universe_rec(M, T, TY)
    if not ok:
        return 'fail', {'universe': why}
    X = list(M) + list(T)
    side = ['M'] * len(M) + ['T'] * len(T)
    # Structural lemma (report E2.3): if the test has a -i ray and M is size-change terminating,
    # every correct saturated diagram contains a test star.  Then the search may start from the
    # test's stars only, and it is exact when it does not overflow.
    # In U_c^rec a test star with a +o ray but no -i ray can only sit in a diagram through a
    # member segment whose i-head is then linked to a -i ray of the test (a free i-head has that
    # ray as a dual); test stars with +i or -o rays violate H3_c.  So the test stars holding a -i
    # ray, and the blank stars, are enough as anchors.
    has_in = any(r[0] == -1 and r[1] == 'i' for st in T for r in st)
    if has_in and sct(M)[0]:
        anchors = [len(M) + g for g, st in enumerate(T)
                   if st == tuple() or any(r[0] == -1 and r[1] == 'i' for r in st)]
    else:
        anchors = list(range(len(X)))
    cnt, sat, ovf = enum_diagrams(X, anchors, VB)
    keys = {shadow_key(X, side, d[0], d[1], mode, rec_blocks=('M',)) for d in sat}
    info = {'diagrams': len(sat), 'classes': len(keys), 'ovf': ovf}
    if len(keys) >= 2:
        return 'fail', info
    if ovf:
        return ('pass?' if len(keys) == 1 else 'fail?'), info
    return ('pass' if len(keys) == 1 else 'fail'), info


def verdict(M, T, TY, mode='ii', VB=9, ground=False, depth=3):
    if not ground:
        return verdict_once(M, T, TY, mode, VB)
    worst = 'pass'
    rank = {'pass': 0, 'pass?': 1, 'fail?': 2, 'fail': 3}
    n = 0
    for Ti in ground_test(T, TY, depth):
        n += 1
        v, _ = verdict_once(M, Ti, TY, mode, VB)
        if rank[v] > rank[worst]:
            worst = v
        if worst == 'fail':
            break
    return worst, {'instances': n}
