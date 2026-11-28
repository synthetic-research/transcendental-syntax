"""D3 (evidence for the hand theorem): eps_B o f ~=_c eps_A at {i} iff f is exhaustive, for every
R_c-shaped candidate f (the empty one included); and among members it is automatic.
  1. eps_B o f by my execution; frozen rays; membership of the composite in U_c alone;
  2. points [-i(a)] for every typed term a of A (closed, generic, partial, correlated) on two
     engines: eps_B o f passes [-i(a)] iff [[a]] meets the coverage; eps_A passes all;
  3. exhaustive f: a battery of random typed tests at {i} against eps_A (separations counted);
     partial f: the separating point is an uncovered closed value;
  4. membership of f in |- A^perp, B against the sequent tests (points x co-points), on two engines:
     members are exactly the exhaustive candidates, so discard holds for all of them."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from dt import V, ray, pair, inl, inr, UNIT, A_, B_, ONE, TWO, THREE, Prod, Sum  # noqa: E402

NCAND = int(os.environ.get('DT_NCAND', '25'))
NTEST = int(os.environ.get('DT_NTEST', '120'))


def copoints(B, rng, nsplit=4):
    w = V('w', B)
    cs = [[], [[ray(+1, 'o', w)]]]
    for p in dt.vta.terms(B):
        if p[0] != 'V' and dt.instances(p) == frozenset(dt.values(B)):
            cs.append([[ray(+1, 'o', p)]])
    seen = set()
    for _ in range(nsplit * 3):
        pats = G.rand_split(B, rng, steps=rng.randint(1, 3), partial=0.0)
        if len(pats) < 2:
            continue
        key = repr(sorted(map(repr, pats)))
        if key in seen:
            continue
        seen.add(key)
        cs.append([[ray(+1, 'o', p)] for p in pats])
        if len(seen) >= nsplit:
            break
    d = G.diag_split(B, rng)
    if d:
        cs.append([[ray(+1, 'o', p)] for p in d])
    return cs


def sequent_tests(A, B, rng):
    return [[[ray(-1, 'i', a)]] + C for a in dt.vta.terms(A) for C in copoints(B, rng)]


def member(f, A, B, tests, stats):
    TY = {'i': A, 'o': B}
    res = True
    for T in tests:
        a, b, dec, agree = dt.both(f, T, TY)
        if not dec:
            stats['member_overflow'] += 1
            continue
        if not agree:
            stats['engine_disagree'] += 1
        if a != 'pass':
            res = False
            break
    return res


def run_one(name, A, B, f, rng, stats, tests, verbose=False):
    TYi = {'i': A}
    R1 = dt.single_out(dt.R_of(f, A)) if f else {c: frozenset() for c in dt.values(A)}
    exh = all(R1[c] for c in dt.values(A))
    cov = {c for c in dt.values(A) if R1[c]}
    E, ovf, nd, frozen = dt.discard_side(f, B)
    if ovf:
        stats['exec_overflow'] += 1
    if frozen:
        stats['frozen'] += 1
    okU, why = dt.in_Uc_alone(E, TYi)
    if f and not okU:
        stats['composite_not_in_Uc'] += 1
    eps = dt.counit(A)
    sep_found = False
    for a in dt.vta.terms(A):
        T = [[ray(-1, 'i', a)]]
        x1, y1, d1, g1 = dt.both(E, T, TYi)
        x2, y2, d2, g2 = dt.both(eps, T, TYi)
        stats['point_tests'] += 1
        if not (d1 and d2):
            stats['point_overflow'] += 1
            continue
        if not (g1 and g2):
            stats['engine_disagree'] += 1
        want = bool(dt.instances(a) & cov) if (f and okU) else False
        if (x1 == 'pass') != want:
            stats['point_mismatch'] += 1
            print('   POINT MISMATCH', name, dt.cstr(f), dt.tstr(a), x1, want)
        if x2 != 'pass':
            stats['point_mismatch'] += 1
        if (x1 == 'pass') != (x2 == 'pass'):
            sep_found = True
    if exh and not sep_found:
        for _ in range(NTEST):
            T = G.rand_test({'i': (+1, A)}, rng)
            x1, y1, d1, g1 = dt.both(E, T, TYi)
            x2, y2, d2, g2 = dt.both(eps, T, TYi)
            stats['bat'] += 1
            if not (d1 and d2):
                stats['bat_overflow'] += 1
                continue
            if (x1 == 'pass') or (x2 == 'pass'):
                stats['bat_informative'] += 1
            if (x1 == 'pass') != (x2 == 'pass'):
                stats['bat_separations'] += 1
                print('   BATTERY SEPARATION', dt.cstr(E), dt.cstr(T))
    stats['cands'] += 1
    stats['exhaustive'] += exh
    if exh == sep_found:
        stats['discard_vs_exhaustive_mismatch'] += 1
        print('   DISCARD MISMATCH', name, dt.cstr(f), exh, sep_found)
    if f:
        mem = member(f, A, B, tests, stats)
        stats['members'] += mem
        if mem != exh:
            stats['member_vs_exhaustive_mismatch'] += 1
            print('   MEMBER MISMATCH', name, dt.cstr(f), mem, exh)
    if verbose:
        print('  %-40s f = %s\n      eps o f = %s (frozen %d, in U_c %s) | exhaustive %s | separated from eps_A %s'
              % (name, dt.cstr(f), dt.cstr(E), frozen, okU, exh, sep_found))


def new_stats():
    return {k: 0 for k in ['cands', 'exhaustive', 'members', 'exec_overflow', 'frozen', 'composite_not_in_Uc',
                           'point_tests', 'point_overflow', 'point_mismatch', 'engine_disagree', 'bat',
                           'bat_overflow', 'bat_informative', 'bat_separations',
                           'discard_vs_exhaustive_mismatch', 'member_overflow', 'member_vs_exhaustive_mismatch']}


def main():
    rng = random.Random(281128)
    t0 = time.time()
    x1, x2, v2 = V('x', ONE), V('x', TWO), V('v', TWO)
    print('== curated')
    st = new_stats()
    cur = [('empty, 2 -> 2', TWO, TWO, []),
           ('partial a |-> v, 2 -> 2', TWO, TWO, dt.cand([(A_, v2)])),
           ('total fresh x |-> v, 2 -> 2', TWO, TWO, dt.cand([(x2, v2)])),
           ('split a |-> b, b |-> v', TWO, TWO, dt.cand([(A_, B_), (B_, v2)])),
           ('3: inl(y) |-> a only', THREE, TWO, dt.cand([(inl(V('y', TWO)), A_)])),
           ('2x2: pair(x,x) |-> a only', Prod(TWO, TWO), TWO, dt.cand([(pair(x2, x2), A_)])),
           ('2x2: diagonal + off-diagonal', Prod(TWO, TWO), TWO,
            dt.cand([(pair(x2, x2), A_), (pair(A_, B_), B_), (pair(B_, A_), v2)]))]
    for name, A, B, f in cur:
        run_one(name, A, B, f, rng, st, sequent_tests(A, B, rng), verbose=True)
    print('curated:', {k: v for k, v in st.items() if v})
    print('\n== random')
    tot = new_stats()
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO), (TWO, ONE), (Prod(TWO, TWO), TWO),
                 (ONE, Prod(TWO, TWO)), (Sum(ONE, Prod(ONE, ONE)), TWO)]:
        st = new_stats()
        tests = sequent_tests(A, B, rng)
        for _ in range(NCAND):
            f = G.rand_cand(A, B, rng, partial=0.4, p_fresh=0.45)
            run_one('rand', A, B, f, rng, st, tests)
        print('%s -> %s (%d sequent tests): %s' % (dt.tname(A), dt.tname(B), len(tests),
                                                  {k: v for k, v in st.items() if v}), flush=True)
        for k, v in st.items():
            tot[k] += v
    print('TOTAL random:', {k: v for k, v in tot.items() if v})
    print('engines (VTa, VTb):', dt.JSTATS)
    print('time %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
