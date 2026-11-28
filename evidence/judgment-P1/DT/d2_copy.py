"""D2 (evidence for the hand theorem): the copy law for arbitrary R_c-shaped candidates f.
For each f (members and non-members, partial, fresh outputs, one-value sorts, correlations):
  1. composites by MY execution (wired cut, freezing): delta_B o f and (f par f) o delta_A at
     {i, o0, o1}; Diag_B o f and (f x f) o Diag_A at {i, o : BxB}; overflow, frozen rays, and
     membership in U_c of each composite alone (typed, valid split; VTa's checks);
  2. their relations read by tree tests [-i(c)] + [+o0(d0)] + [+o1(d1)] (resp. graph probes at
     BxB) on two engines, compared with the Rel composites delta o R_f and (R_f x R_f) o delta;
  3. ~=_c: when Rel predicts a difference, the separating tree test is among those of step 2;
     when Rel predicts equality, a battery of random typed interface tests (separations counted,
     overflow apart);
  4. on the nose (~ps): equal iff f is determinate (literally, no fresh variable).
Rel's prediction: equal iff every fibre R_f(c) has at most one element."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from dt import V, ray, pair, inl, inr, UNIT, A_, B_, ONE, TWO, THREE, Prod, Sum  # noqa: E402

NCAND = int(os.environ.get('DT_NCAND', '20'))
NTEST = int(os.environ.get('DT_NTEST', '150'))


def curated():
    x1, x2 = V('x', ONE), V('x', TWO)
    v1, v2, w2 = V('v', ONE), V('v', TWO), V('w', TWO)
    v11 = V('v', Prod(ONE, ONE))
    out = [
        ('Study 8: 1 -> 2, x |-> v', ONE, TWO, dt.cand([(x1, v2)])),
        ('one-value: 2 -> 1, x |-> v:1', TWO, ONE, dt.cand([(x2, v1)])),
        ('one-value: 1 -> 1x1, x |-> v:1x1', ONE, Prod(ONE, ONE), dt.cand([(x1, v11)])),
        ('one-value: 2 -> 2x1, x |-> pair(x, v:1)', TWO, Prod(TWO, ONE), dt.cand([(x2, pair(x2, v1))])),
        ('two-value fresh in pair: 2 -> 2x2, pair(x, v)', TWO, Prod(TWO, TWO), dt.cand([(x2, pair(x2, v2))])),
        ('correlated: 1 -> 2x2, pair(v, v)', ONE, Prod(TWO, TWO), dt.cand([(x1, pair(v2, v2))])),
        ('independent: 1 -> 2x2, pair(v, w)', ONE, Prod(TWO, TWO), dt.cand([(x1, pair(v2, w2))])),
        ('partial determinate: 2 -> 2, a |-> b', TWO, TWO, dt.cand([(A_, B_)])),
        ('partial fresh: 2 -> 2, a |-> v', TWO, TWO, dt.cand([(A_, v2)])),
        ('mixed: 2 -> 2, a |-> a, b |-> v', TWO, TWO, dt.cand([(A_, A_), (B_, v2)])),
        ('identity 2', TWO, TWO, dt.cand([(x2, x2)])),
        ('swap 2', TWO, TWO, dt.cand([(A_, B_), (B_, A_)])),
        ('3 -> 3: inl(y) |-> inl(v), inr(*) |-> inr(*)', THREE, THREE,
         dt.cand([(inl(V('y', TWO)), inl(v2)), (inr(UNIT), inr(UNIT))])),
    ]
    return out


def joint_check(X, A, B, TY3, Rel, stats, key):
    """tree tests at {i, o0, o1}; compare with Rel (c -> set of pairs)."""
    for c in dt.values(A):
        for d0 in dt.values(B):
            for d1 in dt.values(B):
                T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d0)], [ray(+1, 'o1', d1)]]
                a, b, dec, agree = dt.both(X, T, TY3)
                stats[key + '_tests'] += 1
                if not dec:
                    stats[key + '_overflow'] += 1
                    continue
                if not agree:
                    stats['engine_disagree'] += 1
                want = (d0, d1) in Rel[c]
                if (a == 'pass') != want:
                    stats[key + '_mismatch'] += 1
                    if stats[key + '_mismatch'] <= 4:
                        print('   REL MISMATCH', key, dt.cstr(X), dt.tstr(c), dt.tstr(d0), dt.tstr(d1), a, want)


def times_check(X, A, B, TYx, Rel, stats, key):
    for c in dt.values(A):
        for d0 in dt.values(B):
            for d1 in dt.values(B):
                T = [[ray(-1, 'i', c)], [ray(+1, 'o', pair(d0, d1))]]
                a, b, dec, agree = dt.both(X, T, TYx)
                stats[key + '_tests'] += 1
                if not dec:
                    stats[key + '_overflow'] += 1
                    continue
                if not agree:
                    stats['engine_disagree'] += 1
                want = (d0, d1) in Rel[c]
                if (a == 'pass') != want:
                    stats[key + '_mismatch'] += 1
                    if stats[key + '_mismatch'] <= 4:
                        print('   REL MISMATCH', key, dt.cstr(X), dt.tstr(c), dt.tstr(d0), dt.tstr(d1), a, want)


def battery(X, Y, sites, TY, rng, n, stats, key):
    for _ in range(n):
        T = G.rand_test(sites, rng)
        a1, b1, d1, ag1 = dt.both(X, T, TY)
        a2, b2, d2, ag2 = dt.both(Y, T, TY)
        stats[key + '_bat'] += 1
        if not (d1 and d2):
            stats[key + '_bat_overflow'] += 1
            continue
        if not (ag1 and ag2):
            stats['engine_disagree'] += 1
        p1, p2 = a1 == 'pass', a2 == 'pass'
        if p1 or p2:
            stats[key + '_bat_informative'] += 1
        if p1 != p2:
            stats[key + '_bat_separations'] += 1
            if stats[key + '_bat_separations'] <= 4:
                print('   BATTERY SEPARATION', key, dt.cstr(X), '|', dt.cstr(Y), '|', dt.cstr(T))


def run_one(name, A, B, f, rng, stats, verbose=False):
    TY3 = {'i': A, 'o0': B, 'o1': B}
    TYx = {'i': A, 'o': Prod(B, B)}
    R1 = dt.single_out(dt.R_of(f, A))
    relL, relR = dt.rel_copy(R1)
    rel_equal = (relL == relR)
    syn_equal = all(len(dt.values(s)) == 1 for st in f for s in dt.fresh_vars(st).values())
    if rel_equal != syn_equal:
        stats['rel_vs_syntax_mismatch'] += 1
    stats['cands'] += 1
    stats['rel_equal'] += rel_equal
    # 1. composites
    (L, oL, nL, zL), (Rr, oR, nR, zR) = dt.copy_par_sides(f, A, B)
    (Lx, oLx, nLx, zLx), (Rx, oRx, nRx, zRx) = dt.copy_times_sides(f, A, B)
    if oL or oR or oLx or oRx:
        stats['exec_overflow'] += 1
    if zL or zR or zLx or zRx:
        stats['frozen'] += 1
    for X, TYc in ((L, TY3), (Rr, TY3), (Lx, TYx), (Rx, TYx)):
        ok, why = dt.in_Uc_alone(X, TYc)
        if not ok:
            stats['composite_not_in_Uc'] += 1
            print('   NOT IN U_c', name, dt.cstr(X), why)
    # 2. relations of the composites (both engines), against Rel
    joint_check(L, A, B, TY3, relL, stats, 'parL')
    joint_check(Rr, A, B, TY3, relR, stats, 'parR')
    times_check(Lx, A, B, TYx, relL, stats, 'xL')
    times_check(Rx, A, B, TYx, relR, stats, 'xR')
    # 3. ~=_c
    sites3 = {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}
    sitesx = {'i': (+1, A), 'o': (-1, Prod(B, B))}
    if rel_equal:
        battery(L, Rr, sites3, TY3, rng, NTEST, stats, 'par')
        battery(Lx, Rx, sitesx, TYx, rng, NTEST, stats, 'x')
    # 4. on the nose
    nose_par = dt.canon_ps(L) == dt.canon_ps(Rr)
    nose_x = dt.canon_ps(Lx) == dt.canon_ps(Rx)
    det = dt.determinate(f)
    if nose_par != det or nose_x != det:
        stats['nose_vs_determinate_mismatch'] += 1
        print('   NOSE MISMATCH', name, dt.cstr(f), nose_par, nose_x, det)
    stats['determinate'] += det
    if verbose:
        print('  %-48s f = %s' % (name, dt.cstr(f)))
        print('      delta o f        = %s' % dt.cstr(L))
        print('      (f par f) o delta= %s' % dt.cstr(Rr))
        print('      Diag o f         = %s' % dt.cstr(Lx))
        print('      (f x f) o Diag   = %s' % dt.cstr(Rx))
        print('      fibres <= 1: %s | determinate: %s | on the nose: %s, %s' % (rel_equal, det, nose_par, nose_x))


def new_stats():
    keys = ['cands', 'rel_equal', 'determinate', 'rel_vs_syntax_mismatch', 'exec_overflow', 'frozen',
            'composite_not_in_Uc', 'engine_disagree', 'nose_vs_determinate_mismatch']
    for k in ('parL', 'parR', 'xL', 'xR'):
        keys += [k + '_tests', k + '_overflow', k + '_mismatch']
    for k in ('par', 'x'):
        keys += [k + '_bat', k + '_bat_overflow', k + '_bat_informative', k + '_bat_separations']
    return {k: 0 for k in keys}


def main():
    rng = random.Random(1128)
    t0 = time.time()
    print('== curated candidates')
    st = new_stats()
    for name, A, B, f in curated():
        run_one(name, A, B, f, rng, st, verbose=True)
    print('curated:', st)
    print('\n== random candidates')
    tot = new_stats()
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO), (ONE, ONE), (TWO, ONE),
                 (ONE, Prod(TWO, TWO)), (TWO, Prod(TWO, ONE)), (ONE, Prod(ONE, ONE)), (Prod(TWO, TWO), TWO)]:
        st = new_stats()
        for _ in range(NCAND):
            f = G.rand_cand(A, B, rng, partial=0.3, p_fresh=0.45)
            run_one('rand', A, B, f, rng, st)
        print('%s -> %s: %s' % (dt.tname(A), dt.tname(B), {k: v for k, v in st.items() if v}), flush=True)
        for k, v in st.items():
            tot[k] += v
    print('TOTAL random:', {k: v for k, v in tot.items() if v})
    print('\n== the empty candidate')
    for A, B in [(ONE, TWO), (TWO, TWO)]:
        (L, oL, nL, zL), (Rr, oR, nR, zR) = dt.copy_par_sides([], A, B)
        print('  delta o 0 = %s (frozen %d) | (0 par 0) o delta = %s (frozen %d)' % (dt.cstr(L), zL, dt.cstr(Rr), zR))
        TY3 = {'i': A, 'o0': B, 'o1': B}
        T = [[ray(-1, 'i', dt.values(A)[0])]]
        print('  test [-i(c)]: delta o 0 ->', dt.both(L, T, TY3), '| (0 par 0) o delta ->', dt.both(Rr, T, TY3))
        print('  U_c alone:', dt.in_Uc_alone(L, TY3), dt.in_Uc_alone(Rr, TY3))
    print('engines (VTa, VTb):', dt.JSTATS)
    print('time %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
