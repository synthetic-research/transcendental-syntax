"""E5: conservativity.  On constellations without internal sites (K empty: pad-free R_c+ arrows,
i.e. PM presentations), the universe U_c^rec and the pole with either shadow reading must give
R_c+'s verdicts.  Reference: VIK's verdict_cover (exact on trees; cyclic components searched to
K = 3 sheets, 'pass?' otherwise) and verdict_brute (VB = 8, 'ovf' when inexact), unchanged copies.
Random exhaustive determinate arrows and random interface tests from VIK's vikgen (unchanged),
plus VIK's sequent tests.  Inexact verdicts on either side are counted separately."""
import os
import sys
import time
import random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, 'exec-copies', 'vik'))
from rec_engine import *
from rec_pole import verdict, universe_rec
import vikx
import vikgen

t0 = time.time()
rng = random.Random(2026)
pairs = [(NAT, NAT), (NAT, TWO), (TWO, NAT), (Sum(NAT, ONE), NAT), (Prod(NAT, NAT), TWO), (TWO, TWO)]
stats = {'pairs': 0, 'univ_dis': 0, 'dec': 0, 'dis_i': 0, 'dis_ii': 0, 'inexact': 0, 'i_vs_ii': 0}
for A, B in pairs:
    TY = {'i': A, 'o': B}
    for _ in range(12):
        f = vikgen.random_arrow(A, B, rng, steps=rng.randint(0, 2), nat_depth=2, out_depth=2)
        M = pm_arrow(f)
        tests = [vikgen.random_test(A, B, rng) for _ in range(14)]
        tests += [T for T in vikgen.seq_tests(A, B, rng, nrand_pts=1, nrand_splits=1, d=1)][:10]
        for T in tests:
            stats['pairs'] += 1
            u1 = vikx.analyse(M, T, TY)[0]
            u2 = universe_rec(M, T, TY)[0]
            if u1 != u2:
                stats['univ_dis'] += 1
                print('  universe disagreement:', cstr(M), '|', cstr(T), u1, u2)
            vc = vikx.verdict_cover(M, T, TY, K=3)
            vb = vikx.verdict_brute(M, T, TY, VB=8)
            ri, _ = verdict(M, T, TY, mode='i', VB=8)
            rii, _ = verdict(M, T, TY, mode='ii', VB=8)
            if ri != rii:
                stats['i_vs_ii'] += 1
            ref = None
            if vc in ('pass', 'fail'):
                ref = vc
            elif vb in ('pass', 'fail'):
                ref = vb
            if ref is None or ri.endswith('?'):
                stats['inexact'] += 1
                continue
            stats['dec'] += 1
            stats['dis_i'] += ri != ref
            stats['dis_ii'] += rii.rstrip('?') != ref
            if ri != ref:
                print('  verdict disagreement:', cstr(M), '|', cstr(T), 'VIK', vc, vb, 'RE', ri, rii)
    print('  %s -> %s done (%.0fs)' % (vikx.sstr(A), vikx.sstr(B), time.time() - t0))
print()
print('arrow-test pairs: %d; universe disagreements (VIK analyse vs U_c^rec): %d' % (stats['pairs'], stats['univ_dis']))
print('decided on both sides: %d; disagreements with VIK: reading (i) %d, reading (ii) %d; inexact (skipped): %d'
      % (stats['dec'], stats['dis_i'], stats['dis_ii'], stats['inexact']))
print('pairs where readings (i) and (ii) differ on K = empty: %d' % stats['i_vs_ii'])
