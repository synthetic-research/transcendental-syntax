"""a1: gate A1 (C4) at N: an admissible arrow out of or into a type with N components is a member
of |- A^perp, B iff it is exhaustive.  Evidence only; bounds printed.

Sequent tests S (R00's convention, transported; TFa): a point [-i(a)] of A, a in T_A (closed values
up to depth 2, the generic point, partial and random correlated points) together with a co-point C of
B at o (none, eps, random exhaustive splits).  Every arrow is run against the same tests on E1
(vh+tfsorts, vertex bound VB) and E2 (vtb cover counter, K sheets).

Arrows: random exhaustive admissible presentations (case trees with N-refinements to depth 2), and
non-exhaustive variants (one alternative dropped).  For each non-exhaustive variant the witness
[-i(c)] (+ nothing) at an uncovered closed c is checked separately.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from iklib_vik import *  # noqa: F401,F403

T0 = time.time()
rng = random.Random(20261128)
N = NAT
PAIRS = [(N, TWO), (TWO, N), (N, N), (SUM(ONE, N), N), (N, SUM(ONE, N)), (PROD(N, TWO), SUM(N, N)),
         (SUM(N, N), N), (N, PROD(N, N)), (PROD(N, N), N), (N, PROD(N, TWO)), (THREE, N),
         (PROD(N, N), PROD(N, N))]
NARR = 6
VB, K = 8, 3
stats = dict(arrows=0, exh=0, nonexh=0, tests=0, disagree=0, e1_ovf=0, e2_inexact=0,
             exh_fail=0, nonexh_pass_all=0, witness_ok=0, witness_bad=0)
for A, B in PAIRS:
    TY = {'i': A, 'o': B}
    pts = points(A, 2, rng, extra=3)
    cps = copoints(B, rng, n=3)
    tests = [point(a) + C for a in pts for C in cps]
    line = []
    for j in range(NARR):
        f = random_arrow(A, B, rng, steps=rng.randint(1, 4), nat_depth=2, out_depth=2)
        assert determinate(f) and disjoint(f) and exhaustive_window(f, A, 4)
        variants = [(f, True)]
        if len(f) >= 2:
            g = list(f)
            g.pop(rng.randrange(len(g)))
            variants.append((g, False))
        for h, exh in variants:
            stats['arrows'] += 1
            stats['exh' if exh else 'nonexh'] += 1
            npass = 0
            for T in tests:
                a, b, ag = both(arrow(h), T, TY, VB, K)
                stats['tests'] += 1
                stats['e1_ovf'] += (a == 'ovf')
                stats['e2_inexact'] += b.startswith('inexact')
                if ag == 'DISAGREE':
                    stats['disagree'] += 1
                    print('  DISAGREE', sname(A), sname(B), arrow_str(h), vh.cstr(T), a, b)
                npass += (ag == 'pass')
            if exh and npass != len(tests):
                stats['exh_fail'] += 1
                print('  EXHAUSTIVE ARROW FAILED', arrow_str(h), npass, len(tests))
            if not exh:
                if npass == len(tests):
                    stats['nonexh_pass_all'] += 1
                # witness: an uncovered closed value (window 10) against the empty co-point
                unc = [c for c in values(A, 10) if not evalf(h, c)]
                if unc:
                    a, b, ag = both(arrow(h), point(unc[0]), TY, VB, K)
                    if ag == 'fail':
                        stats['witness_ok'] += 1
                    else:
                        stats['witness_bad'] += 1
                        print('  WITNESS NOT FAILING', arrow_str(h), ts(unc[0]), a, b)
            line.append('%s%d/%d' % ('E' if exh else 'p', npass, len(tests)))
    print('%-10s -> %-10s %s' % (sname(A), sname(B), ' '.join(line)))
print()
print('bounds: E1 vertex bound %d, E2 cover sheets %d; points: closed values with numerals <= 2, '
      'generic, partial, 3 random terms; co-points: none, eps, 3 random exhaustive splits' % (VB, K))
for k, v in stats.items():
    print('  %-16s %d' % (k, v))
print('time %.1fs' % (time.time() - T0))
print('(non-exhaustive variants that pass every bounded sequent test have their uncovered values '
      'beyond the points window; each is rejected by the witness test at an uncovered closed value)')
