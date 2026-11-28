"""J2: H's is-even (and two variants) against the tests of each convention. Evidence only.
Location {p : N, o : 2} (H's names: p is the input site), internal site k : N.
E1 = vh (anchored loop in rjlib), E2 = vtb brute (anchored loop in rjlib).
Anchoring at the point (and at blank stars) is exact here by the hand lemma of the report
(section 1, J2): every saturated diagram that is not a lone blank star contains a point copy.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rjlib import vh_count, vtb_count, sh_verdict, ISEVEN, TY_EVEN, ray, num, S, var, A_, B_, \
    Z, NAT, TWO

T0 = time.time()
v = var('v', NAT)
w = var('w', TWO)
x = var('x', NAT)
y = var('y', NAT)


def point(t):
    return [[ray(-1, 'p', t)]]


COP = {'empty': [], 'eps': [[ray(+1, 'o', w)]], 'split': [[ray(+1, 'o', A_)], [ray(+1, 'o', B_)]]}

ISEVEN_E = [[ray(+1, 'p', x), ray(-1, 'k', x)],
            [ray(+1, 'k', Z), ray(-1, 'o', A_)], [ray(+1, 'k', num(1)), ray(-1, 'o', B_)],
            [ray(+1, 'k', S(y, 2)), ray(-1, 'k', y)]]
REC_A = [[ray(+1, 'p', Z), ray(-1, 'o', A_)], [ray(+1, 'p', S(y)), ray(-1, 'k', y)],
         [ray(+1, 'k', Z), ray(-1, 'o', A_)], [ray(+1, 'k', S(y)), ray(-1, 'k', y)]]
CONST_A = [[ray(+1, 'p', x), ray(-1, 'o', A_)]]

print('(1) which H3_c clauses fail, against [-p(2)] + eps (first failing clause reported)')
for name, M in (('is-even (H)', ISEVEN), ('is-even_E (entry star)', ISEVEN_E), ('rec-const-a', REC_A)):
    for part in ('h3c', 'noeven'):
        T = point(num(2)) + COP['eps']
        r1 = vh_count(M, T, TY_EVEN, 8, part, roots=[len(M)])
        r2 = vtb_count(M, T, TY_EVEN, 8, part, roots=[len(M)])
        print('    %-24s partner=%-7s E1: %s | E2: %s' % (name, part, r1['why'] or 'in universe',
                                                         r2['why'] or 'in universe'))

print('(2) closed sequent tests [-p(c)] + C, C in {empty, eps, split}; partner conditions off;')
print('    anchored at the point; count = classes up to shadows (E1 / E2), overflow flags')
bad = 0
for name, M in (('is-even (H)', ISEVEN), ('is-even_E', ISEVEN_E), ('rec-const-a', REC_A)):
    for c in range(9):
        row = []
        for cn, C in COP.items():
            T = point(num(c)) + C
            VB = c + 6
            r1 = vh_count(M, T, TY_EVEN, VB, 'none', roots=[len(M)])
            r2 = vtb_count(M, T, TY_EVEN, VB, 'none', roots=[len(M)])
            row.append('%s:%d/%d%s' % (cn, r1['n_cls'], r2['n_cls'],
                                       '' if not (r1['ovf'] or r2['ovf']) else ' OVF'))
            bad += (r1['n_cls'] != 1 or r2['n_cls'] != 1 or r1['ovf'] or r2['ovf'])
        print('    %-12s c=%d  %s' % (name, c, '  '.join(row)))
print('    tests not giving exactly one class without overflow on both executors: %d' % bad)

print('(3) the generic sequent test [-p(v)] + eps (anchored, partner conditions off)')
for name, M in (('is-even (H)', ISEVEN), ('is-even_E', ISEVEN_E), ('rec-const-a', REC_A),
                ('const-a (admissible)', CONST_A)):
    out = []
    for VB in (6, 8, 10, 12):
        T = point(v) + COP['eps']
        r1 = vh_count(M, T, TY_EVEN, VB, 'none', roots=[len(M)])
        r2 = vtb_count(M, T, TY_EVEN, VB, 'none', roots=[len(M)])
        out.append('VB%d: %d/%d%s' % (VB, r1['n_cls'], r2['n_cls'], ' ovf' if r1['ovf'] else ''))
    print('    %-22s %s' % (name, '; '.join(out)))
print('    (const-a and rec-const-a compute the same function; the generic test separates them)')

print('(4) convention (c): VIF\'s co-point shape at o, C(a,b) at {o : 2, q : 2, q2 : 2}')
xq = var('xq', TWO)
CAB = [[ray(+1, 'o', A_), ray(-1, 'q', A_), ray(-1, 'q2', B_)],
       [ray(+1, 'o', B_), ray(-1, 'q', B_), ray(-1, 'q2', A_)],
       [ray(+1, 'q', xq), ray(+1, 'q2', xq)], []]
TYc = dict(TY_EVEN, q=TWO, q2=TWO)
for nm, P in (('point a', [[ray(-1, 'o', A_)]]), ('point b', [[ray(-1, 'o', B_)]]),
              ('generic w', [[ray(-1, 'o', w)]])):
    r = vh_count([], P + CAB, TYc, 12, 'h3c', roots=[0, 4])
    print('    %-9s against C(a,b): E1 %s (classes %d, ovf %s)' % (nm, sh_verdict(r), r['n_cls'], r['ovf']))
for c in range(7):
    T = point(num(c)) + CAB
    r1 = vh_count(ISEVEN, T, TYc, 14, 'none', roots=[6, 10])
    r2 = vtb_count(ISEVEN, T, TYc, 14, 'none', roots=[6, 10])
    print('    is-even vs [-p(%d)] + C(a,b): E1 %s (%d cls, ovf %s); E2 %s (%d cls, ovf %s)' % (
        c, sh_verdict(r1), r1['n_cls'], r1['ovf'], sh_verdict(r2), r2['n_cls'], r2['ovf']))
print('time %.1fs' % (time.time() - T0))
