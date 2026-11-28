"""IF c4c: are c4's cyclic verdicts decided, or bounded? (Prompted by IK's T_fix: bounded executors
cannot decide every cyclic verdict at N.) For each point against T_m (m <= 3) this prints:
  A (vh): number of correct classes found, and whether the search overflowed the vertex bound;
  B (vta): verdict, and whether its depth-first search overflowed;
  C (vtb cover): per-component class counts and the 'exact' flag (False = a cyclic component got 0
     because no solvable cover with <= K sheets was found, a BOUNDED zero).
A fail is decided when a correct saturated cyclic diagram is found (then (P1) gives infinitely
many classes). A pass is decided when the search space is exhausted without overflow."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx      # noqa: E402
from nx import num, var, point, A_, B_  # noqa: E402

N, TWO = 'N', ('+', '1', '1')
TY = {'l': N, 'q': TWO, 'q2': TWO}
v, y, x = var('v', N), var('y', N), var('x', TWO)


def T(m):
    return [[(+1, 'l', num(m)), (-1, 'q', A_), (-1, 'q2', B_)],
            [(+1, 'l', num(m + 1, y)), (-1, 'q', B_), (-1, 'q2', A_)],
            [(+1, 'q', x), (+1, 'q2', x)], []]


undecided_A = undecided_B = bounded_C = 0
for m in range(4):
    for t in [num(n) for n in range(6)] + [num(j, v) for j in range(5)]:
        ra, ia = nx.verdictA(point(t), T(m), TY, 10)
        rb, ib = nx.verdictB(point(t), T(m), TY, 10)
        rc, ic = nx.verdictC(point(t), T(m), TY, K=3)
        decA = (ra == 'pass' and not ia.get('overflow')) or ia.get('n_classes', 0) >= 2 or \
            (ra == 'fail' and not ia.get('overflow'))
        decB = rb in ('pass', 'inf') or (rb == 'fail' and not ib.get('overflow'))
        undecided_A += not decA
        undecided_B += not decB
        bounded_C += ic.get('exact') is False
        print('T_%d %-7s A: %-8s classes=%s overflow=%s | B: %-5s overflow=%s | C: %-5s comps=%s exact=%s'
              % (m, nx.show(t), ra, ia.get('n_classes'), ia.get('overflow'), rb, ib.get('overflow'),
                 rc, ic.get('comps'), ic.get('exact')))
print('undecided on A: %d; undecided on B: %d; bounded zeros on C: %d' % (
    undecided_A, undecided_B, bounded_C))
