"""IF c4: the R_c+ counterpart of Pavaux's infinite-chattering counter-design. OUTSIDE the interface
convention: location L' = {l : N, q : 2, q2 : 2}, tests with internal links at q, q2.
  T_m = [+l(s^m 0), -q(a), -q2(b)] + [+l(s^(m+1) y), -q(b), -q2(a)] + [+q(x), +q2(x)] + []
Hand prediction: every closed numeral passes T_m (each copy of the split is forced onto the
alternative its value matches, so the q/q2 cycle never closes: 0 classes, plus the blank star's 1);
s^j(v) fails T_m for j <= m (renamed-apart copies alternate between the two alternatives around the
cycle: every even cover is correct, infinitely many classes) and passes for j > m (only the second
alternative matches). Controls:
  T_m without the blank star: closed numerals fail (0 classes);
  the tree variant [+q(x)] + [+q2(x')] in place of [+q(x), +q2(x)]: v and the numerals get the same
  verdict (no cycle, no divergence).
Executors: A (vh: breadth-first to VB; a fail is DECIDED when >= 2 classes are found, otherwise an
overflow is reported as undecided), B (vta: 'inf' as soon as a correct saturated cyclic diagram is
found), C (vtb cover counter: cycles decided by k-sheeted covers, k <= K)."""
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx      # noqa: E402
from nx import num, var, point, A_, B_  # noqa: E402

T0 = time.time()
N, TWO = 'N', ('+', '1', '1')
TY = {'l': N, 'q': TWO, 'q2': TWO}
v, y, x, x2 = var('v', N), var('y', N), var('x', TWO), var('x2', TWO)


def T(m, blank=True, cyclic=True):
    t = [[(+1, 'l', num(m)), (-1, 'q', A_), (-1, 'q2', B_)],
         [(+1, 'l', num(m + 1, y)), (-1, 'q', B_), (-1, 'q2', A_)]]
    t += [[(+1, 'q', x), (+1, 'q2', x)]] if cyclic else [[(+1, 'q', x)], [(+1, 'q2', x2)]]
    return t + ([[]] if blank else [])


def runA(M, Tt, VB):
    r, info = nx.verdictA(M, Tt, TY, VB)
    if r == 'overflow' and info.get('n_classes', 0) >= 2:
        return 'fail(>=2 classes)'
    return r if r != 'fail' else 'fail(%s classes)' % info.get('n_classes')


def runB(M, Tt):
    return nx.verdictB(M, Tt, TY, VB=10)[0]


def runC(M, Tt):
    r, info = nx.verdictC(M, Tt, TY, K=3)
    return r if r != 'fail' else 'fail(%s)' % info.get('classes')


pts = [num(n) for n in range(6)] + [num(j, v) for j in range(5)]
bad = 0
undecided = 0
for m in range(4):
    print('== T_%d' % m)
    for t in pts:
        closed = t[0] != 'S' or nx.show(t).isdigit()
        closed = nx.show(t).isdigit()
        j = None if closed else (0 if t == v else int(nx.show(t).split('^')[1].split('(')[0])
                                 if '^' in nx.show(t) else 1)
        exp = 'pass' if closed or j > m else 'fail'
        a8 = runA(point(t), T(m), 8)
        a10 = runA(point(t), T(m), 10)
        b = runB(point(t), T(m))
        c = runC(point(t), T(m))
        got = [a8, a10, b, c]
        ok = all((g == 'pass') == (exp == 'pass') for g in got if g != 'overflow')
        undecided += sum(g == 'overflow' for g in got)
        bad += not ok
        print('   %-7s expected %-4s  A(VB=8)=%-18s A(VB=10)=%-18s B=%-6s C=%-10s %s' % (
            nx.show(t), exp, a8, a10, b, c, '' if ok else '<-- MISMATCH'))
print('mismatches: %d; undecided (overflow without 2 classes) entries: %d' % (bad, undecided))

print('== controls on T_1')
for t in [num(0), num(1), num(3), v, num(1, v), num(2, v)]:
    nb = [runA(point(t), T(1, blank=False), 10), runB(point(t), T(1, blank=False)),
          runC(point(t), T(1, blank=False))]
    tr = [runA(point(t), T(1, cyclic=False), 10), runB(point(t), T(1, cyclic=False)),
          runC(point(t), T(1, cyclic=False))]
    print('   %-7s without blank: A=%-16s B=%-6s C=%-10s | tree variant: A=%-16s B=%-6s C=%s' % (
        (nx.show(t),) + tuple(nb) + tuple(tr)))
print('elapsed %.0f s' % (time.time() - T0))
