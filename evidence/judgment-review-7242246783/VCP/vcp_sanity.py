"""Calibration of vcp_core against verdicts recorded in the #58 records (VR 1.5, RJ 1.4, VIF 2,
H 1.4).  Run: python3 -I mine2/vcp_sanity.py"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403

FAIL = []


def check(c, msg):
    print(('ok   ' if c else 'FAIL ') + msg)
    if not c:
        FAIL.append(msg)


t0 = time.time()
TY = {'l': TWO}
v = V('v', TWO)
x1 = V('x', '1')
# points against (G, k) at 2
for (pt, G, k, exp) in [(v, [A_], 0, (True, 1, 1)), (v, [A_], 1, (False, 2, 2)),
                        (v, [A_, B_], 0, (True, 1, 2)), (A_, [B_], 1, (True, 1, 1)),
                        (A_, [], 1, (False, 2, 2)), (inl(x1), [A_], 0, (True, 1, 1)),
                        (v, [inl(x1), inr(V('y', '1'))], 0, (True, 1, 2))]:
    U = Union([plain([point(pt)]), plain(test_Gk(G, k))], TY)
    p, c, d, ov, u = verdict(U)
    check((p, c, d) == exp, 'point %s vs (%s, %d): %s' % (show(pt), [show(g) for g in G], k,
                                                          (p, c, d, ov, u)))

# VR 1.5 / RE 1.4: Phi' and Psi at {i : N, o : 2; k : N} against [-i(v)] + [+o(w)]
TYr = {'i': 'N', 'o': TWO, 'k': 'N'}
y = V('y', 'N')
vN = V('v', 'N')
w2 = V('w', TWO)
Phi1 = [[(+1, 'i', num(0)), (-1, 'o', A_)], [(+1, 'i', num(1)), (-1, 'k', num(0))],
        [(+1, 'i', num(2, y)), (-1, 'o', B_)], [(+1, 'k', num(0)), (-1, 'o', B_)]]
Psi = [[(+1, 'i', num(0)), (-1, 'o', A_)], [(+1, 'i', num(1)), (-1, 'o', B_)],
       [(+1, 'i', num(2, y)), (-1, 'o', B_)]]
gen = [[(-1, 'i', vN)], [(+1, 'o', w2)]]
for name, M, role, exp in [("Phi'", Phi1, 'brec', 2), ('Psi', Psi, 'plain', 1)]:
    part = brec(M, ['k']) if role == 'brec' else plain(M)
    U = Union([part, plain(gen)], TYr)
    p, c, d, ov, u = verdict(U, VB=8)
    check(c == exp and not ov, "%s against [-i(v)] + eps: %s classes (VR: %d), %s diagrams, "
          "overflow %s" % (name, c, exp, d, ov))

# RJ 1.4: rec-const-a against [-p(v)] + eps, anchored at the point: growing class counts
rca = [[(+1, 'i', num(0)), (-1, 'o', A_)], [(+1, 'i', num(1, y)), (-1, 'k', y)],
       [(+1, 'k', num(0)), (-1, 'o', A_)], [(+1, 'k', num(1, y)), (-1, 'k', y)]]
counts = []
for VB in (6, 8, 10):
    U = Union([brec(rca, ['k']), plain(gen)], TYr)
    pidx = len(rca)
    p, c, d, ov, u = verdict(U, VB=VB, anchors=[pidx])
    counts.append((VB, c, ov))
check([c for _, c, _ in counts] == [4, 6, 8], 'rec-const-a at v, (VB, classes, overflow): %s '
      '(RJ: 4, 6, 8 at VB 6-10)' % counts)

# VIF 2: C(c1, c2) at L' = {l : 2, q : 2, q' : 2}
TYL = {'l': TWO, 'q': TWO, 'r': TWO}
xx = V('x', TWO)
C = [[(+1, 'l', A_), (-1, 'q', A_), (-1, 'r', B_)], [(+1, 'l', B_), (-1, 'q', B_), (-1, 'r', A_)],
     [(+1, 'q', xx), (+1, 'r', xx)], []]
for pt, exp in [(A_, True), (B_, True), (v, False)]:
    U = Union([plain([point(pt)]), plain(C)], TYL)
    p, c, d, ov, u = verdict(U, VB=8)
    check(p == exp, 'C(a,b) at L\' against %s: pass %s, classes %s, overflow %s (VIF: %s)'
          % (show(pt), p, c, ov, 'pass' if exp else 'fail'))

# H 1.4 / TFa: the generic point's split against id_2-style copycat is outside H3_c
U = Union([plain([point(v)]), plain([[(+1, 'l', A_)], [(+1, 'l', V('u', TWO))]])], TY)
check(not U.in_universe(), 'unifiable guards a, u in one split: outside the universe')
print('time %.1fs' % (time.time() - t0))
print('all checks passed' if not FAIL else 'FAILURES: %d' % len(FAIL))
