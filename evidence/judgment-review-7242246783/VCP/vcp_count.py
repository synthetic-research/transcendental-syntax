"""Size estimate for check A: points and guard sets per type, and the time of one verdict."""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403
from vcp_A_finite import antichains  # noqa: E402

for name, tau in [('1', '1'), ('2', TWO), ('3', THREE), ('1x2', prod('1', TWO)),
                  ('2+2', summ(TWO, TWO)), ('2x2', prod(TWO, TWO)),
                  ('2+(1x2)', summ(TWO, prod('1', TWO))), ('3x1', prod(THREE, '1')),
                  ('2x3', prod(TWO, THREE))]:
    pts = all_terms(tau)
    t0 = time.time()
    G = antichains(pts) if len(pts) < 40 else []
    print(name, len(pts), 'terms;', len(G), 'guard sets; %.2fs' % (time.time() - t0))
TY = {'l': prod(TWO, TWO)}
pts = all_terms(prod(TWO, TWO))
t0 = time.time()
n = 0
for t in pts:
    for g in pts[:10]:
        U = Union([plain([point(t)]), plain(test_Gk([g, ], 1))], TY)
        verdict(U, VB=6)
        n += 1
print('%d verdicts in %.2fs' % (n, time.time() - t0))
