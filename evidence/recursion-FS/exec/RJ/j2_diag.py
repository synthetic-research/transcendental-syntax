"""Diagnostic: why E1 and E2 report different class counts for H's is-even against the generic
test at VB 6 (both overflow, both fail). Prints each executor's correct saturated diagrams as
vertex sequences (star indices)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rjlib import vh_count, vtb_count, ISEVEN, TY_EVEN, ray, var, NAT, TWO  # noqa: E402
import rjlib  # noqa: E402

T = [[ray(-1, 'p', var('v', NAT))], [ray(+1, 'o', var('w', TWO))]]
X = list(ISEVEN) + T
P1 = rjlib.vh.partners(X, TY_EVEN, 'Dc')
d1, o1 = rjlib.vh_diagrams(X, P1, [6], 6)
X2 = [list(s) for s in rjlib.const2(ISEVEN)] + [list(s) for s in rjlib.const2(T)]
P2 = rjlib.vtb.partner_map(X2, rjlib.TY2(TY_EVEN), 'Dc')
d2, o2 = rjlib.vtb_diagrams(X2, P2, [6], 6)
print('E1: %d diagrams, overflow %s' % (len(d1), o1))
for verts, links in d1:
    print('   ', sorted(verts))
print('E2: %d diagrams, overflow %s' % (len(d2), o2))
for verts, links in d2:
    print('   ', sorted(verts))
