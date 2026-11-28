"""debug: one double-link test against the identity of 2, on both engines, with details."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
from dt import V, ray, A_, B_, TWO  # noqa: E402
from d1_cyclic import rel_of_test_star, predict_cycle  # noqa: E402

x = V('x', TWO)
f = dt.cand([(x, x)])
TY = {'i': TWO, 'o': TWO}
for a, g in [(A_, B_), (A_, A_), (V('h', TWO), V('h', TWO))]:
    T = [[ray(-1, 'i', a), ray(+1, 'o', g)], []]
    rel = rel_of_test_star([(a, g)], TWO, TWO)
    Rf = dt.single_out(dt.R_of(f, TWO))
    print('X = [-i(%s), +o(%s)] + []' % (dt.tstr(a), dt.tstr(g)))
    print('   predicted cycle:', predict_cycle(Rf, rel, TWO))
    print('   vta:', dt.vta.verdict(dt.to_vta(f), dt.to_vta(T), dict(TY), VB=10, detail=True))
    print('   vtb:', dt.verdict_vtb(f, T, TY))
