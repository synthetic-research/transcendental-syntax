"""debug: the first projection 2 par 2 -> 2 against par-point sequent tests."""
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
from d3_discard import copoints  # noqa: E402
from dt import V, ray, A_, B_, TWO  # noqa: E402

rng = random.Random(1)
x, y = V('x', TWO), V('y', TWO)
f = [[ray(+1, 'i0', x), ray(-1, 'o', x)], [ray(+1, 'i1', y)]]
TY = {'i0': TWO, 'i1': TWO, 'o': TWO}
n = 0
for a0 in dt.vta.terms(TWO):
    for a1 in dt.vta.terms(TWO):
        for C in copoints(TWO, rng):
            T = [[ray(-1, 'i0', a0), ray(-1, 'i1', a1)]] + C
            v = dt.vta.verdict(dt.to_vta(f), dt.to_vta(T), dict(TY), VB=10, detail=True)
            if v[0] != 'pass' and n < 6:
                n += 1
                print(dt.cstr(T), '->', v)
print('failures shown:', n)
