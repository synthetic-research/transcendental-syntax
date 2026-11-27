"""TFa tf0: smoke test of tfsorts (term enumeration, instance sets, a few verdicts, timing)."""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, point, test, predict,  # noqa: E402
                     run, STAR, inl, inr, pair, cs)
from vh import Var  # noqa: E402

for s in [ONE, TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]:
    T = terms(s)
    print('%-8s |V| = %d, |T| up to renaming = %d' % (sname(s), len(values(s)), len(T)))
    if len(T) <= 12:
        print('   ', [ts(t) for t in T])

s = Prod(TWO, TWO)
TY = {'l': s}
v, w = Var('v', TWO), Var('w', TWO)
pvv, pvw = pair(v, v), pair(v, w)
a, b = inl(STAR), inr(STAR)
tests = [([], 0), ([pair(a, b)], 0), ([pair(a, b)], 1), ([Var('z', s)], 0), ([], 1)]
t0 = time.time()
n = 0
for t in [pvv, pvw, pair(a, a)]:
    for G, k in tests:
        r, info = run(point(t), test(G, k), TY)
        n += 1
        print('  %-12s vs %-28s exec %-5s predicted %-5s %s' % (ts(t), cs(test(G, k)), r, predict(t, G, k), info))
print('time per verdict: %.4f s' % ((time.time() - t0) / n))
