"""TFa tf3b: diagnose the (star) mismatches of tf3 (X) on tests with an extra R00 site q."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import TWO, Prod, terms, ts, point, run, cs  # noqa: E402
from tf3_routes import extra_site_tests, lift_left  # noqa: E402

rng = random.Random(8)
A, B = TWO, TWO
P_ = Prod(A, B)
prs = [t for t in terms(P_) if t[0] == 'f']
shown = 0
kinds = {}
for X in extra_site_tests(A, rng, 150):
    XL = lift_left(X, B, 'c')
    for t in rng.sample(prs, min(8, len(prs))):
        r1, i1 = run(point(t), XL, {'l': P_}, 10)
        r0, i0 = run(point(t[2][0]), X, {'l': A}, 10)
        if r1 != r0:
            key = (i0.get('why'), i1.get('why'), i0.get('n_classes'), i1.get('n_classes'))
            kinds[key] = kinds.get(key, 0) + 1
            if shown < 6:
                shown += 1
                print('point %-22s lifted: %s %s' % (ts(t), r1, i1))
                print('   test   %s' % cs(XL))
                print('point %-22s plain : %s %s' % (ts(t[2][0]), r0, i0))
                print('   test   %s' % cs(X))
print(kinds)
