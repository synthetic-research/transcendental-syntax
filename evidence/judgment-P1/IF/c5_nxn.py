"""IF c5: N x N, the compactness mechanism behind SC's counterexample, on executors A and B.
(a) Finite stages: X_M = {(p,q) closed : p != q < M} u {pair(x,y)}. The test (Y_M, 0), Y_M = the
    M^2 - M closed off-diagonal points < M, is passed by every member of X_M and failed by pair(v,v)
    (0 classes); so pair(v,v) is NOT in X_M^perpperp, for every finite M, while it IS in X^perpperp
    for the infinite union X (hand proof in the report: no finite union of pattern instance sets
    covers N^2 minus the diagonal while avoiding it). The separating test grows with M.
    Also printed: the off-diagonal ray pair(x, s x) passes (Y_M, 0).
(b) The finite form of the key lemma, by enumeration: no shape (instance set of an N x N term)
    with parameters <= d that avoids the diagonal D(0,0) contains the point (d+1, 2d+3); so a
    realisable cover of all off-diagonal points by terms of depth <= d must contain a quadrant,
    which meets D. Checked for d <= 5 by matching closed values in a window."""
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx      # noqa: E402
import ifsem   # noqa: E402
from nx import num, var, point, test  # noqa: E402

T0 = time.time()
N, NN = 'N', ('x', 'N', 'N')
TY = {'l': NN}
x, y, v = var('x', N), var('y', N), var('v', N)


def P(a, b):
    return ('P', a, b)


for M in (2, 3, 4):
    Y = [P(num(p), num(q)) for p in range(M) for q in range(M) if p != q]
    X = Y + [P(x, y)]
    for e, fn in [('A', nx.verdictA), ('B', nx.verdictB)]:
        mem_ok = all(fn(point(t), test(Y, 0), TY)[0] == 'pass' for t in X)
        vv = fn(point(P(v, v)), test(Y, 0), TY)
        off = fn(point(P(v, num(1, v))), test(Y, 0), TY)[0]
        print('M=%d executor %s: |Y_M| = %2d guards; every member of X_M passes (Y_M,0): %s; '
              'pair(v,v): %s (%s classes); pair(v, s v): %s' % (
                  M, e, len(Y), mem_ok, vv[0], vv[1].get('n_classes'), off))

W = 20
bad = 0
count = 0
for d in range(6):
    target = (d + 1, 2 * d + 3)
    shapes = []
    a, b = var('a', N), var('b', N)
    for i in range(d + 1):
        for j in range(d + 1):
            shapes += [P(num(i), num(j)), P(num(i), num(j, b)), P(num(i, a), num(j)),
                       P(num(i, a), num(j, b)), P(num(i, a), num(j, a))]
    diag = {P(num(k), num(k)) for k in range(W)}
    tgt = P(num(target[0]), num(target[1]))
    for sh in shapes:
        ins = ifsem.inst(sh, NN, W)
        if ins & diag:
            continue            # meets the diagonal (within the window)
        count += 1
        if tgt in ins:
            bad += 1
print('(b) diagonal-avoiding shapes with parameters <= d (d = 0..5): %d checked, %d contain '
      '(d+1, 2d+3) [window %d]' % (count, bad, W))
print('elapsed %.0f s' % (time.time() - T0))
