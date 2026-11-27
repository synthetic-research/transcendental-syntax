"""H4, the finiteness gate. Evidence only.
(1) The cut union of R_c arrows has finitely many saturated diagrams, exactly
    sum over f-stars of the product over its cut outputs of the number of g-stars facing it,
    even when its dependency graph is cyclic (alternatives sharing the wiring stars).
(2) Iterated composites of pred grow linearly: pred^n has n+1 alternatives.
(3) The boundary: recursion through an internal site (is-even) is outside the admissible shape;
    against the generic test it has unboundedly many correct saturated classes (one per
    unfolding), against each ground test exactly one."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, hat, num, show  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


a_, b_ = hat('a'), hat('b')
print('== (1) a cut whose dependency graph is cyclic ==')
dsplit = [[R(+1, 'in', a_), R(-1, 'a', a_), R(-1, 'b', a_)], [R(+1, 'in', b_), R(-1, 'a', b_), R(-1, 'b', b_)]]
idd = [[R(+1, 'a2', V('B_x')), R(-1, 'oa', V('B_x'))], [R(+1, 'b2', V('B_y')), R(-1, 'ob', V('B_y'))]]
K = [[R(+1, 'a', V('B_z')), R(-1, 'a2', V('B_z'))], [R(+1, 'b', V('B_z')), R(-1, 'b2', V('B_z'))]]
X = dsplit + K + idd
P = rc.partner_table(X, 'D', {})
print('wiring K_a f-side ray partners:', P[(2, 0)], ' K_b f-side ray partners:', P[(3, 0)],
      ' (so K_a - A_a - K_b - A_b - K_a is a cycle of the dependency graph)')
ds, ov = rc.saturated_diagrams(X, 'D', {}, 12, prune=False)
print('saturated diagrams (correct or not): %d, overflow: %s; predicted sum over f-stars of products: %d'
      % (len(ds), ov, 1 * 1 + 1 * 1))
res, nd = rc.wcut(dsplit, idd, [('a', 'a2', -1), ('b', 'b2', -1)])
print('composite:', show(rc.rename_sorted(res)))

print()
print('== (2) iterated pred ==')
pred = [[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(V('N_x'))), R(-1, 'o', V('N_x'))]]


def comp(g, f):
    res, nd = rc.wcut(rc.relabel(f, {'o': 'c1'}), rc.relabel(g, {'p': 'c2'}), [('c1', 'c2', -1)],
                      TYPES={'c1': 'N', 'c2': 'N'})
    return rc.rename_sorted(res), nd


f = pred
for n in range(2, 7):
    f, nd = comp(pred, f)
    print('pred^%d: %d alternatives, %d correct saturated diagrams in the last cut:' % (n, len(f), nd), show(f))

print()
print('== (3) the boundary: is-even by recursion through an internal site k ==')
TY = {'p': 'N', 'k': 'N', 'o': 'B'}
y = V('N_y')
iseven = [[R(+1, 'p', ZERO), R(-1, 'o', a_)], [R(+1, 'p', S(ZERO)), R(-1, 'o', b_)],
          [R(+1, 'p', S(S(y))), R(-1, 'k', y)],
          [R(+1, 'k', ZERO), R(-1, 'o', a_)], [R(+1, 'k', S(ZERO)), R(-1, 'o', b_)],
          [R(+1, 'k', S(S(y))), R(-1, 'k', y)]]
print('(typed duality Dc at the N-typed sites p, k and the B-typed site o; classes up to alternatives)')
for VB in (6, 8, 10, 12):
    gen = [[R(-1, 'p', V('N_v'))], [R(+1, 'o', V('B_w'))]]
    keys, ds, ov = rc.classes_up_to_alternatives(rc.norm(iseven + gen), TY, VB)
    print('generic test, vertex bound %2d: %d classes up to alternatives (%d diagrams), overflow %s'
          % (VB, len(keys), len(ds), ov))
for n in range(7):
    T = [[R(-1, 'p', num(n))], [R(+1, 'o', V('B_w'))]]
    X = rc.norm(iseven + T)
    keys, ds, ov = rc.classes_up_to_alternatives(X, TY, 2 * n + 6)
    outs = sorted({rc.show_t(r[3]) for d in ds for r in rc.actualise(X, d) if r[0] == 's'})
    print('ground test p = %d: %d classes up to alternatives (%d diagrams), overflow %s, residual site rays %s'
          % (n, len(keys), len(ds), ov, outs))
print('(the overflow on ground tests comes from the k-chains, which can always be extended by one more')
print(' unfolding before failing; every completed correct diagram is the one computing parity)')
