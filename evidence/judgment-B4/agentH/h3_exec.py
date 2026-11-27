"""H3, the execution gate: composition of case-defined arrows by ES2022 execution with branching
rays (rc.wcut). Calibrations: pred.pred, pred.s, s.pred, p with maps into E; disjointness and
exhaustiveness of composites; associativity on pools; the fresh-output counterexample.
Evidence only. Bounds: ground values of N up to depth 6; the pools listed below."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rc import V, C, S, ZERO, hat, num, wcut, relabel, rename_sorted, canon_E, show, splits, \
    unify, scope, typed_ok, ground_values  # noqa: E402

x = V('N_x')


def arrow(*stars):
    return [list(s) for s in stars]


def inp(t):
    return ('s', +1, 'p', t)


def out(t):
    return ('s', -1, 'o', t)


def comp(g, f, tin, tmid, tout):
    """g o f for arrows with input site p and output site o."""
    f2 = relabel(f, {'o': 'c1'})
    g2 = relabel(g, {'p': 'c2'})
    TY = {'p': tin, 'c1': tmid, 'c2': tmid, 'o': tout}
    res, nd = wcut(f2, g2, [('c1', 'c2', -1)], TYPES=TY)
    return rename_sorted(res), nd


def all_saturated(g, f, tin, tmid, tout):
    """Number of saturated diagrams of the cut union, correct or not (no pruning)."""
    import rc
    f2 = relabel(f, {'o': 'c1'})
    g2 = relabel(g, {'p': 'c2'})
    K = [[('s', +1, 'c1', V(tmid + '_z')), ('s', -1, 'c2', V(tmid + '_z'))]]
    ds, ov = rc.saturated_diagrams(f2 + K + g2, 'D', {}, 10, prune=False)
    assert not ov
    return len(ds)


idN = arrow([inp(x), out(x)])
succ = arrow([inp(x), out(S(x))])
pred = arrow([inp(ZERO), out(ZERO)], [inp(S(x)), out(x)])
etaN = arrow([inp(ZERO), out(ZERO)], [inp(S(x)), out(S(x))])
const0 = arrow([inp(x), out(ZERO)])
min1 = arrow([inp(ZERO), out(ZERO)], [inp(S(x)), out(S(ZERO))])
ss = arrow([inp(x), out(S(S(x)))])
fz = arrow([inp(x), out(V('N_w'))])           # a fresh output: not determinate

a_, b_ = hat('a'), hat('b')
X_, Y_, Z_ = hat('x'), hat('y'), hat('z')
eB = V('E_e')
p_ = arrow([inp(X_), out(a_)], [inp(Y_), out(a_)], [inp(Z_), out(b_)])
idE = arrow([inp(eB), out(eB)])
swap = arrow([inp(X_), out(Y_)], [inp(Y_), out(X_)], [inp(Z_), out(Z_)])
sig1 = arrow([inp(a_), out(X_)], [inp(b_), out(Z_)])
sig2 = arrow([inp(a_), out(Y_)], [inp(b_), out(Z_)])
etaB = arrow([inp(a_), out(a_)], [inp(b_), out(b_)])
constX = arrow([inp(V('B_u')), out(X_)])
idB = arrow([inp(V('B_u')), out(V('B_u'))])


def same(f, g):
    return canon_E(f) == canon_E(g)


def guards(f):
    return [r[3] for st in f for r in st if r[0] == 's' and r[2] == 'p' and r[1] == +1]


def exhaustive_disjoint(f, ty, depth=6):
    """Every ground value up to the depth matches exactly one guard."""
    gs = guards(f)
    for v in ground_values(ty, depth):
        k = sum(1 for g in gs if unify([(v, scope(g, 1))]) is not None)
        if k != 1:
            return False, v, k
    return True, None, None


print('== H3 calibrations (composition = ES2022 execution with branching rays) ==')
cases = [
    ('pred o pred', pred, pred, 'N', 'N', 'N',
     arrow([inp(ZERO), out(ZERO)], [inp(S(ZERO)), out(ZERO)], [inp(S(S(x))), out(x)])),
    ('pred o s', pred, succ, 'N', 'N', 'N', idN),
    ('s o pred', succ, pred, 'N', 'N', 'N',
     arrow([inp(ZERO), out(S(ZERO))], [inp(S(x)), out(S(x))])),
    ('pred o id', pred, idN, 'N', 'N', 'N', pred),
    ('id o pred', idN, pred, 'N', 'N', 'N', pred),
    ('pred o etaN', pred, etaN, 'N', 'N', 'N', arrow([inp(ZERO), out(ZERO)], [inp(S(x)), out(x)])),
    ('p o id_E', p_, idE, 'E', 'E', 'B', p_),
    ('p o swap(x,y)', p_, swap, 'E', 'E', 'B', p_),
    ('p o sigma1', p_, sig1, 'B', 'E', 'B', etaB),
    ('p o sigma2', p_, sig2, 'B', 'E', 'B', etaB),
    ('p o const x', p_, constX, 'B', 'E', 'B', arrow([inp(V('B_u')), out(a_)])),
    ('sigma1 o idB', sig1, idB, 'B', 'B', 'E', sig1),
]
for name, g, f, ti, tm, to, expect in cases:
    res, nd = comp(g, f, ti, tm, to)
    _, ok_s = splits(res, {'p': ti, 'o': to})
    ex = exhaustive_disjoint(res, ti)[0]
    ty = typed_ok(res, {'p': ti, 'o': to})
    nall = all_saturated(g, f, ti, tm, to)
    print('%-16s %-62s saturated=%d correct=%d  expected=%s  disjoint=%s exhaustive=%s typed=%s'
          % (name, show(res), nall, nd, same(res, expect), ok_s, ex, ty))

print()
print('== the mixed diagrams of (pred par pred) o delta, and delta o pred ==')
delta = [[('s', +1, 'p', x), ('s', -1, 'a', x), ('s', -1, 'b', x)]]
predA = relabel(pred, {'p': 'a2', 'o': 'oa'})
predB = relabel(pred, {'p': 'b2', 'o': 'ob'})
TY = {'p': 'N', 'a': 'N', 'b': 'N', 'a2': 'N', 'b2': 'N', 'oa': 'N', 'ob': 'N', 'c1': 'N', 'c2': 'N'}
K = [[('s', +1, 'a', V('N_z')), ('s', -1, 'a2', V('N_z'))], [('s', +1, 'b', V('N_z')), ('s', -1, 'b2', V('N_z'))]]
from rc import saturated_diagrams, equations  # noqa: E402
Xall = delta + K + predA + predB
# all saturated diagrams, correct or not: enumerate with a permissive copy (no pruning) by brute force
import rc  # noqa: E402
P = rc.partner_table(Xall, 'D', {})
print('partners of the wiring rays at a2 and b2:', len(P[(1, 1)]), len(P[(2, 1)]))
tot = 0
for ja in [3, 4]:
    for jb in [5, 6]:
        verts = [0, 1, 2, ja, jb]
        links = {(0, 1): (1, 0), (1, 0): (0, 1), (0, 2): (2, 0), (2, 0): (0, 2),
                 (1, 1): (3, 0), (3, 0): (1, 1), (2, 1): (4, 0), (4, 0): (2, 1)}
        s = unify(equations(Xall, verts, links))
        print('  choice (%s, %s): %s' % ('0' if ja == 3 else 's', '0' if jb == 5 else 's',
                                         'correct' if s is not None else 'unsolvable'))
        tot += 1
res, nd = wcut(delta, predA + predB, [('a', 'a2', -1), ('b', 'b2', -1)], TYPES=TY)
res = rename_sorted(res)
dp, _ = comp(relabel(delta, {}), pred, 'N', 'N', 'N') if False else (None, None)
deltaO = [[('s', +1, 'p', x), ('s', -1, 'oa', x), ('s', -1, 'ob', x)]]
f2 = relabel(pred, {'o': 'c1'})
g2 = relabel(deltaO, {'p': 'c2'})
dpred, _ = wcut(f2, g2, [('c1', 'c2', -1)], TYPES=TY)
print('(pred par pred) o delta =', show(res))
print('delta o pred            =', show(rename_sorted(dpred)))
print('equal up to ~E:', canon_E(res) == canon_E(rename_sorted(dpred)))
eps = [[('s', +1, 'c2', V('N_u'))]]
epred, nd = wcut(relabel(pred, {'o': 'c1'}), eps, [('c1', 'c2', -1)], TYPES=TY)
print('eps o pred              =', show(rename_sorted(epred)), ' (the split counit; eps = [+p(u)])')

print()
print('== p: (p par p) o delta_E versus delta_B o p ==')
TYE = {'p': 'E', 'a': 'E', 'b': 'E', 'a2': 'E', 'b2': 'E', 'oa': 'B', 'ob': 'B', 'c1': 'B', 'c2': 'B'}
dE = [[('s', +1, 'p', eB), ('s', -1, 'a', eB), ('s', -1, 'b', eB)]]
pA = relabel(p_, {'p': 'a2', 'o': 'oa'})
pB = relabel(p_, {'p': 'b2', 'o': 'ob'})
r1, n1 = wcut(dE, pA + pB, [('a', 'a2', -1), ('b', 'b2', -1)], TYPES=TYE)
dB = [[('s', +1, 'c2', V('B_v')), ('s', -1, 'oa', V('B_v')), ('s', -1, 'ob', V('B_v'))]]
r2, n2 = wcut(relabel(p_, {'o': 'c1'}), dB, [('c1', 'c2', -1)], TYPES=TYE)
print('(p par p) o delta_E =', show(rename_sorted(r1)), ' diagrams', n1, '(9 saturated, 3 correct)')
print('delta_B o p         =', show(rename_sorted(r2)))
print('equal up to ~E:', canon_E(r1) == canon_E(r2))
epsB = [[('s', +1, 'c2', V('B_u'))]]
ep, _ = wcut(relabel(p_, {'o': 'c1'}), epsB, [('c1', 'c2', -1)], TYPES=TYE)
print('eps_B o p           =', show(rename_sorted(ep)), ' (the full split of eps_E)')

print()
print('== disjointness needs determinacy: the fresh output fz = [+p(x), -o(w)] ==')
res, nd = comp(pred, fz, 'N', 'N', 'N')
print('pred o fz =', show(res), ' disjoint-split:', splits(res, {'p': 'N', 'o': 'N'})[1],
      ' (two stars, both with guard x: a conflict on every input)')

print()
print('== associativity on pools (all triples), up to ~E ==')
poolN = {'id': idN, 's': succ, 'pred': pred, 'etaN': etaN, 'const0': const0, 'min1': min1,
         'ss': ss, 'predpred': comp(pred, pred, 'N', 'N', 'N')[0]}
bad = 0
tot = 0
for (nf, f), (ng, g), (nh, h) in itertools.product(poolN.items(), repeat=3):
    left = comp(comp(h, g, 'N', 'N', 'N')[0], f, 'N', 'N', 'N')[0]
    right = comp(h, comp(g, f, 'N', 'N', 'N')[0], 'N', 'N', 'N')[0]
    tot += 1
    if canon_E(left) != canon_E(right):
        bad += 1
        print('  MISMATCH', nf, ng, nh, show(left), '|', show(right))
    ok = splits(left, {'p': 'N', 'o': 'N'})[1] and exhaustive_disjoint(left, 'N')[0]
    if not ok:
        print('  composite not a disjoint exhaustive split:', nf, ng, nh, show(left))
        bad += 1
print('N pool: %d triples, %d problems' % (tot, bad))
poolE = {'idE': idE, 'swap': swap,
         'cyc': arrow([inp(X_), out(Y_)], [inp(Y_), out(Z_)], [inp(Z_), out(X_)]),
         'cst': arrow([inp(eB), out(Z_)]),
         'fold': arrow([inp(X_), out(X_)], [inp(Y_), out(X_)], [inp(Z_), out(Z_)])}
bad = 0
tot = 0
for (nf, f), (ng, g), (nh, h) in itertools.product(poolE.items(), repeat=3):
    left = comp(comp(h, g, 'E', 'E', 'E')[0], f, 'E', 'E', 'E')[0]
    right = comp(h, comp(g, f, 'E', 'E', 'E')[0], 'E', 'E', 'E')[0]
    tot += 1
    if canon_E(left) != canon_E(right):
        bad += 1
        print('  MISMATCH', nf, ng, nh)
# then p after
for (nf, f), (ng, g) in itertools.product(poolE.items(), repeat=2):
    left = comp(comp(p_, g, 'E', 'E', 'B')[0], f, 'E', 'E', 'B')[0]
    right = comp(p_, comp(g, f, 'E', 'E', 'E')[0], 'E', 'E', 'B')[0]
    tot += 1
    if canon_E(left) != canon_E(right):
        bad += 1
        print('  MISMATCH p', nf, ng)
print('E pool (+ p last): %d triples, %d mismatches' % (tot, bad))

print()
print('== the absolute generic point [-o(z)] (no input) fed to a split ==')
gpt = [[out(V('N_z'))]]
res, nd = wcut(relabel(gpt, {'o': 'c1'}), relabel(pred, {'p': 'c2'}), [('c1', 'c2', -1)],
               TYPES={'c1': 'N', 'c2': 'N'})
print('pred o [-o(z)] =', show(rename_sorted(res)), ' (two producer stars at o, no guard: not a point, a conflict)')
gpt0 = [[out(ZERO)]]
res, nd = wcut(relabel(gpt0, {'o': 'c1'}), relabel(pred, {'p': 'c2'}), [('c1', 'c2', -1)],
               TYPES={'c1': 'N', 'c2': 'N'})
print('pred o [-o(0)] =', show(rename_sorted(res)))
