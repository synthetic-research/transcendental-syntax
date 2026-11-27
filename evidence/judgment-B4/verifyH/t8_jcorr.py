"""VH t8: H's corrections to J (H section 1.13). (a) J1.5's junk clause: a junk alternative is
observable when admitted (untyped universe, Robinson unification). (b) J's illustrative pole,
re-implemented from J's own j1_shape.py (prune the member stars whose designated rays have no
ES2022 partner; execute under ES2022's duality; count correct saturated diagrams with every
member star relabelled 'alt'), on H's indirect test. Evidence only."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from vh import Var, hat, ZERO, suc, ray, cstr, verdict, partners, diagrams, canon, L  # noqa: E402

a_, b_ = hat('a'), hat('b')
print('== (a) junk ==')
TB = {'i': 'B', 'o': 'B'}
constA = [[ray(+1, 'i', a_), ray(-1, 'o', a_)], [ray(+1, 'i', b_), ray(-1, 'o', a_)]]
junk = constA + [[ray(+1, 'i', L), ray(-1, 'o', b_)]]
T = [[ray(-1, 'i', Var('u', 'B'))], [ray(+1, 'o', b_)]]
print('  test %s, untyped universe: const a (split) %s; const a + junk %s'
      % (cstr(T), verdict(constA, T, TB, typing='none', detail=True), verdict(junk, T, TB, typing='none', detail=True)))
print('  typed universe: const a + junk is typed: %s (so it fails every test: %s)'
      % (vh.typed(junk, TB), verdict(junk, T, TB)))
# also: is the junk member separated from its own canonical split by a TYPED test? (no: it is not typed)

print('== (b) J\'s illustrative pole on the indirect test ==')


def jpole(member, T, desig):
    X = list(T) + list(member)
    P = partners(X, {}, 'D')
    keep = list(range(len(T)))
    for i in range(len(T), len(X)):
        des = [p for p, r in enumerate(X[i]) if r[0] == 'ray' and r[2] in desig]
        if all(P[(i, p)] for p in des):
            keep.append(i)
    Y = [X[i] for i in keep]
    lab = {n: ('alt',) for n, i in enumerate(keep) if i >= len(T)}
    ds, ov = diagrams(Y, partners(Y, {}, 'D'), 10)
    vh.NRAYS = {i: len(s) for i, s in enumerate(Y)}
    keys = {canon(v, l, lambda i: lab.get(i, ('t', i)), lambda i, p: p)[0] for v, l in ds}
    return len(ds), len(keys), ov


N = 'N'
x, y, v, w = Var('x', N), Var('y', N), Var('v', N), Var('w', N)
T4 = {'p1': N, 'o1': N, 'p2': N, 'o2': N}
predp = [[ray(+1, 'p1', ZERO), ray(-1, 'o1', ZERO)], [ray(+1, 'p1', suc(x)), ray(-1, 'o1', x)]]
etap = [[ray(+1, 'p1', ZERO), ray(-1, 'o1', ZERO)], [ray(+1, 'p1', suc(x)), ray(-1, 'o1', suc(x))]]
id1 = [[ray(+1, 'p1', x), ray(-1, 'o1', x)]]
id2 = [[ray(+1, 'p2', y), ray(-1, 'o2', y)]]
for nm_o, out in [('s(w)', suc(w)), ('w', w)]:
    Tind = [[ray(-1, 'p1', v), ray(+1, 'o2', v)], [ray(-1, 'p2', ZERO)], [ray(+1, 'o1', out)]]
    print('  indirect test %s:' % cstr(Tind))
    for nm, M in [('pred par id', predp + id2), ('etaN par id', etap + id2), ('id par id', id1 + id2)]:
        nd, nc, ov = jpole(M, Tind, {'p1', 'p2'})
        print('    %-12s J pole: %d correct saturated diagrams, %d classes -> %s;  P_sh %s'
              % (nm, nd, nc, nc == 1 and not ov, verdict(M, Tind, T4)))
# J's own calibration tests for its pole (j1_shape (c)): id_E versus split_E
TE = {'i': 'E', 'o': 'E'}
e = Var('e', 'E')
idE = [[ray(+1, 'i', e), ray(-1, 'o', e)]]
splitE = [[ray(+1, 'i', hat(c)), ray(-1, 'o', hat(c))] for c in 'xyz']
for tin, tout in [(Var('u', 'E'), Var('w', 'E'))] + [(hat(c), hat(d)) for c in 'xy' for d in 'xy']:
    T = [[ray(-1, 'i', tin)], [ray(+1, 'o', tout)]]
    r = [jpole(M, T, {'i'}) for M in (idE, splitE)]
    print('  J pole, %s: id_E %s, split_E %s' % (cstr(T), r[0], r[1]))
