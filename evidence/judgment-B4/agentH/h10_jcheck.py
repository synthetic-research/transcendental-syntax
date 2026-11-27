"""Agent J's hypotheses and pole requirements, checked under H's pole sh (rc.py). Evidence only.

(1) J's p example under the thesis/ES2022 duality and under sh.
(2) J's id_E / split_E tests (generic and four ground) under sh.
(3) J's candidate pole (static pruning of alternatives without partner, ES2022 duality,
    identification of alternative choices) against a captured-star test with a constrained
    generic producer; sh on the same test.
(4) (J-H5) derived from membership: a two-input star (AND) fails the par-point test; an uneven
    split (alternatives holding different outputs) fails the generic test by the count up to
    alternatives, with the shape check switched off.
(5) Junk alternatives: observable under unsorted unification if admitted; excluded by typing.
(6) (J-H3a) for par: congruence of eta-refinement under par, over a test family.
(7) (J-H3c) at case-typed placements: id_U versus const u (a singleton type) are identified;
    shared versus unshared fresh names at B outputs are separated in both directions.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, hat, show, pole_sh  # noqa: E402

rc.CONS['U'] = ['u']          # a singleton finite type, for (7)


def R(sign, site, t):
    return ('s', sign, site, t)


x_, y_, z_ = hat('x'), hat('y'), hat('z')
a_, b_ = hat('a'), hat('b')
l_ = ('f', 'l', ())

print('== (1) J1.1(g): p + [-i(x)] + [+o(w)] ==')
TY = {'i': 'E', 'o': 'B'}
p_ = rc.Mem([[R(+1, 'i', x_), R(-1, 'o', a_)], [R(+1, 'i', y_), R(-1, 'o', a_)], [R(+1, 'i', z_), R(-1, 'o', b_)]])
for nm, T in [('ground x', [[R(-1, 'i', x_)], [R(+1, 'o', V('B_w'))]]),
              ('generic', [[R(-1, 'i', V('E_u'))], [R(+1, 'o', V('B_w'))]])]:
    U = rc.norm(p_ + T)
    ds, ov = rc.saturated_diagrams(U, 'D', {}, 8)
    acts = [show([rc.actualise(U, d)]) for d in ds]
    keys, dsc, ovc = rc.classes_up_to_alternatives(U, TY, 8, (p_ + T).owners)
    print('  %-8s ES2022 duality: %d correct saturated diagrams %s;  typed duality: %d diagrams, %d class(es)'
          ' up to alternatives; sh verdict %s' % (nm, len(ds), acts, len(dsc), len(keys), pole_sh(p_ + T, TY)))

print()
print("== (2) J's id_E / split_E tests under sh ==")
TE = {'i': 'E', 'o': 'E'}
idE = rc.Mem([[R(+1, 'i', V('E_x')), R(-1, 'o', V('E_x'))]])
splitE = rc.Mem([[R(+1, 'i', hat(c)), R(-1, 'o', hat(c))] for c in 'xyz'])
rows = []
for tn, tin, tout in [('generic', V('E_u'), V('E_w'))] + [('%s/%s' % (c, d), hat(c), hat(d)) for c in 'xy' for d in 'xy']:
    T = [[R(-1, 'i', tin)], [R(+1, 'o', tout)]]
    rows.append('%s: id %s split %s' % (tn, pole_sh(idE + T, TE), pole_sh(splitE + T, TE)))
print('  ' + '; '.join(rows))


def pole_jcand(member, T, TYPES):
    """J's illustrative candidate (j1_shape (c)), re-implemented: remove the member's alternatives
    whose ray at a designated site has no ES2022 partner in the union; execute with ES2022's
    duality; count correct saturated diagrams up to the choice of alternatives; one class."""
    X = list(member) + list(T)
    P = rc.partner_table(X, 'D', {})
    keep = list(range(len(member), len(X)))
    for i in range(len(member)):
        des = [p for p, r in enumerate(X[i]) if r[0] == 's' and r[2] in TYPES and r[1] == +1]
        if all(P[(i, p)] for p in des):
            keep.append(i)
    keep.sort()
    Y = [X[i] for i in keep]
    own = [0 if i < len(member) else 1 for i in keep]
    Yn = rc.norm(Y)
    alt, _ = rc.splits(Yn, TYPES, own)
    ds, ov = rc.saturated_diagrams(Yn, 'D', {}, 10)
    keys = {rc.canon(d.verts, d.links, Yn, lambda i: ('alt', alt[i]) if i in alt else ('st', i)) for d in ds}
    return (not ov) and len(keys) == 1


print()
print("== (3) J's candidate pole against a captured-star test with a constrained generic producer ==")
TY4 = {'p1': 'N', 'o1': 'N', 'p2': 'N', 'o2': 'N'}
pred1 = [[R(+1, 'p1', ZERO), R(-1, 'o1', ZERO)], [R(+1, 'p1', S(V('N_x'))), R(-1, 'o1', V('N_x'))]]
eta1 = [[R(+1, 'p1', ZERO), R(-1, 'o1', ZERO)], [R(+1, 'p1', S(V('N_x'))), R(-1, 'o1', S(V('N_x')))]]
id1 = [[R(+1, 'p1', V('N_x')), R(-1, 'o1', V('N_x'))]]
id2 = [[R(+1, 'p2', V('N_y')), R(-1, 'o2', V('N_y'))]]
v, w = V('N_v'), V('N_w')
for tn, cons, exp in [('indirect, output s(w)', S(w), 'fail for all three'), ('indirect, output w', w, 'pass for all three')]:
    T = [[R(-1, 'p1', v), R(+1, 'o2', v)], [R(-1, 'p2', ZERO)], [R(+1, 'o1', cons)]]
    out = []
    for nm, m in [('pred par id', pred1 + id2), ('etaN par id', eta1 + id2), ('id par id', id1 + id2)]:
        out.append('%s: J-candidate %s, sh %s' % (nm, pole_jcand(m, T, TY4), pole_sh(rc.Mem(m) + T, TY4)))
    print('  %s (expected %s): %s' % (tn, exp, '; '.join(out)))

print()
print('== (4) (J-H5) from membership ==')
TA = {'p1': 'B', 'p2': 'B', 'o': 'B'}
table = {('a', 'a'): 'a', ('a', 'b'): 'b', ('b', 'a'): 'b', ('b', 'b'): 'b'}
AND = rc.Mem([[R(+1, 'p1', hat(p)), R(+1, 'p2', hat(q)), R(-1, 'o', hat(r))] for (p, q), r in table.items()])
Tpt = [[R(-1, 'p1', V('B_u1')), R(-1, 'p2', V('B_u2'))], [R(+1, 'o', V('B_w'))]]
keys, ds, ov = rc.classes_up_to_alternatives(rc.norm(AND + Tpt), TA, 8, (AND + Tpt).owners)
print('  AND table (stars with two inputs) against the par-point test %s: overflow (solvable cycle) %s; sh %s'
      % (show(Tpt), ov, pole_sh(AND + Tpt, TA)))
TU = {'p': 'B', 'q1': 'B', 'q2': 'B'}
uneven = rc.Mem([[R(+1, 'p', a_), R(-1, 'q1', a_)], [R(+1, 'p', b_), R(-1, 'q2', b_)]])
Tg = [[R(-1, 'p', V('B_u'))], [R(+1, 'q1', V('B_w1'))], [R(+1, 'q2', V('B_w2'))]]
keys, ds, ov = rc.classes_up_to_alternatives(rc.norm(uneven + Tg), TU, 8, (uneven + Tg).owners)
print('  uneven split %s against the generic test: %d correct diagrams, %d classes up to alternatives'
      ' (shape check off) -> fails' % (show(uneven), len(ds), len(keys)))
even = rc.Mem([[R(+1, 'p', a_), R(-1, 'q1', a_), R(-1, 'q2', a_)], [R(+1, 'p', b_), R(-1, 'q1', b_), R(-1, 'q2', b_)]])
keys, ds, ov = rc.classes_up_to_alternatives(rc.norm(even + Tg), TU, 8, (even + Tg).owners)
print('  control, even split (delta_B split): %d correct diagrams, %d class; sh %s' % (len(ds), len(keys), pole_sh(even + Tg, TU)))

print()
print('== (5) junk alternatives ==')
TB = {'i': 'B', 'o': 'B'}
constA = rc.Mem([[R(+1, 'i', a_), R(-1, 'o', a_)], [R(+1, 'i', b_), R(-1, 'o', a_)]])
junk = rc.Mem([[R(+1, 'i', a_), R(-1, 'o', a_)], [R(+1, 'i', b_), R(-1, 'o', a_)], [R(+1, 'i', l_), R(-1, 'o', b_)]])
Tj = [[R(-1, 'i', V('B_u'))], [R(+1, 'o', b_)]]
print('  const a versus const a + junk [+i(l), -o(b)] against %s, untyped admitted: %s versus %s;'
      ' junk arrow in the typed universe: %s' % (show(Tj), pole_sh(constA + Tj, TB, check_typed=False),
                                                 pole_sh(junk + Tj, TB, check_typed=False), rc.typed_ok(junk, TB)))

print()
print('== (6) (J-H3a) for par: eta_B par g versus id_B par g, g in {id_E, p} ==')
TP = {'i': 'B', 'o': 'B', 'i2': 'E', 'o2': 'E', 'o3': 'B'}
idB = [[R(+1, 'i', V('B_x')), R(-1, 'o', V('B_x'))]]
etaB = [[R(+1, 'i', a_), R(-1, 'o', a_)], [R(+1, 'i', b_), R(-1, 'o', b_)]]
gs = {'id_E': ([[R(+1, 'i2', V('E_y')), R(-1, 'o2', V('E_y'))]], 'o2'),
      'p': ([[R(+1, 'i2', x_), R(-1, 'o3', a_)], [R(+1, 'i2', y_), R(-1, 'o3', a_)],
             [R(+1, 'i2', z_), R(-1, 'o3', b_)]], 'o3')}
random.seed(31)
for gn, (g, og) in gs.items():
    pays = {'i': [a_, b_, V('B_u')], 'o': [a_, b_, V('B_w')], 'i2': [x_, y_, z_, V('E_u')],
            og: ([x_, y_, z_, V('E_w')] if og == 'o2' else [a_, b_, V('B_v')])}
    rays = [R(-1, s, t) for s in ('i', 'i2') for t in pays[s]] + [R(+1, s, t) for s in ('o', og) for t in pays[s]]
    tests = []
    for _ in range(1500):
        T = []
        for _ in range(random.randint(1, 4)):
            T.append(random.sample(rays, random.randint(1, 2)))
        tests.append(T)
    bad = sum(1 for T in tests if pole_sh(rc.Mem(idB + g) + T, TP) != pole_sh(rc.Mem(etaB + g) + T, TP))
    npass = sum(1 for T in tests if pole_sh(rc.Mem(idB + g) + T, TP))
    print('  g = %-5s: %d random typed tests (1-4 stars of 1-2 rays), %d passed by id_B par g, %d separate'
          % (gn, len(tests), npass, bad))

print()
print('== (7) (J-H3c) at case-typed placements ==')
TUu = {'i': 'U', 'o': 'U'}
idU = rc.Mem([[R(+1, 'i', V('U_x')), R(-1, 'o', V('U_x'))]])
cU = rc.Mem([[R(+1, 'i', V('U_x')), R(-1, 'o', hat('u'))]])
pool = [R(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in (hat('u'), V('U_v'), V('U_w'))]
st = [[r] for r in pool] + [list(c) for c in itertools.combinations(pool, 2)]
testsU = [[]] + [[s] for s in st] + [list(c) for c in itertools.combinations(st, 2)]
bad = sum(1 for T in testsU if pole_sh(idU + T, TUu) != pole_sh(cU + T, TUu))
print('  id_U versus const u (not ~E): %d typed tests, %d separate  (identified by eta: both refine to [+i(u), -o(u)])'
      % (len(testsU), bad))
TF = {'i': 'B', 'a': 'B', 'b': 'B'}
shared = rc.Mem([[R(+1, 'i', V('B_x')), R(-1, 'a', V('B_z')), R(-1, 'b', V('B_z'))]])
unshared = rc.Mem([[R(+1, 'i', V('B_x')), R(-1, 'a', V('B_z1')), R(-1, 'b', V('B_z2'))]])
T1 = [[R(-1, 'i', a_)], [R(+1, 'a', a_)], [R(+1, 'b', b_)]]
T2 = [[R(+1, 'a', a_), R(+1, 'b', b_)], [R(-1, 'i', a_)], []]
print('  shared versus unshared fresh name at B outputs: probe %s -> %s / %s; cycle test with a blank star %s -> %s / %s'
      % (show(T1), pole_sh(shared + T1, TF), pole_sh(unshared + T1, TF),
         show(T2[:2]) + ' + []', pole_sh(shared + T2, TF), pole_sh(unshared + T2, TF)))

print()
print('== (8) (J-H6) on par-domains: arrows B par E -> E par B against sequent tests ==')
# tests: producers at the inputs (separate points, or one par-point star holding both inputs, with
# values or sorted variables), consumers at each output (eps, the exhaustive split, or nothing)
TS = {'p0': 'B', 'p1': 'E', 'q0': 'E', 'q1': 'B'}
vB = [a_, b_, V('B_u')]
vE = [x_, y_, z_, V('E_u')]
prods = [[[R(-1, 'p0', s)], [R(-1, 'p1', t)]] for s in vB for t in vE] + \
        [[[R(-1, 'p0', s), R(-1, 'p1', t)]] for s in vB for t in vE]
consE = [[[R(+1, 'q0', V('E_w'))]], [[R(+1, 'q0', hat(c))] for c in 'xyz'], []]
consB = [[[R(+1, 'q1', V('B_w'))]], [[R(+1, 'q1', hat(c))] for c in 'ab'], []]
seq = [P + c0 + c1 for P in prods for c0 in consE for c1 in consB]
fE = {'a': 'y', 'b': 'z'}        # q0 attached to p0 (B -> E)
fB = {'x': 'a', 'y': 'b', 'z': 'a'}   # q1 attached to p1 (E -> B)
arrow = [[R(+1, 'p0', hat(c)), R(-1, 'q0', hat(fE[c]))] for c in 'ab'] + \
        [[R(+1, 'p1', hat(c)), R(-1, 'q1', hat(fB[c]))] for c in 'xyz']
cross = [[R(+1, 'p0', hat(c))] for c in 'ab'] + \
        [[R(+1, 'p1', hat(c)), R(-1, 'q0', hat(c)), R(-1, 'q1', hat(fB[c]))] for c in 'xyz']
partial = arrow[:-1]               # drops the z-alternative at p1
for nm, f in [('separable arrow', arrow), ('both outputs on p1', cross), ('non-exhaustive at p1', partial)]:
    ok = sum(1 for T in seq if pole_sh(rc.Mem(f) + T, TS))
    print('  %-22s passes %d of %d sequent tests' % (nm, ok, len(seq)))
print('  split by producer shape: par-point star (the sequent tests) / two separate points (not tests of')
print('  the sequent: each block then forms its own component)')
pp = [P + c0 + c1 for P in prods[len(vB) * len(vE):] for c0 in consE for c1 in consB]
sp = [P + c0 + c1 for P in prods[:len(vB) * len(vE)] for c0 in consE for c1 in consB]
for nm, f in [('separable arrow', arrow), ('both outputs on p1', cross), ('non-exhaustive at p1', partial)]:
    ok1 = sum(1 for T in pp if pole_sh(rc.Mem(f) + T, TS))
    ok2 = sum(1 for T in sp if pole_sh(rc.Mem(f) + T, TS))
    fails = [show(T[:1]) for T in pp if not pole_sh(rc.Mem(f) + T, TS)]
    print('  %-22s par-point tests: %d of %d pass; separate points: %d of %d pass; first failing par-point test: %s'
          % (nm, ok1, len(pp), ok2, len(sp), fails[0] if fails else '-'))

print()
print('== (9) (J-H3b) on N: maps N -> N, separated by closed points iff their functions differ ==')
TN = {'p': 'N', 'o': 'N'}
X0 = V('N_x')
num = rc.num


def rule(pat, out):
    return [R(+1, 'p', pat), R(-1, 'o', out)]


maps = {
    'id': [rule(X0, X0)],
    'id split1': [rule(ZERO, ZERO), rule(S(X0), S(X0))],
    'id split2': [rule(ZERO, ZERO), rule(S(ZERO), S(ZERO)), rule(S(S(X0)), S(S(X0)))],
    'succ': [rule(X0, S(X0))],
    'pred': [rule(ZERO, ZERO), rule(S(X0), X0)],
    'pred split': [rule(ZERO, ZERO), rule(S(ZERO), ZERO), rule(S(S(X0)), S(X0))],
    'const0': [rule(X0, ZERO)],
    'const0 split': [rule(ZERO, ZERO), rule(S(X0), ZERO)],
    'min1': [rule(ZERO, ZERO), rule(S(X0), S(ZERO))],
    'swap01': [rule(ZERO, S(ZERO)), rule(S(ZERO), ZERO), rule(S(S(X0)), S(S(X0)))],
}


def fun(f, n):
    for st in f:
        pat, outt = st[0][3], st[1][3]
        s = rc.unify([(num(n), rc.scope(pat, 1))])
        if s is not None:
            return rc.show_t(rc.resolve(rc.scope(outt, 1), s))
    return None


depth = 6
probes = [[[R(-1, 'p', num(n))], [R(+1, 'o', num(m))]] for n in range(depth) for m in range(depth + 2)]
bad_same = bad_diff = 0
pairs = 0
for (n1, f1), (n2, f2) in itertools.combinations(maps.items(), 2):
    pairs += 1
    same = all(fun(f1, n) == fun(f2, n) for n in range(12))
    v1 = [pole_sh(rc.Mem(f1) + T, TN) for T in probes]
    v2 = [pole_sh(rc.Mem(f2) + T, TN) for T in probes]
    fwd = any(a and not b for a, b in zip(v1, v2))
    bwd = any(b and not a for a, b in zip(v1, v2))
    if same and (fwd or bwd):
        bad_same += 1
        print('  SEPARATED, same function:', n1, n2)
    if not same and not (fwd and bwd):
        bad_diff += 1
        print('  NOT separated both ways, different functions:', n1, n2)
print('  %d pairs of maps (functions compared on 0..11; probes [-p(n)]+[+o(m)], n < %d, m < %d):'
      ' %d same-function pairs separated, %d different-function pairs not separated both ways'
      % (pairs, depth, depth + 2, bad_same, bad_diff))
