"""VH t4: J's requirements under P_sh (H section 1.13): (J-H3c) id_U vs const u with a correctly
sorted singleton type U; shared vs unshared fresh names; (P1) solvable cycles; (P4) totality;
(J-H5) the uneven split and two-input stars; (J-H6) membership on par-domains. Evidence only."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from vh import Var, hat, ZERO, suc, num, ray, cstr, verdict, partners, diagrams, splits, canon, \
    ports_shadow  # noqa: E402

a_, b_, u_ = hat('a'), hat('b'), hat('u')
print('== (J-H3c) id_U versus const u, U = {u} correctly sorted ==')
TU = {'i': 'U', 'o': 'U'}
xu = Var('x', 'U')
idU = [[ray(+1, 'i', xu), ray(-1, 'o', xu)]]
cU = [[ray(+1, 'i', xu), ray(-1, 'o', u_)]]
pool = [ray(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in (u_, Var('v', 'U'), Var('w', 'U'))]
st = [[r] for r in pool] + [list(c) for c in itertools.combinations(pool, 2)]
tests = [[]] + [[s] for s in st] + [list(c) for c in itertools.combinations(st, 2)]
rng = random.Random(3)
tests += [rng.sample(st, 3) for _ in range(3000)]
sep = [T for T in tests if verdict(idU, T, TU) != verdict(cU, T, TU)]
npass = sum(verdict(idU, T, TU) for T in tests)
print('  %d typed tests (H\'s family of all <= 2-star tests, plus 3000 random 3-star ones): id_U passes %d;'
      ' %d separate' % (len(tests), npass, len(sep)))
for T in sep[:3]:
    print('    SEPARATING', cstr(T))
print('  examples: generic [-i(v)]+[+o(w)]:', verdict(idU, [[ray(-1, 'i', Var('v', 'U'))], [ray(+1, 'o', Var('w', 'U'))]], TU),
      verdict(cU, [[ray(-1, 'i', Var('v', 'U'))], [ray(+1, 'o', Var('w', 'U'))]], TU))

print()
print('== shared versus unshared fresh name at B outputs (not determinate arrows) ==')
TF = {'i': 'B', 'a': 'B', 'b': 'B'}
xb, zb = Var('x', 'B'), Var('z', 'B')
shared = [[ray(+1, 'i', xb), ray(-1, 'a', zb), ray(-1, 'b', zb)]]
unshared = [[ray(+1, 'i', xb), ray(-1, 'a', Var('z1', 'B')), ray(-1, 'b', Var('z2', 'B'))]]
T1 = [[ray(-1, 'i', a_)], [ray(+1, 'a', a_)], [ray(+1, 'b', b_)]]
T2 = [[ray(+1, 'a', a_), ray(+1, 'b', b_)], [ray(-1, 'i', a_)], []]
print('  probe %s: shared %s, unshared %s' % (cstr(T1), verdict(shared, T1, TF), verdict(unshared, T1, TF)))
print('  cycle test %s + []: shared %s, unshared %s' % (cstr(T2[:2]), verdict(shared, T2, TF, detail=True),
                                                      verdict(unshared, T2, TF, detail=True)))

print()
print('== (P1) solvable cycles: the class count grows with the vertex bound ==')
TA = {'p1': 'B', 'p2': 'B', 'o': 'B'}
AND = [[ray(+1, 'p1', hat(p)), ray(+1, 'p2', hat(q)), ray(-1, 'o', hat('a' if (p, q) == ('b', 'b') else 'b'))]
       for p in 'ab' for q in 'ab']
Tpt = [[ray(-1, 'p1', Var('u1', 'B')), ray(-1, 'p2', Var('u2', 'B'))], [ray(+1, 'o', Var('w', 'B'))]]
for VB in (6, 8, 10):
    X = AND + Tpt
    P = partners(X, TA, 'Dc')
    ds, ov = diagrams(X, P, VB)
    print('  AND table vs par-point test, VB=%d: %d correct saturated diagrams, overflow %s; P_sh %s'
          % (VB, len(ds), ov, verdict(AND, Tpt, TA, VB)))
TB = {'i': 'B', 'o': 'B'}
idB = [[ray(+1, 'i', xb), ray(-1, 'o', xb)]]
Hc = [[ray(-1, 'i', Var('v', 'B')), ray(+1, 'o', a_)]]
for VB in (6, 8, 10):
    X = idB + Hc
    ds, ov = diagrams(X, partners(X, TB, 'Dc'), VB)
    print('  id_B vs double link [-i(v), +o(a)], VB=%d: %d correct saturated diagrams (cyclic covers), overflow %s'
          % (VB, len(ds), ov))

print()
print('== (P4) totality ==')
p_ = [[ray(+1, 'i', hat('x')), ray(-1, 'o', a_)], [ray(+1, 'i', hat('y')), ray(-1, 'o', a_)],
      [ray(+1, 'i', hat('z')), ray(-1, 'o', b_)]]
TE = {'i': 'E', 'o': 'B'}
for c in 'xyz':
    T = [[ray(-1, 'i', hat(c))], [ray(+1, 'o', Var('w', 'B'))]]
    print('  point %s: p %s, p without z %s' % (c, verdict(p_, T, TE, detail=True), verdict(p_[:2], T, TE, detail=True)))

print()
print('== (J-H5) uneven split, shape check off and on ==')
TU2 = {'p': 'B', 'q1': 'B', 'q2': 'B'}
uneven = [[ray(+1, 'p', a_), ray(-1, 'q1', a_)], [ray(+1, 'p', b_), ray(-1, 'q2', b_)]]
even = [[ray(+1, 'p', a_), ray(-1, 'q1', a_), ray(-1, 'q2', a_)], [ray(+1, 'p', b_), ray(-1, 'q1', b_), ray(-1, 'q2', b_)]]
Tg = [[ray(-1, 'p', Var('v', 'B'))], [ray(+1, 'q1', Var('w1', 'B'))], [ray(+1, 'q2', Var('w2', 'B'))]]
for nm, M in [('uneven', uneven), ('even', even)]:
    X = M + Tg
    side = [0] * len(M) + [1] * len(Tg)
    ds, ov = diagrams(X, partners(X, TU2, 'Dc'))
    alt, ok = splits(X, side, TU2)
    pt = ports_shadow(X)
    vh.NRAYS = {i: len(s) for i, s in enumerate(X)}
    keys = {canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i), lambda i, p: pt[i][p])[0] for v, l in ds}
    print('  %-7s: %d correct saturated diagrams, %d shadows (shape check off); shape ok %s; P_sh %s'
          % (nm, len(ds), len(keys), ok, verdict(M, Tg, TU2)))

print()
print('== (J-H6) membership on par-domains B par E -> E par B ==')
TS = {'p0': 'B', 'p1': 'E', 'q0': 'E', 'q1': 'B'}
vB = [a_, b_, Var('uB', 'B')]
vE = [hat('x'), hat('y'), hat('z'), Var('uE', 'E')]
pp = [[[ray(-1, 'p0', s), ray(-1, 'p1', t)]] for s in vB for t in vE]
sp = [[[ray(-1, 'p0', s)], [ray(-1, 'p1', t)]] for s in vB for t in vE]
consE = [[[ray(+1, 'q0', Var('w', 'E'))]], [[ray(+1, 'q0', hat(c))] for c in 'xyz'], []]
consB = [[[ray(+1, 'q1', Var('w', 'B'))]], [[ray(+1, 'q1', hat(c))] for c in 'ab'], []]
fE = {'a': 'y', 'b': 'z'}
fB = {'x': 'a', 'y': 'b', 'z': 'a'}
arrow = [[ray(+1, 'p0', hat(c)), ray(-1, 'q0', hat(fE[c]))] for c in 'ab'] + \
        [[ray(+1, 'p1', hat(c)), ray(-1, 'q1', hat(fB[c]))] for c in 'xyz']
cross = [[ray(+1, 'p0', hat(c))] for c in 'ab'] + \
        [[ray(+1, 'p1', hat(c)), ray(-1, 'q0', hat(c)), ray(-1, 'q1', hat(fB[c]))] for c in 'xyz']
partial = arrow[:-1]
for nm, f in [('separable arrow', arrow), ('both outputs on p1', cross), ('non-exhaustive at p1', partial)]:
    r1 = [P + c0 + c1 for P in pp for c0 in consE for c1 in consB]
    r2 = [P + c0 + c1 for P in sp for c0 in consE for c1 in consB]
    ok1 = sum(verdict(f, T, TS) for T in r1)
    ok2 = sum(verdict(f, T, TS) for T in r2)
    fails = [cstr(T[:1]) for T in r1 if not verdict(f, T, TS)]
    print('  %-22s par-point tests %d/%d pass; separate points %d/%d pass; failing par-point producers: %s'
          % (nm, ok1, len(r1), ok2, len(r2), sorted(set(fails))[:4]))
