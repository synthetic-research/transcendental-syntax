"""D6 boundaries (evidence; the hand arguments are in the report).
(A) beyond R_c shape: determinate exhaustive stars with several output rays at o satisfy the copy
    law on the nose and the discard law up to ~=_c, yet are not members, hence ~=_c to no
    admissible arrow; and two other non-R_c shapes fail a law.
(B) par-stage domains {i0:A0, i1:A1, o:B}: separable candidates (outputs on the i0-holder, a
    consumer on i1, either possibly partial): membership, the copy law with the par-copier, the
    discard law with eps_A0 (+) eps_A1; and the two-input star pack, outside the shape.
(C) the untyped universe (no typing; VH's junk co-points): the generic point leaves A, and
    membership alone forces determinacy, one-value fresh outputs included.
(D) the one-value precision: fresh variables of one-value sorts are ~=_c to their value, satisfy
    the copy law up to ~=_c but not on the nose; a fresh variable of a sort with >= 2 values
    makes some fibre have >= 2 elements, so no determinate arrow is ~=_c to it."""
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from d3_discard import copoints, sequent_tests  # noqa: E402
from dt import V, ray, pair, inl, inr, UNIT, A_, B_, ONE, TWO, THREE, Prod, Sum  # noqa: E402

rng = random.Random(606)
NB = int(os.environ.get('DT_NB', '300'))


def battery(X, Y, sites, TY, n):
    sep = und = inf_ = 0
    for _ in range(n):
        T = G.rand_test(sites, rng)
        v1, v2 = dt.judge(X, T, TY), dt.judge(Y, T, TY)
        if v1 is None or v2 is None:
            und += 1
            continue
        if 'pass' in (v1, v2):
            inf_ += 1
        if v1 != v2:
            sep += 1
            if sep <= 2:
                print('      separating test:', dt.cstr(T))
    return dict(tests=n, undecided=und, informative=inf_, separations=sep)


def ground_functions(A, B):
    import itertools
    vs = dt.values(A)
    for img in itertools.product(dt.values(B), repeat=len(vs)):
        yield dt.cand(list(zip(vs, img)))


print('== (A) beyond R_c shape: several output rays per star')
x1, x2 = V('x', ONE), V('x', TWO)
multi = [('1 -> 1: [+i(x), -o(*), -o(*)]', ONE, ONE, [[ray(+1, 'i', x1), ray(-1, 'o', UNIT), ray(-1, 'o', UNIT)]]),
         ('1 -> 2: [+i(x), -o(a), -o(b)]', ONE, TWO, [[ray(+1, 'i', x1), ray(-1, 'o', A_), ray(-1, 'o', B_)]]),
         ('2 -> 2: a |-> (a, b), b |-> (b, b)', TWO, TWO,
          [[ray(+1, 'i', A_), ray(-1, 'o', A_), ray(-1, 'o', B_)], [ray(+1, 'i', B_), ray(-1, 'o', B_), ray(-1, 'o', B_)]])]
for name, A, B, P in multi:
    L = dt.wired_cut(P, dt.delta(B), [('o', 'i', B)])
    R = dt.wired_cut(dt.delta(A, i='i', o0='c0', o1='c1'), dt.par2(P), [('c0', 'i0', A), ('c1', 'i1', A)])
    E = dt.discard_side(P, B)
    print('  %s' % name)
    print('    delta o P       = %s' % dt.cstr(L[0]))
    print('    (P par P) o del = %s' % dt.cstr(R[0]))
    print('    copy law on the nose (~ps): %s' % (dt.canon_ps(L[0]) == dt.canon_ps(R[0])))
    print('    eps o P = %s ; ~ps eps_A: %s' % (dt.cstr(E[0]), dt.canon_ps(E[0]) == dt.canon_ps(dt.counit(A))))
    print('    discard law up to ~=_c, battery at {i}:', battery(E[0], dt.counit(A), {'i': (+1, A)}, {'i': A}, NB // 3))
    TY = {'i': A, 'o': B}
    T = [[ray(-1, 'i', dt.values(A)[0])], [ray(+1, 'o', V('w', B))]]
    vP = dt.judge(P, T, TY)
    va = [dt.judge(g, T, TY) for g in ground_functions(A, B)]
    print('    sequent test [-i(c)] + eps: P -> %s ; every admissible arrow (%d ground functions) -> %s'
          % (vP, len(va), sorted(set(va))))
others = [('bystander output: [+i(x)] + [-o(a)]', ONE, TWO, [[ray(+1, 'i', x1)], [ray(-1, 'o', A_)]]),
          ('no output: [+i(x)]', ONE, TWO, [[ray(+1, 'i', x1)]])]
for name, A, B, P in others:
    L = dt.wired_cut(P, dt.delta(B), [('o', 'i', B)])
    R = dt.wired_cut(dt.delta(A, i='i', o0='c0', o1='c1'), dt.par2(P), [('c0', 'i0', A), ('c1', 'i1', A)])
    E = dt.discard_side(P, B)
    TY3 = {'i': A, 'o0': B, 'o1': B}
    print('  %s' % name)
    print('    delta o P = %s | (P par P) o delta = %s | eps o P = %s' % (dt.cstr(L[0]), dt.cstr(R[0]), dt.cstr(E[0])))
    print('    copy law ~=_c battery:', battery(L[0], R[0], {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}, TY3, NB // 3))
    print('    discard law ~=_c battery:', battery(E[0], dt.counit(A), {'i': (+1, A)}, {'i': A}, NB // 3))

print('\n== (B) par-stage domains {i0:A0, i1:A1, o:B}')


def par_dom_copy(f, A0, A1, B):
    """(delta_B o f, (f par f) o delta_{A0 par A1}) at {i0, i1, o0, o1}"""
    L = dt.wired_cut(f, dt.delta(B, i='i', o0='o0', o1='o1'), [('o', 'i', B)])
    x, y = V('x', A0), V('y', A1)
    D = [[ray(+1, 'i0', x), ray(-1, 'c00', x), ray(-1, 'c10', x)],
         [ray(+1, 'i1', y), ray(-1, 'c01', y), ray(-1, 'c11', y)]]
    F0 = dt.relabel(f, {'i0': 'j00', 'i1': 'j01', 'o': 'o0'})
    F1 = dt.relabel([dt.fresh_star(s) for s in f], {'i0': 'j10', 'i1': 'j11', 'o': 'o1'})
    R = dt.wired_cut(D, F0 + F1, [('c00', 'j00', A0), ('c01', 'j01', A1), ('c10', 'j10', A0), ('c11', 'j11', A1)])
    return L, R


def par_points(A0, A1):
    """typed par-points: the components renamed apart, plus the correlated [-i0(x), -i1(x)]
    when A0 = A1."""
    pts = []
    for a0 in dt.vta.terms(A0):
        for a1 in dt.vta.terms(A1):
            pts.append([ray(-1, 'i0', dt.tag(a0, 'L')), ray(-1, 'i1', dt.tag(a1, 'R'))])
    if A0 == A1:
        z = V('z', A0)
        pts.append([ray(-1, 'i0', z), ray(-1, 'i1', z)])
    return pts


def par_dom_member(f, A0, A1, B):
    TY = {'i0': A0, 'i1': A1, 'o': B}
    for p in par_points(A0, A1):
        for C in copoints(B, rng):
            T = [p] + C
            v = dt.judge(f, T, TY)
            if v != 'pass':
                return False
    return True


cases = []
y2 = V('y', TWO)
v2 = V('v', TWO)
cases.append(('first projection: [+i0(x), -o(x)] + [+i1(y)]', TWO, TWO, TWO,
              [[ray(+1, 'i0', x2), ray(-1, 'o', x2)], [ray(+1, 'i1', y2)]]))
cases.append(('fresh output: [+i0(x), -o(v)] + [+i1(y)]', TWO, TWO, TWO,
              [[ray(+1, 'i0', x2), ray(-1, 'o', v2)], [ray(+1, 'i1', y2)]]))
cases.append(('partial consumer: [+i0(x), -o(x)] + [+i1(a)]', TWO, TWO, TWO,
              [[ray(+1, 'i0', x2), ray(-1, 'o', x2)], [ray(+1, 'i1', A_)]]))
cases.append(('split consumer: [+i0(x), -o(x)] + [+i1(a)] + [+i1(b)]', TWO, TWO, TWO,
              [[ray(+1, 'i0', x2), ray(-1, 'o', x2)], [ray(+1, 'i1', A_)], [ray(+1, 'i1', B_)]]))
cases.append(('outputs on i1, split at i0 consumer: [+i0(a)] + [+i0(b)] + [+i1(y), -o(y)]', TWO, TWO, TWO,
              [[ray(+1, 'i0', A_)], [ray(+1, 'i0', B_)], [ray(+1, 'i1', y2), ray(-1, 'o', y2)]]))
cases.append(('out of shape, pack: [+i0(x), +i1(y), -o(pair(x,y))]', TWO, TWO, Prod(TWO, TWO),
              [[ray(+1, 'i0', x2), ray(+1, 'i1', y2), ray(-1, 'o', pair(x2, y2))]]))
for name, A0, A1, B, f in cases:
    TY4 = {'i0': A0, 'i1': A1, 'o0': B, 'o1': B}
    L, R = par_dom_copy(f, A0, A1, B)
    E = dt.discard_side(f, B)
    epsA = [[ray(+1, 'i0', V('x', A0))], [ray(+1, 'i1', V('y', A1))]]
    mem = par_dom_member(f, A0, A1, B)
    print('  %s' % name)
    print('    member: %s' % mem)
    print('    delta o f = %s' % dt.cstr(L[0]))
    print('    (f par f) o delta = %s' % dt.cstr(R[0]))
    sep_copy = None
    for c0 in dt.values(A0):
        for c1 in dt.values(A1):
            for d0 in dt.values(B):
                for d1 in dt.values(B):
                    T = [[ray(-1, 'i0', c0), ray(-1, 'i1', c1)], [ray(+1, 'o0', d0)], [ray(+1, 'o1', d1)]]
                    if dt.judge(L[0], T, TY4) != dt.judge(R[0], T, TY4):
                        sep_copy = (c0, c1, d0, d1)
    print('    copy: on the nose %s; tree-test separation %s' % (
        dt.canon_ps(L[0]) == dt.canon_ps(R[0]), None if sep_copy is None else ' '.join(map(dt.tstr, sep_copy))))
    if sep_copy is None:
        print('      battery:', battery(L[0], R[0], {'i0': (+1, A0), 'i1': (+1, A1), 'o0': (-1, B), 'o1': (-1, B)}, TY4, NB // 3))
    sep_d = None
    for c0 in dt.values(A0):
        for c1 in dt.values(A1):
            T = [[ray(-1, 'i0', c0), ray(-1, 'i1', c1)]]
            if dt.judge(E[0], T, {'i0': A0, 'i1': A1}) != dt.judge(epsA, T, {'i0': A0, 'i1': A1}):
                sep_d = (c0, c1)
    print('    eps o f = %s ; discard separation at par-point %s' % (dt.cstr(E[0]), None if sep_d is None else ' '.join(map(dt.tstr, sep_d))))
    if sep_d is None:
        print('      battery:', battery(E[0], epsA, {'i0': (+1, A0), 'i1': (+1, A1)}, {'i0': A0, 'i1': A1}, NB // 3))

print('\n== (C) the untyped universe (typing off; VH junk co-points)')
L_ = ('F', 'l', ())


def vut(M, T, TY):
    a = dt.vta.verdict(dt.to_vta(M), dt.to_vta(T), dict(TY), VB=10, typing=False)
    TYb = {k: dt._ty_vtb(v) for k, v in TY.items()}
    b = dt.vtb.verdict(dt.to_vtb(M), dt.to_vtb(T), TYb, method='cover', typing='none')
    return a, b


junk = [[ray(+1, 'o', L_)], []]
print('  the point side: generic point [-l(v)] against [+l(l)] + []:', vut([[ray(-1, 'l', V('v', TWO))]], [[ray(+1, 'l', L_)], []], {'l': TWO}),
      '| closed point a:', vut([[ray(-1, 'l', A_)]], [[ray(+1, 'l', L_)], []], {'l': TWO}))
for name, A, B, f in [('identity 2', TWO, TWO, dt.cand([(x2, x2)])),
                      ('swap 2', TWO, TWO, dt.cand([(A_, B_), (B_, A_)])),
                      ('fresh x |-> v (2 -> 2)', TWO, TWO, dt.cand([(x2, v2)])),
                      ('one-value fresh x |-> v:1 (2 -> 1)', TWO, ONE, dt.cand([(x2, V('v', ONE))])),
                      ('const * (2 -> 1)', TWO, ONE, dt.cand([(x2, UNIT)]))]:
    TY = {'i': A, 'o': B}
    res = []
    for c in dt.values(A):
        T = [[ray(-1, 'i', c)]] + junk
        res.append(vut(f, T, TY))
    typed_member = all(dt.judge(f, T, TY) == 'pass' for T in sequent_tests(A, B, rng))
    print('  %-36s typed member: %s | untyped: [-i(c)] + [+o(l)] + [] for each closed c -> %s' % (name, typed_member, res))

print('\n== (D) the one-value precision')
v1, v11 = V('v', ONE), V('v', Prod(ONE, ONE))
w111 = V('w', Prod(Prod(ONE, ONE), ONE))
dcases = [('2 -> 1: x |-> v:1', TWO, ONE, dt.cand([(x2, v1)]), dt.cand([(x2, UNIT)])),
          ('1 -> 1x1: x |-> v:1x1', ONE, Prod(ONE, ONE), dt.cand([(x1, v11)]), dt.cand([(x1, pair(UNIT, UNIT))])),
          ('2 -> 2x1: x |-> pair(x, v:1)', TWO, Prod(TWO, ONE), dt.cand([(x2, pair(x2, v1))]), dt.cand([(x2, pair(x2, UNIT))])),
          ('2 -> 1+(1x1): a |-> inr(v:1x1), b |-> inl(*)', TWO, Sum(ONE, Prod(ONE, ONE)),
           dt.cand([(A_, inr(v11)), (B_, inl(UNIT))]), dt.cand([(A_, inr(pair(UNIT, UNIT))), (B_, inl(UNIT))])),
          ('1 -> (1x1)x1: x |-> w', ONE, Prod(Prod(ONE, ONE), ONE), dt.cand([(x1, w111)]),
           dt.cand([(x1, pair(pair(UNIT, UNIT), UNIT))]))]
for name, A, B, f, f0 in dcases:
    TY = {'i': A, 'o': B}
    sites = {'i': (+1, A), 'o': (-1, B)}
    eq = battery(f, f0, sites, TY, NB // 2)
    (L, *_), (R, *_) = dt.copy_par_sides(f, A, B)
    TY3 = {'i': A, 'o0': B, 'o1': B}
    cp = battery(L, R, {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}, TY3, NB // 2)
    print('  %-44s f ~=_c f[values]: %s | copy law ~=_c: %s | on the nose: %s'
          % (name, eq, cp, dt.canon_ps(L) == dt.canon_ps(R)))
print('  a fresh variable of a sort with >= 2 values: some closed c has two passing graph probes')
for name, A, B, f in [('1 -> 2: x |-> v', ONE, TWO, dt.cand([(x1, v2)])),
                      ('2 -> 2x1: x |-> pair(v, *)', TWO, Prod(TWO, ONE), dt.cand([(x2, pair(v2, UNIT))])),
                      ('3 -> 3: inl(y) |-> inl(v)', THREE, THREE, dt.cand([(inl(V('y', TWO)), inl(v2)), (inr(UNIT), inr(UNIT))]))]:
    TY = {'i': A, 'o': B}
    worst = 0
    for c in dt.values(A):
        k = sum(dt.judge(f, [[ray(-1, 'i', c)], [ray(+1, 'o', d)]], TY) == 'pass' for d in dt.values(B))
        worst = max(worst, k)
    print('    %-30s max number of passing probes at one c: %d (a determinate arrow has at most 1)' % (name, worst))
print('engines (VTa, VTb):', dt.JSTATS)
