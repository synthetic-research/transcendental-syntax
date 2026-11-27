"""TFb tf6: G6, reusability. Evidence only.
1. delta_tau (variable sharing, one star) vs the case-analysis copiers (one level; ground), for
   tau in {2, 1+2, 2x2, (2x1)+1}: random interface-located tests at {p0, q0, q1}.
2. Comonoid laws for delta_tau, eps_tau on the nose (~ps); for the ground copier up to ~c.
3. Correlated points: (a) absolute points [-l(s)] at their own location: same verdicts on a test
   family iff same sets of closed instances; (b) images of generic points under the diagonal and
   under delta; (c) pair(v, v) vs pair(v, w): separated, projections not; (d) ~c-equal arrows
   differ on a correlated absolute point.
4. The boundary: replication. Under 'no partner condition', multi-ray points become members of 2,
   an arrow with two output rays at one leaf passes the sequent tests, and replicating diagrams
   occur.
Bounds printed; overflow counted separately."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, relabel, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, \
    gen_closed, canon_ps, refine, tstr, partners, diagrams  # noqa: E402

VB = 8
t0 = time.time()
THREE = SUM(ONE, TWO)


def run(M, T, TY, **kw):
    r, info = verdict(M, T, TY, VB=VB, detail=True, **kw)
    return r, bool(info.get('overflow'))


def delta(A):
    x = Var('x', A)
    return ([A], [A, A], [[ray(+1, 'p0', x), ray(-1, 'q0', x), ray(-1, 'q1', x)]])


def copier_ground(A):
    return ([A], [A, A], [[ray(+1, 'p0', c), ray(-1, 'q0', c), ray(-1, 'q1', c)] for c in gen_closed(A)])


def copier_level(A):
    x = Var('x', A)
    if A == ONE:
        ims = [STAR]
    elif A[0] == '+':
        ims = [INL(Var('y', A[1])), INR(Var('z', A[2]))]
    else:
        ims = [PAIR(Var('y', A[1]), Var('z', A[2]))]
    return ([A], [A, A], refine(delta(A)[2][0], 'x', ims))


def campaign(M1, M2, TY, sites, n, seed):
    rng = random.Random(seed)
    dec = ov = sep = 0
    ex = None
    for _ in range(n):
        T = R.struct_test(sites, rng)
        r1, o1 = run(M1, T, TY)
        r2, o2 = run(M2, T, TY)
        if o1 or o2:
            ov += 1
            continue
        dec += 1
        if r1 != r2:
            sep += 1
            ex = ex or T
    return dec, ov, sep, ex


print('== 1. delta_tau vs the case-analysis copiers ==')
for A in (TWO, THREE, PROD(TWO, TWO), SUM(PROD(TWO, ONE), ONE)):
    TY = {'p0': A, 'q0': A, 'q1': A}
    sites = {'p0': (+1, A), 'q0': (-1, A), 'q1': (-1, A)}
    for nm, C in (('one-level copier', copier_level(A)), ('ground copier', copier_ground(A))):
        d, o, s, ex = campaign(delta(A)[2], C[2], TY, sites, 800, 61)
        print('  tau = %-12s delta vs %-16s 800 tests: %4d decided, %3d overflow, %d separate'
              % (G.sstr(A), nm, d, o, s))
        if ex:
            print('    SEPARATING', cstr(ex))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 2. comonoid laws ==')


def par(f, g):
    """f par g on disjoint leaves: f keeps its sites, g's p_j/q_k are shifted after f's."""
    ni, no = len(f[0]), len(f[1])
    mp = {'p%d' % j: 'p%d' % (j + ni) for j in range(len(g[0]))}
    mp.update({'q%d' % k: 'q%d' % (k + no) for k in range(len(g[1]))})
    return (f[0] + g[0], f[1] + g[1], f[2] + relabel(g[2], mp))


def eps(A):
    return ([A], [], [[ray(+1, 'p0', Var('w', A))]])


for A in (TWO, PROD(TWO, THREE)):
    d = delta(A)
    i = R.ident(A)
    coassoc_l = R.comp(par(d, i), d)
    coassoc_r = R.comp(par(i, d), d)
    counit_l = R.comp(par(eps(A), i), d)
    counit_r = R.comp(par(i, eps(A)), d)
    swap = ([A, A], [A, A], [[ray(+1, 'p0', Var('x', A)), ray(-1, 'q1', Var('x', A))],
                             [ray(+1, 'p1', Var('y', A)), ray(-1, 'q0', Var('y', A))]])
    cocomm = R.comp(swap, d)
    print('  tau = %s: (delta par id) o delta = %s; (id par delta) o delta = %s; equal ~ps %s'
          % (G.sstr(A), cstr(coassoc_l[2]), cstr(coassoc_r[2]), canon_ps(coassoc_l[2]) == canon_ps(coassoc_r[2])))
    print('     (eps par id) o delta ~ps id %s; (id par eps) o delta ~ps id %s; swap o delta ~ps delta %s'
          % (canon_ps(counit_l[2]) == canon_ps(i[2]), canon_ps(counit_r[2]) == canon_ps(i[2]),
             canon_ps(cocomm[2]) == canon_ps(d[2])))
A = TWO
dg = copier_ground(A)
cl = R.comp(par(dg, R.ident(A)), dg)
cr = R.comp(par(R.ident(A), dg), dg)
print('  ground copier on 2: coassociativity ~ps %s; counit ~ps id: %s (only ~c: it is the ground split of id)'
      % (canon_ps(cl[2]) == canon_ps(cr[2]), canon_ps(R.comp(par(eps(A), R.ident(A)), dg)[2]) == canon_ps(R.ident(A)[2])))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 3. correlated points ==')


def inst_set(s, A):
    return frozenset(c for c in gen_closed(A) if G.unifiable(s, c))


for A in (PROD(TWO, TWO), PROD(TWO, THREE)):
    TL = {'l': A}
    rng = random.Random(62)
    pool = []
    seen = set()
    v, w = Var('v', A[1]), Var('w', A[2])
    base = [Var('u', A), PAIR(v, w), PAIR(v, A[2] and gen_closed(A[2])[0]), PAIR(gen_closed(A[1])[0], w)]
    if A[1] == A[2]:
        base += [PAIR(v, Var('v', A[2]))]
    cands = base + [R.rand_term(A, rng, depth=3, pvar=0.45) for _ in range(40)] + gen_closed(A)
    for s in cands:
        k = repr(canon_ps([[ray(-1, 'l', s)]]))
        if k not in seen and G.typed([[ray(-1, 'l', s)]], TL):
            seen.add(k)
            pool.append(s)
    tests = [[], [[ray(+1, 'l', Var('z', A))]], [[]]] + [[[ray(+1, 'l', c)]] for c in gen_closed(A)]
    for _ in range(40):
        tests.append(R.consumers('l', A, rng))
        tests.append(R.consumers('l', A, rng) + ([[]] if rng.random() < 0.3 else []))
    st = dict(same=0, same_sep=0, diff=0, diff_sep=0, ov=0)
    for s1, s2 in itertools.combinations(pool, 2):
        same = inst_set(s1, A) == inst_set(s2, A)
        sep = False
        for T in tests:
            r1, o1 = run([[ray(-1, 'l', s1)]], T, TL)
            r2, o2 = run([[ray(-1, 'l', s2)]], T, TL)
            if o1 or o2:
                st['ov'] += 1
                continue
            if r1 != r2:
                sep = True
                break
        st['same' if same else 'diff'] += 1
        st['same_sep' if same else 'diff_sep'] += sep
    print('  tau = %s: %d absolute points; pairs with equal instance sets %d (separated %d); with different sets %d'
          ' (separated %d); overflowing tests %d' % (G.sstr(A), len(pool), st['same'], st['same_sep'], st['diff'],
                                                    st['diff_sep'], st['ov']))
T22 = PROD(TWO, TWO)
vv = Var('v', TWO)
Dg = ([TWO], [T22], [[ray(+1, 'p0', Var('x', TWO)), ray(-1, 'q0', PAIR(Var('x', TWO), Var('x', TWO)))]])
print('  the diagonal <id, id> = %s (joint refinement of id and id: %s)'
      % (cstr(Dg[2]), canon_ps(R.pairing(R.ident(TWO), R.ident(TWO))[2]) == canon_ps(Dg[2])))
print('  Ex(Diag + generic point) = %s' % cstr(R.point_exec(vv, Dg)))
print('  Ex(<pi1, pi2> + generic point of 2x2) = %s' % cstr(R.point_exec(Var('u', T22), R.pairing(R.proj(TWO, TWO, 1), R.proj(TWO, TWO, 2)))))
print('  Ex(delta_2 + generic point) = %s (a correlated par-point)' % cstr(R.point_exec(vv, delta(TWO))))
pvv, pvw = PAIR(vv, vv), PAIR(vv, Var('w', TWO))
sepT = [[ray(+1, 'l', PAIR(A_, B_))]]
print('  pair(v,v) vs pair(v,w) at {l}: test %s gives %s / %s'
      % (cstr(sepT), run([[ray(-1, 'l', pvv)]], sepT, {'l': T22})[0], run([[ray(-1, 'l', pvw)]], sepT, {'l': T22})[0]))
for i in (1, 2):
    e1 = R.point_exec(pvv, R.proj(TWO, TWO, i))
    e2 = R.point_exec(pvw, R.proj(TWO, TWO, i))
    rng = random.Random(63 + i)
    seps = sum(run(e1, T, {'q0': TWO})[0] != run(e2, T, {'q0': TWO})[0] for T in
               [R.consumers('q0', TWO, rng) for _ in range(150)])
    print('  pi%d of pair(v,v) = %s, of pair(v,w) = %s: separated by %d of 150 tests at {q0}' % (i, cstr(e1), cstr(e2), seps))
pi1 = R.proj(TWO, TWO, 1)
pi1g = R.from_table(T22, TWO, {c: c[2][0] for c in gen_closed(T22)})
e1, e2 = R.point_exec(pvv, pi1), R.point_exec(pvv, pi1g)
print('  ~c-equal arrows on the correlated point: pi1 gives %s, its ground split gives %s; empty test: %s / %s'
      % (cstr(e1), cstr(e2), run(e1, [], {'q0': TWO})[0], run(e2, [], {'q0': TWO})[0]))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 4. the boundary: replication (no partner condition) ==')
T2 = {'l': TWO}
basis_tests = [[], [[ray(+1, 'l', Var('z', TWO))]], [[ray(+1, 'l', A_)], [ray(+1, 'l', B_)]]]
for nm, X in (('[-l(a), -l(b)]', [[ray(-1, 'l', A_), ray(-1, 'l', B_)]]),
              ('[-l(a), -l(a)]', [[ray(-1, 'l', A_), ray(-1, 'l', A_)]]),
              ('[-l(v), -l(w)]', [[ray(-1, 'l', Var('v', TWO)), ray(-1, 'l', Var('w', TWO))]])):
    print('  point %-15s vs {empty, eps, ground split}: P_sh %s; no partner condition %s'
          % (nm, [run(X, T, T2)[0] for T in basis_tests], [run(X, T, T2, partner='none')[0] for T in basis_tests]))
two_out = [[ray(+1, 'p0', Var('x', TWO)), ray(-1, 'q0', Var('x', TWO)), ray(-1, 'q0', Var('x', TWO))]]
S = R.sequent_tests(TWO, TWO, [A_, B_, Var('v', TWO)])
TYa = R.TYof([TWO], [TWO])
print('  arrow with two output rays at one leaf %s: passes the sequent tests: P_sh %d/%d; no partner condition %d/%d'
      % (cstr(two_out), sum(run(two_out, T, TYa)[0] for T in S), len(S),
         sum(run(two_out, T, TYa, partner='none')[0] for T in S), len(S)))
cop = R.copair(R.inj(ONE, ONE, 1), R.inj(ONE, ONE, 2))[2]
copy = [[ray(-1, 'p0', A_), ray(-1, 'p0', B_)], [ray(+1, 'q0', Var('w', TWO))]]
X = cop + copy
ds, ov = diagrams(X, partners(X, TYa, 'Dc'), VB)
print('  eta_2 against the copycat %s with no partner condition: %d correct saturated diagram(s); vertices %s'
      % (cstr(copy), len(ds), [len(v) for v, l in ds]))
print('  (%.0fs)' % (time.time() - t0))
