"""TFb tf3: G4, the closure principle for P_sh with interface-located tests. Evidence only.
1. Arrows (Theorem G4.1): f: A -> B, g: B -> C admissible; T any interface-located test of g o f.
   (a) f |- (K + g + T)   (b) g |- (f + K + T)   versus   (g o f) |- T.
   Also: f not determinate; g partial so that the support condition fails.
2. Closed absolute points (Theorem G4.4): f |- ([-p0(a)] + T) versus Ex(a + K + f) |- T, T at {q0};
   f R_c-shaped (outputs possibly fresh), f defined or undefined at a.
3. Non-closed absolute points: the same comparison; tabulated against the number of guards of f
   that unify with the point's payload.
4. SB2 calibration: SB's test with an untyped internal site q; the adjunction form with q untyped
   and with q typed; test-side execution without wiring.
5. The corollary: (i) membership against points x co-points, (ii) Ex(a + K + f) in B for every
   closed a, (iii) exhaustive; and the literal version with the generic point.
Bounds: VB = 8 for verdicts; overflowing tests are counted separately."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, relabel, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, \
    gen_closed, tstr, Cst  # noqa: E402

VB = 8
t0 = time.time()


def run(M, T, TY):
    r, info = verdict(M, T, TY, VB=VB, detail=True)
    return r, bool(info.get('overflow')), info


THREE = SUM(ONE, TWO)
print('== 1. arrows: f |- (K + g + T)  vs  g |- (f + K + T)  vs  (g o f) |- T ==')


def closure_arrows(f, g, T):
    (A,), (B,), _ = f
    (_,), (C,), _ = g
    f2 = relabel(f[2], {'q0': 'c0'})
    g2 = relabel(g[2], {'p0': 'd0'})
    z = Var('z_k', B)
    K = [[ray(+1, 'c0', z), ray(-1, 'd0', z)]]
    TYall = {'p0': A, 'c0': B, 'd0': B, 'q0': C}
    la = run(f2, K + g2 + T, TYall)
    lb = run(g2, f2 + K + T, TYall)
    gf = R.comp(g, f)
    rr = run(gf[2], T, R.TYof([A], [C]))
    return la, lb, rr, gf


for label, fo, part in (('determinate, exhaustive', 0.0, 0.0), ('f not determinate (fresh outputs)', 0.5, 0.0),
                        ('g partial (support may fail)', 0.0, 0.6)):
    rng = random.Random(21)
    st = dict(n=0, ov=0, agree_a=0, agree_b=0, ab=0, dis=0)
    examples = []
    for it in range(36):
        A, B, C = rng.choice([TWO, THREE]), rng.choice([TWO, THREE, PROD(TWO, ONE)]), rng.choice([TWO, THREE])
        f = R.rand_arrow(A, B, rng, fresh_out=fo)
        g = R.rand_arrow(B, C, rng, partial=part)
        sites = {'p0': (+1, A), 'q0': (-1, C)}
        for k in range(25):
            T = R.struct_test(sites, rng)
            la, lb, rr, gf = closure_arrows(f, g, T)
            if la[1] or lb[1] or rr[1]:
                st['ov'] += 1
                continue
            st['n'] += 1
            st['agree_a'] += la[0] == rr[0]
            st['agree_b'] += lb[0] == rr[0]
            st['ab'] += la[0] == lb[0]
            if la[0] != rr[0] and len(examples) < 2:
                examples.append((f, g, gf, T, la, rr))
    print('  %-34s decided %4d (overflow %3d): (a) = right %4d; (b) = right %4d; (a) = (b) %4d'
          % (label, st['n'], st['ov'], st['agree_a'], st['agree_b'], st['ab']))
    for f, g, gf, T, la, rr in examples:
        print('    DISAGREE f=%s | g=%s | g o f=%s | T=%s | left %s %s | right %s %s'
              % (cstr(f[2]), cstr(g[2]), cstr(gf[2]), cstr(T), la[0], la[2], rr[0], rr[2]))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 2./3. absolute points: f |- ([-p0(s)] + T)  vs  Ex(s + K + f) |- T  (T at {q0}) ==')


def cons_tests(B, rng, n):
    out = [[], [[ray(+1, 'q0', Var('w', B))]], [[]], [[ray(+1, 'q0', Var('w', B))], []]]
    out += [[[ray(+1, 'q0', c)]] for c in gen_closed(B)]
    for _ in range(n):
        out.append(R.consumers('q0', B, rng))
    return out


rows = {}
wired_vs_direct = [0, 0]
for it in range(70):
    rng = random.Random(1000 + it)
    A, B = rng.choice([TWO, THREE, PROD(TWO, TWO)]), rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng, fresh_out=0.25, partial=0.3)
    TYf = R.TYof([A], [B])
    Ts = cons_tests(B, rng, 6)
    pool = R.point_pool(A, rng, n=6)
    for s in pool:
        closed = not G.tvars(s)
        nmatch = sum(G.unifiable(R.guard(st_)[1], s) for st_ in f[2])
        ex = R.point_exec(s, f)
        dis = ov = 0
        for T in Ts:
            l = run(f[2], [[ray(-1, 'p0', s)]] + T, TYf)
            # the wired form of the same test: the point at site c, relayed by K
            z = Var('z_k', A)
            lw = run(f[2], [[ray(-1, 'c', s)], [ray(+1, 'c', z), ray(-1, 'p0', z)]] + T, dict(TYf, c=A))
            wired_vs_direct[0] += 1
            wired_vs_direct[1] += l[0] == lw[0]
            r = run(ex, T, {'q0': B})
            if l[1] or r[1]:
                ov += 1
                continue
            dis += l[0] != r[0]
        key = ('closed' if closed else 'non-closed', min(nmatch, 2))
        rows.setdefault(key, [0, 0, 0])
        rows[key][0] += 1
        rows[key][1] += dis > 0
        rows[key][2] += ov
print('  direct point at p0 vs the point at c relayed by K: same verdict in %d of %d' % tuple(wired_vs_direct[::-1]))
print('  %-26s %8s %22s %10s' % ('point / #guards unifying', 'points', 'with a disagreeing T', 'overflow'))
for key in sorted(rows):
    print('  %-26s %8d %22d %10d' % ('%s, %s' % (key[0], {0: '0', 1: '1', 2: '>=2'}[key[1]]), *rows[key]))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 4. SB2 calibration ==')
l2 = {'l': TWO}
c1, c2 = Cst('c1'), Cst('c2')
v = Var('v', TWO)
pts = (('a', A_), ('b', B_), ('generic v', v))
Tsb = [[ray(+1, 'l', A_), ray(-1, 'q', c1)], [ray(+1, 'l', B_), ray(-1, 'q', c2)], [ray(+1, 'q', c1)]]
Tstar = R.ex_alone(Tsb)
print('  (a) SB2 as printed, q an untyped R00 site: T = %s; Ex(T) = %s' % (cstr(Tsb), cstr(Tstar)))
for nm, s in pts:
    P = [[ray(-1, 'l', s)]]
    print('      %-9s vs T %s; vs Ex(T) %s' % (nm, run(P, Tsb, l2)[2], run(P, Tstar, l2)[2]))
for qty, Psi, Tq, lab in ((None, Tsb[:2], [Tsb[2]], 'q untyped'),
                          (TWO, [[ray(+1, 'l', A_), ray(-1, 'q', A_)], [ray(+1, 'l', B_), ray(-1, 'q', B_)]],
                           [[ray(+1, 'q', A_)]], 'q typed 2')):
    print('  (b) adjunction form, wired, %s: Psi = %s, T\' = %s' % (lab, cstr(Psi), cstr(Tq)))
    TYq = {'c': TWO, 'l': TWO}
    if qty:
        TYq['q'] = qty
    for nm, s in pts:
        z = Var('z_k', TWO)
        left = run([[ray(-1, 'c', s)]], [[ray(+1, 'c', z), ray(-1, 'l', z)]] + Psi + Tq, TYq)
        exe, n, _, _ = G.wired_cut([[ray(-1, 'c', s)]], Psi, [('c', 'l', -1)], VB=10, TY={'c': TWO})
        right = run(exe, Tq, {'q': qty} if qty else {})
        print('      %-9s left %-5s %s | Ex = %s | right %-5s %s' % (nm, left[0], left[2], cstr(exe), right[0], right[2]))
Psi = [[ray(+1, 'l', A_), ray(-1, 'q', A_)], [ray(+1, 'l', B_), ray(-1, 'q', B_)]]
Ex_t = R.ex_alone(Psi + [[ray(+1, 'q', A_)]])
print('  (c) test-side execution without wiring, q typed: Ex(Psi + [+q(a)]) = %s' % cstr(Ex_t))
for nm, s in pts:
    P = [[ray(-1, 'l', s)]]
    print('      %-9s vs Psi + [+q(a)] %s; vs its execution %s'
          % (nm, run(P, Psi + [[ray(+1, 'q', A_)]], {'l': TWO, 'q': TWO})[2], run(P, Ex_t, {'l': TWO, 'q': TWO})[2]))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 5. the corollary ==')
st = dict(n=0, agree=0, lit_fail=0, exh=0)
bad = []
for it in range(60):
    rng = random.Random(3000 + it)
    A, B = rng.choice([TWO, THREE, PROD(TWO, TWO)]), rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng, fresh_out=0.2, partial=0.35)
    TYf = R.TYof([A], [B])
    cop = [[], [[ray(+1, 'q0', Var('w', B))]], [[ray(+1, 'q0', c)] for c in gen_closed(B)]]
    cop += [[[ray(+1, 'q0', p)] for p in R.rand_split_patterns(B, rng)] for _ in range(3)]
    pool = R.point_pool(A, rng, n=5)
    i_ = all(run(f[2], [[ray(-1, 'p0', s)]] + T, TYf)[0] for s in pool for T in cop)
    ii = all(run(R.point_exec(a, f), T, {'q0': B})[0] for a in gen_closed(A) for T in cop)
    iii = all(R.evaluate(f, 0, a) != ('bad', 0) for a in gen_closed(A)) and R.disjoint(f[2])
    st['n'] += 1
    st['exh'] += iii
    st['agree'] += i_ == ii == iii
    if not (i_ == ii == iii):
        bad.append((cstr(f[2]), i_, ii, iii))
    lit = all(run(R.point_exec(Var('v', A), f), T, {'q0': B})[0] for T in cop)
    st['lit_fail'] += iii and not lit and len(f[2]) > 1
print('  %(n)d R_c-shaped arrows (%(exh)d exhaustive): (i), (ii), (iii) agree in %(agree)d' % st)
for b in bad[:3]:
    print('    MISMATCH', b)
print('  exhaustive arrows with a proper split whose execution at the GENERIC point is not in B: %(lit_fail)d' % st)
print('  (%.0fs)' % (time.time() - t0))
