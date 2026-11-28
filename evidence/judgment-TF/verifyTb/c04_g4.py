"""VTb c04: G4, the closure principle, on my executor (cover counter, K = 2 sheets; tree
components exact). Bounded verdicts (a cyclic component with no solvable cover of <= 2 sheets) are
counted separately as 'bounded' and excluded from the agreement counts.
1. R9: (a) f |- K+g+T, (b) g |- f+K+T, (c) gof |- T, for T interface-located at {p, q}.
   Families: determinate exhaustive; f with fresh outputs; g partial.
2. R10: f |- [-c(s)]+K+T versus Ex([-c(s)]+K+f) |- T, T at {q}; by (closed?, #guards unifying).
3. R11: (i) membership against points x co-points, (ii) Ex at every closed point is in B,
   (iii) exhaustive; and the literal version at the generic point.
4. R13: SB2, as printed and in the adjunction form."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, THREE, SUM, PRD, A_, B_  # noqa: E402

t0 = time.time()


def run(M, T, TY):
    r, info = V.verdict(M, T, TY, method='cover', K=2, detail=True)
    bounded = info.get('exact') is False and info.get('classes') != 'inf'
    return r, bounded, info


print('== 1. R9 ==')
for label, fo, part in (('determinate, exhaustive', 0.0, 0.0), ('f with fresh outputs', 0.5, 0.0),
                        ('g partial', 0.0, 0.6)):
    rng = random.Random(77)
    st = dict(n=0, bounded=0, a=0, b=0, ab=0)
    ex = []
    for it in range(40):
        A = rng.choice([TWO, THREE, PRD(TWO, TWO)])
        B = rng.choice([TWO, THREE, PRD(TWO, ONE)])
        C = rng.choice([TWO, THREE])
        f = R.rand_arrow(A, B, rng, fresh_out=fo)
        g = R.rand_arrow(B, C, rng, partial=part)
        gf, n, frozen = R.compose(g, f)
        f2 = R.relabel(f[2], {'q': 'c'})
        g2 = R.relabel(g[2], {'p': 'd'})
        z = R.fv(B, 'zk')
        K = [[ray(+1, 'c', z), ray(-1, 'd', z)]]
        TYall = {'p': A, 'c': B, 'd': B, 'q': C}
        for k in range(25):
            T = R.rand_test({'p': (+1, A), 'q': (-1, C)}, rng)
            la = run(f2, K + g2 + T, TYall)
            lb = run(g2, f2 + K + T, TYall)
            rr = run(gf[2], T, {'p': A, 'q': C})
            if la[1] or lb[1] or rr[1]:
                st['bounded'] += 1
                continue
            st['n'] += 1
            st['a'] += la[0] == rr[0]
            st['b'] += lb[0] == rr[0]
            st['ab'] += la[0] == lb[0]
            if la[0] != rr[0] and len(ex) < 2:
                ex.append((f, g, gf, T, la, rr))
    print('  %-26s decided %4d (bounded %3d): (a)=(c) %4d  (b)=(c) %4d  (a)=(b) %4d'
          % (label, st['n'], st['bounded'], st['a'], st['b'], st['ab']))
    for f, g, gf, T, la, rr in ex:
        print('     e.g. f=%s | g=%s | gof=%s | T=%s | left %s %s | right %s %s'
              % (V.cstr(f[2]), V.cstr(g[2]), V.cstr(gf[2]), V.cstr(T), la[0], la[2], rr[0], rr[2]))
print('  (%.0fs)' % (time.time() - t0))

print('== 2. R10 ==')


def point_exec(s, f):
    A = f[0]
    z = R.fv(A, 'zk')
    X = [[ray(-1, 'c', s)], [ray(+1, 'c', z), ray(-1, 'p', z)]] + [list(st) for st in f[2]]
    stars, ovf, n = V.execute(X, VB=6)
    assert not ovf
    return stars


def cons_tests(B, rng, n):
    out = [[], [[ray(+1, 'q', R.fv(B, 'w'))]], [[]], [[ray(+1, 'q', R.fv(B, 'w'))], []]]
    out += [[[ray(+1, 'q', c)]] for c in V.values(B)]
    out += [[[ray(+1, 'q', c)], []] for c in V.values(B)]
    for _ in range(n):
        out.append(R.rand_consumer('q', B, rng))
        out.append(R.rand_consumer('q', B, rng) + [[]])
    return out


def point_pool(A, rng, n=6):
    pts = list(V.values(A)) + [R.fv(A, 'v')]
    for _ in range(n):
        pts.append(R.rand_term(A, rng, ['v', 'w'], depth=2, pvar=0.4))
    seen, out = set(), []
    for t in pts:
        k = V.canon_ps([[ray(-1, 'p', t)]])
        if k not in seen:
            seen.add(k)
            out.append(t)
    return out


rows = {}
direct = [0, 0]
for it in range(60):
    rng = random.Random(500 + it)
    A, B = rng.choice([TWO, THREE, PRD(TWO, TWO)]), rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng, fresh_out=0.25, partial=0.3)
    Ts = cons_tests(B, rng, 5)
    for s in point_pool(A, rng):
        closed = not V.occ(s)
        nm = sum(V.unifiable(R.guard(st), s) for st in f[2])
        exs = point_exec(s, f)
        dis = bnd = 0
        for T in Ts:
            z = R.fv(A, 'zk')
            l = run(f[2], [[ray(-1, 'c', s)], [ray(+1, 'c', z), ray(-1, 'p', z)]] + T, {'c': A, 'p': A, 'q': B})
            ld = run(f[2], [[ray(-1, 'p', s)]] + T, {'p': A, 'q': B})
            direct[0] += 1
            direct[1] += l[0] == ld[0]
            r = run(exs, T, {'q': B})
            if l[1] or r[1]:
                bnd += 1
                continue
            dis += l[0] != r[0]
        key = ('closed' if closed else 'non-closed', min(nm, 2))
        rows.setdefault(key, [0, 0, 0])
        rows[key][0] += 1
        rows[key][1] += dis > 0
        rows[key][2] += bnd
print('  point relayed by K versus the point directly at p: same verdict %d of %d' % (direct[1], direct[0]))
for key in sorted(rows):
    print('  %-12s guards unifying %-3s: points %4d, with a disagreeing T %4d, bounded %d'
          % (key[0], {0: '0', 1: '1', 2: '>=2'}[key[1]], *rows[key]))
print('  (%.0fs)' % (time.time() - t0))

print('== 3. R11 ==')
st = dict(n=0, agree=0, exh=0, lit=0, nondet_members=0)
bad = []
for it in range(60):
    rng = random.Random(900 + it)
    A, B = rng.choice([TWO, THREE, PRD(TWO, TWO)]), rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng, fresh_out=0.2, partial=0.35)
    cop = [[], [[ray(+1, 'q', R.fv(B, 'w'))]], [[ray(+1, 'q', c)] for c in V.values(B)]]
    cop += [[[ray(+1, 'q', p)] for p in R.rand_split(B, rng, steps=rng.randint(1, 3))] for _ in range(3)]
    pool = point_pool(A, rng, n=5)
    i_ = all(run(f[2], [[ray(-1, 'p', s)]] + T, {'p': A, 'q': B})[0] for s in pool for T in cop)
    ii = all(run(point_exec(a, f), T, {'q': B})[0] for a in V.values(A) for T in cop)
    iii = R.exhaustive(f)
    st['n'] += 1
    st['exh'] += iii
    st['agree'] += (i_ == ii == iii)
    st['nondet_members'] += i_ and not R.determinate(f)
    if not (i_ == ii == iii):
        bad.append((V.cstr(f[2]), i_, ii, iii))
    lit = all(run(point_exec(R.fv(A, 'v'), f), T, {'q': B})[0] for T in cop)
    st['lit'] += iii and (not lit) and len(f[2]) > 1
print('  %(n)d arrows (%(exh)d exhaustive): (i), (ii), (iii) agree in %(agree)d; non-determinate members: '
      '%(nondet_members)d; exhaustive proper splits whose generic-point execution is not in B: %(lit)d' % st)
for b in bad[:3]:
    print('   MISMATCH', b)

print('== 4. R13, SB2 ==')
c1, c2 = V.F('c1'), V.F('c2')
v = V.V('v', TWO)
pts = (('a', A_), ('b', B_), ('v', v))
Tsb = [[ray(+1, 'l', A_), ray(-1, 'q', c1)], [ray(+1, 'l', B_), ray(-1, 'q', c2)], [ray(+1, 'q', c1)]]
Tst, ovf, n = V.execute(Tsb, VB=6)
print('  (a) as printed: T = %s ; Ex(T) = %s' % (V.cstr(Tsb), V.cstr(Tst)))
for nm, s in pts:
    print('      %s: vs T %s ; vs Ex(T) %s' % (nm, run([[ray(-1, 'l', s)]], Tsb, {'l': TWO})[2],
                                              run([[ray(-1, 'l', s)]], Tst, {'l': TWO})[2]))
for lab, qty, Psi, Tq in (('q untyped', None, Tsb[:2], [Tsb[2]]),
                          ('q typed 2', TWO, [[ray(+1, 'l', A_), ray(-1, 'q', A_)], [ray(+1, 'l', B_), ray(-1, 'q', B_)]],
                           [[ray(+1, 'q', A_)]])):
    print('  (b) adjunction form, wired, %s' % lab)
    TYq = {'c': TWO, 'l': TWO}
    if qty:
        TYq['q'] = qty
    for nm, s in pts:
        z = R.fv(TWO, 'zk')
        left = run([[ray(-1, 'c', s)]], [[ray(+1, 'c', z), ray(-1, 'l', z)]] + Psi + Tq, TYq)
        exe, ovf, n = V.execute([[ray(-1, 'c', s)], [ray(+1, 'c', z), ray(-1, 'l', z)]] + Psi, VB=6)
        right = run(exe, Tq, {'q': qty} if qty else {})
        print('      %s: left %s %s | Ex = %s | right %s %s' % (nm, left[0], left[2], V.cstr(exe), right[0], right[2]))
Psi = [[ray(+1, 'l', A_), ray(-1, 'q', A_)], [ray(+1, 'l', B_), ray(-1, 'q', B_)]]
Ext, ovf, n = V.execute(Psi + [[ray(+1, 'q', A_)]], VB=6)
print('  (c) test-side execution without wiring, q typed: Ex = %s' % V.cstr(Ext))
for nm, s in pts:
    print('      %s: vs Psi+[+q(a)] %s ; vs Ex %s' % (nm, run([[ray(-1, 'l', s)]], Psi + [[ray(+1, 'q', A_)]], {'l': TWO, 'q': TWO})[2],
                                                  run([[ray(-1, 'l', s)]], Ext, {'l': TWO, 'q': TWO})[2]))
print('  (%.0fs)' % (time.time() - t0))
