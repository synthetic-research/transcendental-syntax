"""VTb c05: G5 on my executor. R14 (beta by my own execution), R15 (eta campaigns, my random
interface tests, cover counter K = 2; bounded verdicts counted apart), R16 (necessity: each witness
re-run with one ingredient changed, on the brute enumerator VB = 8, in my own implementation of each
modified regime). Types as in TFb: 3 := 1+2."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD, A_, B_  # noqa: E402

THREE = SUM(ONE, TWO)
A23 = PRD(TWO, THREE)
T22 = PRD(TWO, TWO)


def run(M, T, TY, **kw):
    r, info = V.verdict(M, T, TY, method='cover', K=2, detail=True, **kw)
    bounded = info.get('exact') is False and info.get('classes') != 'inf'
    return r, bounded


def campaign(name, M1, M2, A, B, n, seed):
    rng = random.Random(seed)
    dec = bnd = sep = passed = 0
    ex = None
    for _ in range(n):
        T = R.rand_test({'p': (+1, A), 'q': (-1, B)}, rng)
        r1, b1 = run(M1, T, {'p': A, 'q': B})
        r2, b2 = run(M2, T, {'p': A, 'q': B})
        if b1 or b2:
            bnd += 1
            continue
        dec += 1
        passed += r1
        if r1 != r2:
            sep += 1
            ex = ex or T
    print('  %-44s %5d tests: %4d decided (%4d pass), %3d bounded, %d separate' % (name, n, dec, passed, bnd, sep))
    if ex:
        print('     SEPARATING', V.cstr(ex))


print('== R15: eta campaigns ==')
idA = R.ident(A23)[2]
pp = R.pairing(R.proj(TWO, THREE, 1), R.proj(TWO, THREE, 2))[2]
print('  <pi1, pi2> computed by joint refinement:', V.cstr(pp))
campaign('id_{2x3} vs <pi1, pi2>', idA, pp, A23, A23, 1500, 1)
idS = R.ident(THREE)[2]
cop = R.copair(R.inj(ONE, TWO, 1), R.inj(ONE, TWO, 2))[2]
campaign('id_{1+2} vs [inl, inr]', idS, cop, THREE, THREE, 1500, 2)
S = SUM(T22, ONE)
xs = R.fv(S, 'x')
h = (S, PRD(S, TWO), [[ray(+1, 'p', xs), ray(-1, 'q', pair(xs, A_))]])
hc = R.copair(R.compose(h, R.inj(T22, ONE, 1))[0], R.compose(h, R.inj(T22, ONE, 2))[0])
print('  [h o inl, h o inr] =', V.cstr(hc[2]))
campaign('h vs [h o inl, h o inr]', h[2], hc[2], S, PRD(S, TWO), 1000, 3)
id22 = R.ident(T22)[2]
g22 = [[ray(+1, 'p', c), ray(-1, 'q', c)] for c in V.values(T22)]
campaign('id_{2x2} vs its ground split', id22, g22, T22, T22, 1500, 4)
x, y = R.fv(TWO, 'x'), R.fv(TWO, 'y')
pi1d = [[ray(+1, 'p', pair(x, x)), ray(-1, 'q', x)], [ray(+1, 'p', pair(A_, B_)), ray(-1, 'q', A_)],
        [ray(+1, 'p', pair(B_, A_)), ray(-1, 'q', B_)]]
campaign('pi1 vs a non-linear presentation', R.proj(TWO, TWO, 1)[2], pi1d, T22, TWO, 1500, 5)

print('== R14: beta by execution ==')
f1 = R.from_table(T22, TWO, {c: (A_ if c == pair(A_, A_) else B_) for c in V.values(T22)})
f2 = (T22, THREE, [[ray(+1, 'p', pair(x, y)), ray(-1, 'q', inr(x))]])
pr = R.pairing(f1, f2)
for i, fi in ((1, f1), (2, f2)):
    c, n, fr = R.compose(R.proj(TWO, THREE, i), pr)
    print('  pi%d o <f1,f2>: ~ps f%d %s; same function %s; frozen %d; composite %s'
          % (i, i, V.canon_ps(c[2]) == V.canon_ps(fi[2]), R.fn(c) == R.fn(fi), fr, V.cstr(c[2])))
f = (ONE, TWO, [[ray(+1, 'p', STAR), ray(-1, 'q', B_)]])
g = (TWO, TWO, [[ray(+1, 'p', y), ray(-1, 'q', y)]])
cp = R.copair(f, g)
for i, k in ((1, f), (2, g)):
    c, n, fr = R.compose(cp, R.inj(ONE, TWO, i))
    print('  [f,g] o %s ~ps %s: %s (correct diagrams %d, frozen %d)'
          % ('inl' if i == 1 else 'inr', 'f' if i == 1 else 'g', V.canon_ps(c[2]) == V.canon_ps(k[2]), n, fr))

print('== R16: necessity (brute enumerator VB = 8; first two columns: changed regime; last: P_sh) ==')


def show(nm, M1, M2, T, TY, **kw):
    r1, i1 = V.verdict(M1, T, TY, method='brute', VB=8, detail=True, **kw)
    r2, i2 = V.verdict(M2, T, TY, method='brute', VB=8, detail=True, **kw)
    p1 = V.verdict(M1, T, TY, method='brute', VB=8)
    p2 = V.verdict(M2, T, TY, method='brute', VB=8)
    print('  %-30s %s\n      changed: %-5s %-5s | P_sh: %-5s %-5s | %s | %s' % (nm, V.cstr(T), r1, r2, p1, p2, i1, i2))


L = V.F('l')
TYa = {'p': A23, 'q': A23}
show('no typed universe', idA, pp, [[ray(-1, 'p', L)], [ray(+1, 'q', R.fv(A23, 'w'))]], TYa, typing='none')
TY22 = {'p': T22, 'q': T22}
show('no nested sorting, depth 2', id22, g22, [[ray(-1, 'p', pair(L, R.fv(TWO, 'w')))], [ray(+1, 'q', R.fv(T22, 'z'))]],
     TY22, typing='outer')
show('no nested sorting, depth 1', idA, pp, [[ray(-1, 'p', pair(L, R.fv(THREE, 'w')))], [ray(+1, 'q', R.fv(A23, 'w'))]],
     TYa, typing='outer')
T21 = PRD(TWO, PRD(ONE, ONE))
g21 = [[ray(+1, 'p', c), ray(-1, 'q', c)] for c in V.values(T21)]
show('two-sort names allowed', R.ident(T21)[2], g21,
     [[ray(-1, 'p', pair(V.V('v', TWO), V.V('v', PRD(ONE, ONE))))], [ray(+1, 'q', R.fv(T21, 'z'))]],
     {'p': T21, 'q': T21}, twosort=False)
TYs = {'p': THREE, 'q': THREE}
ws = R.fv(THREE, 'w')
show('ES2022 duality', idS, cop, [[ray(-1, 'p', inl(STAR))], [ray(+1, 'q', ws)]], TYs, duality='D')
show('exact counting', idS, cop, [[ray(-1, 'p', R.fv(THREE, 'u'))], [ray(+1, 'q', ws)]], TYs, counting='exact')
copy = [[ray(-1, 'p', inl(STAR)), ray(-1, 'p', inr(A_))], [ray(+1, 'q', ws)]]
show('no partner condition', idS, cop, copy, TYs, partner='none')
show('H3 on plain stars, no bundles', idS, cop, copy, TYs, partner='plain')
# the bundle clause alone, dropped: random tests with double queries, no partner condition at all
rng = random.Random(6)
dec = bnd = sep = 0
for _ in range(1500):
    T = R.rand_test({'p': (+1, THREE), 'q': (-1, THREE)}, rng)
    if rng.random() < 0.4:
        T.append([ray(-1, 'p', R.rand_term(THREE, rng, ['d'])), ray(-1, 'p', R.rand_term(THREE, rng, ['d']))])
    r1, i1 = V.verdict(idS, T, TYs, method='brute', VB=8, partner='none', detail=True)
    r2, i2 = V.verdict(cop, T, TYs, method='brute', VB=8, partner='none', detail=True)
    if i1.get('overflow') or i2.get('overflow'):
        bnd += 1
        continue
    dec += 1
    sep += r1 != r2
print('  no partner condition: 1500 random tests (40%% with a double query): %d decided, %d overflow, %d separate'
      % (dec, bnd, sep))
