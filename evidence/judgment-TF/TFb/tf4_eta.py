"""TFb tf4: G5, beta and eta with nested sorts; the necessity calibrations. Evidence only.
1. eta campaigns: each pair (Phi, Phi') is an eta-ref instance (exhaustive disjoint refinement of
   one star, fresh variables); random interface-located typed tests, VB = 8; overflowing tests are
   counted separately.
2. beta by execution: pi_i o <f1, f2> and [f, g] o inl, ~ps checks on named cases.
3. Necessity: P_sh with exactly one ingredient changed separates an eta pair:
   typed universe (none), nested sorting ('outer'), two-sort names ('twosort'), typed duality (D),
   counting up to alternatives (exact), and the partner condition (none; VH's reading (b))."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, relabel, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, \
    gen_closed, refine, L, partners, splits, skel  # noqa: E402

VB = 8
t0 = time.time()
THREE = SUM(ONE, TWO)


def run(M, T, TY, **kw):
    r, info = verdict(M, T, TY, VB=VB, detail=True, **kw)
    return r, bool(info.get('overflow'))


def campaign(name, M1, M2, A, B, n, seed):
    TY = R.TYof([A], [B])
    sites = {'p0': (+1, A), 'q0': (-1, B)}
    rng = random.Random(seed)
    dec = ov = sep = passed = tsplit = 0
    ex = None
    for _ in range(n):
        T = R.struct_test(sites, rng)
        r1, o1 = run(M1, T, TY)
        r2, o2 = run(M2, T, TY)
        if o1 or o2:
            ov += 1
            continue
        dec += 1
        passed += r1
        cnt = {}
        for st in T:
            for r in st:
                if r[0] == 'ray' and r[1] > 0:
                    cnt[r[2]] = cnt.get(r[2], 0) + 1
        tsplit += any(c >= 2 for c in cnt.values())
        if r1 != r2:
            sep += 1
            ex = ex or T
    print('  %-46s %5d tests: %4d decided (%4d pass, %4d with a test split), %3d overflow, %d separate'
          % (name, n, dec, passed, tsplit, ov, sep))
    if ex:
        print('    SEPARATING', cstr(ex))


print('== 1. eta campaigns (eta-ref instances with nested sorts) ==')
A23 = PROD(TWO, THREE)
x2, y3 = Var('x', TWO), Var('y', THREE)
idA = R.ident(A23)[2]
pp = R.pairing(R.proj(TWO, THREE, 1), R.proj(TWO, THREE, 2))[2]
campaign('id_{2x3} vs <pi1, pi2>', idA, pp, A23, A23, 2500, 31)
idS = R.ident(THREE)[2]
cop = R.copair(R.inj(ONE, TWO, 1), R.inj(ONE, TWO, 2))[2]
campaign('id_{1+2} vs [inl, inr]', idS, cop, THREE, THREE, 2500, 32)
S = SUM(PROD(TWO, TWO), ONE)
xs = Var('x', S)
h = [[ray(+1, 'p0', xs), ray(-1, 'q0', PAIR(xs, A_))]]
hh = ([S], [PROD(S, TWO)], h)
hc = R.copair(R.comp(hh, R.inj(PROD(TWO, TWO), ONE, 1)), R.comp(hh, R.inj(PROD(TWO, TWO), ONE, 2)))[2]
print('  h = %s;  [h o inl, h o inr] = %s' % (cstr(h), cstr(hc)))
campaign('h vs [h o inl, h o inr], h: (2x2)+1 -> ((2x2)+1)x2', h, hc, S, PROD(S, TWO), 1500, 33)
T22 = PROD(TWO, TWO)
id22 = R.ident(T22)[2]
g22 = [[ray(+1, 'p0', c), ray(-1, 'q0', c)] for c in gen_closed(T22)]
campaign('id_{2x2} vs its ground split (depth 2)', id22, g22, T22, T22, 2500, 34)
x, y = Var('x', TWO), Var('y', TWO)
pi1_diag = [[ray(+1, 'p0', PAIR(x, x)), ray(-1, 'q0', x)], [ray(+1, 'p0', PAIR(A_, B_)), ray(-1, 'q0', A_)],
            [ray(+1, 'p0', PAIR(B_, A_)), ray(-1, 'q0', B_)]]
campaign('pi1 on 2x2 vs a non-linear presentation', R.proj(TWO, TWO, 1)[2], pi1_diag, T22, TWO, 2000, 35)
epsA = [[ray(+1, 'p0', Var('w', A23))]]
eps_r = [[ray(+1, 'p0', PAIR(x2, y3))]]
eps_g = [[ray(+1, 'p0', c)] for c in gen_closed(A23)]
TYe = {'p0': A23}


def campaign_eps(name, M1, M2, n, seed):
    rng = random.Random(seed)
    dec = ov = sep = 0
    for _ in range(n):
        T = R.struct_test({'p0': (+1, A23)}, rng)
        r1, o1 = run(M1, T, TYe)
        r2, o2 = run(M2, T, TYe)
        if o1 or o2:
            ov += 1
            continue
        dec += 1
        sep += r1 != r2
    print('  %-46s %5d tests: %4d decided, %3d overflow, %d separate' % (name, n, dec, ov, sep))


campaign_eps('eps_{2x3} vs [+p0(pair(x, y))]', epsA, eps_r, 1500, 36)
campaign_eps('eps_{2x3} vs its ground split', epsA, eps_g, 1500, 37)
print('  (%.0fs)' % (time.time() - t0))

print()
print('== 2. beta by execution ==')
f1 = R.from_table(T22, TWO, {c: (A_ if c == PAIR(A_, A_) else B_) for c in gen_closed(T22)})
f2 = ([T22], [THREE], [[ray(+1, 'p0', PAIR(x, y)), ray(-1, 'q0', INR(x))]])
pr = R.pairing(f1, f2)
for i, fi in ((1, f1), (2, f2)):
    c = R.comp(R.proj(TWO, THREE, i), pr)
    print('  pi%d o <f1, f2>: ~ps f%d %s; same function %s; composite %s'
          % (i, i, G.canon_ps(c[2]) == G.canon_ps(fi[2]), R.table(c) == R.table(fi), cstr(c[2])))
f = ([ONE], [TWO], [[ray(+1, 'p0', STAR), ray(-1, 'q0', B_)]])
g = ([TWO], [TWO], [[ray(+1, 'p0', y), ray(-1, 'q0', y)]])
cp = R.copair(f, g)
for i, k in ((1, f), (2, g)):
    c, ncorr, nall, frozen = R.compose(cp, R.inj(ONE, TWO, i), count_all=True)
    print('  [f, g] o %s ~ps %s: %s (correct/saturated diagrams %d/%d, frozen %d)'
          % ('inl' if i == 1 else 'inr', 'f' if i == 1 else 'g', G.canon_ps(c[2]) == G.canon_ps(k[2]), ncorr, nall, frozen))

print()
print('== 3. necessity calibrations (P_sh with one ingredient changed) ==')


def show(nm, M1, M2, T, TY, **kw):
    r1 = verdict(M1, T, TY, VB=VB, detail=True, **kw)
    r2 = verdict(M2, T, TY, VB=VB, detail=True, **kw)
    r1f = verdict(M1, T, TY, VB=VB)
    r2f = verdict(M2, T, TY, VB=VB)
    print('  %-34s %s\n      changed regime: %-5s %-5s | P_sh: %-5s %-5s | %s | %s'
          % (nm, cstr(T), r1[0], r2[0], r1f, r2f, r1[1], r2[1]))


TYa = R.TYof([A23], [A23])
w = Var('w', A23)
show('no typed universe (none)', idA, pp, [[ray(-1, 'p0', L)], [ray(+1, 'q0', w)]], TYa, typing='none')
TY22 = R.TYof([T22], [T22])
show('no nested sorting (outer), depth 2', id22, g22, [[ray(-1, 'p0', PAIR(L, Var('w', TWO)))], [ray(+1, 'q0', Var('z', T22))]],
     TY22, typing='outer')
show('no nested sorting (outer), depth 1', idA, pp, [[ray(-1, 'p0', PAIR(L, Var('w', THREE)))], [ray(+1, 'q0', w)]],
     TYa, typing='outer')
T21 = PROD(TWO, PROD(ONE, ONE))
TY21 = R.TYof([T21], [T21])
g21 = [[ray(+1, 'p0', c), ray(-1, 'q0', c)] for c in gen_closed(T21)]
v2 = Var('v', TWO)
v11 = Var('v', PROD(ONE, ONE))
show('two-sort names allowed (twosort)', R.ident(T21)[2], g21, [[ray(-1, 'p0', PAIR(v2, v11))], [ray(+1, 'q0', Var('z', T21))]],
     TY21, typing='twosort')
TYs = R.TYof([THREE], [THREE])
ws = Var('w', THREE)
show('ES2022 duality (D)', idS, cop, [[ray(-1, 'p0', INL(STAR))], [ray(+1, 'q0', ws)]], TYs, duality='D')
show('exact counting', idS, cop, [[ray(-1, 'p0', Var('u', THREE))], [ray(+1, 'q0', ws)]], TYs, counting='exact')
copy = [[ray(-1, 'p0', INL(STAR)), ray(-1, 'p0', INR(A_))], [ray(+1, 'q0', ws)]]
show('no partner condition (none), copycat', idS, cop, copy, TYs, partner='none')


def verdict_h3_nonalt(M, T, TY):
    """VH's reading (b), re-implemented from ref/t6_nec.py: H3 for the rays of non-alternative
    stars (partners in one split count once), no condition on bundles."""
    X = list(M) + list(T)
    side = [0] * len(M) + [1] * len(T)
    if not G.typed(X, TY):
        return False
    P = partners(X, TY, 'Dc')
    alt, ok = splits(X, side, TY)
    if not ok:
        return False
    for (i, p), ps in P.items():
        if i in alt:
            continue
        if len({skel(alt, X, j, q) for (j, q) in ps}) > 1:
            return False
        if len({j for (j, q) in ps}) != len(ps):
            return False
    return verdict(M, T, TY, VB=VB, partner='none')


print('  %-34s %s\n      changed regime: %-5s %-5s | P_sh: %-5s %-5s'
      % ('H3 on plain stars, no bundle clause', cstr(copy), verdict_h3_nonalt(idS, copy, TYs),
         verdict_h3_nonalt(cop, copy, TYs), verdict(idS, copy, TYs, VB=VB), verdict(cop, copy, TYs, VB=VB)))
# no partner condition at all: does any small test separate id_{1+2} from [inl, inr]?
rng = random.Random(38)
sep = tot = ov = 0
sites = {'p0': (+1, THREE), 'q0': (-1, THREE)}
for _ in range(2500):
    T = R.struct_test(sites, rng)
    if rng.random() < 0.4:
        T.append([ray(-1, 'p0', R.rand_term(THREE, rng)), ray(-1, 'p0', R.rand_term(THREE, rng))])
    r1, o1 = run(idS, T, TYs, partner='none')
    r2, o2 = run(cop, T, TYs, partner='none')
    if o1 or o2:
        ov += 1
        continue
    tot += 1
    sep += r1 != r2
print('  no partner condition: 2500 random tests (40%% with a double query at p0): %d decided, %d overflow, %d separate'
      % (tot, ov, sep))
print('  (%.0fs)' % (time.time() - t0))
