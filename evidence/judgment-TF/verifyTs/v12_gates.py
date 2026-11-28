"""v12: gates 1 and 2 (TS sections 1.1, 1.2) with my executor: p, its membership, the comonoid
laws, the section counts through executed cuts, VJ's artefact, and whether determinacy is
load-bearing for the counts."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403
from v3_lib import rand_arrow, fams  # noqa: E402

t0 = time.time()
rng = random.Random(5812)
p = p_family()


def V(A, T, VB=8):
    return verdict(stars_of(A), T, TYof(A), VB)


def rtests(dom, cod, n, seed, extra_pts=()):
    r = random.Random(seed)
    pin = all_points(dom) + closed(dom) + list(extra_pts)
    pout = all_points(cod) + closed(cod)
    spl = exhaustive_splits(cod, 30)
    return [fresh_copy(random_test(r, dom, cod, pin, pout, spl)) for _ in range(n)]


print('GATE 1')
ca = arrow(A_a, B, [(var(A_a, 'x'), a)])
cb = arrow(A_b, B, [(var(A_b, 'x'), b)])
print('  p ~ps [const_a, const_b]:', eq_ps(p, copair(ca, cb)))
ok, n, ov, first = member_S(p)
print('  p against S: %d / %d, overflow %d' % (ok, n, ov))
r = battery(p, full_split(p), sequent_tests(E, B) + rtests(E, B, 600, 1))
print('  p vs its full split: %d tests, separating %d, passes %d/%d, overflow %d' %
      (r['n'], r['sep'], r['pass1'], r['pass2'], r['overflow']))
# one-leaf form of delta-naturality
x = var(E, 'x')
dE = arrow(E, PRD(E, E), [(x, pair(x, x))])
yb = var(B, 'y')
dB = arrow(B, BB, [(yb, pair(yb, yb))])
pxp = product_map(p, p_family())
l = compose(pxp, dE)[0]
rr = compose(dB, p)[0]
print('  one-leaf: (p x p) o delta_E ~ps delta_B o p:', eq_ps(l, rr), '|', astr(l))
# counits
bang_p = compose(const(B, ONE, STAR), p)[0]
r = battery(bang_p, const(E, ONE, STAR), sequent_tests(E, ONE) + rtests(E, ONE, 500, 2))
print('  !_B o p = %s ; ~ps !_E: %s ; battery vs !_E: %d tests, sep %d, overflow %d' %
      (astr(bang_p), eq_ps(bang_p, const(E, ONE, STAR)), r['n'], r['sep'], r['overflow']))
# par-form counit: eps_B o p = [+i(inl w)] + [+i(inr w')] against eps_E = [+i(x)], at {i : E}
epsp = [[(+1, 'i', inl(var(A_a, 'w')))], [(+1, 'i', inr(var(A_b, 'w')))]]
epsE = [[(+1, 'i', var(E, 'x'))]]
sep = tot = 0
for t in all_points(E):
    for extra in ([], [[]]):
        T = [[(-1, 'i', t)]] + extra
        v1 = verdict(epsp, T, {'i': E})[0]
        v2 = verdict(epsE, T, {'i': E})[0]
        tot += 1
        sep += v1 != v2
print('  eps_B o p vs eps_E: %d point(+blank) tests at {i : E}, separating %d' % (tot, sep))
# delta-naturality on the nose for random admissible arrows, both forms; and fresh outputs
bad1 = bad2 = 0
TYPES = [B, E, BB, SUM(ONE, B), PRD(B, ONE)]
for _ in range(150):
    X, Y = rng.choice(TYPES), rng.choice(TYPES)
    f = rand_arrow(rng, X, Y)
    xv = var(X, 'x')
    yv = var(Y, 'y')
    l = compose(product_map(f, f), arrow(X, PRD(X, X), [(xv, pair(xv, xv))]))[0]
    rr = compose(arrow(Y, PRD(Y, Y), [(yv, pair(yv, yv))]), f)[0]
    bad1 += not eq_ps(l, rr)
    fs = [[(+1, 'n1', g), (-1, 'q1', t)] for g, t in f[2]] + [[(+1, 'n2', g), (-1, 'q2', t)] for g, t in f[2]]
    comp = wired_cut([[(+1, 'i', xv), (-1, 'o1', xv), (-1, 'o2', xv)]], fs, [('o1', 'n1', X), ('o2', 'n2', X)],
                     {'i': X, 'q1': Y, 'q2': Y})[0]
    want = [[(+1, 'i', g), (-1, 'q1', t), (-1, 'q2', t)] for g, t in f[2]]
    bad2 += canon_ps(comp) != canon_ps(want)
print('  150 random admissible arrows: one-leaf delta-naturality failures %d, par-form failures %d' % (bad1, bad2))
nd = arrow(B, B, [(var(B, 'x'), var(B, 'v'))])
xv = var(B, 'x')
l = compose(product_map(nd, nd), arrow(B, BB, [(xv, pair(xv, xv))]))[0]
rr = compose(dB, nd)[0]
print('  a fresh output [x |-> v]: (f x f) o delta = %s ; delta o f = %s ; ~ps: %s' % (astr(l), astr(rr), eq_ps(l, rr)))

print()
print('GATE 2: sections through executed cuts; FinSet reference 2^{#sigma^-1(a)}')
grand = dict(cuts=0, correct=0, frozen=0, mismatch=0, batt=0, batt_sep=0, batt_ov=0, probes=0, probe_bad=0)
for Th in [ONE, B, E, SUM(ONE, B), BB]:
    pool = list(all_functions(Th, E)) + [rand_arrow(rng, Th, E) for _ in range(25)]
    comps = []
    for u in pool:
        c, nc, _, fr = compose(p, u)
        grand['cuts'] += 1
        grand['correct'] += nc
        grand['frozen'] += fr
        comps.append((u, c))
    sigmas = list(all_functions(Th, B)) + [rand_arrow(rng, Th, B) for _ in range(6)]
    line = []
    for s in sigmas:
        secs = [(u, c) for u, c in comps if fn(c) == fn(s)]
        classes = {fn(u) for u, c in secs}
        ref = 2 ** sum(1 for v in fn(s) if v == a)
        grand['mismatch'] += len(classes) != ref
        line.append('%s:%d' % (''.join(tstr(v) for v in fn(s)), len(classes)))
        # sections: battery p o u vs sigma (small sample)
        for u, c in secs[:2]:
            rb = battery(c, s, sequent_tests(Th, B)[:40] + rtests(Th, B, 25, hash(tstr(u[2][0][0])) % 1000))
            grand['batt'] += rb['n']
            grand['batt_sep'] += rb['sep']
            grand['batt_ov'] += rb['overflow']
        # non-sections: a probe passes sigma and fails p o u
        for u, c in [(u, c) for u, c in comps if fn(c) != fn(s)][:4]:
            cc = next(cc for cc in closed(Th) if ev(c, cc) != ev(s, cc))
            T = [[(-1, 'i', cc)], [(+1, 'o', ev(s, cc))]]
            grand['probes'] += 1
            grand['probe_bad'] += not (V(s, T)[0] and not V(c, T)[0])
    print('  stage %-14s sections per sigma (sigma-bar : #classes): %s' % (sstr(Th), ' '.join(line[:16])))
print('  totals:', grand)

print()
print('VJ\'s artefact: arrows into 1 at single-leaf stages')
for Th in [ONE, B, E, BB]:
    pres = [const(Th, ONE, STAR), full_split(const(Th, ONE, STAR))] + [rand_arrow(rng, Th, ONE) for _ in range(5)]
    print('  C(%s, 1): %d presentations, %d function(s)' % (sstr(Th), len(pres), len({fn(q) for q in pres})))
r = battery(ident(ONE), const(ONE, ONE, STAR), sequent_tests(ONE, ONE) + rtests(ONE, ONE, 300, 3))
print('  id_1 vs const *: %d tests, separating %d, passes %d, overflow %d' % (r['n'], r['sep'], r['pass1'], r['overflow']))

print()
print('Is determinacy load-bearing for the counts? A non-determinate MEMBER u = [x |-> inl(v)] : 1 -> E')
v = var(A_a, 'v')
u = arrow(ONE, E, [(var(ONE, 'x'), inl(v))])
print('  admissible?', admissible(u))
ok, n, ov, first = member_S(u)
print('  u against S at {i : 1, o : E}: %d / %d, overflow %d' % (ok, n, ov))
c, nc, _, fr = compose(p, u)
print('  p o u (executed) =', astr(c), '| ~ps const a:', eq_ps(c, const(ONE, B, a)))
for d in closed(E):
    T = [[(-1, 'i', STAR)], [(+1, 'o', d)]]
    print('  probe (*, %s): u %s ; section inl(a) %s ; section inl(b) %s' %
          (tstr(d), V(u, T)[0], V(from_values(ONE, E, [inl(a)]), T)[0], V(from_values(ONE, E, [inl(b)]), T)[0]))
print('  so over members, Tm_1(a) would have at least 3 classes (TS: 2, over determinate arrows)')
print('v12 done in %.1fs' % (time.time() - t0))
