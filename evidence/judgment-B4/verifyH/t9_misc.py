"""VH t9: the finiteness gate and N (H sections 1.6, 1.10): pred^n; the cyclic cut of a split
delta against id par id; is-even under P_sh; maps N -> N separated by closed-point probes exactly
when their functions differ. Evidence only; bounds printed."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from vh import Var, hat, ZERO, suc, num, ray, cstr, verdict, partners, diagrams, splits, canon, \
    ports_shadow, mgu, scoped, resolve, refine  # noqa: E402
from vharrows import compose  # noqa: E402

N = 'N'
x = Var('x', N)
pred = ([N], [N], [[ray(+1, 'p0', ZERO), ray(-1, 'q0', ZERO)], [ray(+1, 'p0', suc(x)), ray(-1, 'q0', x)]])
print('== pred^n ==')
c = pred
for n in range(2, 7):
    c, ncorr, nall, frozen = compose(pred, c, count_all=True)
    print('  pred^%d: %d alternatives; last cut %d correct of %d saturated; frozen %d' % (n, len(c[2]), ncorr, nall, frozen))
print('== a cut with a cyclic dependency graph: split delta_B against id par id ==')
a_, b_ = hat('a'), hat('b')
dsplit = (['B'], ['B', 'B'], [[ray(+1, 'p0', a_), ray(-1, 'q0', a_), ray(-1, 'q1', a_)],
                              [ray(+1, 'p0', b_), ray(-1, 'q0', b_), ray(-1, 'q1', b_)]])
u, w = Var('u', 'B'), Var('w', 'B')
idid = (['B', 'B'], ['B', 'B'], [[ray(+1, 'p0', u), ray(-1, 'q0', u)], [ray(+1, 'p1', w), ray(-1, 'q1', w)]])
c, ncorr, nall, frozen = compose(idid, dsplit, count_all=True)
print('  %d saturated (correct or not), %d correct, frozen %d: %s' % (nall, ncorr, frozen, cstr(c[2])))

print('== is-even through an internal site k ==')
TY = {'p': N, 'k': N, 'o': 'B'}
y = Var('y', N)
iseven = [[ray(+1, 'p', ZERO), ray(-1, 'o', a_)], [ray(+1, 'p', num(1)), ray(-1, 'o', b_)],
          [ray(+1, 'p', num(2, y)), ray(-1, 'k', y)],
          [ray(+1, 'k', ZERO), ray(-1, 'o', a_)], [ray(+1, 'k', num(1)), ray(-1, 'o', b_)],
          [ray(+1, 'k', num(2, y)), ray(-1, 'k', y)]]
gen = [[ray(-1, 'p', Var('v', N))], [ray(+1, 'o', Var('w', 'B'))]]
print('  P_sh against the generic test:', verdict(iseven, gen, TY, detail=True))
X = iseven + gen
side = [0] * len(iseven) + [1] * len(gen)
for VB in (6, 8, 10):
    ds, ov = diagrams(X, partners(X, TY, 'Dc'), VB)
    alt, ok = splits(X, side, TY)
    pt = ports_shadow(X)
    vh.NRAYS = {i: len(s) for i, s in enumerate(X)}
    keys = {canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i), lambda i, p: pt[i][p])[0] for v, l in ds}
    print('  without the universe check, VB=%d: %d correct saturated diagrams, %d shadows, overflow %s (split shape ok: %s)'
          % (VB, len(ds), len(keys), ov, ok))

print('== maps N -> N: separated by closed-point probes iff the functions differ ==')
rng = random.Random(23)


def rand_map():
    k = rng.randint(0, 2)
    outs = [num(rng.randint(0, 3)) for _ in range(k)]
    tail = num(rng.randint(0, 2), x) if rng.random() < 0.6 else num(rng.randint(0, 3))
    st = [[ray(+1, 'p', num(i)), ray(-1, 'o', outs[i])] for i in range(k)]
    st.append([ray(+1, 'p', num(k, x)), ray(-1, 'o', tail)])
    return st


def fun(f, n):
    for s in f:
        m = mgu([(scoped(s[0][3], 0), num(n))])
        if m is not None:
            t = resolve(scoped(s[1][3], 0), m)
            d = 0
            while t != ZERO:
                t = t[2][0]
                d += 1
            return d
    return None


TN = {'p': N, 'o': N}
maps = [rand_map() for _ in range(14)]
# add refined presentations of some (same function)
for f in maps[:5]:
    i = len(f) - 1
    maps.append(f[:i] + refine(f[i], 'x', [ZERO, suc(Var('z', N))]))
probes = {(n, m): [[ray(-1, 'p', num(n))], [ray(+1, 'o', num(m))]] for n in range(6) for m in range(8)}
same_sep = diff_ns = pairs = 0
for i in range(len(maps)):
    for j in range(i + 1, len(maps)):
        f, g = maps[i], maps[j]
        pairs += 1
        same = all(fun(f, n) == fun(g, n) for n in range(12))
        fw = any(verdict(f, T, TN) and not verdict(g, T, TN) for T in probes.values())
        bw = any(verdict(g, T, TN) and not verdict(f, T, TN) for T in probes.values())
        if same and (fw or bw):
            same_sep += 1
        if not same and not (fw and bw):
            diff_ns += 1
print('  %d pairs of maps (patterns of depth <= 2, functions compared on 0..11; probes n < 6, m < 8):'
      ' %d same-function pairs separated; %d different-function pairs not separated both ways' % (pairs, same_sep, diff_ns))
