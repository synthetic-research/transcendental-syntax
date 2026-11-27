"""VH t0: calibrations of my executor against H's report: the pole table of section 1.4, E1/E2
(section 1.2), J's p example (section 1.13 (P2)), the named cases (section 1.10). Evidence only."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, hat, ZERO, suc, num, ray, cstr, verdict, r00, partners, diagrams, splits, \
    actualise, rstr  # noqa: E402

N = 'N'
x = Var('x', N)
pred = [[ray(+1, 'p', ZERO), ray(-1, 'o', ZERO)], [ray(+1, 'p', suc(x)), ray(-1, 'o', x)]]
TN = {'p': N, 'o': N}


def glob(M, T, TY):
    return verdict(M, T, TY, duality='D', typing='none', partner='none', counting='exact')


def branches(M, TY):
    side = [0] * len(M)
    alt, _ = splits(M, side, TY)
    groups = {}
    for i, k in alt.items():
        groups.setdefault(k, []).append(i)
    ctx = [i for i in range(len(M)) if i not in alt]
    ks = sorted(groups)
    for ch in itertools.product(*[groups[k] for k in ks]):
        yield [M[i] for i in ctx + list(ch)], dict(zip(ks, ch))


def bexists(M, T, TY):
    return any(r00(B, T) for B, _ in branches(M, TY))


def bstatic(M, T, TY):
    live_any = False
    for B, ch in branches(M, TY):
        X = B + T
        P = partners(X, {}, 'D')
        live = True
        for (side, d), i in ch.items():
            k = B.index(M[i])
            g = [p for p, r in enumerate(B[k]) if r[0] == 'ray' and r[1] == +1 and r[2] == d][0]
            if not P[(k, g)]:
                live = False
        if live:
            live_any = True
            if not r00(B, T):
                return False
    return live_any


def gdisc(M, T, TY):
    """ES2022 duality, discard diagrams containing an inactive alternative, count up to alts."""
    X = M + T
    side = [0] * len(M) + [1] * len(T)
    alt, _ = splits(X, side, TY)
    P = partners(X, TY, 'D')
    inactive = set()
    for i in alt:
        d = alt[i][1]
        g = [p for p, r in enumerate(X[i]) if r[0] == 'ray' and r[1] == +1 and r[2] == d][0]
        if not P[(i, g)]:
            inactive.add(i)
    ds, ov = diagrams(X, P)
    ds = [d for d in ds if not (set(d[0]) & inactive)]
    import vh
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
    pt = vh.ports_shadow(X)
    keys = {vh.canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i), lambda i, p: pt[i][p])[0]
            for (v, l) in ds}
    return len(keys) == 1 and not ov


v, w = Var('v', N), Var('w', N)
tests = [
    ('generic [-p(v)]+[+o(w)]', [[ray(-1, 'p', v)], [ray(+1, 'o', w)]], True),
    ('E1 [-p(0)]+[+o(w)]', [[ray(-1, 'p', ZERO)], [ray(+1, 'o', w)]], True),
    ('E2 [-p(0)]+[+o(s w)]', [[ray(-1, 'p', ZERO)], [ray(+1, 'o', suc(w))]], False),
    ('[-p(s0)]+[+o(0)]', [[ray(-1, 'p', num(1))], [ray(+1, 'o', ZERO)]], True),
    ('[-p(s0)]+[+o(s w)]', [[ray(-1, 'p', num(1))], [ray(+1, 'o', suc(w))]], False),
    ('[-p(v)]+[+o(s w)]', [[ray(-1, 'p', v)], [ray(+1, 'o', suc(w))]], True),
    ('split consumer', [[ray(-1, 'p', v)], [ray(+1, 'o', ZERO)], [ray(+1, 'o', suc(w))]], True),
    ('empty test', [], True),
]
print('== section 1.4 table: pred against tests (my executor) ==')
print('%-28s %-8s %-6s %-6s %-8s %-8s %-6s' % ('test', 'expect', 'P_sh', 'glob', 'bstatic', 'bexists', 'gdisc'))
for nm, T, exp in tests:
    print('%-28s %-8s %-6s %-6s %-8s %-8s %-6s' % (nm, exp, verdict(pred, T, TN), glob(pred, T, TN),
                                                   bstatic(pred, T, TN), bexists(pred, T, TN), gdisc(pred, T, TN)))
# E1 under ES2022 duality, counting up to alternatives
for nm, T, exp in tests[1:3]:
    r, info = verdict(pred, T, TN, duality='D', detail=True)
    print('  %s under ES2022 duality, up to alternatives: %s %s' % (nm, r, info))

print()
print('== the indirect test at pred par id (pred at p1,o1; id at p2,o2) ==')
T4 = {'p1': N, 'o1': N, 'p2': N, 'o2': N}
predp = [[ray(+1, 'p1', ZERO), ray(-1, 'o1', ZERO)], [ray(+1, 'p1', suc(x)), ray(-1, 'o1', x)]]
etap = [[ray(+1, 'p1', ZERO), ray(-1, 'o1', ZERO)], [ray(+1, 'p1', suc(x)), ray(-1, 'o1', suc(x))]]
id1 = [[ray(+1, 'p1', x), ray(-1, 'o1', x)]]
y = Var('y', N)
id2 = [[ray(+1, 'p2', y), ray(-1, 'o2', y)]]
for out_nm, out in [('w', w), ('s(w)', suc(w))]:
    Tind = [[ray(-1, 'p1', v), ray(+1, 'o2', v)], [ray(-1, 'p2', ZERO)], [ray(+1, 'o1', out)]]
    for nm, M in [('pred par id', predp + id2), ('etaN par id', etap + id2), ('id par id', id1 + id2)]:
        r, info = verdict(M, Tind, T4, detail=True)
        print('  output %-5s %-12s P_sh=%s %s glob=%s bstatic=%s bexists=%s r00=%s' %
              (out_nm, nm, r, info, glob(M, Tind, T4), bstatic(M, Tind, T4), bexists(M, Tind, T4), r00(M, Tind)))

print()
print("== J's p example (P2) ==")
TE = {'i': 'E', 'o': 'B'}
p_ = [[ray(+1, 'i', hat('x')), ray(-1, 'o', hat('a'))], [ray(+1, 'i', hat('y')), ray(-1, 'o', hat('a'))],
      [ray(+1, 'i', hat('z')), ray(-1, 'o', hat('b'))]]
for nm, T in [('ground x', [[ray(-1, 'i', hat('x'))], [ray(+1, 'o', Var('w', 'B'))]]),
              ('generic', [[ray(-1, 'i', Var('u', 'E'))], [ray(+1, 'o', Var('w', 'B'))]])]:
    X = p_ + T
    for dual in ('D', 'Dc'):
        P = partners(X, TE, dual)
        ds, ov = diagrams(X, P)
        acts = ['[' + ', '.join(rstr(r) for r in actualise(X, *d)) + ']' for d in ds]
        print('  %-9s duality %-2s: %d correct saturated diagrams, actualisations %s' % (nm, dual, len(ds), acts))
    print('            P_sh:', verdict(p_, T, TE, detail=True))

print()
print('== named cases (section 1.10) ==')
TQ = {'p0': 'B', 'q0': 'E'}
X1 = [[ray(-1, 'q0', hat('x'))]]
Y1 = [[ray(-1, 'q0', hat('y'))]]
for c in 'xy':
    T = [[ray(+1, 'q0', hat(c))]]
    print('  points x, y against [+q0(%s)]:' % c, verdict(X1, T, {'q0': 'E'}), verdict(Y1, T, {'q0': 'E'}))
s1 = [[ray(+1, 'p0', hat('a')), ray(-1, 'q0', hat('x'))], [ray(+1, 'p0', hat('b')), ray(-1, 'q0', hat('z'))]]
s2 = [[ray(+1, 'p0', hat('a')), ray(-1, 'q0', hat('y'))], [ray(+1, 'p0', hat('b')), ray(-1, 'q0', hat('z'))]]
for c in 'xy':
    T = [[ray(-1, 'p0', hat('a'))], [ray(+1, 'q0', hat(c))]]
    print('  sigma1, sigma2 against [-p0(a)]+[+q0(%s)]:' % c, verdict(s1, T, TQ), verdict(s2, T, TQ))
