"""Ablation 2(c): H3 dropped in the interpretation as well (agent S, #58 D2). Evidence only.

Without H3 the atomic test sets grow: at a positive leaf, gen^perp contains copycat stars
[t l(U1), t l(U2), anchor] (verifier V); we check which copycats lie in gen^perp-perp at a
negative leaf. Then we build the generated tests of |- X, X^p and of Gamma[v] from these atomic
options and compute Des and Pass with no H3 anywhere.
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, anchored_success, V, C, dot, ANC

def prune(G):
    return [[r for r in st if r != ANC] for st in G]

def gperp(G, J, bound=10):
    a = anchored_success(Const(prune(G) + J), bound)
    b = anchored_success(Const(prune(J) + G), bound)
    return a[0] is True and b[0] is True

lam = (0, ())
iY = dot(C('i0'), V('Y'))
gen = [[[('s', +1, lam, V('X')), ANC]], [[('s', +1, lam, iY), ANC]]]
wire_m = [[('s', -1, lam, V('U1')), ANC]]
cc2_m = [[('s', -1, lam, V('U1')), ('s', -1, lam, V('U2')), ANC]]
cc3_m = [[('s', -1, lam, V('U1')), ('s', -1, lam, V('U2')), ('s', -1, lam, V('U3')), ANC]]
print('gen^perp (no H3): wire', all(gperp(g, wire_m) for g in gen), ' copycat2', all(gperp(g, cc2_m) for g in gen),
      ' copycat3', all(gperp(g, cc3_m) for g in gen))
# gen^perp-perp at the same leaf (these are the tests at a NEGATIVE leaf, sign +)
wire_p = [[('s', +1, lam, V('Q1')), ANC]]
cc2_p = [[('s', +1, lam, V('Q1')), ('s', +1, lam, V('Q2')), ANC]]
for name, K in [('wire', wire_p), ('copycat2', cc2_p)]:
    ok = all(gperp(K, J) for J in [wire_m, cc2_m, cc3_m])
    print(f'gen^perp-perp candidate {name}: orthogonal to wire, cc2, cc3 of gen^perp: {ok}')

# ---- tests of a sequent built from atomic options (generic payloads)
cnt = itertools.count()
def atomic(site, positive, kind):
    sign = -1 if positive else +1
    k = 1 if kind == 'wire' else 2
    return [('s', sign, site, V('T%d' % next(cnt))) for _ in range(k)]

def formula_tests(f, path, k):
    """List of (stars, root index) for formula f at (k, path); atomic options: wire everywhere,
    copycat2 at positive leaves only."""
    if f[0] == 'at':
        kinds = ['wire', 'cc2'] if f[2] else ['wire']
        return [([atomic((k, path), f[2], kd)], 0) for kd in kinds]
    A = formula_tests(f[1], path + ('l',), k); B = formula_tests(f[2], path + ('r',), k)
    out = []
    for (SA, ra), (SB, rb) in itertools.product(A, B):
        if f[0] == 't':
            stars = [s for i, s in enumerate(SA) if i != ra] + [s for i, s in enumerate(SB) if i != rb]
            stars.append(SA[ra] + SB[rb]); out.append((stars, len(stars) - 1))
        else:
            out.append((SA + SB, ra)); out.append((SA + SB, len(SA) + rb))
    return out

def seq_tests(G):
    per = [formula_tests(f, (), k) for k, f in enumerate(G)]
    for choice in itertools.product(*per):
        for kk in range(len(G)):
            stars = []
            for j, (S, r) in enumerate(choice):
                for i, s in enumerate(S):
                    stars.append(s + [ANC] if (j == kk and i == r) else list(s))
            yield stars

def inst(f, o):
    if f[0] == 'at':
        return (o, f, f) if f[2] else ('p' if o == 't' else 't', f, f)
    return (f[0], inst(f[1], o), inst(f[2], o))

def relocate(stars):
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's':
                (k, path) = r[2]; d = path[-1]
                ns.append(('s', r[1], (k, path[:-1]), dot(dot(C('r'), C(d)), r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def des(G, phi, bound=12):
    for T in seq_tests(G):
        v = anchored_success(Const(phi + T), bound)
        if v[0] is not True:
            return False, (T, v[1], v[2])
    return True, None

def passes(G, phi, bound=14):
    for o in ('t', 'p'):
        Gv = [inst(f, o) for f in G]
        for T in seq_tests(Gv):
            v = anchored_success(Const(phi + relocate(T)), bound)
            if v[0] is not True:
                return False, (o, T, v[1], v[2])
    return True, None

X, Xp = ('at', 0, True), ('at', 0, False)
G = [X, Xp]
a, b = (0, ()), (1, ())
x, y = V('x'), V('y')
cands = {
    'identity': [[('s', +1, a, x), ('s', -1, b, x)]],
    'unshared wire': [[('s', +1, a, x), ('s', -1, b, y)]],
    'copying at a [+a x, +a x, -b x]': [[('s', +1, a, x), ('s', +1, a, x), ('s', -1, b, x)]],
    'copying at b [+a x, -b x, -b x]': [[('s', +1, a, x), ('s', -1, b, x), ('s', -1, b, x)]],
    'two identities': [[('s', +1, a, x), ('s', -1, b, x)], [('s', +1, a, y), ('s', -1, b, y)]],
}
for name, phi in cands.items():
    d = des(G, phi)
    p = passes(G, phi) if d[0] else (None, None)
    print(f'{name}: Des_noH3={d[0]}  Pass_noH3={p[0]}' + ('' if d[0] else f'  (fails test with classes={d[1][1]}, hit={d[1][2]})'))
