"""Ablations 2(c), 2(d), 2(e) for PI-anchor (agent S, #58 D2). Evidence only.

Uses verifier V's model (vlib/): R01, strict anchored pole, generated tests.
 (d) structured payloads: the side-coupled unshared wire [+a(dot(U,V)), -b(dot(U,W))] at |- X, X^p;
 (e) partial instantiation (single-atom steps only): the fused pair at |- X, X^p, Y, Y^p;
 (c) H3 dropped everywhere: copycat atomic tests [t a(U1), t a(U2), anchor]; identity and a
     copying design at |- X, X^p.
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, anchored_success, V, C, dot, ANC
from vformulas import (seq_leaves, inst, seq_structs, build_test, payload_generic,
                       payload_typed, relocate, all_v, atoms_of)

def des(G, phi, payloads=('generic', 'typed'), h3=True, extra=2):
    for blocks, root in seq_structs(G):
        for name in payloads:
            pl = payload_generic(G) if name == 'generic' else payload_typed(G)
            T = build_test(G, blocks, root, pl)
            verdict, n, hit, rep = anchored_success(Const(phi + T), len(phi) + len(T) + extra, require_h3=h3)
            if verdict is not True:
                return False, (blocks, root, name, n, hit)
    return True, None

def inst_partial(f, v):
    """Instantiate only the atoms in v (dict i -> 't'/'p'); others stay atomic."""
    if f[0] == 'at':
        if f[1] not in v:
            return f
        o = v[f[1]]
        return (o, f, f) if f[2] else ('p' if o == 't' else 't', f, f)
    return (f[0], inst_partial(f[1], v), inst_partial(f[2], v))

def relocate_partial(stars, G_orig):
    """Relocate only rays whose site is a sub-leaf (one deeper than a leaf of G_orig)."""
    orig = {lf for lf, i, pos in seq_leaves(G_orig)}
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's' and r[2] not in orig:
                (k, path) = r[2]
                d = path[-1]
                ns.append(('s', r[1], (k, path[:-1]), dot(dot(C('r'), C(d)), r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def passes(G, phi, vs, partial=False, payloads=('generic', 'typed'), extra=2):
    for v in vs:
        Gv = [inst_partial(f, v) if partial else inst(f, v) for f in G]
        for blocks, root in seq_structs(Gv):
            for name in payloads:
                pl = payload_generic(Gv) if name == 'generic' else payload_typed(Gv)
                T = build_test(Gv, blocks, root, pl)
                RT = relocate_partial(T, G) if partial else relocate(T)
                U = Const(phi + RT)
                verdict, n, hit, rep = anchored_success(U, 2 * len(phi) + len(T) + extra)
                if verdict is not True:
                    return False, (v, blocks, root, name, n, hit)
    return True, None

X, Xp, Y, Yp = ('at', 0, True), ('at', 0, False), ('at', 1, True), ('at', 1, False)
U_, V_, W_, x, y = V('U'), V('Vv'), V('W'), V('x'), V('y')

print('== 2(d) structured payloads, |- X, X^p')
G1 = [X, Xp]
phiU = [[('s', +1, (0, ()), dot(U_, V_)), ('s', -1, (1, ()), dot(U_, W_))]]
print('  side-coupled unshared wire: Des =', des(G1, phiU)[0], ' pass =', passes(G1, phiU, list(all_v(G1))))
phiI = [[('s', +1, (0, ()), x), ('s', -1, (1, ()), x)]]
print('  identity (control):          Des =', des(G1, phiI)[0], ' pass =', passes(G1, phiI, list(all_v(G1)))[0])
phiTy = [[('s', +1, (0, ()), dot(C('i0'), x)), ('s', -1, (1, ()), dot(C('i0'), x))]]
print('  typed identity [+a(0.x), -b(0.x)]: Des =', des(G1, phiTy)[0], ' pass =', passes(G1, phiTy, list(all_v(G1))))

print('== 2(e) partial instantiation, |- X, X^p, Y, Y^p')
G2 = [X, Xp, Y, Yp]
phiF = [[('s', +1, (0, ()), x), ('s', -1, (1, ()), x), ('s', +1, (2, ()), y), ('s', -1, (3, ()), y)]]
singles = [{0: 't'}, {0: 'p'}, {1: 't'}, {1: 'p'}]
print('  fused pair: Des =', des(G2, phiF)[0])
print('  fused pair, single-atom steps only:', passes(G2, phiF, singles, partial=True))
print('  fused pair, all-compound v:        ', passes(G2, phiF, list(all_v(G2)))[0])
phiN = [[('s', +1, (0, ()), x), ('s', -1, (1, ()), x)], [('s', +1, (2, ()), y), ('s', -1, (3, ()), y)]]
print('  two-star MIX net: Des =', des(G2, phiN)[0])

print('== 2(c) H3 dropped in the interpretation, |- X, X^p')
a, b = (0, ()), (1, ())
def wire(site, sign, z, anc):
    st = [('s', sign, site, z)]
    return st + [ANC] if anc else st
def copycat(site, sign, z1, z2, anc):
    st = [('s', sign, site, z1), ('s', sign, site, z2)]
    return st + [ANC] if anc else st
tests_a = [lambda anc: [wire(a, -1, V('A1'), anc)], lambda anc: [copycat(a, -1, V('A1'), V('A2'), anc)]]
tests_b = [lambda anc: [wire(b, +1, V('B1'), anc)], lambda anc: [copycat(b, +1, V('B1'), V('B2'), anc)]]
def des_noh3(phi, extra=3):
    for ta, tb in itertools.product(tests_a, tests_b):
        for anc_a in (True, False):
            T = ta(anc_a) + tb(not anc_a)
            verdict, n, hit, rep = anchored_success(Const(phi + T), 2 * len(phi) + 2 * len(T) + extra, require_h3=False)
            if verdict is not True:
                return False, (T, n, hit)
    return True, None
cands = {
    'identity': [[('s', +1, a, x), ('s', -1, b, x)]],
    'copying at a: [+a(x), +a(x), -b(x)]': [[('s', +1, a, x), ('s', +1, a, x), ('s', -1, b, x)]],
    'two identities': [[('s', +1, a, x), ('s', -1, b, x)], [('s', +1, a, y), ('s', -1, b, y)]],
    'unshared wire': [[('s', +1, a, x), ('s', -1, b, y)]],
}
for name, phi in cands.items():
    print(f'  {name}: Des_noH3 =', des_noh3(phi)[0], ' (H3 Des =', des(G1, phi)[0], ')')
