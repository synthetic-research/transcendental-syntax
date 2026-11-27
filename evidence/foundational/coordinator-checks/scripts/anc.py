"""Main-session check: does the multiplicity of the anchor in the residual matter? (V's model)"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'agentV'))
from vmodel import Const, anchored_success, classes, anchored_report, V, C, dot, ANC
from vformulas import seq_leaves, inst, seq_structs, build_test, payload_generic, payload_typed, relocate, all_v
from vcheck import designs, is_mll_net, CASES, fmt

def success_once(K, bound):
    """Strict pole with exactly one anchor occurrence in the unique class."""
    found, hit = classes(K, bound)
    rep = anchored_report(K, found)
    n = len(found)
    if n >= 2:
        return False
    if n == 1:
        labels, adj, s = list(found.values())[0]
        k = sum(1 for l in labels for r in K.stars[l] if r == ANC)
        if not (rep[0][1] and k == 1):
            return False
        return None if hit else True
    return None if hit else False

def success_any(K, bound):
    return anchored_success(K, bound)[0]

def inst_partial(f, v):
    if f[0] == 'at':
        if f[1] not in v:
            return f
        o = v[f[1]]
        return (o, f, f) if f[2] else ('p' if o == 't' else 't', f, f)
    return (f[0], inst_partial(f[1], v), inst_partial(f[2], v))

def relocate_partial(stars, G):
    orig = {lf for lf, i, pos in seq_leaves(G)}
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's' and r[2] not in orig:
                (k, path) = r[2]
                ns.append(('s', r[1], (k, path[:-1]), dot(dot(C('r'), C(path[-1])), r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def passes(G, phi, vs, succ, partial=False, extra=2):
    for v in vs:
        Gv = [inst_partial(f, v) if partial else inst(f, v) for f in G]
        for blocks, root in seq_structs(Gv):
            for pl in (payload_generic(Gv), payload_typed(Gv)):
                T = build_test(Gv, blocks, root, pl)
                RT = relocate_partial(T, G) if partial else relocate(T)
                if succ(Const(phi + RT), 2 * len(phi) + len(T) + extra) is not True:
                    return False, (v, blocks, root)
    return True, None

X, Xp, Y, Yp = ('at', 0, True), ('at', 0, False), ('at', 1, True), ('at', 1, False)
x, y = V('x'), V('y')
G2 = [X, Xp, Y, Yp]
phiF = [[('s', +1, (0, ()), x), ('s', -1, (1, ()), x), ('s', +1, (2, ()), y), ('s', -1, (3, ()), y)]]
singles = [{0: 't'}, {0: 'p'}, {1: 't'}, {1: 'p'}]
for nm, succ in (('anchor may repeat', success_any), ('exactly one anchor', success_once)):
    print('fused pair, single-atom steps, %-18s:' % nm, passes(G2, phiF, singles, succ, partial=True))
# Theorem P's nets under the exactly-one reading, all-compound v
for name in ['id', 'idpar', 'tens3', 'tensT', 'swap', 'parpar']:
    G = CASES[name]
    nets = [phi for phi in designs(G) if is_mll_net(G, phi)]
    res = [passes(G, phi, list(all_v(G)), success_once)[0] for phi in nets]
    print('%-7s nets %d, pass under exactly-one: %s' % (name, len(nets), res))
U_, V_, W_ = V('U'), V('Vv'), V('W')
phiU = [[('s', +1, (0, ()), dot(U_, V_)), ('s', -1, (1, ()), dot(U_, W_))]]
print('unshared wire (2d) under exactly-one:', passes([X, Xp], phiU, list(all_v([X, Xp])), success_once)[0])
