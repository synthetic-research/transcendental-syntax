"""Probe: Lemma T's wording (one constant c at every positive leaf) and B4's star count."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vcheck
from vcheck import designs, is_mll_net, fmt, CASES
from vmodel import Const, anchored_success, V
from vformulas import (seq_structs, build_test, payload_generic, payload_typed, payload_typed_same,
                       payload_odd, relocate, split, all_v, inst, ktensor)

def in_des_with(G, phi, payloads):
    for blocks, root in seq_structs(G):
        for name, pl in payloads(G):
            T = build_test(G, blocks, root, pl)
            verdict, n, hit, rep = anchored_success(Const(phi + T), len(phi) + len(T) + 2, require_h3=True)
            if verdict is not True:
                return False
    return True

def passes_with(G, phi, payloads):
    for v in all_v(G):
        Gv = [inst(f, v) for f in G]
        for blocks, root in seq_structs(Gv):
            for name, pl in payloads(Gv):
                T = build_test(Gv, blocks, root, pl)
                verdict, n, hit, rep = anchored_success(Const(phi + relocate(T)), 2 * len(phi) + len(T) + 2)
                if verdict is not True:
                    return False
    return True

same = lambda G: [('generic', payload_generic(G)), ('same', payload_typed_same(G))]
dist = lambda G: [('generic', payload_generic(G)), ('typed', payload_typed(G))]

G = CASES['tpp']
print('tpp: |- X(x)X^perp, X, X^perp')
for phi in designs(G):
    a = in_des_with(G, phi, same)
    if not a:
        continue
    b = in_des_with(G, phi, dist)
    nst = len(phi)
    p_same = passes_with(G, phi, same)
    p_dist = passes_with(G, phi, dist) if b else False
    print(' stars=%d DesSame=%s DesDist=%s PassSame=%s PassDist=%s MLL=%s  %s' % (
        nst, a, b, p_same, p_dist, is_mll_net(G, phi), fmt(phi)))
