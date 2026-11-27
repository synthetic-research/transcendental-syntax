"""Probe: is H3 needed for Lemma 0? A one-star guardian with two test-sign rays at one leaf,
J = [t lam(u), t lam(u'), anchor], against gen = {[s lam(X), anchor], [s lam(i.Y), anchor]},
under Def 8 (dogs): G^- perp J and J^- perp G, strict anchored pole, with and without H3."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmodel import Const, anchored_success, V, C, dot, ANC

lam = (0, ())
iY = dot(C('i0'), V('Y'))
gen = [[('s', +1, lam, V('X')), ANC], [('s', +1, lam, iY), ANC]]
def prune(G):
    return [[r for r in st if r != ANC] for st in G]
cands = {
    'two-ray star': [[('s', -1, lam, V('U1')), ('s', -1, lam, V('U2')), ANC]],
    'two stars': [[('s', -1, lam, V('U1')), ANC], [('s', -1, lam, V('U2'))]],
    'wire': [[('s', -1, lam, V('U1')), ANC]],
    'copycat': [[('s', -1, lam, V('U1')), ('s', +1, lam, C('k')), ANC]],
}
for name, J in cands.items():
    for h3 in (True, False):
        ok = True
        detail = []
        for G in gen:
            a = anchored_success(Const(prune([G]) + J), 8, require_h3=h3)
            b = anchored_success(Const(prune(J) + [G]), 8, require_h3=h3)
            detail.append((a[0], a[1], b[0], b[1]))
            ok = ok and a[0] is True and b[0] is True
        print('%-13s H3=%-5s in gen^perp: %s   %s' % (name, h3, ok, detail))
