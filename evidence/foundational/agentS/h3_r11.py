"""R11 contrast (roles, not signs): paint the role-1 object's rays + and the role-2 object's rays -,
so that V's intrinsic links become role cross-links (agent S, #58 D2, review 25). Evidence only.
Checks the R01 garbage guardian and the R01 internal-link design D1 under R11, strict pole, no H3."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *

def paint(stars, sign):
    return [[(r[0], sign, r[2], r[3]) if r[0] == 's' else r for r in st] for st in stars]
def prune(S):
    return [[r for r in st if r != ANC] for st in S]

LAM = (0, ())
GEN = [[[('s', +1, LAM, V('X')), ANC]], [[('s', +1, LAM, dot(C('i0'), V('Y'))), ANC]]]
J = [[('s', -1, LAM, dot(C('i0'), V('Yp'))), ANC], [('s', +1, LAM, dot(C('l'), V('V'))), ('s', -1, LAM, V('V'))]]
res = []
for g in GEN:
    r1 = succ_once(Const(paint(prune(g), +1) + paint(J, -1)), 9)        # g^- (role 1) vs J (role 2)
    r2 = succ_once(Const(paint(prune(J), +1) + paint(g, -1)), 9)        # J^- (role 1) vs g (role 2)
    res.append((r1, r2))
print('R11: garbage guardian J against the generators (g^- vs J, J^- vs g):', res)

G = [('t', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)]
x, y, xb, yb = (0, ('l',)), (0, ('r',)), (1, ()), (2, ())
D1 = [[('s', +1, x, V('v'))], [('s', -1, x, V('w')), ('s', +1, y, V('w')), ('s', -1, xb, V('w')), ('s', -1, yb, V('w'))]]
verdicts = []
for blocks, root in seq_structs(G):
    T = build_test(G, blocks, root, payload_generic(G))
    verdicts.append(succ_once(Const(paint(D1, +1) + paint(T, -1)), 14))
print('R11: D1 (signs dropped) against the generic tests of |- X(x)Y, X^p, Y^p:', verdicts)
