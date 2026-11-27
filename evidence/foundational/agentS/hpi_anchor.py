"""H-PI with anchored tests (agent S, #58 D2, task 3). Uses sat3.py's model.

The anchor is a plain ray ('anc') in the petiole; designs take sign + at a and - at b
(the member signs of X, X^perp), guardians the opposite (role-assigned polarity painted
by placedSign, Lemma P). Success (anchored pole): exactly one static class, it contains
the petiole and leaves no site ray free."""
import sys
sys.path.insert(0, '.')
from sat3 import V, C, F, Const, classes, used_ports

def d(m, u): return F('dot', C(m), u)

def anchored_report(name, stars, petiole, bound):
    C_ = Const(stars)
    st, mx, cp, hit = classes(C_, bound)
    ok = []
    for labels, edges in st:
        used = used_ports(edges)
        free_site = [(v, j) for v, k in enumerate(labels) for j in range(len(C_.stars[k]))
                     if (v, j) not in used and C_.stars[k][j][0] != 0]
        ok.append((petiole in labels, not free_site))
    print(f"{name}: static classes={len(st)} (petiole in class, no free site ray)={ok}")

x, Y1, Y2, Z1, Z2 = V('x'), V('Y1'), V('Y2'), V('Z1'), V('Z2')
I = [(+1, 'a', x), (-1, 'b', x)]
anc = (0, 'anc', V('w'))
# v' : X -> X par X ; X^perp -> X^perp tensor X^perp.  Anchored test, anchor in the par part.
G1 = [[(-1, 'a', d('ml', Y1)), anc], [(-1, 'a', d('mr', Y2))], [(+1, 'b', d('ml', Z1)), (+1, 'b', d('mr', Z2))]]
anchored_report("I + pi(G1) [anchor in X par X]", [I] + G1, petiole=1, bound=8)
# anchor in the tensor part (fused petiole), par part pruned
G2 = [[(-1, 'a', d('ml', Y1))], [(-1, 'a', d('mr', Y2))], [(+1, 'b', d('ml', Z1)), (+1, 'b', d('mr', Z2)), anc]]
anchored_report("I + pi(G2) [anchor in fused petiole]", [I] + G2, petiole=3, bound=8)
# v : X -> X tensor X ; X^perp -> X^perp par X^perp
G3 = [[(-1, 'a', d('ml', Y1)), (-1, 'a', d('mr', Y2)), anc], [(+1, 'b', d('ml', Z1))], [(+1, 'b', d('mr', Z2))]]
anchored_report("I + pi(G3) [v = tensor]", [I] + G3, petiole=1, bound=8)
# verifier E's unbalanced R00 test T' (no anchor; plain one-class pole) for contrast
Tp = [[(-1, 'a', d('mr', Y1))], [(+1, 'b', d('ml', Z1)), (+1, 'b', d('mr', Z2))]]
C_ = Const([I] + Tp); st, mx, cp, hit = classes(C_, 8)
print(f"I + pi(T') [R00, unbalanced]: static classes={len(st)}")
# a two-variable star (fused pair at X,X^perp,X,X^perp is 4 leaves; use the 2-leaf unshared U) against G1
U = [(+1, 'a', x), (-1, 'b', V('y'))]
anchored_report("U + pi(G1)", [U] + G1, petiole=1, bound=8)
