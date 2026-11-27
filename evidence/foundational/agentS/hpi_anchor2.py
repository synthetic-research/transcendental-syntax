"""H-PI with anchored tests, more cases (agent S, #58 D2, task 3). Uses sat3.py."""
import sys
sys.path.insert(0, '.')
from sat3 import V, C, F, Const, classes, used_ports

def d(m, u): return F('dot', C(m), u)
def idx(i, u): return F('dot', C(f'i{i}'), u)

def report(name, stars, petiole, bound):
    C_ = Const(stars)
    st, mx, cp, hit = classes(C_, bound)
    ok = []
    for labels, edges in st:
        used = used_ports(edges)
        free_site = [(v, j) for v, k in enumerate(labels) for j in range(len(C_.stars[k]))
                     if (v, j) not in used and C_.stars[k][j][0] != 0]
        ok.append((petiole in labels, not free_site, len(labels)))
    good = sum(1 for p, f, _ in ok if p and f)
    print(f"{name}: static classes={len(st)} anchored-good={good} details={ok}")

anc = (0, 'anc', C('k'))
x, y = V('x'), V('y')
Y = [V(f'Y{i}') for i in range(8)]
Z = [V(f'Z{i}') for i in range(8)]
# typed tests: tests of X carry payloads unifying with 0.Y (idx 0); tests of X^perp (guardians of X)
# carry payloads generalising 0.Y, here 0.Z
I = [(+1, 'a', x), (-1, 'b', x)]
Gt = [[(-1, 'a', d('ml', idx(0, Y[0]))), (-1, 'a', d('mr', idx(0, Y[1]))), anc],
      [(+1, 'b', d('ml', idx(0, Z[0])))], [(+1, 'b', d('mr', idx(0, Z[1])))]]
report("I + typed pi(G), v = tensor", [I] + Gt, petiole=1, bound=8)
# lone-leaf star with one variable (positive copying) at |- X, X^perp, X, v = tensor
L1v = [(+1, 'a', x), (-1, 'b', x), (+1, 'c', x)]
Gc = [[(-1, 'a', d('ml', Y[0])), (-1, 'a', d('mr', Y[1])), anc],
      [(+1, 'b', d('ml', Z[0]))], [(+1, 'b', d('mr', Z[1]))],
      [(-1, 'c', d('ml', Y[2])), (-1, 'c', d('mr', Y[3]))]]
report("Lambda_one-variable + pi(G), v = tensor", [L1v] + Gc, petiole=1, bound=10)
# lone-leaf star with a fresh variable (two variables) at |- X, X^perp, X, v = par
L2v = [(+1, 'a', x), (-1, 'b', x), (+1, 'c', y)]
Gp = [[(-1, 'a', d('ml', Y[0])), anc], [(-1, 'a', d('mr', Y[1]))],
      [(+1, 'b', d('ml', Z[0])), (+1, 'b', d('mr', Z[1]))],
      [(-1, 'c', d('ml', Y[2]))], [(-1, 'c', d('mr', Y[3]))]]
report("Lambda (fresh y) + pi(G), v = par", [L2v] + Gp, petiole=1, bound=10)
