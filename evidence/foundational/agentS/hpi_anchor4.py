"""Evidence for task 5 (agent S): L2 on the fused pair, singleton death. Uses sat3.py."""
import sys
sys.path.insert(0, '.')
from sat3 import V, C, F, Const, classes, used_ports
def d(m, u): return F('dot', C(m), u)
anc = (0, 'anc', C('k'))
def report(name, stars, petiole, bound):
    C_ = Const(stars)
    st, mx, cp, hit = classes(C_, bound)
    good = 0
    for labels, edges in st:
        used = used_ports(edges)
        free_site = [(v, j) for v, k in enumerate(labels) for j in range(len(C_.stars[k]))
                     if (v, j) not in used and C_.stars[k][j][0] != 0]
        if petiole in labels and not free_site:
            good += 1
    print(f"{name}: static classes={len(st)}, anchored-complete={good}, sizes={sorted(len(l) for l, e in st)}")
x, y = V('x'), V('y')
W = [V(f'W{i}') for i in range(12)]
# fused pair at |- X, X^perp, Y, Y^perp (sites a,b,c,d), v = (tensor, tensor):
# a: X(x)X -> fused test star; b: X^perp par X^perp -> two stars; c, d likewise.
Fp = [(+1, 'a', x), (-1, 'b', x), (+1, 'c', y), (-1, 'd', y)]
T = [[(-1, 'a', d('ml', W[0])), (-1, 'a', d('mr', W[1])), anc],
     [(+1, 'b', d('ml', W[2]))], [(+1, 'b', d('mr', W[3]))],
     [(-1, 'c', d('ml', W[4])), (-1, 'c', d('mr', W[5]))],
     [(+1, 'd', d('ml', W[6]))], [(+1, 'd', d('mr', W[7]))]]
report("fused pair + anchored generic test, v=(T,T)", [Fp] + T, petiole=1, bound=9)
# singleton death: |- X, X^perp, X (+ the third leaf alone): Phi = [+a(x), -b(x)] + [+c(z)]
# (grade aside), v = par on X: X par X at a and c (positive), X^perp tensor X^perp at b.
Ph = [[(+1, 'a', x), (-1, 'b', x)], [(+1, 'c', V('z'))]]
T2 = [[(-1, 'a', d('ml', W[0])), anc], [(-1, 'a', d('mr', W[1]))],
      [(+1, 'b', d('ml', W[2])), (+1, 'b', d('mr', W[3]))],
      [(-1, 'c', d('ml', W[4]))], [(-1, 'c', d('mr', W[5]))]]
report("identity + singleton at c, v=par, test H+K^- at c", Ph + T2, petiole=2, bound=9)
