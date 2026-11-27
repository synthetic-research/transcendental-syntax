"""Lambda with one variable against an anchored relocated test, larger bound (agent S)."""
import sys
sys.path.insert(0, '.')
from sat3 import V, C, F, Const, classes, used_ports
def d(m, u): return F('dot', C(m), u)
anc = (0, 'anc', C('k'))
x = V('x'); Y = [V(f'Y{i}') for i in range(4)]; Z = [V(f'Z{i}') for i in range(2)]
L1v = [(+1, 'a', x), (-1, 'b', x), (+1, 'c', x)]
Gc = [[(-1, 'a', d('ml', Y[0])), (-1, 'a', d('mr', Y[1])), anc],
      [(+1, 'b', d('ml', Z[0]))], [(+1, 'b', d('mr', Z[1]))],
      [(-1, 'c', d('ml', Y[2])), (-1, 'c', d('mr', Y[3]))]]
bound = int(sys.argv[1])
C_ = Const([L1v] + Gc)
st, mx, cp, hit = classes(C_, bound)
print(f"bound {bound}: static classes={len(st)}; sizes={sorted(len(l) for l, e in st)}")
