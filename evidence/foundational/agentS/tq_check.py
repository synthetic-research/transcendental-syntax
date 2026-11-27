"""T_Q separation of the review-20 fibre-mates (agent S, #58 D2). Uses sat3.py's model."""
import sys
sys.path.insert(0, '.')
from sat3 import V, C, Const, classes

def run(name, stars, bound):
    C_ = Const(stars)
    st, mx, cp, hit = classes(C_, bound)
    print(f"{name}: H3={C_.h3()} static={len(st)} maxcorrect={len(mx)} complete={len(cp)}"
          f" (bound {bound}{', mc lower bound' if hit else ''})")

x = [V(f'x{i}') for i in range(4)]
u = [V(f'u{i}') for i in range(8)]
# member sign: + at leaves 0..3, - at 4..7 ; links p0={0,4} p1={1,5} p2={2,6} p3={3,7}
A = [(+1, 0, x[0]), (-1, 4, x[0])]
B = [(+1, 1, x[1]), (-1, 5, x[1]), (+1, 2, x[2]), (-1, 6, x[2])]
Cc = [(+1, 3, x[3]), (-1, 7, x[3])]
Phi1 = [A, B, Cc]
D1 = [(+1, 1, x[1]), (-1, 5, x[1])]
E1 = [(+1, 2, x[2]), (-1, 6, x[2])]
F1 = [(+1, 0, x[0]), (-1, 4, x[0]), (+1, 3, x[3]), (-1, 7, x[3])]
Phi2 = [D1, E1, F1]
q0 = [(-1, 0, u[0]), (-1, 3, u[3]), (-1, 1, u[1])]
singles = [[(-1, 2, u[2])], [(+1, 4, u[4])], [(+1, 5, u[5])], [(+1, 6, u[6])], [(+1, 7, u[7])]]
TQ = [q0] + singles
bound = int(sys.argv[1]) if len(sys.argv) > 1 else 10
run("Phi1 + T_Q", Phi1 + TQ, bound)
run("Phi2 + T_Q", Phi2 + TQ, bound)
