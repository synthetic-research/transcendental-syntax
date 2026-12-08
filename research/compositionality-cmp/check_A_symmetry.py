"""Question A/D: witness symmetry, the only failure left when (Sep), (L1), (L2) hold.

Psi = [+b, -b, +e] (one star), Psi' = [-e, a] + [-e, d] (a, d neutral).  Ex(Psi) is
infinite: one b-cycle C_k for each k >= 1, with k free +e ports and rotation group Z/k.
We compare the multiplicity of each entry with at most 3 neutral rays.

Bounds and exactness: an entry with j neutral rays comes, in the union, from a cycle
C_j with j leaves (2j vertices) and, staged, from the star E_j = [+e^j] with j leaves
(j + 1 vertices); no other diagram gives it (each S occurrence brings one +e port,
which must be capped, and a leaf has one linkable port).  So the union is enumerated up
to 2*3 = 6 vertices, Ex(Psi) up to 3 vertices, and the staged side up to 4 vertices,
which captures every class with such an entry.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa

S_star = (ray(+1, 'b'), ray(-1, 'b'), ray(+1, 'e'))
psi = [S_star]
psi2 = [(ray(-1, 'e'), neutral(Fn('a'))), (ray(-1, 'e'), neutral(Fn('d')))]

ex_psi = Execution(psi, 3)
print('Ex(Psi) up to 3 vertices:', entries_str(ex_psi.entries()))
U = Execution(psi2 + psi, 6, max_ports=16)
St = Execution(psi2 + ex_psi.as_constellation(), 4)
u, s = U.entries(), St.entries()
keys = sorted(set(u) | set(s), key=lambda e: (len(e), e))
print('entry : union multiplicity vs staged multiplicity')
for e in keys:
    if 1 <= len(e) <= 3:
        print('  %-12s %d vs %d' % (show_star(e), u.get(e, 0), s.get(e, 0)))
