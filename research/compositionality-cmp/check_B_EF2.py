"""Question B: explicit forms do not remove witness symmetry (#192's constellation).

Phi = [+b(x), -b(x), +a(y)] + [-a(z), d(z)] + [-a(z), e(z)], A = {a}, B = {b}.
Compare the multiplicity of the unmarked entry [d(_), e(_)] in one step Ex_{a,b}(Phi + CA)
and in two steps Ex_a(Ex_b(Phi + CA_b) + CA_a), and in ES2022 (no catch-alls).
Exactness: every class with this entry is the b-cycle of two copies of the first star
with both +a ports capped by the two leaves (4 vertices in one step; 2 then 3 vertices in
two steps), so the bounds 4 / (2, 3) capture all of them; the executions are infinite.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_B_EF import catch_alls, marked  # noqa

x, y, z = V('x'), V('y'), V('z')
phi = [(ray(+1, 'b', x), ray(-1, 'b', x), ray(+1, 'a', y)),
       (ray(-1, 'a', z), neutral(Fn('d', z))), (ray(-1, 'a', z), neutral(Fn('e', z)))]


def de(entries):
    return sum(m for e, m in entries.items()
               if len(e) == 2 and not marked(e)
               and sorted(r[1][1] for r in e) == ['d', 'e'])


one = Execution(phi + catch_alls(phi), 4, max_ports=16)
st1 = Execution(phi + catch_alls(phi, {'b'}), 2, sel={'b'}).as_constellation()
two = Execution(st1 + catch_alls(phi, {'a'}), 3, sel={'a'}, max_ports=16)
print('explicit forms: [d, e] one step %d, two steps %d' % (de(one.entries()), de(two.entries())))
p1 = Execution(phi, 4)
p2 = Execution(Execution(phi, 2, sel={'b'}).as_constellation(), 3, sel={'a'})
print('ES2022:         [d, e] one step %d, two steps %d' % (de(p1.entries()), de(p2.entries())))
