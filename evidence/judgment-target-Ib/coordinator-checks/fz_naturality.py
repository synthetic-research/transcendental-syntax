"""Coordinator check: is the admissible arrow f_z = [+qi(x), -o(z)] : Y -> Y (Y = X^perp), which
forgets its input and outputs a fresh generic point, a comonoid morphism for N9's delta?
Compares delta o f_z with (f_z par f_z) o delta, using agent N's executed wired cut (comonoid_adm.wired).
Also checks the term map [+qi(x), -o(i.x)] (N found it is a comonoid morphism) as a control."""
import os, sys
N = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'judgment-target-I', 'agentN')
sys.path.insert(0, N)
from comonoid_adm import wired, cf, V
delta = lambda i, a, b: [[('s', 1, i, V('x')), ('s', -1, a, V('x')), ('s', -1, b, V('x'))]]
def arrow(kind):
    if kind == 'fz':
        return lambda i, o: [[('s', 1, i, V('x')), ('s', -1, o, V('z'))]]
    return lambda i, o: [[('s', 1, i, V('x')), ('s', -1, o, ('f', 'dot', (('f', 'i', ()), V('x'))))]]
for kind in ('fz', 'term map x -> i.x'):
    f = arrow(kind)
    lhs, fl = wired(f('qi', 'o'), delta('in', 'c1', 'c2'), [('o', 'in', -1)])
    s1, _ = wired(delta('qi', 'a1', 'a2'), f('ra', 'c1'), [('a1', 'ra', -1)])
    rhs, fr = wired(s1, f('sa', 'c2'), [('a2', 'sa', -1)])
    print(kind, '| delta o f :', lhs, '| (f par f) o delta :', rhs, '| equal:', cf(lhs) == cf(rhs), '| frozen', fl, fr)
