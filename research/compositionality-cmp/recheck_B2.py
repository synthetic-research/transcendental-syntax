"""Recheck check_B2's disagreements with a larger union bound.

The three ground disagreements of the stubbed encoding have union classes of 7 vertices
(a context star [+c,+c] or [-c,-c] joined to two copies of a 3-vertex private class),
beyond check_B2's bound of 6, while their contractions have 3 vertices.  Recompute the
union with bound 8.  Then print the unary disagreement (seed 52) with bound 8 as well.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
import check_B  # noqa
from check_B import ex_private, stubbed, labelled  # noqa
from check_B2 import module, context  # noqa

n_, m_ = neutral(Fn('n')), neutral(Fn('m'))
pa, ma, pc, mc = ray(+1, 'a'), ray(-1, 'a'), ray(+1, 'c'), ray(-1, 'c')
cases = [([(ma, n_), (pa, pa, mc, n_)], [(pc, m_), (pc, pc)]),
         ([(ma, n_), (pa, pa, mc, n_)], [(pc, pc)]),
         ([(ma,), (pa, pc, pa)], [(mc,), (mc, mc)])]
for psi, T in cases:
    exb = ex_private(psi)
    U = Execution(T + psi, 8, max_ports=20)
    E = Execution(T + stubbed(psi, exb), 6, max_ports=16)
    print('union (bound 8):', entries_str(U.entries()), ' stubbed (bound 6):',
          entries_str(E.entries()), ' agree:', U.entries() == E.entries())

rng = random.Random(52)
for _ in range(150):
    psi = module(rng, 'unary')
    exb = ex_private(psi)
    if not exb.probably_finite():
        continue
    K = stubbed(psi, exb)
    for _ in range(8):
        T = context(rng, 'unary')
        U = Execution(T + psi, 6)
        if not U.probably_finite():
            continue
        E = Execution(T + K, 6, max_ports=16)
        if not E.probably_finite():
            continue
        if E.entries() != U.entries():
            U8 = Execution(T + psi, 8, max_ports=20)
            L = Execution(T + labelled(psi, exb), 6, max_ports=16)
            print('unary: Psi =', ' + '.join(show_star([r[0] for r in s]) for s in psi),
                  '| T =', ' + '.join(show_star([r[0] for r in s]) for s in T))
            print('   union (6):', entries_str(U.entries()), ' union (8):', entries_str(U8.entries()))
            print('   stubbed:', entries_str(E.entries()), ' labelled:', entries_str(L.entries()))
