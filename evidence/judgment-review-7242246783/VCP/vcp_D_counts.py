"""VCP: f_t's diagram and class counts against [-i(t)] + eps_1, listed per non-closed point
(trace shadows, RE's universe), to show that the diagrams number 1 + #{pi in G_c1 met by t} while
the classes are always 2.  Run: python3 -I mine2/vcp_D_counts.py"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403

for name, tau in [('2', TWO), ('3', THREE), ('2+2', summ(TWO, TWO)), ('2x2', prod(TWO, TWO))]:
    TY = {'i': tau, 'o': '1', 'k': '1'}
    eps1 = [(+1, 'o', V('w', '1'))]
    row = []
    for t in all_terms(tau):
        it = instances(t)
        if len(it) < 2:
            continue
        c1 = sorted(it, key=show)[0]
        G = complement(c1, tau)
        f = [[(+1, 'i', c1), (-1, 'k', STAR)]] + [[(+1, 'i', g), (-1, 'o', STAR)] for g in G] + \
            [[(+1, 'k', STAR), (-1, 'o', STAR)]]
        p, c, d, ov, u = verdict(Union([brec(f, ['k']), plain([point(t, 'i'), eps1])], TY), VB=8)
        row.append('%s: %d diagrams, %s classes' % (show(t), d, c))
    print('%s  ' % name + '; '.join(row))
