"""Agent NF, check C13: presentations of one function, compared test by test under readings (i),
(ii) and P_ext. Run: python3 -I nf_pairs.py"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf_engine import nf_int, raw_pole, ext_pole
from nf_zoo import MEMBERS, tests

VB = 8
L = 9
PAIRS = [('rec-const-a', 'const-a'), ("Phi'", 'Psi'), ('Fold(N,0,s)', 'id_N'), ('D1', 'D3'),
         ('div', 'stuck'), ('div', 'partial'), ('is-even', 'is-even_E')]


def exact(r):
    return (not r.universe) or (not r.overflow) or len(r.classes) >= 2


def vector(name, mode):
    f, TY, K = MEMBERS[name]
    out = {}
    if mode == 'ext':
        stars, prov, ov, ports = nf_int(f, K, L)
        ghost = frozenset() if any(s for s in stars) else frozenset(ports)
    for tn, T in tests(TY):
        if mode == 'ext':
            r = ext_pole(stars, T, TY, VB, ghost=ghost)
        else:
            r = raw_pole(f, T, TY, K, VB, mode)
        out[tn] = (r.passes, exact(r))
    return out


print('== C13. Presentations of one function: tests on which the verdicts differ ==')
for a, b in PAIRS:
    line = []
    for mode in ('i', 'ii', 'ext'):
        va, vb = vector(a, mode), vector(b, mode)
        diff = [tn for tn in va if va[tn][0] != vb[tn][0]]
        exact_diff = [tn for tn in diff if va[tn][1] and vb[tn][1]]
        line.append('%s: %d (%d exact)%s' % (mode, len(diff), len(exact_diff),
                                             (' e.g. ' + ', '.join(exact_diff[:3])) if exact_diff else ''))
    print('%-12s vs %-12s  %s' % (a, b, ' | '.join(line)))
