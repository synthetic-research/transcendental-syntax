"""VET: the enumeration of v2 part (F) (my repaired statement of ET's open problem 1) with every verdict
computed on a copy of VTa's vta.py instead of my executor.  Same pools, batteries and conditions."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import ONE, ZERO, TWO, A_, B_  # noqa: E402
from vxlib import tests_q, cut_union  # noqa: E402
import vxbridge as br  # noqa: E402
import v2_obstruction_pool as pl  # noqa: E402


def vv(M, T, TY):
    return br.vta_verdict(M, T, TY, VB=10)


def left(e, g, T, B, C):
    fr, Kg = cut_union(e, g, B)
    return vv(fr, Kg + T, {'p': ZERO, 'c': B, 'd': B, 'q': C})


for B in [ONE, TWO]:
    TY = {'p': ZERO, 'q': B}
    TqB, Tq2 = tests_q(B), tests_q(TWO)
    ca, cb, idB = vx.const(B, A_), vx.const(B, B_), vx.ident(B)
    st = {'constellations': 0, 'in_universe': 0, 'satisfy': 0, 'satisfy_nondegenerate': 0, 'degenerate': 0,
          'overflow': 0}
    for e in pl.pool_constellations(B):
        st['constellations'] += 1
        v = vv(e, [], TY)
        if v in ('inf', 'h3c', 'untyped', 'overflow'):
            st['overflow'] += v == 'overflow'
            continue
        st['in_universe'] += 1
        ok = all((left(e, idB, T, B, B) == 'pass') == (vv(e, T, TY) == 'pass') for T in TqB)
        ok = ok and all((left(e, ca, T, B, TWO) == 'pass') == (left(e, cb, T, B, TWO) == 'pass') for T in Tq2)
        deg = not any(vv(e, T, TY) == 'pass' for T in TqB)
        st['degenerate'] += deg
        if ok:
            st['satisfy'] += 1
            st['satisfy_nondegenerate'] += not deg
    print('B=%s (vta): %s' % (vx.sname(B), st))
