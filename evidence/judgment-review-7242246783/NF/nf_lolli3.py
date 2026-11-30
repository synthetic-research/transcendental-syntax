"""Agent NF, check C12b: the lollipop's collapse fails exactly when distinguishable test stars sit on
the two branches of a symmetric 2-fold cover. Run: python3 -I nf_lolli3.py"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf_engine as E
from nf_engine import nf_int, collapse_check, cstr, partners, diagrams, exact_key
from nf_zoo import pl, mi, st, wb

xb, yb = E.V('x', 'B'), E.V('y', 'B')
lolli = [st(pl('i', xb), mi('o', xb), mi('m', xb)), st(pl('k', yb), mi('k', yb), pl('m', yb))]
TY = {'i': 'B', 'o': 'B', 'k': 'B', 'm': 'B'}
K = ['k', 'm']
A, Bc = E.A_, E.B_
u = E.V('u', 'B')
battery = [
    [st(mi('i', u)), st(mi('i', u)), st(pl('o', wb))],
    [st(mi('i', A)), st(mi('i', Bc)), st(pl('o', wb))],
    [st(mi('i', u)), st(pl('o', A)), st(pl('o', Bc))],
    [st(mi('i', u)), st(mi('i', A))],
    [st(pl('o', A)), st(pl('o', u))],
]
stars, prov, ov, ports = nf_int(lolli, K, 9)
for VB in (6, 8):
    print('VB=%d' % VB, flush=True)
    for T in battery:
        r, n, ok, det = collapse_check(lolli, T, TY, K, VB, stars, prov, ghost=frozenset(ports))
        print('   T = %-36s raw %3d, NF %3d, bijection %s %s' % (cstr(T), r, n, ok, '' if ok else det),
              flush=True)
