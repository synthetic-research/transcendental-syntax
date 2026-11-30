"""Agent NF: investigate the collapse check on the three-ray lollipop. Run: python3 -I nf_lolli.py"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf_engine as E
from nf_engine import nf_int, collapse_check, cstr, sstr, partners, diagrams, exact_key
from nf_zoo import pl, mi, st, xb, yb, wb

lolli = [st(pl('i', xb), mi('o', xb), mi('m', xb)), st(pl('k', yb), mi('k', yb), pl('m', yb))]
TY = {'i': 'B', 'o': 'B', 'k': 'B', 'm': 'B'}
K = ['k', 'm']
VB = 7
random.seed(30112026)
# replay the generator of nf_checks3 up to the lollipop stage is fragile; test a fixed battery
A, Bc = E.A_, E.B_
u = E.V('u', 'B')
battery = [
    [st(mi('i', A)), st(pl('o', wb))],
    [st(mi('i', A))],
    [st(pl('o', A))],
    [],
    [st()],
    [st(mi('i', u), pl('o', u))],
    [st(mi('i', A), pl('o', A))],
    [st(mi('i', u)), st(pl('o', u))],
    [st(mi('i', A), mi('i', Bc))],
    [st(pl('o', A), pl('o', Bc))],
    [st(mi('i', u), pl('o', A)), st(pl('o', wb))],
]
for L in (7, 9, 13):
    stars, prov, ov, ports = nf_int(lolli, K, L)
    print('L=%d: NF has %d stars (overflow %s); sizes %s' % (L, len(stars), ov, [len(p[0]) for p in prov]))
    for T in battery:
        r, n, ok, det = collapse_check(lolli, T, TY, K, VB, stars, prov, ghost=frozenset(ports))
        if not ok:
            print('   T = %-34s raw %d, NF %d, %s' % (cstr(T), r, n, det))
# inspect the K-saturated diagrams of the lollipop alone
X = list(lolli)
P = partners(X, sites=set(K))
ds, ov = diagrams(X, P, 7)
print('K-saturated correct diagrams of the lollipop alone (VB 7):')
for verts, links in ds:
    print('   verts %s, %d links' % (verts, len(links) // 2))
