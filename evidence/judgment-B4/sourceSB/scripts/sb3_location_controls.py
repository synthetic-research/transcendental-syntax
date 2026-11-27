"""SB3: controls for SB1/SB2, with agent H's rc.py (copied unchanged into ../ref-H/). Evidence only.
Run from the sourceSB folder:  python3 -I scripts/sb3_location_controls.py

(a) SB1's test T with R00 constants l, r in place of the fresh c1, c2.
(b) A uniform control: both alternatives reach the same test star.
(c) The blank star [] (used in tests by agents D and H) as a test: no point passes it.
(d) Interface-only attempt: f = id_B (par) (r.-) : B par Y -> B par Y, tested with a split at o whose
    alternatives also hold a ray at the untyped interface site q (no site outside the interface).
    Input side: the par-point (one star), or two separate points.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'ref-H'))
import rc  # noqa: E402
from rc import V, C, F, hat, pole_sh, Mem  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


def counts(member, test, TY):
    X = Mem(member) + test
    Xn = rc.norm(X)
    keys, ds, ov = rc.classes_up_to_alternatives(Xn, TY, 10, X.owners)
    return 'pass=%-5s typed=%-5s H3c=%-5s correct-saturated=%d classes=%d overflow=%s' % (
        pole_sh(X, TY, VB=10), rc.typed_ok(Xn, TY), rc.h3c(Xn, TY, owners=X.owners), len(ds),
        len(keys), ov)


a, b = hat('a'), hat('b')
L, Rr = C('l'), C('r')
TY = {'l': 'B'}
points = [('a^', [[R(-1, 'l', a)]]), ('b^', [[R(-1, 'l', b)]]), ('generic v', [[R(-1, 'l', V('B_v'))]])]

print('== (a) T with R00 constants ==')
T = [[R(+1, 'l', a), R(-1, 'q', L)], [R(+1, 'l', b), R(-1, 'q', Rr)], [R(+1, 'q', L)]]
print(' T =', rc.show(T))
for pn, P in points:
    print('  %-10s %s' % (pn, counts(P, T, TY)))

print('== (b) uniform control: both alternatives reach the consumer at q ==')
Tu = [[R(+1, 'l', a), R(-1, 'q', L)], [R(+1, 'l', b), R(-1, 'q', L)], [R(+1, 'q', V('w'))]]
print(' Tu =', rc.show(Tu))
for pn, P in points:
    print('  %-10s %s' % (pn, counts(P, Tu, TY)))

print('== (c) the blank star as a test, alone and beside epsilon ==')
for tn, Tb in [('[]', [[]]), ('[+l(w)] + []', [[R(+1, 'l', V('B_w'))], []])]:
    print(' test', tn)
    for pn, P in points:
        print('  %-10s %s' % (pn, counts(P, Tb, TY)))

print('== (d) interface-only: f = [+i(x), -o(x)] + [+j(y), -q(r.y)] : B par Y -> B par Y ==')
TYd = {'i': 'B', 'o': 'B'}
dot = lambda s, t: F('.', s, t)
f = [[R(+1, 'i', V('B_x')), R(-1, 'o', V('B_x'))], [R(+1, 'j', V('y')), R(-1, 'q', dot(Rr, V('y')))]]
split = [[R(+1, 'o', a), R(+1, 'q', dot(Rr, V('z')))], [R(+1, 'o', b), R(+1, 'q', L)]]
k = L
for inn, u in [('a^', a), ('b^', b), ('generic', V('B_u'))]:
    parpoint = [[R(-1, 'i', u), R(-1, 'j', k)]]
    sep = [[R(-1, 'i', u)], [R(-1, 'j', k)]]
    print('  input %-8s par-point : %s' % (inn, counts(f, parpoint + split, TYd)))
    print('  input %-8s separate  : %s' % (inn, counts(f, sep + split, TYd)))
