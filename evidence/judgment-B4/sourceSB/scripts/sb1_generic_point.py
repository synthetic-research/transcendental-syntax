"""SB1: is the absolute generic point in the biorthogonal of B's constructor basis under P_sh?

Uses agent H's executor rc.py, copied unchanged into ../ref-H/ (sha256 b82165e503f2...).
Evidence only. Run from the sourceSB folder:  python3 -I scripts/sb1_generic_point.py

The candidate separating test T (at the case-typed leaf l, with an internal untyped site q):
    A = [+l(a^), -q(c1)]   B = [+l(b^), -q(c2)]   C = [+q(c1)]
A and B form an even split at l (same sites, same signs, disjoint guards).  c1, c2 are distinct
untyped (R00) constants, so at q duality goes by unification: only A's ray has a partner (C).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'ref-H'))
import rc  # noqa: E402
from rc import V, C, hat, pole_sh, Mem  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


def verdict(member, test, TY):
    X = Mem(member) + test
    typed = rc.typed_ok(rc.norm(X), TY)
    h3 = rc.h3c(rc.norm(X), TY, owners=X.owners)
    keys, ds, ov = rc.classes_up_to_alternatives(rc.norm(X), TY, 8, X.owners)
    return pole_sh(X, TY), typed, h3, len(ds), len(keys), ov


def report(name, member, test, TY):
    p, typed, h3, nd, nk, ov = verdict(member, test, TY)
    print('  %-34s pass=%-5s typed=%-5s H3c=%-5s correct-saturated=%d classes=%d overflow=%s'
          % (name, p, typed, h3, nd, nk, ov))
    return p


a, b, v = hat('a'), hat('b'), V('B_v')
c1, c2 = C('c1'), C('c2')
TY = {'l': 'B'}

points = [('a^', [[R(-1, 'l', a)]]), ('b^', [[R(-1, 'l', b)]]), ('generic v', [[R(-1, 'l', v)]])]

print('== 0. sanity: H\'s tests of B (epsilon, empty, the split) ==')
eps = [[R(+1, 'l', V('B_w'))]]
split = [[R(+1, 'l', a)], [R(+1, 'l', b)]]
for tn, T in [('epsilon', eps), ('empty', []), ('split [+l(a)]+[+l(b)]', split)]:
    print(' test', tn)
    for pn, P in points:
        report(pn, P, T, TY)

print('== 1. the test T (even split at l, untyped internal site q) ==')
T = [[R(+1, 'l', a), R(-1, 'q', c1)], [R(+1, 'l', b), R(-1, 'q', c2)], [R(+1, 'q', c1)]]
print(' T =', rc.show(T))
res = {}
for pn, P in points:
    res[pn] = report(pn, P, T, TY)
print(' T is a test of {a^, b^} (both pass):', res['a^'] and res['b^'])
print(' the generic point passes T:', res['generic v'])

print('== 2. control: q case-typed (typed duality at q) ==')
TYq = {'l': 'B', 'q': 'B'}
Tq = [[R(+1, 'l', a), R(-1, 'q', a)], [R(+1, 'l', b), R(-1, 'q', b)], [R(+1, 'q', a)]]
print(' Tq =', rc.show(Tq))
for pn, P in points:
    report(pn, P, Tq, TYq)

print('== 3. control: an uneven split (different sites) is outside the universe ==')
Tu = [[R(+1, 'l', a), R(-1, 'q1', c1)], [R(+1, 'l', b), R(-1, 'q2', c1)], [R(+1, 'q1', c1)], [R(+1, 'q2', c1)]]
print(' Tu =', rc.show(Tu))
for pn, P in points:
    report(pn, P, Tu, TY)

print('== 4. arrows: id_B and eta_B against an input point at i and T moved to the output o ==')
TYa = {'i': 'B', 'o': 'B'}
idB = [[R(+1, 'i', V('B_x')), R(-1, 'o', V('B_x'))]]
etaB = [[R(+1, 'i', a), R(-1, 'o', a)], [R(+1, 'i', b), R(-1, 'o', b)]]
To = rc.relabel(T, {'l': 'o'})
for inn, pt in [('input a^', a), ('input b^', b), ('generic input', V('B_u'))]:
    test = [[R(-1, 'i', pt)]] + To
    print(' test: [-i(%s)] + T at o' % rc.show_t(pt))
    report('id_B', idB, test, TYa)
    report('eta_B', etaB, test, TYa)

print('== 5. delta_B = [+in(x), -a(x), -b(x)] against T at a and epsilon at b ==')
TYd = {'in': 'B', 'a': 'B', 'b': 'B'}
delta = [[R(+1, 'in', V('B_x')), R(-1, 'a', V('B_x')), R(-1, 'b', V('B_x'))]]
Ta = rc.relabel(T, {'l': 'a', 'q': 'qa'})
epsb = [[R(+1, 'b', V('B_w'))]]
for inn, pt in [('input a^', a), ('input b^', b), ('generic input', V('B_u'))]:
    test = [[R(-1, 'in', pt)]] + Ta + epsb
    report('delta_B, ' + inn, delta, test, TYd)
