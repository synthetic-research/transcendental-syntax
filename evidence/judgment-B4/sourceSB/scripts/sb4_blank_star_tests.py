"""SB4: blank-star tests at the type's own location, with agent H's rc.py (copied unchanged into
../ref-H/). Evidence only.  Run from the sourceSB folder:  python3 -I scripts/sb4_blank_star_tests.py

(a) VH's test, reproduced: in H's untyped universe (check_typed=False), [+l(l)] + [] passes the
    closed points and fails the generic point.
(b) Typed universe, location {l}: S + [] passes exactly the points that S does not match.  For the
    non-exhaustive basis {b^}, [+l(a^)] + [] is in {b^}^perp and the generic point fails it.
(c) Typed universe, location {l}: every test built from typed consumer patterns at l (a single
    pattern or a split of pairwise non-unifiable ones), the empty test, and up to two blank stars,
    that passes both a^ and b^, also passes the generic point.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'ref-H'))
import rc  # noqa: E402
from rc import V, C, hat, pole_sh, Mem  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


def passes(point, test, TY, typed=True):
    return pole_sh(Mem(point) + test, TY, check_typed=typed)


a, b, v = hat('a'), hat('b'), V('B_v')
TY = {'l': 'B'}
pa, pb, pv = [[R(-1, 'l', a)]], [[R(-1, 'l', b)]], [[R(-1, 'l', v)]]

print('== (a) VH: untyped universe, test [+l(l)] + [] ==')
T = [[R(+1, 'l', C('l'))], []]
for n, p in [('a^', pa), ('b^', pb), ('generic', pv)]:
    print('  %-8s pass=%s' % (n, passes(p, T, TY, typed=False)))

print('== (b) typed universe: [+l(a^)] + [] ==')
T = [[R(+1, 'l', a)], []]
for n, p in [('a^', pa), ('b^', pb), ('generic', pv)]:
    print('  %-8s pass=%s' % (n, passes(p, T, TY)))

print('== (c) typed universe, location {l}: all small tests ==')
pats = [a, b, V('B_w')]
splits = [[]]
for k in (1, 2):
    for c in itertools.combinations(pats, k):
        if k == 2 and any(rc.unifiable(s, t) for s, t in itertools.combinations(c, 2)):
            continue
        splits.append([[R(+1, 'l', t)] for t in c])
n_tests = n_basis = n_v = 0
for S in splits:
    for blanks in (0, 1, 2):
        T = S + [[] for _ in range(blanks)]
        n_tests += 1
        if passes(pa, T, TY) and passes(pb, T, TY):
            n_basis += 1
            ok = passes(pv, T, TY)
            n_v += ok
            print('  in basis^perp: %-40s generic passes: %s' % (rc.show(T) if T else 'empty', ok))
print('  %d tests; %d pass a^ and b^; the generic point passes %d of them' % (n_tests, n_basis, n_v))
