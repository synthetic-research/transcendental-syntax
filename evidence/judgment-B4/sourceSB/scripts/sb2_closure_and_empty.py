"""SB2: two follow-ups to SB1, with agent H's rc.py (copied unchanged into ../ref-H/). Evidence only.
Run from the sourceSB folder:  python3 -I scripts/sb2_closure_and_empty.py

(1) Closure principle.  Ludics proves that a test can be replaced by its normal form
    (associativity: Locus Solum Thm 4-5; BF Prop 4.39; BT Lemma 2.8).  Here: execute the test T of
    SB1 on its own (its internal site q), giving T*, and compare verdicts and class counts.
(2) The empty type.  In ludics 0 = (empty set)^perp-perp = {Dai}, because Dai is orthogonal to every
    design.  Here: is there a test in the typed universe that every point at l fails?
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'ref-H'))
import rc  # noqa: E402
from rc import V, C, hat, pole_sh, Mem  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


def counts(member, test, TY):
    X = Mem(member) + test
    Xn = rc.norm(X)
    alt, ok = rc.splits(Xn, TY, X.owners)
    keys, ds, ov = rc.classes_up_to_alternatives(Xn, TY, 8, X.owners)
    return dict(pass_sh=pole_sh(X, TY), typed=rc.typed_ok(Xn, TY), splits_ok=ok,
                h3c=rc.h3c(Xn, TY, owners=X.owners), correct_saturated=len(ds), classes=len(keys),
                overflow=ov)


a, b, v = hat('a'), hat('b'), V('B_v')
c1, c2 = C('c1'), C('c2')
TY = {'l': 'B'}
points = [('a^', [[R(-1, 'l', a)]]), ('b^', [[R(-1, 'l', b)]]), ('generic v', [[R(-1, 'l', v)]])]

T = [[R(+1, 'l', a), R(-1, 'q', c1)], [R(+1, 'l', b), R(-1, 'q', c2)], [R(+1, 'q', c1)]]

print('== (1) executing the test T on its own ==')
print(' T  =', rc.show(T))
ds, ov = rc.saturated_diagrams(T, 'D', {}, 8)
Tstar = [rc.actualise(T, d) for d in ds]
Tstar = rc.rename_sorted(Tstar)
print(' Ex(T) has %d correct saturated diagrams (overflow=%s)' % (len(ds), ov))
print(' T* = Ex(T) =', rc.show(Tstar))
for pn, P in points:
    print('  %-10s against T : %s' % (pn, counts(P, T, TY)))
    print('  %-10s against T*: %s' % (pn, counts(P, Tstar, TY)))

print('== (2) a test that every point at l fails (a second, disconnected component) ==')
D0 = [[R(+1, 'l', V('B_w'))], [R(+1, 'k', V('u'))], [R(-1, 'k', C('c'))]]
print(' D0 =', rc.show(D0))
for pn, P in points:
    print('  %-10s against D0: %s' % (pn, counts(P, D0, TY)))
print(' (if D0 is in the universe, no point at l is orthogonal to every test, so the')
print('  biorthogonal of the empty basis is empty: there is no Dai-like point)')
