"""SA check 2 (evidence only): limit points and recursive tests at the one-leaf type N, under
agent H's pole P_sh (unmodified copy of H's rc.py), untyped universe as in H's section 1.7.

(C3) An omega-like point given by a looping constellation (Terui's generator for omega*,
     transposed): [-l(s(x)), +k(x)] + [-k(s(y)), +k(y)]. Against the empty test, the generic
     consumer and N's depth-2 split.
(C4) A recursive test, the stellar transposition of ludics's infinite-chattering counter-design:
     consume s(.) forever through an internal site k, accept 0. Its splits are uneven (the base
     alternatives hold fewer sites), so it lies outside H's universe; it is evaluated with the
     split SHAPE check switched off (sa1's pole_noshape), everything else as in pole_sh.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, num, show, pole_sh  # noqa: E402
from sa_helpers import pole_noshape, nclasses, point, split, R  # noqa: E402

TY = {'l': 'N', 'k': 'N'}
print()
print('== C3: an omega-like point (looping constellation) ==')
omega = rc.Mem([[R(-1, 'l', S(V('x'))), R(+1, 'k', V('x'))],
                [R(-1, 'k', S(V('y'))), R(+1, 'k', V('y'))]])
tests = {'empty': [], 'generic [+l(w)]': [[R(+1, 'l', V('w'))]],
         'depth-2 split {0, s0, ss(y)}': split([ZERO, S(ZERO), S(S(V('y')))])}
for nm, T in tests.items():
    print('   omega vs %-30s pole_sh=%s ; %s' % (nm, pole_sh(omega + T, TY, check_typed=False),
                                                 nclasses(omega + T, TY)))

print()
print('== C4: a recursive (chattering-style) test ==')
Trec = [[R(+1, 'l', S(V('x'))), R(-1, 'k', V('x'))], [R(+1, 'l', ZERO)],
        [R(+1, 'k', S(V('y'))), R(-1, 'k', V('y'))], [R(+1, 'k', ZERO)]]
print('test:', show(Trec))
for t in [ZERO, num(1), num(2), num(3), V('v'), S(V('v')), S(rc.C('junk'))]:
    print('   %-10s pole_sh=%s ; shape check off: %s' % (
        rc.show_t(t), pole_sh(point(t) + Trec, TY, check_typed=False), pole_noshape(point(t) + Trec, TY)))
