"""Agent F, open problem 1: the restriction idempotents g_s = [+p(s), -o(s)] (evidence only).

Checks, for s in {V.W, r.W}: g_s o g_s = g_s; eps o g_s = the predicate [+p(s)]; and, for points
sigma in C(Y_0, Y_0), g_s o sigma = sigma iff sigma's term is not the variable x.  Also: g_{V.W} and
g_{r.W} are different arrows, separated by one universe test, though no typed point tells them apart.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K  # noqa: E402
from flib import V, r_, l_, dot, rx, relabel, comp, same_ps, same_E, orth  # noqa: E402

PTS0 = {'x': V('x'), 'r.x': rx(V('x')), 'r.(x.x)': rx(dot(V('x'), V('x'))), 'r.l': rx(l_),
        'r.(l.x)': rx(dot(l_, V('x'))), 'r.(r.x)': rx(rx(V('x')))}


def g(s):
    return [[('s', 1, 'p', s), ('s', -1, 'o', s)]]


def after(a, b):  # b o a, one-star arrows over p/o
    return comp(relabel(a, {'o': 'm'}), ['m'], relabel(b, {'p': 'M'}), ['M'])


def main():
    for nm, s in (('V.W', dot(V('S'), V('T'))), ('r.W', rx(V('S')))):
        gs = g(s)
        print('g_%s: idempotent %s; eps o g = %s' %
              (nm, same_ps(after(gs, gs), gs), K.show(after(gs, [[('s', 1, 'p', V('u'))]]))))
        for nt, t in PTS0.items():
            sig = [[('s', 1, 'p', V('x')), ('s', -1, 'o', t)]]
            print('   g o %-8s = %-30s equal to the point: %s' %
                  (nt, K.show(after(sig, gs)), same_ps(after(sig, gs), sig)))
    a, b = g(dot(V('S'), V('T'))), g(rx(V('S')))
    T = [[('s', -1, 'p', dot(l_, l_))], [('s', 1, 'o', dot(l_, l_))]]
    print('g_V.W ~E g_r.W: %s; the test [-p(l.l)] + [+o(l.l)] accepts them: %s, %s' %
          (same_E(a, b), orth(T, a), orth(T, b)))


if __name__ == '__main__':
    main()
