"""Agent F: the points used in the report are comonoid morphisms Y_0 -> Y_0 (evidence only).

For t in {x, r.x, r.(x.x), r.l, r.(l.l), r.(l.x), r.(r.x)}, the arrow [+p(x), -o(t)] is checked for
membership (K's finite family of k3_morphisms), delta- and eps-preservation (K's is_comon of
k2_fox).  For contrast: f_z and the partial identity g fail one of the two.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k2_fox as KF  # noqa: E402
import k3_morphisms as K3  # noqa: E402
from flib import V, r_, l_, dot, rx  # noqa: E402

PTS = {'x': V('x'), 'r.x': rx(V('x')), 'r.(x.x)': rx(dot(V('x'), V('x'))), 'r.l': rx(l_),
       'r.(l.l)': rx(dot(l_, l_)), 'r.(l.x)': rx(dot(l_, V('x'))), 'r.(r.x)': rx(rx(V('x')))}


def main():
    fam = K3.family(['g0'], ['o0'], [0], [0])
    for name, t in PTS.items():
        f = lambda ins, outs, t=t: [[('s', 1, ins[0], V('x')), ('s', -1, outs[0], t)]]
        mem = K3.is_member(f(['g0'], ['o0']), fam)
        okD, okE = KF.is_comon(f, ['g0'], ['o0'])
        print('  %-8s member %-5s delta %-5s eps %-5s' % (name, mem, okD, okE))
    fz = lambda ins, outs: [[('s', 1, ins[0], V('x')), ('s', -1, outs[0], V('z'))]]
    g = lambda ins, outs: [[('s', 1, ins[0], rx(V('w'))), ('s', -1, outs[0], rx(V('w')))]]
    for name, f in (('f_z', fz), ('g', g)):
        okD, okE = KF.is_comon(f, ['g0'], ['o0'])
        print('  %-8s member %-5s delta %-5s eps %-5s' % (name, K3.is_member(f(['g0'], ['o0']), fam), okD, okE))


if __name__ == '__main__':
    main()
