"""Agent NF, check C14: the records' separating tests for presentations of one function (VR's
doubling test, RJ's point-free test, RE's test for Phi' and Psi), under readings (i), (ii) and
P_ext. Run: python3 -I nf_vr.py"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf_engine import nf_int, raw_pole, ext_pole, cstr, num, Z, A_
from nf_zoo import MEMBERS, pl, mi, st, x, wb

VB = 9
CASES = [(('D1', 'D3'), [st(mi('i', x)), st(pl('o', Z)), st(pl('o', num(2)))]),
         (('D1', 'D3'), [st(pl('o', Z)), st(pl('o', num(2)))]),
         (('rec-const-a', 'const-a'), [st(pl('o', A_))]),
         (("Phi'", 'Psi'), [st(mi('i', x)), st(pl('o', wb))])]
for names, T in CASES:
    for name in names:
        f, TY, K = MEMBERS[name]
        NF = nf_int(f, K, 12)[0]
        print('%-12s T = %-36s (i) %-10s (ii) %-10s P_ext %s'
              % (name, cstr(T), raw_pole(f, T, TY, K, VB, 'i').tag(),
                 raw_pole(f, T, TY, K, VB, 'ii').tag(), ext_pole(NF, T, TY, VB).tag()))
