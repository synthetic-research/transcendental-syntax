"""VNF check 7: the lollipop's verdicts (NF's claim that (i) fails by covers and that P_ext
fails on the universe), and the headline's 'tests whose input points are closed' read with no
input point at all (point-free tests).  Run: python3 -I vnf_c7.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, csat, nf_int, p_ext, raw_pole, trace_shadow, side_splits
from vnf_zoo import Z, TS

t0 = time.time()
lol = C('[+i(x), -o(x), -m(x)]', '[+k(y), -k(y), +m(y)]')
K = ['k', 'm']
T = C('[-i(a)]', '[+o(w)]')
for VB in (7, 8, 9):
    X = lol + T
    ds, ov = csat(X, TS, VB)
    alts, _, _ = side_splits(X, range(len(lol)), TS, 0)
    print('   lollipop + %s, VB %d: %d correct saturated diagrams (sizes %s), overflow %s' % (
        cstr(T), VB, len(ds), sorted(len(d[0]) for d in ds), ov))
print('   P_ext:', p_ext(lol, K, T, TS, 8, 7).tag())
print()
print('== point-free tests: (i) and P_ext differ although no input point is non-closed ==')
for name, Ts in (('rec-const-a', ['[+o(a)]']), ("Phi'", ['[+o(b)]']), ("Phi'", [])):
    f, K = Z[name]
    T = C(*Ts)
    print('   %-12s %-10s (i) %-10s P_ext %s' % (name, cstr(T), raw_pole(f, K, T, TS, 8, 'i').tag(),
                                             p_ext(f, K, T, TS, 8, 10).tag()))
print('time %.1fs' % (time.time() - t0))
