"""VNF check 2b: the collapse check must detect a failure.  The lollipop (three-ray stars):
NF-1's bijection fails; and statistics on how many raw diagrams the bijections in vnf_c2 cover.
Run: python3 -I vnf_c2b.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, collapse_check, nf_int
from vnf_zoo import TS

t0 = time.time()
lol = C('[+i(x), -o(x), -m(x)]', '[+k(y), -k(y), +m(y)]')
K = ['k', 'm']
NF, codes, sizes, ov, nauto = nf_int(lol, K, TS, 7)
print('lollipop NF_int (K-diagrams up to 7 vertices):')
for s, n, a in zip(NF, sizes, nauto):
    print('   %d vertices, %d automorphic canonical orders: %s' % (n, a, cstr([s])))
for VB in (6, 7):
    for Ts in (['[-i(u)]', '[-i(a)]'], ['[+o(a)]', '[+o(u)]'], ['[-i(a)]', '[+o(w)]'],
               ['[-i(u)]', '[-i(u)]', '[+o(w)]']):
        T = C(*Ts)
        r = collapse_check(lol, K, T, TS, VB, VB)
        print('   VB %d %-28s raw %d, NF side %d, nf_only %d, raw_only %d, ambiguous %d, '
              'bijection %s' % (VB, cstr(T), r['collapsed'], r['nf'], r['nf_only'], r['raw_only'],
                                r['ambiguous'], r['bijection']))
print('time %.1fs' % (time.time() - t0))
