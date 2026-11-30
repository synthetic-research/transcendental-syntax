"""VNF check 2c: NF-1's bijection at a larger raw bound, on tests in which no star carries both
an i-ray and an o-ray (so no cycle runs through the test; such tests make the bounded search
exponential in the number of alternatives).  Run: python3 -I vnf_c2c.py [VB]"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, collapse_check
from vnf_zoo import Z, TS

VB = int(sys.argv[1]) if len(sys.argv) > 1 else 9
t0 = time.time()
T_N2 = [['[-i(2)]', '[+o(w)]'], ['[-i(v)]', '[+o(w)]'], ['[-i(s(v))]'], ['[-i(v)]', '[+o(a)]', '[+o(b)]'],
        ['[+o(a)]'], ['[+o(a)]', '[+o(b)]', '[]'], ['[-i(0)]', '[-i(v)]'], ['[+i(1)]', '[+o(b)]'],
        ['[]', '[-i(1)]', '[+o(b)]']]
T_NN = [['[-i(2)]', '[+o(w)]'], ['[-i(v)]', '[+o(w)]'], ['[-i(v)]', '[+o(0)]', '[+o(2)]'],
        ['[+o(0)]', '[+o(2)]'], ['[-i(v)]', '[+o(4)]'], ['[+i(1)]', '[+o(w)]']]
cases = [('is-even', T_N2), ('is-even_E', T_N2), ('rec-const-a', T_N2), ("Phi'", T_N2),
         ('div', T_N2), ('stuck', T_N2), ('dom0', T_N2), ('deadend', T_N2), ('nohead', T_N2),
         ('D1', T_NN), ('D3', T_NN), ('Fold(N,0,s)', T_NN)]
tot = good = raws = 0
for name, tests in cases:
    f, K = Z[name]
    t1 = time.time()
    for Ts in tests:
        T = C(*Ts)
        r = collapse_check(f, K, T, TS, VB, VB)
        tot += 1
        good += r['bijection']
        raws += r['collapsed']
        if not r['bijection']:
            print('   %-12s %-30s %s' % (name, cstr(T), r), flush=True)
    print('   %-12s done (%d tests so far, %d bijections, %.0fs)' % (name, tot, good, time.time() - t1),
          flush=True)
print('total at raw bound %d: %d of %d tests with an exact bijection, %d raw diagram classes in all'
      % (VB, good, tot, raws))
print('time %.1fs' % (time.time() - t0))
