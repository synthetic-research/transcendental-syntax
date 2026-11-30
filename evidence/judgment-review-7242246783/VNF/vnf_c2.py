"""VNF check 2: NF-1's collapse, a bijection between the correct saturated diagrams of f + T (at
most VB vertices) and those of NF_int(f) + T whose expansion has at most VB vertices.
Run: python3 -I vnf_c2.py [VB]"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, collapse_check, brec
from vnf_zoo import Z, TS

VB = int(sys.argv[1]) if len(sys.argv) > 1 else 7
t0 = time.time()

TESTS_N2 = [  # interface tests at {i : N, o : 2}
    ['[-i(2)]', '[+o(w)]'], ['[-i(v)]', '[+o(w)]'], ['[-i(s(v))]'], ['[-i(v)]', '[+o(a)]', '[+o(b)]'],
    ['[+o(a)]'], ['[+o(a)]', '[+o(b)]', '[]'], ['[-i(0)]', '[-i(v)]'], ['[-i(v), -i(3)]', '[+o(w)]'],
    ['[-i(1), +o(a)]', '[-i(2), +o(b)]'], ['[+i(1)]', '[+o(b)]'], ['[-i(v)]', '[+o(w), -i(u)]'],
    ['[]', '[-i(1)]', '[+o(b)]'],
]
TESTS_NN = [  # at {i : N, o : N}
    ['[-i(2)]', '[+o(w)]'], ['[-i(v)]', '[+o(w)]'], ['[-i(v)]', '[+o(0)]', '[+o(2)]'],
    ['[+o(0)]', '[+o(2)]'], ['[-i(x), +o(x)]'], ['[-i(v)]', '[+o(4)]'], ['[+i(1)]', '[+o(w)]'],
]
TESTS_22 = [['[-i(a)]', '[+o(b)]'], ['[-i(v)]', '[+o(w)]'], ['[-i(x), +o(x)]'], ['[]']]

cases = [('is-even', TESTS_N2), ('is-even_E', TESTS_N2), ('rec-const-a', TESTS_N2),
         ("Phi'", TESTS_N2), ('div', TESTS_N2), ('stuck', TESTS_N2), ('dom0', TESTS_N2),
         ('deadend', TESTS_N2), ('D1', TESTS_NN), ('D3', TESTS_NN), ('Fold(N,0,s)', TESTS_NN),
         ('cyc', TESTS_22)]
# beyond B_rec: an orphan (S6 fails), a dead end without (S7), a non-determinate member
extra = {
    'orphan(S6 fails)': (C('[+i(x), -o(a)]', '[+k(x), -o(b)]'), ['k'], TESTS_N2),
    'S7 fails': (C('[+i(0), -o(a)]', '[+i(s(x)), -k(x)]'), ['k'], TESTS_N2),
    'X4 nondet': (C('[+i(x), -k(y)]', '[+k(0), -o(a)]', '[+k(s(z)), -o(b)]'), ['k'], TESTS_N2),
    'no head': (Z['nohead'][0], ['k'], TESTS_N2),
}
tot = good = 0
print('== NF-1: diagram bijection, raw VB %d ==' % VB)
for name, tests in cases:
    f, K = Z[name]
    for Ts in tests:
        T = C(*Ts)
        r = collapse_check(f, K, T, TS, VB, VB)
        tot += 1
        good += r['bijection']
        if not r['bijection'] or r['ambiguous']:
            print('   %-12s %-32s %s' % (name, cstr(T), r))
    print('   %-12s done (%d tests so far, %d bijections)' % (name, tot, good), flush=True)
for name, (f, K, tests) in extra.items():
    for Ts in tests:
        T = C(*Ts)
        r = collapse_check(f, K, T, TS, VB, VB)
        tot += 1
        good += r['bijection']
        if not r['bijection'] or r['ambiguous']:
            print('   %-16s %-32s %s' % (name, cstr(T), r))
    print('   %-16s done (%d tests so far, %d bijections) clauses %s' % (name, tot, good, brec(f, K)), flush=True)
print('total: %d of %d tests with an exact bijection (within the bound)' % (good, tot))
print('time %.1fs' % (time.time() - t0))
