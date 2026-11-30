"""VNF check 2d: NF-1 in well-typed cut contexts, which are not interface tests: U = a wiring, a member with
its own internal sites, and a test.  f = D1, Phi' or Fold(N,0,s) at {i, c; k}; U = [+c(z), -d(z)] + g[i:=d,
k:=kg] + T.  Run: python3 -I vnf_c2d.py [VB]"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, collapse_check
from vnf_zoo import Z, TS

VB = int(sys.argv[1]) if len(sys.argv) > 1 else 10
t0 = time.time()


def ren(X, m):
    return [tuple((s, m.get(site, site), t) for (s, site, t) in st) for st in X]


W = C('[+c(z), -d(z)]')
Z['not2'] = (C('[+i(a), -o(b)]', '[+i(b), -o(a)]'), [])   # 2 -> 2
tot = good = raws = 0
for fn, gn, tests in (('D1', 'is-even', [['[-i(2)]', '[+o(w)]'], ['[-i(v)]', '[+o(a)]', '[+o(b)]'],
                                          ['[+o(a)]'], ['[-i(1)]', '[]']]),
                      ("Phi'", 'not2', [['[-i(v)]', '[+o(w)]'], ['[+o(a)]'], ['[-i(1)]']]),
                      ('Fold(N,0,s)', 'g1', [['[-i(v)]', '[+o(w)]'], ['[-i(3)]', '[+o(b)]']])):
    f, K = Z[fn]
    g, Kg = Z[gn]
    fr = ren(f, {'o': 'c'})
    U0 = W + ren(g, {'i': 'd', 'k': 'kg'})
    for Ts in tests:
        U = U0 + C(*Ts)
        r = collapse_check(fr, K, U, TS, VB, VB)
        tot += 1
        good += r['bijection']
        raws += r['collapsed']
        print('   f = %-11s U = W + %-8s + %-26s raw %3d, NF side %3d, bijection %s' % (
            fn, gn, cstr(C(*Ts)), r['collapsed'], r['nf'], r['bijection']), flush=True)
print('total at raw bound %d: %d of %d contexts with an exact bijection' % (VB, good, tot))
print('time %.1fs' % (time.time() - t0))
