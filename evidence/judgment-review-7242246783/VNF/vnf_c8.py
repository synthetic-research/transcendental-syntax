"""VNF check 8: the port convention for members without a tail at o (notail) or without a head
at i (nohead): (ii) with RE's fixed ports (i,+), (o,-) against (ii) with the member's own ports,
and P_ext with its own ports.  Run: python3 -I vnf_c8.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, p_ext, raw_pole
from vnf_zoo import Z, TS

t0 = time.time()
for name, tests in (('notail', [['[+o(a), +o(b)]'], ['[+o(a)]', '[+o(b)]'], ['[-i(0)]'],
                                ['[-i(0)]', '[+o(w)]'], ['[]']]),
                    ('nohead', [['[-i(0), -i(1)]'], ['[-i(0)]', '[+o(w)]'], ['[+o(a)]', '[]']])):
    f, K = Z[name]
    for Ts in tests:
        T = C(*Ts)
        print('   %-7s %-20s (ii) fixed ports %-12s (ii) own ports %-12s P_ext own ports %-12s'
              ' P_ext fixed ports %s' % (
                  name, cstr(T), raw_pole(f, K, T, TS, 8, 'ii').tag(),
                  raw_pole(f, K, T, TS, 8, 'ii', fiat=False).tag(),
                  p_ext(f, K, T, TS, 8, 9).tag(), p_ext(f, K, T, TS, 8, 9, fiat=True).tag()))
f, K = Z['nohead']
ok = []
for c in ('0', '1', '2', '3'):
    for d in ('a', 'b'):
        T = C('[-i(%s)]' % c, '[+o(%s)]' % d)
        ok.append((raw_pole(f, K, T, TS, 8, 'i').passes, p_ext(f, K, T, TS, 8, 9).passes))
print('   nohead against the closed probes [-i(c)] + [+o(d)], c <= 3, d in {a, b}: (i) passes %d of 8,'
      ' P_ext (own ports) passes %d of 8' % (sum(a for a, b in ok), sum(b for a, b in ok)))
T = C('[-i(0)]', '[+o(a)]')
print('   two empty functions against the closed probe %s under (i): dom0 %s, nohead %s' % (
    cstr(T), raw_pole(*Z['dom0'], T, TS, 8, 'i').tag(), raw_pole(f, K, T, TS, 8, 'i').tag()))
print('time %.1fs' % (time.time() - t0))
