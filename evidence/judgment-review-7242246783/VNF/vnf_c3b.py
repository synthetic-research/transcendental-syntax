"""VNF check 3b: calibration of my executor against the records' separating tests (VR s1.5,
s1.7; RJ s1.4; RE s1.4; VH's is-even counts).  Run: python3 -I vnf_c3b.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, p_ext, raw_pole
from vnf_zoo import Z, TS

t0 = time.time()
rows = [('is-even', ['[-i(v)]', '[+o(w)]']), ('is-even', ['[-i(2)]', '[+o(w)]']),
        ("Phi'", ['[-i(v)]', '[+o(w)]']), ('Psi', ['[-i(v)]', '[+o(w)]']),
        ("Phi'", ['[+o(b)]']), ("Phi'", ['[+o(a)]']), ("Phi'", []),
        ('D1', ['[-i(v)]', '[+o(0)]', '[+o(2)]']), ('D3', ['[-i(v)]', '[+o(0)]', '[+o(2)]']),
        ('D1', ['[+o(0)]', '[+o(2)]']), ('rec-const-a', ['[+o(a)]']), ('const-a', ['[+o(a)]']),
        ('rec-const-a', ['[-i(v)]', '[+o(w)]']), ('Fold(N,0,s)', ['[-i(v)]']), ('id_N', ['[-i(v)]'])]
for VB in (6, 8, 10):
    print('== VB %d ==' % VB)
    for name, Ts in rows:
        f, K = Z[name]
        T = C(*Ts)
        vi = raw_pole(f, K, T, TS, VB, 'i')
        vii = raw_pole(f, K, T, TS, VB, 'ii')
        ve = p_ext(f, K, T, TS, VB, 12)
        print('   %-12s %-30s (i) %-10s [%d diagrams]  (ii) %-10s  P_ext %s' % (
            name, cstr(T), vi.tag(), vi.ndiag, vii.tag(), ve.tag()))
print('time %.1fs' % (time.time() - t0))
