"""IF c4b: the cyclic tests T_m of c4 far from c4's range, on executors B (vta) and C (vtb cover):
closed numerals n in {0, 9, 30, 50} against T_m, m in {3, 12, 25}; s^j(v) for j in {9, 10, 13, 26}.
Prediction: closed pass; s^j(v) fails iff j <= m."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "exec"))
import c4_chatter as c4  # noqa: E402  (reruns c4 on import; its printout goes first)
from nx import num, point  # noqa: E402
bad = 0
for m in (3, 12, 25):
    for t, exp in [(num(n), 'pass') for n in (0, 9, 30, 50)] + [
            (num(j, c4.v), 'fail' if j <= m else 'pass') for j in (9, 10, 13, 26)]:
        b = c4.runB(point(t), c4.T(m))
        c = c4.runC(point(t), c4.T(m))
        ok = (b == 'pass') == (exp == 'pass') and (c == 'pass') == (exp == 'pass')
        bad += not ok
        print('T_%-2d %-9s expected %-4s B=%-5s C=%s %s' % (m, c4.nx.show(t), exp, b, c,
                                                           '' if ok else '<-- MISMATCH'))
print('far-range mismatches: %d' % bad)
