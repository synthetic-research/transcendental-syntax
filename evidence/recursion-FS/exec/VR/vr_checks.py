"""VR's decisive checks, on VR's own executor (vr_exec.py).  Hand arguments in the report make the
'pass?' verdicts exact; a 'fail' with >= 2 classes is exact whatever the overflow."""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vr_exec import *

t0 = time.time()
v, w, x, y = V('v'), V('w'), V('x'), V('y')

def show(name, M, T, VB, modes=('i', 'ii')):
    res = []
    for m in modes:
        vd, k, ovf = verdict(M, T, m, VB)
        res.append('%s:%s(%d cls%s)' % (m, vd, k, ', ovf' if ovf else ''))
    print('  %-34s %s' % (name, '  '.join(res)))

# ------------------------------------------------------------ C1: RE 1.4, Phi' versus Psi
print('== C1  RE 1.4: Phi\' (one acyclic internal link) versus Psi (that link executed)')
PHI1 = [(P('i', Z), N('o', A)), (P('i', num(1)), N('k', Z)), (P('i', s(y, 2)), N('o', B)), (P('k', Z), N('o', B))]
PSI = [(P('i', Z), N('o', A)), (P('i', num(1)), N('o', B)), (P('i', s(y, 2)), N('o', B))]
print('  Phi\' =', cstr(PHI1), ' shape:', shape_violations(PHI1) or 'B_rec')
print('  Psi  =', cstr(PSI), ' shape:', shape_violations(PSI) or 'B_rec')
for c in range(5):
    assert run(PHI1, num(c))[1] == run(PSI, num(c))[1]
print('  same function on 0..4:', [tstr(run(PHI1, num(c))[1]) for c in range(5)])
tests = [('[-i(v)]+[+o(w)]', [(N('i', v),), (P('o', w),)]),
         ('[-i(v)]', [(N('i', v),)]),
         ('[+o(b)]', [(P('o', B),)]),
         ('[+o(a)]', [(P('o', A),)]),
         ('empty test', []),
         ('[-i(s v)]+[+o(w)]', [(N('i', s(v)),), (P('o', w),)])]
for nm, T in tests:
    for M, mn in ((PHI1, "Phi'"), (PSI, 'Psi')):
        show('%s vs %s' % (mn, nm), M, T, 8)
cl = 0
for c in range(4):
    for d in (A, B):
        T = [(N('i', num(c)),), (P('o', d),)]
        a1 = verdict(PHI1, T, 'i', 8)[0].rstrip('?')
        a2 = verdict(PSI, T, 'i', 8)[0].rstrip('?')
        cl += (a1 != a2)
print('  closed probes [-i(c)]+[+o(d)], c<=3, d in {a,b}: disagreements under (i):', cl)

# ------------------------------------------------------------ C2: two presentations of doubling
print('== C2  two presentations of doubling (not PM), separated under (i)')
D1 = [(P('i', y), N('k', pair(y, Z))),
      (P('k', pair(Z, x)), N('o', x)),
      (P('k', pair(s(y), x)), N('k', pair(y, s(x, 2))))]
D3 = [(P('i', Z), N('o', Z)), (P('i', num(1)), N('o', num(2))), (P('i', s(y, 2)), N('k', pair(y, num(4)))),
      (P('k', pair(Z, x)), N('o', x)),
      (P('k', pair(s(y), x)), N('k', pair(y, s(x, 2))))]
print('  D1 =', cstr(D1), ' shape:', shape_violations(D1) or 'B_rec')
print('  D3 =', cstr(D3), ' shape:', shape_violations(D3) or 'B_rec')
for n in range(12):
    assert run(D1, num(n))[1] == num(2 * n) and run(D3, num(n))[1] == num(2 * n), n
print('  both compute n -> 2n on n <= 11 (runs)')
T = [(N('i', v),), (P('o', Z),), (P('o', num(2)),)]
print('  T = [-i(v)] + ([+o(0)] + [+o(2)]) (consumer split at o); universe:', universe(D1, T), universe(D3, T))
for VB in (6, 8, 10):
    show('D1 vs T, VB=%d' % VB, D1, T, VB)
    show('D3 vs T, VB=%d' % VB, D3, T, VB)
# details of the classes for D1 under (i)
keys, diags, ovf = classes(D1, T, 'i', 8)
for kk in sorted(keys):
    print('    D1 class (i):', len(kk[1]), 'vertices')
dis = 0
for n in range(4):
    for m in range(8):
        Tn = [(N('i', num(n)),), (P('o', num(m)),)]
        a1 = verdict(D1, Tn, 'i', 10)[0]
        a3 = verdict(D3, Tn, 'i', 10)[0]
        exp = 'pass' if m == 2 * n else 'fail'
        dis += (a1.rstrip('?') != exp) + (a3.rstrip('?') != exp)
print('  closed probes [-i(n)]+[+o(m)], n<=3, m<=7, VB 10: mismatches with the graph of doubling:', dis)
# another separating test: point-free consumer split
T2 = [(P('o', Z),), (P('o', num(2)),)]
show('D1 vs [+o(0)]+[+o(2)]', D1, T2, 8)
show('D3 vs [+o(0)]+[+o(2)]', D3, T2, 8)

# ------------------------------------------------------------ C3: partial execution leaves B_rec
print('== C3  partial execution with an internal site whose only caller is unreachable')
F0 = [(P('i', x), N('o', Z))]                     # const 0 : N -> N
G = PHI1                                          # RE's own Phi' : N -> 2, total, SCT, in B_rec
PE = [(P('i', x), N('o', A)), (P('k', Z), N('o', B))]          # g <> f by RE's definition
CU = [(P('i', x), N('c', Z)), (P('c', V('z')), N('d', V('z'))),
      (P('d', Z), N('o', A)), (P('d', num(1)), N('k', Z)), (P('d', s(y, 2)), N('o', B)), (P('k', Z), N('o', B))]
PR = [(P('i', x), N('o', A))]                     # g <> f pruned
print('  g <> f =', cstr(PE), ' shape:', shape_violations(PE))
print('  g ._K f =', cstr(CU), ' shape:', shape_violations(CU) or 'B_rec')
for c in range(3):
    for nm, T in (('[-i(c)]+[+o(w)]', [(N('i', num(c)),), (P('o', w),)]),
                  ('[-i(c)]', [(N('i', num(c)),)]),
                  ('[-i(c)]+([+o(a)]+[+o(b)])', [(N('i', num(c)),), (P('o', A),), (P('o', B),)]),
                  ('[-i(c)]+[+o(a)]', [(N('i', num(c)),), (P('o', A),)])):
        line = []
        for M, mn in ((CU, 'cut-union'), (PE, 'partial-exec'), (PR, 'pruned')):
            r = [verdict(M, T, m, 10)[0] for m in ('i', 'ii')]
            line.append('%s %s/%s' % (mn, r[0], r[1]))
        print('  c=%d %-28s %s' % (c, nm, '  '.join(line)))

# ------------------------------------------------------------ C4: is-even, generic sequent test
print('== C4  H\'s is-even against [-i(v)]+[+o(w)]: (i) classes grow with VB, (ii) one class')
ISEVEN = [(P('i', Z), N('o', A)), (P('i', num(1)), N('o', B)), (P('i', s(y, 2)), N('k', y)),
          (P('k', Z), N('o', A)), (P('k', num(1)), N('o', B)), (P('k', s(y, 2)), N('k', y))]
T = [(N('i', v),), (P('o', w),)]
for VB in (4, 6, 8, 10):
    show('is-even vs generic, VB=%d' % VB, ISEVEN, T, VB)
for c in range(6):
    T = [(N('i', num(c)),), (P('o', w),)]
    r = [verdict(ISEVEN, T, m, 10)[0] for m in ('i', 'ii')]
    print('  is-even vs [-i(%d)]+[+o(w)]: (i) %s, (ii) %s' % (c, r[0], r[1]))
print('time %.1fs' % (time.time() - t0))
