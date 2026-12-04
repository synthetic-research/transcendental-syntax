"""E1/E3: trace shadows (i) are not invariant under executing ONE acyclic internal link.
Phi' = [+i(0), -o(a)] + [+i(1), -k(0)] + [+i(ss y), -o(b)] + [+k(0), -o(b)]  at {i:N, o:2; k:N}
(no cycle, no recursion; one internal site).  Executing the link at k gives the PM arrow
Psi = [+i(0), -o(a)] + [+i(1), -o(b)] + [+i(ss y), -o(b)]  (= [0 -> a | s y -> b] after eta).
Both compute n |-> a if n = 0 else b.  Verdicts against closed sequent tests, input-anchored
observers (the ~=_in tests), generic points and point-free tests, under (i) and (ii)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zoo import *
from rec_pole import verdict

y = V('y', NAT)
PHI = [((+1, 'i', ZERO), (-1, 'o', A_)), ((+1, 'i', num(1)), (-1, 'k', ZERO)),
       ((+1, 'i', S(y, 2)), (-1, 'o', B_)), ((+1, 'k', ZERO), (-1, 'o', B_))]
TYP = {'i': NAT, 'k': NAT, 'o': TWO}
pe_res = []
for st in PHI:
    if st[0][1] == "k":
        continue
    if st[1][1] != "k":
        pe_res.append(st)
    else:
        pe_res.append((st[0], (-1, 'o', B_)))     # [+i(1), -k(0)] executed against [+k(0), -o(b)]
PSI = pe_res
print('Phi\' =', cstr(PHI), '  SCT', sct(PHI)[0], ' acyclic call graph:', not call_arcs(PHI) or
      all(a != b for a, b, _ in call_arcs(PHI)))
print('Psi  =', cstr(PSI), ' (the link at k executed)')
w = V('w', TWO)
v = V('v', NAT)
tests = []
for pn, pt in [('0', ZERO), ('1', num(1)), ('2', num(2)), ('v', v), ('s v', S(v))]:
    for cn, C in [('none', []), ('eps', [((+1, 'o', w),)]), ('[+o(a)]', [((+1, 'o', A_),)]),
                  ('[+o(b)]', [((+1, 'o', B_),)]), ('a|b', [((+1, 'o', A_),), ((+1, 'o', B_),)])]:
        tests.append(('[-i(%s)] + %s' % (pn, cn), 'closed' if pn in '012' else 'generic',
                      [((-1, 'i', pt),)] + C))
for cn, C in [('none', []), ('eps', [((+1, 'o', w),)]), ('[+o(b)]', [((+1, 'o', B_),)])]:
    tests.append(('point-free %s' % cn, 'free', C))
for mode in ('i', 'ii'):
    sep = {}
    for tname, kind, T in tests:
        r1, i1 = verdict(PHI, T, TYP, mode=mode, VB=8)
        r2, i2 = verdict(PSI, T, {'i': NAT, 'o': TWO}, mode=mode, VB=8)
        if r1.rstrip('?') != r2.rstrip('?'):
            sep.setdefault(kind, []).append((tname, r1, i1.get('classes'), r2, i2.get('classes')))
    print('(%s): separating tests by kind: %s' % (mode, {k: len(v_) for k, v_ in sep.items()} or 'none'))
    for kind, lst in sep.items():
        for (tname, r1, c1, r2, c2) in lst[:3]:
            print('      %-22s Phi\': %-5s (%s classes)   Psi: %-5s (%s classes)' % (tname, r1, c1, r2, c2))

# a second internal-site presentation of the same function, routed differently
PHI2 = [((+1, 'i', ZERO), (-1, 'k', ZERO)), ((+1, 'k', ZERO), (-1, 'o', A_)), ((+1, 'i', S(y)), (-1, 'o', B_))]
print()
print('Phi\'\' =', cstr(PHI2), ' (0 routed through k instead of 1)')
for mode in ('i', 'ii'):
    sep = []
    for tname, kind, T in tests:
        r1, i1 = verdict(PHI, T, TYP, mode=mode, VB=8)
        r2, i2 = verdict(PHI2, T, TYP, mode=mode, VB=8)
        if r1.rstrip('?') != r2.rstrip('?'):
            sep.append((tname, r1, i1.get('classes'), r2, i2.get('classes')))
    print('(%s): Phi\' vs Phi\'\' separated by %d tests%s' % (mode, len(sep), (', e.g. %s: %s (%s classes) vs %s (%s classes)' % sep[0]) if sep else ''))
