"""VR checks, part 2: (C3b) the partial-execution counterexample inside M^rec (every split
exhaustive), on VR's executor and on RE's engine (copies in exRE/); (C5) RJ's separation of
rec-const-a from const-a, on VR's executor."""
import os
import sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import vr_exec as X

v, w, x, y = X.V('v'), X.V('w'), X.V('x'), X.V('y')
P, N, Z, A, B, num, s = X.P, X.N, X.Z, X.A, X.B, X.num, X.s

print('== C3b  g1 = [+i(0),-o(a)] + [+i(s y),-k(y)] + [+k(x),-o(b)]  (N -> 2, k : N, every split exhaustive)')
G1 = [(P('i', Z), N('o', A)), (P('i', s(y)), N('k', y)), (P('k', x), N('o', B))]
F0 = [(P('i', x), N('o', Z))]
PE = [(P('i', x), N('o', A)), (P('k', x), N('o', B))]
CU = [(P('i', x), N('c', Z)), (P('c', X.V('z')), N('d', X.V('z'))),
      (P('d', Z), N('o', A)), (P('d', s(y)), N('k', y)), (P('k', x), N('o', B))]
print('  g1 shape', X.shape_violations(G1) or 'B_rec', ' g1 on 0..3:', [X.tstr(X.run(G1, num(c))[1]) for c in range(4)])
print('  g1 <> f =', X.cstr(PE), ' shape', X.shape_violations(PE))
print('  g1 ._K f shape', X.shape_violations(CU) or 'B_rec')
for c in range(3):
    for nm, T in (('[-i(c)]+[+o(w)]', [(N('i', num(c)),), (P('o', w),)]),
                  ('[-i(c)]', [(N('i', num(c)),)]),
                  ('[-i(c)]+([+o(a)]+[+o(b)])', [(N('i', num(c)),), (P('o', A),), (P('o', B),)])):
        r = []
        for M in (CU, PE):
            r.append('/'.join(X.verdict(M, T, m, 10)[0] for m in ('i', 'ii')))
        print('  c=%d %-28s cut-union %s   partial-exec %s' % (c, nm, r[0], r[1]))

sys.path.insert(0, os.path.join(here, 'exRE'))
import rec_engine as RE
import rec_pole as RP
yy, xx = RE.V('y', RE.NAT), RE.V('x', RE.NAT)
G1r = [((+1, 'i', RE.ZERO), (-1, 'o', RE.A_)), ((+1, 'i', RE.S(yy)), (-1, 'k', yy)), ((+1, 'k', xx), (-1, 'o', RE.B_))]
TYg = {'i': RE.NAT, 'o': RE.TWO, 'k': RE.NAT}
F0r = [((+1, 'i', xx), (-1, 'o', RE.ZERO))]
TYf = {'i': RE.NAT, 'o': RE.NAT}
print('  [RE engine] g1 shape', RE.shape_check(G1r, TYg) or 'B_rec', 'sct', RE.sct(G1r)[0],
      'exhaustive', RE.exhaustive_sites(G1r, TYg))
PEr, TYpe = RE.partial_exec(F0r, G1r, TYf, TYg)
CUr, TYcu = RE.cut_union(F0r, G1r, TYf, TYg, RE.NAT)
print('  [RE engine] partial_exec =', RE.cstr(PEr), ' shape_check', RE.shape_check(PEr, TYpe))
print('  [RE engine] cut_union shape_check', RE.shape_check(CUr, TYcu) or 'B_rec')
ww = RE.V('w2', RE.TWO)
for c in range(2):
    Tc = [((-1, 'i', RE.num(c)),), ((+1, 'o', ww),)]
    print('  [RE engine] c=%d [-i(c)]+[+o(w)]: cut-union %s, partial-exec %s' % (
        c, RP.verdict(CUr, Tc, TYcu, mode='ii', VB=10)[0], RP.verdict(PEr, Tc, TYpe, mode='ii', VB=10)))

print('== C5  RJ 1.4: rec-const-a versus const-a (N -> 2), on VR\'s executor')
RCA = [(P('p', Z), N('o', A)), (P('p', s(y)), N('k', y)), (P('k', Z), N('o', A)), (P('k', s(y)), N('k', y))]
CA = [(P('p', x), N('o', A))]
def rename_site(M, a, b):
    return [tuple((r[0], b if r[1] == a else r[1], r[2]) for r in st) for st in M]
RCA, CA = rename_site(RCA, 'p', 'i'), rename_site(CA, 'p', 'i')
for nm, T in (('[-i(v)]+[+o(w)]', [(N('i', v),), (P('o', w),)]), ('[+o(a)]', [(P('o', A),)])):
    for VB in (6, 8, 10, 12):
        r1 = X.verdict(RCA, T, 'i', VB)
        r2 = X.verdict(CA, T, 'i', VB)
        r3 = X.verdict(RCA, T, 'ii', VB)
        print('  %-16s VB=%2d  rec-const-a (i) %s %d cls   const-a (i) %s %d cls   rec-const-a (ii) %s' % (
            nm, VB, r1[0], r1[1], r2[0], r2[1], r3[0]))
dis = 0
for c in range(6):
    for d in (A, B):
        T = [(N('i', num(c)),), (P('o', d),)]
        dis += X.verdict(RCA, T, 'i', 12)[0].rstrip('?') != X.verdict(CA, T, 'i', 12)[0].rstrip('?')
print('  closed probes c <= 5: disagreements', dis)
