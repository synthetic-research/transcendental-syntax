"""VR checks, part 3: (C6) a finite-codomain counterexample to 'presentations of the same non-PM
function are ~c-equal' (RJ s1.4, under trace shadows (i)): g : N -> 3, g(0) = g(1) = c,
g(n) = parity(n) in {a, b} for n >= 2 (not eventually constant, so not PM)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vr_exec as X

v, w, y = X.V('v'), X.V('w'), X.V('y')
P, N, Z, A, B, num, s = X.P, X.N, X.Z, X.A, X.B, X.num, X.s
C = X.F('c')
KPART = [(P('k', Z), N('o', A)), (P('k', num(1)), N('o', B)), (P('k', s(y, 2)), N('k', y))]
P1 = [(P('i', Z), N('o', C)), (P('i', num(1)), N('o', C)), (P('i', s(y, 2)), N('k', y))] + KPART
P2 = [(P('i', Z), N('o', C)), (P('i', s(y)), N('m', y)), (P('m', Z), N('o', C)), (P('m', s(y)), N('k', y))] + KPART
def g(n):
    return C if n < 2 else (A if n % 2 == 0 else B)
for nm, M in (('P1', P1), ('P2', P2)):
    vals = [X.run(M, num(n))[1] for n in range(16)]
    assert vals == [g(n) for n in range(16)], nm
    print(nm, '=', X.cstr(M), ' shape:', X.shape_violations(M) or 'B_rec', ' computes g on 0..15')
T = [(N('i', v),), (P('o', C),)]
print('T = [-i(v)] + [+o(c)]; universe', X.universe(P1, T), X.universe(P2, T))
for VB in (6, 8, 10):
    r1 = [X.verdict(P1, T, m, VB) for m in ('i', 'ii')]
    r2 = [X.verdict(P2, T, m, VB) for m in ('i', 'ii')]
    print('VB=%2d  P1 (i) %s %d cls, (ii) %s   |   P2 (i) %s %d cls, (ii) %s' % (
        VB, r1[0][0], r1[0][1], r1[1][0], r2[0][0], r2[0][1], r2[1][0]))
dis = 0
for n in range(6):
    for d in (A, B, C):
        Tn = [(N('i', num(n)),), (P('o', d),)]
        dis += X.verdict(P1, Tn, 'i', 12)[0].rstrip('?') != X.verdict(P2, Tn, 'i', 12)[0].rstrip('?')
print('closed probes n <= 5, d in {a,b,c}: disagreements', dis)
