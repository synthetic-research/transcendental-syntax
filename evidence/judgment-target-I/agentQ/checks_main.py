"""Agent Q: numerical checks for the report.
(a) |S(Gamma_N(A), A)| for Gamma_N(A) = X^{(x)N} (x) (X^{(x)N} -o A): >= N! (= N! for A = X).
(b) For the 2-object candidates P (A = X), the smallest N with |S(Gamma_N, P)| != |S(Gamma_N, X)|^2.
(c) Terminal objects in full subcategories: hom-set sizes for C = {X, Z}, Z = X (x) (X -o X),
    and C = {X, W}, W = ((X -o X) (x) (X -o X)) -o X.
(d) The known facts: |S(X,X)| = 1; S(X, X (x) X) empty (defect -1); the evaluation net and its swap."""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
import gnets as M

def Gam(N, A):
    return tensor(tensor(*([X] * N)), lolli(tensor(*([X] * N)), A))

print('(a)')
for A, nm in ((X, 'X'), (tensor(X, X), 'X(x)X'), (lolli(X, X), 'X-oX'), (par(X, Xd), 'X|X~'), (tensor(X, Y), 'X(x)Y')):
    row = []
    for N in range(1, 5):
        G = Gam(N, A)
        assert d(G) == d(A)
        row.append(len(hom(G, A)))
    print('  A = %-6s |S(Gamma_N(A), A)|, N=1..4:' % nm, row, ' N! =', [math.factorial(N) for N in range(1, 5)])

print('(b)')
for P, nm in ((tensor(X, lolli(X, X), lolli(X, X)), 'X (x) (X-oX) (x) (X-oX)'),
              (tensor(par(tensor(Xd, X), X), lolli(X, X)), '((X~ (x) X) | X) (x) (X-oX)'),
              (lolli(tensor(lolli(X, X), lolli(X, X)), X), '((X-oX)(x)(X-oX)) -o X')):
    out = []
    for N in range(1, 5):
        G = Gam(N, X)
        out.append((N, len(hom(G, P)), len(hom(G, X)) ** 2))
    print('  P = %-28s (N, |S(Gamma_N,P)|, |S(Gamma_N,X)|^2):' % nm, out)

print('(c)')
Z = tensor(X, lolli(X, X)); W = lolli(tensor(lolli(X, X), lolli(X, X)), X)
for nm, O in (('Z = X (x) (X-oX)', Z), ('W = ((X-oX)(x)(X-oX)) -o X', W)):
    print('  %s: |S(X,X)|=%d |S(%s,X)|=%d |S(X,%s)|=%d |S(%s,%s)|=%d' % (
        nm, len(hom(X, X)), nm[0], len(hom(O, X)), nm[0], len(hom(X, O)), nm[0], nm[0], len(hom(O, O))))
# the two global points of W are distinct arrows; print them
print('  global points X -> W:', [sorted(p) for p in hom(X, W)])

print('(d)')
print('  |S(X,X)| =', len(hom(X, X)), '; defect of [X^perp, X (x) X] =', Seq([Xd, tensor(X, X)]).defect,
      '; G-nets there (agent M, all degrees):', len(M.gnets(M.Sequent([Xd, tensor(X, X)]))))
E = tensor(X, X, par(Xd, Xd, X))
print('  Delta = X (x) X (x) (X~ | X~ | X): |S(Delta, X)| =', len(hom(E, X)), sorted(map(sorted, hom(E, X))))
print('  G-nets at [X^perp | X^perp, X] (X (x) X -> X, degree 1), agent M:', len(M.gnets(M.Sequent([par(Xd, Xd), X]))))
