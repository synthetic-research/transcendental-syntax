"""Agent P, checks B and C (evidence only).

B. At |- X, X^perp (leaves 0: X, 1: X^perp; X = X_0): the axiom vehicle, the padded vehicle and the
   unshared vehicle, against a sample of generated tests (placedTests = tests(X) (.) tests(X^perp)).
C. At |- X(x)X, X^perp, X^perp, Y (leaves 0,1: X(x)X; 2, 3: X^perp; 4: Y; X = X_0, Y = X_1): agent A's
   Phi1 and Phi2 (the lone leaf 4 moved between the two stars), against a sample of generated tests:
   outputs (residuals) against erased disputes; and M2.9's case-1 test (outside the type).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from stellar import orthogonal, solvable, scope, BLANK
from disp import dispute, iso_over_T, output
from terms_util import terms, unifies, generalises, dot, V, LL, RR

I0 = RR                      # indexTerm 0
I1 = dot(LL, RR)             # indexTerm 1


def iY(i):
    return dot(I0 if i == 0 else I1, V(9))


T1 = terms(1, 2)
T2 = terms(2, 2)
gen0 = [t for t in T2 if generalises(t, iY(0))]          # payloads of Omega_0 (sampled)
u0 = [u for u in T1 + [dot(I0, V(0)), dot(I0, LL)] if unifies(u, iY(0))]
u1 = [u for u in T1 + [dot(I1, V(0)), dot(I1, LL), dot(V(0), RR)] if unifies(u, iY(1))]


def pos_atom_tests(leaf, us):
    """A sample of Omega^perp at a positive leaf: empty, [-leaf(u)], [-leaf(u), +leaf(v)]."""
    out = [[]]
    for u in us:
        out.append([[('s', -1, leaf, u)]])
        for v in T1[:6]:
            if not unifies(u, v):
                out.append([[('s', -1, leaf, u), ('s', 1, leaf, v)]])
    return out


def neg_atom_tests(leaf):
    """A sample of Omega at a negative leaf (the tests of X^perp): [+leaf(t)], t generalising 0.Y."""
    return [[[('s', 1, leaf, t)]] for t in gen0]


def pretensor(*families):
    for combo in itertools.product(*families):
        yield [s for T in combo for s in T]


# ---------------- B ----------------
LB = {0, 1}
axiom = [[('s', 1, 0, V(0)), ('s', -1, 1, V(0))]]
padded = [[('s', 1, 0, V(0)), ('s', -1, 1, V(0)), ('p', V(0))]]
unshared = [[('s', 1, 0, V(0)), ('s', -1, 1, V(1))]]
testsB = list(pretensor(pos_atom_tests(0, u0), neg_atom_tests(1)))
print('B: sampled generated tests at |- X, X^perp:', len(testsB))
for name, Phi in (('axiom', axiom), ('padded', padded), ('unshared', unshared)):
    print('   ', name, 'orthogonal to all sampled tests:', all(orthogonal(LB, T, Phi)[0] for T in testsB))
signB = BLANK and [list(BLANK), [('s', -1, 0, LL)], [('s', 1, 1, RR)]]
print('    sign test (blank + [-0(l)] + [+1(r)]):',
      {n: orthogonal(LB, signB, P)[0] for n, P in (('axiom', axiom), ('padded', padded),
                                                     ('unshared', unshared))})


def cmp(X1, X2, tests, L):
    ed = all(iso_over_T(dispute(X1, T, L, True), dispute(X2, T, L, True)) for T in tests)
    rd = all(iso_over_T(dispute(X1, T, L, False), dispute(X2, T, L, False)) for T in tests)
    od = all(output(X1, T, L) == output(X2, T, L) for T in tests)
    return {'erased-dispute equal': ed, 'raw-dispute equal': rd, 'output equal': od}


print('    axiom vs padded  :', cmp(axiom, padded, testsB, LB))
print('    axiom vs unshared:', cmp(axiom, unshared, testsB, LB))

# ---------------- C ----------------
LC = {0, 1, 2, 3, 4}
Phi1 = [[('s', 1, 0, V(0)), ('s', -1, 2, V(0)), ('s', 1, 4, V(1))], [('s', 1, 1, V(2)), ('s', -1, 3, V(2))]]
Phi2 = [[('s', 1, 0, V(0)), ('s', -1, 2, V(0))], [('s', 1, 1, V(2)), ('s', -1, 3, V(2)), ('s', 1, 4, V(1))]]
def shift(t, k):
    if t[0] == 'v':
        return ('v', t[1] + k)
    return ('f', t[1], tuple(shift(a, k) for a in t[2]))


# one star [-0(a), -1(b)], the two payloads with disjoint variables (each unifies with 0.Y)
tensor_tests = [[[('s', -1, 0, a), ('s', -1, 1, shift(b, 2))]] for a in u0[:4] for b in u0[:4]]
testsC = list(pretensor(tensor_tests, neg_atom_tests(2), neg_atom_tests(3), pos_atom_tests(4, u1[:3])))
print('C: sampled generated tests at |- X(x)X, X^perp, X^perp, Y:', len(testsC))
print('    Phi1, Phi2 orthogonal to all sampled tests:',
      all(orthogonal(LC, T, Phi1)[0] for T in testsC), all(orthogonal(LC, T, Phi2)[0] for T in testsC))
print('    Phi1 vs Phi2:', cmp(Phi1, Phi2, testsC, LC))
c = LL
TQ = [[('s', -1, 1, c), ('s', -1, 4, c)], [('s', -1, 0, c)], [('s', 1, 2, c)], [('s', 1, 3, c)]]
print('    case-1 test q0 = {1, 4} (one colour):', 'Phi1', orthogonal(LC, TQ, Phi1)[0],
      'Phi2', orthogonal(LC, TQ, Phi2)[0])
ex = testsC[5]
print('    e.g. test', ex)
print('      output Phi1:', output(Phi1, ex, LC))
print('      output Phi2:', output(Phi2, ex, LC))
