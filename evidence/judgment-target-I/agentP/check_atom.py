"""Agent P, check A: the members of the R00 atom X_0 at one leaf, Omega = {[+l(X)], [+l(0.Y)]}^perp perp,
against a finite sample of its tests; disputes and outputs on them (evidence only: a finite check
can refute, not establish).

Prediction [hand, agent P]: Omega^perp = {empty} + {[-l(u)] ++ [+l(v_j)] ++ pads : u ~ 0.Y, v_j !~ u},
and Omega = {[+l(t)] ++ pads : t generalises 0.Y} = (up to padding and renaming) the three stars
[+l(X)], [+l(Z.W)], [+l(r.W)].
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from stellar import orthogonal, solvable, scope, evaluate
from disp import dispute, iso_over_T, output

from terms_util import terms, unifies, generalises, dot, V, LL, RR

L = {0}


IY = dot(RR, V(9))   # i.Y for i = 0 (indexTerm 0 = r)

T1 = terms(1, 2)
T2 = terms(2, 2)
# a sample of tests of the atom (Omega^perp), by the predicted description
U_sample = [u for u in T2 if unifies(u, IY)]
tests = [[]]
tests += [[[('s', -1, 0, u)]] for u in U_sample]
for u in U_sample[:40]:
    for v in T1:
        if not unifies(u, v):
            tests.append([[('s', -1, 0, u), ('s', 1, 0, v)]])
print('sample of Omega^perp:', len(tests), 'tests')

# check that every sampled test is orthogonal to both generators (so lies in Omega^perp)
gens = [[[('s', 1, 0, V(0))]], [[('s', 1, 0, IY)]]]
bad = [T for T in tests if not all(orthogonal(L, T, g)[0] for g in gens)]
print('sampled tests not orthogonal to both generators:', len(bad))

# candidate members: one positive ray with payload t (depth <= 2)
passing = []
for t in T2:
    Phi = [[('s', 1, 0, t)]]
    if all(orthogonal(L, T, Phi)[0] for T in tests):
        passing.append(t)
pred = [t for t in T2 if generalises(t, IY)]
print('one-ray candidates passing the sample:', len(passing), ' predicted (generalise 0.Y):', len(pred),
      ' agree:', sorted(map(repr, passing)) == sorted(map(repr, pred)))
print('  passing payloads:', passing)

# candidates with an extra negative ray, or two positive rays, or two stars
fails = 0
total = 0
for t in pred:
    for w in T1:
        for cand in ([[('s', 1, 0, t), ('s', -1, 0, w)]],
                     [[('s', 1, 0, t), ('s', 1, 0, w)]],
                     [[('s', 1, 0, t)], [('s', -1, 0, w)]]):
            total += 1
            if not all(orthogonal(L, T, cand)[0] for T in tests):
                fails += 1
print('two-ray / two-star candidates rejected by the sample:', fails, 'of', total)

# padding is invisible to membership
pad = ('p', V(0))
for t in pred:
    Phi = [[('s', 1, 0, t), pad]]
    assert all(orthogonal(L, T, Phi)[0] for T in tests)
print('padded members [+l(t), pad(...)] pass the whole sample: ok')

# the three points up to renaming, and universe tests outside the type that separate them
pts = {'X': V(0), 'Z.W': dot(V(0), V(1)), 'r.W': dot(RR, V(0))}
seps = {'[-l(l)]': [[('s', -1, 0, LL)]], '[-l(l.l)]': [[('s', -1, 0, dot(LL, LL))]]}
for name, T in seps.items():
    inside = all(orthogonal(L, T, g)[0] for g in gens)
    print('test', name, 'in Omega^perp:', inside, ' verdicts:',
          {k: orthogonal(L, T, [[('s', 1, 0, t)]])[0] for k, t in pts.items()})

# erased and raw disputes, and outputs, against the sample: points and padded points
P = {k: [[('s', 1, 0, t)]] for k, t in pts.items()}
Ppad = {k: [[('s', 1, 0, t), ('p', t)]] for k, t in pts.items()}   # padding sharing t's variables


def eq_disp(X1, X2, erased):
    return all(iso_over_T(dispute(X1, T, L, erased), dispute(X2, T, L, erased)) for T in tests)


def eq_out(X1, X2):
    return all(output(X1, T, L) == output(X2, T, L) for T in tests)


names = list(pts)
for a, b in itertools.combinations(names, 2):
    print('points', a, b, ': erased-dispute equal', eq_disp(P[a], P[b], True),
          ' output-equal', eq_out(P[a], P[b]))
for k in names:
    print('point', k, 'vs padded: erased-dispute equal', eq_disp(P[k], Ppad[k], True),
          ' raw-dispute equal', eq_disp(P[k], Ppad[k], False), ' output-equal', eq_out(P[k], Ppad[k]))
