"""Agent P, check F (evidence for Theorem D1 on the sign-tested sector).

For every G-net of a few small sequents (agent M's enumeration), compare:
- erased disputes against ONE generated test (a generic one: one star per tensor block, variable
  payloads; the atoms' generic tests), and against a few more generated tests;
- ~E, which on G-nets is equality of the star and class partitions (erasedEquivalent_iff_partitions).
D1 predicts: dispute-isomorphic over the test exactly when the partitions agree.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from gnets import Sequent, gnets, net_constellation
from stellar import orthogonal
from disp import dispute, iso_over_T
from terms_util import V, dot, RR, LL

X, Xd = ('a', 0, 1), ('a', 0, -1)
Y, Yd = ('a', 1, 1), ('a', 1, -1)
T_ = lambda a, b: ('t', a, b)
P_ = lambda a, b: ('p', a, b)


def generic_test(seq, fs):
    """A generated test: for each formula, the generic test of its dual's witness shape: one star
    per block of one dual witness partition, test signs, fresh variable payloads."""
    W = seq.WG[0]
    out = []
    k = 0
    for blk in W:
        out.append([('s', -seq.sign[j], j, V(100 + j)) for j in sorted(blk)])
    return out


cases = [
    [T_(X, X), Xd, Xd, Y],
    [T_(X, X), X, Xd, Xd, Xd],
    [T_(X, Xd), P_(Xd, X)],
    [X, Xd, X, Xd],
    [T_(X, Y), Xd, Yd, X, Xd],
]
for fs in cases:
    seq = Sequent(fs)
    nets = gnets(seq)
    L = set(range(seq.n))
    tests = []
    for W in seq.WG[:4]:
        tests.append([[('s', -seq.sign[j], j, V(100 + j)) for j in sorted(blk)] for blk in W])
    cons = [net_constellation(seq, n) for n in nets]
    okT = all(orthogonal(L, T, c)[0] for T in tests for c in cons)
    agree = 0
    disagree = 0
    for (i, a), (j, b) in itertools.combinations(enumerate(nets), 2):
        same = (frozenset(a[0]), frozenset(a[1])) == (frozenset(b[0]), frozenset(b[1]))
        d_one = iso_over_T(dispute(cons[i], tests[0], L, True), dispute(cons[j], tests[0], L, True))
        if d_one == same:
            agree += 1
        else:
            disagree += 1
    print('%-40s G-nets %3d, tests orthogonal to all: %s, pairs agreeing with ~E: %d, disagreeing: %d'
          % (repr([repr(f) for f in fs])[:40], len(nets), okT, agree, disagree))
