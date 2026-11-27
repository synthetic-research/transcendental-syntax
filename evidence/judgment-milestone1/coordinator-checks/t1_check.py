"""Coordinator check of A2's T1 (v)-(vi) with agent M's R00 evaluator (stellar.py, gnets.py, m29.py).
(v): Phi1, Phi2 at |- X(x)X, X^, X^, Y are G-nets with equal verdicts on every test of T_D
     (T_{W,c}, blank+T_{W,c} for W in the dual witness family; placedTest c = blank+colourStars,
     which includes the sign test), and M2.9's separator splits them.
(vi): their cuts against rho = [-y'(u), +z(v), -zbar(v)] at leaf 4 are G-nets separated by a placedTest.
"""
import itertools, os, sys
M = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'foundational', 'agentM')
sys.path.insert(0, M)
from stellar import orthogonal, in_universe, BLANK, colour, evaluate
from gnets import Sequent, gnets, net_constellation, colour_tree, colour_stars, canon
from m29 import separate

def net(P, C):
    return canon([frozenset(b) for b in P], [frozenset(c) for c in C])

def TD_verdicts(seq, N):
    L = set(range(seq.n)); X = net_constellation(seq, N); out = {}
    for c in itertools.product((0, 1), repeat=seq.n):
        for wi, W in enumerate(seq.WG):
            T = colour_tree(seq, W, c)
            out[('T', wi, c)] = orthogonal(L, T, X)[0]
            out[('bT', wi, c)] = orthogonal(L, [BLANK] + T, X)[0]
        out[('placed', c)] = orthogonal(L, [BLANK] + colour_stars(seq, c), X)[0]
    return out

def report(seq, A, B, label):
    nets = set(gnets(seq))
    print(label, 'G-nets:', A in nets, B in nets, '| #G-nets on sequent:', len(nets))
    va, vb = TD_verdicts(seq, A), TD_verdicts(seq, B)
    diff = [k for k in va if va[k] != vb[k]]
    print('  T_D tests:', len(va), ' passed by A:', sum(va.values()), ' by B:', sum(vb.values()),
          ' differing verdicts:', len(diff), diff[:6])
    case, T, pred = separate(seq, A, B)
    L = set(range(seq.n))
    oA = orthogonal(L, T, net_constellation(seq, A))[0]; oB = orthogonal(L, T, net_constellation(seq, B))[0]
    print('  M2.9 separator case', case, 'test in U:', in_universe(T, L), 'verdicts', (oA, oB), 'predicted', pred)
    return diff

# (v)  leaves: 0,1 under the tensor (X), 2,3 the two X^, 4 the Y
s5 = Sequent([('t', ('a', 0, 1), ('a', 0, 1)), ('a', 0, -1), ('a', 0, -1), ('a', 1, 1)])
print('signs', s5.sign, 'atoms', s5.atom, 'k', s5.k, 'WG', [sorted(sorted(b) for b in W) for W in s5.WG])
Phi1 = net([{0, 2, 4}, {1, 3}], [{0, 2}, {4}, {1, 3}])
Phi2 = net([{0, 2}, {1, 3, 4}], [{0, 2}, {4}, {1, 3}])
report(s5, Phi1, Phi2, '(v) Phi1/Phi2')

# rho at |- Y^, Z, Z^ is a G-net
s3 = Sequent([('a', 1, -1), ('a', 2, 1), ('a', 2, -1)])
rho = net([{0, 1, 2}], [{0}, {1, 2}])
print('rho G-net:', rho in set(gnets(s3)))

# (vi) composites at |- X(x)X, X^, X^, Z, Z^ (leaves 4 = Z, 5 = Z^), by fusing the star holding 4 with rho
s6 = Sequent([('t', ('a', 0, 1), ('a', 0, 1)), ('a', 0, -1), ('a', 0, -1), ('a', 2, 1), ('a', 2, -1)])
K1 = net([{0, 2, 4, 5}, {1, 3}], [{0, 2}, {4, 5}, {1, 3}])
K2 = net([{0, 2}, {1, 3, 4, 5}], [{0, 2}, {4, 5}, {1, 3}])
d = report(s6, K1, K2, '(vi) composites')
print('  placedTest separators:', [k for k in d if k[0] == 'placed'][:4])
