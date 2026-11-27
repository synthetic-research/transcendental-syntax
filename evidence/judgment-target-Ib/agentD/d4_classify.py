"""Agent D, I(b1) task D4: which formulas carry a commutative par-comonoid in A (evidence only).

For a formula A with n leaves, p pars and t tensors:
- delta ranges over admissible-shaped constellations of |- A^perp (in), A (a), A (b) whose star
  partition satisfies condition (e) (agent M's star_partitions: k(x)+1 = p+2t+1 blocks, a tree with
  every dual witness partition), with variable payloads (one variable per class of a set partition
  of each star's leaves) and, optionally, one typed payload i.x;
- eps ranges over admissible-shaped constellations of |- A^perp (e), condition (e), variable or typed
  payloads.
Checked: (L3) cocommutativity, sigma.delta ~E delta (sigma swaps a and b), and (L1) one counit
law, eps o_b delta ~E id_A, with N's executed wired cut. The partition-level core (L1 + L3 on
partitions alone, all components solvable) is also counted. The hand proof in the report covers
all payloads and all formulas.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M
from gnets import Sequent, star_partitions, set_partitions
from comonoid_adm import wired, cf
from a1 import canon
from dlib import V, dot


def dualF(A):
    if A[0] == 'a':
        return ('a', A[1], -A[2])
    return ('p' if A[0] == 't' else 't', dualF(A[1]), dualF(A[2]))


def show(A):
    if A[0] == 'a':
        return 'X%d%s' % (A[1], '' if A[2] == 1 else '^')
    return '(%s %s %s)' % (show(A[1]), '*' if A[0] == 't' else '|', show(A[2]))


def idx(i):
    t = ('f', 'r', ())
    for _ in range(i):
        t = dot(('f', 'l', ()), t)
    return t


def leafsites(n):
    return [('in', j) for j in range(n)] + [('a', j) for j in range(n)] + [('b', j) for j in range(n)]


def var_patterns(block, typed_atoms=None):
    """Payload assignments for one star: a set partition of its leaves into variable classes;
    optionally one leaf typed i.x (with i the leaf's atom)."""
    out = []
    for cp in set_partitions(sorted(block)):
        base = {}
        for k, c in enumerate(cp):
            for j in c:
                base[j] = V('v%d' % k)
        out.append(dict(base))
        if typed_atoms is not None:
            for j in sorted(block):
                tb = dict(base)
                tb[j] = dot(idx(typed_atoms[j]), base[j])
                out.append(tb)
    return out


def classify(A, typed=True):
    n = Sequent([A]).n
    seqD = Sequent([dualF(A), A, A])
    seqE = Sequent([dualF(A)])
    sites = leafsites(n)
    signA = Sequent([A]).sign
    atomA = Sequent([A]).atom
    swap = lambda j: j if j < n else (j + n if j < 2 * n else j - n)
    res = dict(formula=show(A), delta_partitions=0, symmetric_partitions=0, core_partitions=0,
               delta_candidates=0, cocommutative=0, eps_candidates=0, solutions=0, sols=[])
    eps_list = []
    for P in star_partitions(seqE):
        for combo in itertools.product(*[var_patterns(b, seqE.atom if typed else None) for b in P]):
            pay = {}
            for d in combo:
                pay.update(d)
            eps_list.append([[('s', seqE.sign[j], ('e', j), pay[j]) for j in sorted(b)] for b in P])
    res['eps_candidates'] = len(eps_list)
    epsP = star_partitions(seqE)
    ident = [[('s', -signA[j], ('in', j), V('x')), ('s', signA[j], ('a', j), V('x'))]
             for j in range(n)]
    for P in star_partitions(seqD):
        res['delta_partitions'] += 1
        if set(frozenset(swap(j) for j in b) for b in P) != set(P):
            continue
        res['symmetric_partitions'] += 1
        # partition-level core of (L1): components of G_b, read on in + a
        for Pe in epsP:
            par = {}

            def find(x):
                while par.setdefault(x, x) != x:
                    x = par[x]
                return x
            for k, b in enumerate(P):
                for j in b:
                    if j >= 2 * n:
                        e = [m for m, be in enumerate(Pe) if (j - 2 * n) in be][0]
                        par[find(('d', k))] = find(('e', e))
            comps = {}
            for k, b in enumerate(P):
                comps.setdefault(find(('d', k)), set()).update(j for j in b if j < 2 * n)
            wires = {frozenset([j, j + n]) for j in range(n)}
            if {frozenset(c) for c in comps.values()} == wires:
                res['core_partitions'] += 1
        for combo in itertools.product(*[var_patterns(b, seqD.atom if typed else None) for b in P]):
            pay = {}
            for d in combo:
                pay.update(d)
            delta = [[('s', seqD.sign[j], sites[j], pay[j]) for j in sorted(b)] for b in P]
            res['delta_candidates'] += 1
            sw = [[(r[0], r[1], ('b' if r[2][0] == 'a' else 'a' if r[2][0] == 'b' else 'in',
                                 r[2][1]), r[3]) for r in st] for st in delta]
            if cf(sw) != cf(delta):
                continue
            res['cocommutative'] += 1
            for eps in eps_list:
                pairs = [(('b', j), ('e', j), signA[j]) for j in range(n)]
                try:
                    out, _ = wired(delta, eps, pairs)
                except AssertionError:
                    continue
                if cf(out) == cf(ident):
                    res['solutions'] += 1
                    mem = member_family(A, n, signA, atomA, delta)
                    res['solutions_passing_tests'] = res.get('solutions_passing_tests', 0) + mem
                    if len(res['sols']) < 2:
                        res['sols'].append((delta, eps))
    return res


def member_family(A, n, signA, atomA, delta):
    """A necessary condition for membership of |- A^perp, A, A when A is a par of literals: the
    union with tests T_in + T_a + T_b, with T_in one star of fresh variables at 'in' (a member of
    A there), and one one-ray star per leaf at 'a' and 'b' (members of the duals of the literals:
    [+(g)] with g in Gen(i.Y) at a negative literal, [-(u)] with u ~ i.Y at a positive one)."""
    pools = {}
    for j in range(n):
        i = atomA[j]
        if signA[j] == -1:      # A's literal X_i^perp: its dual X_i, members [+(g)], g in Gen(i.Y)
            pools[j] = [V('G'), dot(V('Z'), V('W')), dot(idx(i), V('W'))]
        else:                   # A's literal X_i: dual X_i^perp, members [-(u)], u ~ i.Y
            pools[j] = [dot(idx(i), ('f', 'l', ())), dot(idx(i), ('f', 'r', ())), V('U')]
    Tin = [[('s', signA[j], ('in', j), V('t%d' % j)) for j in range(n)]]
    sites = {('in', j) for j in range(n)} | {('a', j) for j in range(n)} | {('b', j) for j in range(n)}
    for ca in itertools.product(*[pools[j] for j in range(n)]):
        for cb in itertools.product(*[pools[j] for j in range(n)]):
            T = Tin + [[('s', -signA[j], ('a', j), ca[j])] for j in range(n)] + \
                [[('s', -signA[j], ('b', j), cb[j])] for j in range(n)]
            if not M.orthogonal(sites, T, delta)[0]:
                return False
    return True


FORMULAS = []
a = lambda i, s: ('a', i, s)
for A in [a(0, -1), a(0, 1)]:
    FORMULAS.append(A)
for x, y in itertools.product([a(0, 1), a(0, -1)], repeat=2):
    FORMULAS.append(('t', x, y))
    FORMULAS.append(('p', x, y))
FORMULAS += [('p', a(0, -1), a(1, -1)), ('t', a(0, -1), a(1, -1)), ('p', a(0, -1), a(1, 1)),
             ('p', ('p', a(0, -1), a(0, -1)), a(1, -1)), ('t', ('p', a(0, -1), a(0, -1)), a(0, -1)),
             ('p', ('t', a(0, -1), a(0, -1)), a(0, -1)), ('t', a(0, -1), ('t', a(0, -1), a(0, -1))),
             ('p', ('p', a(0, -1), a(0, 1)), a(0, -1))]

if __name__ == '__main__':
    for A in FORMULAS:
        r = classify(A, typed=(Sequent([A]).n <= 2))
        sols = r.pop('sols')
        print(r)
        for d, e in sols[:1]:
            print('    e.g. delta =', d)
            print('         eps   =', e)
