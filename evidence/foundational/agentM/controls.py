"""Agent M: controls for the M2.9 runs.

N1 the coordinator's 8-leaf family F3: the fibre-mate pairs that the recorded H19 condition
   ("the other member has exactly one star inside B") misses, and what the construction does there;
   also agent A's own B-test (one-ray stars without the blank, constant exactly on B's content).
N2 negative controls, relative to the classes of tests named: no colour-tree test (blank + T_{W,c},
   any W, any two-colouring) separates two G-nets with the same classes; no one-ray colour test
   (with or without the blank, any two-colouring) separates two G-nets with the same classes and
   the same star contents (case (c)).
N3 the harness reports a wrong prediction (sanity check of the FAIL counters).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from stellar import orthogonal, BLANK, colour
from gnets import Sequent, gnets, net_constellation, colour_tree, colour_stars
from m29 import separate, contents, run_pairs
from run_m29 import sequents


def h19_covered(n1, n2):
    s1 = {b for b in n1[0]}
    s2 = {b for b in n2[0]}
    for A, Bs in ((s1, s2), (s2, s1)):
        for B in A - Bs:
            if sum(1 for C in Bs if C <= B) == 1:
                return True
    return False


def a_btest(seq, x, B):
    """Agent A's test for star B of x: one-ray stars, no blank; constant on the classes inside B
    (and on lone classes), split on the other classes with >= 2 leaves."""
    c = [1] * seq.n
    for D in x[1]:
        if D <= B or len(D) == 1:
            for j in D:
                c[j] = 0
        else:
            for j in D:
                c[j] = 0 if j == min(D) else 1
    return colour_stars(seq, c)


def n1():
    st = Counter()
    example = None
    for fs in sequents((0,), 2, 8, even_only=True):
        seq = Sequent(fs)
        L = set(range(seq.n))
        nets = gnets(seq, linear_only=True)
        byC = {}
        for net in nets:
            byC.setdefault(net[1], []).append(net)
        for C, fib in byC.items():
            for a, b in itertools.combinations(fib, 2):
                st['fibre-mate pairs'] += 1
                if h19_covered(a, b):
                    continue
                st['not covered by the recorded H19 condition'] += 1
                case, T, pred = separate(seq, a, b)
                oa, _ = orthogonal(L, T, net_constellation(seq, a))
                ob, _ = orthogonal(L, T, net_constellation(seq, b))
                st['of these separated by the construction (case ' + case + ')'] += (oa != ob)
                # agent A's B-test on a star of one member that is not a star of the other
                sep = False
                for x, y in ((a, b), (b, a)):
                    for B in set(x[0]) - set(y[0]):
                        T2 = a_btest(seq, x, B)
                        o1, _ = orthogonal(L, T2, net_constellation(seq, x))
                        o2, _ = orthogonal(L, T2, net_constellation(seq, y))
                        if o1 != o2:
                            sep = True
                st["of these separated by A's B-test (one-ray, no blank)"] += sep
                if example is None and fs == [('t', ('a', 0, 1), ('a', 0, 1))] * 2 + [('p', ('a', 0, -1), ('a', 0, -1))] * 2:
                    example = (seq, a, b, case, T, oa, ob)
    print('N1:', dict(st), flush=True)
    return example


def n2(atoms, fmax, smax, limit_pairs=None):
    st = Counter()
    for fs in sequents(atoms, fmax, smax):
        seq = Sequent(fs)
        L = set(range(seq.n))
        nets = gnets(seq)
        cols = list(itertools.product((0, 1), repeat=seq.n))
        for a, b in itertools.combinations(nets, 2):
            if set(a[1]) != set(b[1]):
                continue
            same_cont = set(contents(a).values()) == set(contents(b).values())
            key = 'case c pairs' if same_cont else 'case b pairs'
            st[key] += 1
            Na, Nb = net_constellation(seq, a), net_constellation(seq, b)
            for c in cols:
                for W in seq.WG:
                    T = [BLANK] + colour_tree(seq, W, c)
                    if orthogonal(L, T, Na)[0] != orthogonal(L, T, Nb)[0]:
                        st['FAIL: a colour tree separates equal classes'] += 1
                if same_cont:
                    for T in ([BLANK] + colour_stars(seq, c), colour_stars(seq, c)):
                        if orthogonal(L, T, Na)[0] != orthogonal(L, T, Nb)[0]:
                            st['FAIL: a one-ray colour test separates a case (c) pair'] += 1
    print(f'N2 ({len(atoms)} atoms, formulas <= {fmax}, <= {smax} leaves):', dict(st), flush=True)


def n3():
    st = Counter()
    seq = Sequent([('t', ('a', 0, 1), ('a', 0, 1)), ('p', ('a', 0, -1), ('a', 0, -1))])
    nets = gnets(seq)
    import m29
    orig = m29.separate

    def wrong(seq_, x, y):
        case, T, pred = orig(seq_, x, y)
        return case, T, (not pred[0], not pred[1])
    m29.separate = wrong
    run_pairs(seq, itertools.combinations(nets, 2), st)
    m29.separate = orig
    print('N3 (predictions flipped on purpose):', dict(st), flush=True)


def record_example():
    """The pair of the review 20 record, point 1."""
    from gnets import canon
    X, Xd = ('a', 0, 1), ('a', 0, -1)
    seq = Sequent([('t', X, X), ('t', X, X), ('p', Xd, Xd), ('p', Xd, Xd)])
    p = [frozenset({0, 4}), frozenset({1, 5}), frozenset({2, 6}), frozenset({3, 7})]
    a = canon([p[0], p[1] | p[2], p[3]], p)
    b = canon([p[1], p[2], p[0] | p[3]], p)
    nets = gnets(seq, linear_only=True)
    assert a in nets and b in nets
    L = set(range(seq.n))
    case, T, pred = separate(seq, a, b)
    from stellar import evaluate, union
    Va = evaluate(union(T, net_constellation(seq, a)), L)
    Vb = evaluate(union(T, net_constellation(seq, b)), L)
    print('record example: fibre size', sum(1 for n in nets if n[1] == a[1]),
          '| H19 covered:', h19_covered(a, b), '| case', case)
    print('  test T =', T)
    print('  T + N1: universe', Va.universe, 'classes', Va.classes, Va.comp_info)
    print('  T + N2: universe', Vb.universe, 'classes', Vb.classes, Vb.comp_info)


if __name__ == '__main__':
    record_example()
    n1()
    n3()
    n2((0,), 2, 6)
    n2((0, 1), 2, 5)
