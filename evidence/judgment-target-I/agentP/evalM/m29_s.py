"""Agent M: agent S's argument for M2.9's converse, run through the evaluator of stellar.py.

Case 1, P_x != P_y: leaves a, b in one star of y and in different stars of x. T_Q = one star q0
with rays of the tests' sign and fresh variables at a, at b and at the least leaf of every other
star of x, and a one-ray star with a fresh variable at every other leaf. Prediction: x + T_Q is a
solvable tree (one class, in U); y + T_Q has a double link with variable-to-variable equations
(infinitely many classes, not in U).
Case 2, P_x == P_y, C_x != C_y with some class of y inside no class of x: T_{W,kappa} without the
blank, kappa constant on each class of x and injective across them. Prediction: x + T is a
solvable tree (one class); y + T is the same tree, unsolvable (no class).

usage: python3 -I m29_s.py linear | all <atoms> <fmax> <smax> [even] | small
"""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from stellar import evaluate, union, in_universe
from gnets import Sequent, gnets, net_constellation
from run_m29 import sequents


def tq_test(seq, x, a, b):
    sx = {j: B for B in x[0] for j in B}
    reps = [min(B) for B in x[0] if B not in (sx[a], sx[b])]
    q0_leaves = [a, b] + reps
    q0 = [('s', -seq.sign[j], j, ('v', 'u%d' % j)) for j in q0_leaves]
    singles = [[('s', -seq.sign[j], j, ('v', 'u%d' % j))] for j in range(seq.n) if j not in q0_leaves]
    return [q0] + singles


def wk_test(seq, x, W):
    cls = {j: k for k, D in enumerate(x[1]) for j in D}
    return [[('s', -seq.sign[j], j, ('f', 'k%d' % cls[j], ())) for j in sorted(B)] for B in W]


def separate_s(seq, n1, n2):
    """Return (case, T, x, y)."""
    if set(n1[0]) != set(n2[0]):
        for x, y in ((n1, n2), (n2, n1)):
            sx = {j: B for B in x[0] for j in B}
            for B in y[0]:
                for a, b in itertools.combinations(sorted(B), 2):
                    if sx[a] != sx[b]:
                        return 1, tq_test(seq, x, a, b), x, y
        raise AssertionError('case 1 not found')
    for x, y in ((n1, n2), (n2, n1)):
        for D in y[1]:
            if not any(D <= E for E in x[1]):
                return 2, wk_test(seq, x, seq.WG[0]), x, y
    raise AssertionError('case 2 not found')


def run_pairs_s(seq, pairs, st, verbose=3):
    L = set(range(seq.n))
    for n1, n2 in pairs:
        case, T, x, y = separate_s(seq, n1, n2)
        st['pairs'] += 1
        st['case %d' % case] += 1
        if not in_universe(T, L):
            st['FAIL test not in U'] += 1
        Vx = evaluate(union(T, net_constellation(seq, x)), L)
        Vy = evaluate(union(T, net_constellation(seq, y)), L)
        ox = Vx.universe and Vx.classes == 1
        oy = Vy.universe and Vy.classes == 1
        if Vx.general or Vy.general:
            st['general cycle search used'] += 1
        if not ox:
            st['FAIL x does not pass'] += 1
        if oy:
            st['FAIL y passes'] += 1
        if case == 1 and Vy.finite:
            st['FAIL case 1: y + T_Q has finitely many classes'] += 1
        if case == 2 and not (Vy.universe and Vy.classes == 0):
            st['FAIL case 2: y + T not (in U with no class)'] += 1
        if ox == oy and st['NOT SEPARATED'] < verbose:
            print('NOT SEPARATED', seq.fs, n1, n2, case, Vx.comp_info, Vy.comp_info, flush=True)
        if ox == oy:
            st['NOT SEPARATED'] += 1
    return st


def linear_family(name, atoms, fmax, smax):
    t0 = time.time()
    st = Counter()
    for fs in sequents(atoms, fmax, smax, even_only=True):
        seq = Sequent(fs)
        byC = {}
        for net in gnets(seq, linear_only=True):
            byC.setdefault(net[1], []).append(net)
        for C, fib in byC.items():
            run_pairs_s(seq, itertools.combinations(fib, 2), st)
    print(f'{name}: {dict(st)} ({time.time() - t0:.0f} s)', flush=True)


def all_family(name, atoms, fmax, smax, even_only):
    t0 = time.time()
    st = Counter()
    for fs in sequents(atoms, fmax, smax, even_only):
        seq = Sequent(fs)
        nets = gnets(seq)
        st['sequents'] += 1
        st['G-nets'] += len(nets)
        run_pairs_s(seq, itertools.combinations(nets, 2), st)
    print(f'{name}: {dict(st)} ({time.time() - t0:.0f} s)', flush=True)


def small_brute_force(limit=300, vmax=8):
    """Lemma D on T_Q unions, from the definitions (diagrams.py): x side one class, y side correct
    classes on several sizes."""
    from diagrams import classes_upto
    st = Counter()
    done = 0
    for fs in sequents((0, 1), 2, 4):
        seq = Sequent(fs)
        nets = gnets(seq)
        L = set(range(seq.n))
        for n1, n2 in itertools.combinations(nets, 2):
            case, T, x, y = separate_s(seq, n1, n2)
            for who, net in (('x', x), ('y', y)):
                X = union(T, net_constellation(seq, net))
                V = evaluate(X, L)
                cls, alld = classes_upto(X, vmax)
                sizes = Counter(len(d[0]) for d in cls)
                st['brute-force checks'] += 1
                if V.finite:
                    if len(cls) != V.classes:
                        st['FAIL count'] += 1
                        print('FAIL count', fs, net, T, V.comp_info, dict(sizes))
                else:
                    ms = [m for kind, m, ok in V.comp_info if kind == 'cycle' and ok]
                    expect = {d * m for m in ms for d in range(1, vmax // m + 1)}
                    st['infinite (case %d, %s)' % (case, who)] += 1
                    if not expect <= set(sizes):
                        st['FAIL infinite'] += 1
                        print('FAIL infinite', fs, net, T, V.comp_info, dict(sizes))
            done += 1
            if done >= limit:
                return st
    return st


if __name__ == '__main__':
    if sys.argv[1] == 'linear':
        linear_family('F1 linear fibre-mates, S tests', (0, 1), 2, 6)
        linear_family('F3 linear fibre-mates, S tests', (0,), 2, 8)
    elif sys.argv[1] == 'small':
        print('brute force on S tests (<= 4 leaves, up to 8 vertices):', dict(small_brute_force()), flush=True)
    else:
        atoms = tuple(range(int(sys.argv[2])))
        fmax, smax = int(sys.argv[3]), int(sys.argv[4])
        even = len(sys.argv) > 5 and sys.argv[5] == 'even'
        all_family(f'all G-net pairs, S tests ({len(atoms)} atoms, formulas <= {fmax} leaves, '
                   f'<= {smax} leaves{", even" if even else ""})', atoms, fmax, smax, even)
