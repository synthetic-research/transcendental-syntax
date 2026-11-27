"""Agent M: the separating tests of M2.9's converse, run through the general evaluator.

For two G-nets N1 = (P1, C1), N2 = (P2, C2) on one sequent, not ~E (that is, (P1, C1) != (P2, C2)):
(a) C1 != C2. Take x, y with some class Dy of y not inside one class of x; l a leaf of Dy, Dx the
    class of l in x; c = left on Dx, right elsewhere (classColouring). T = blank + T_{W,c}, W any
    member of the dual witness family. Prediction: x fails, y passes.
(b) C1 == C2, the star contents differ (content of a star: its classes with >= 2 leaves). Take a
    star B' of y whose content contains the content of no star of x. c = left on B'; outside B',
    each class with >= 2 leaves gets left at its least leaf and right at the others; lone leaves
    outside B' get right. T = placedTest = blank + one-ray stars. Prediction: x passes, y fails.
(c) C1 == C2, the same contents, P1 != P2. phi: the content bijection. Take a lone leaf l, with
    S the star of l in x and S' the star of l in y, S' != phi(S); m a leaf of a class D of S' with
    >= 2 leaves. c = left on S; outside S, classes with >= 2 leaves get left at their least leaf and
    right at the others, lone leaves right. T = blank + [l, m] + one-ray stars at the other leaves.
    Prediction: x passes, y fails.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from stellar import orthogonal, in_universe, BLANK, colour
from gnets import Sequent, gnets, net_constellation, colour_tree, colour_stars


def contents(net):
    P, C = net
    out = {}
    for B in P:
        out[B] = frozenset(D for D in C if D <= B and len(D) >= 2)
    return out


def class_of(C, j):
    for D in C:
        if j in D:
            return D
    raise ValueError


def split_colouring(seq, C, inside):
    """left on the leaves in `inside`; outside, classes with >= 2 leaves get left at their least
    leaf and right at the others; lone leaves outside get right."""
    c = [1] * seq.n
    for j in inside:
        c[j] = 0
    for D in C:
        if len(D) >= 2 and not (D <= inside):
            assert not (D & inside)
            c[min(D)] = 0
            for j in D:
                if j != min(D):
                    c[j] = 1
    return c


def separate(seq, n1, n2):
    """Return (case, T, x, y, predicted verdicts for (n1, n2))."""
    P1, C1 = n1
    P2, C2 = n2
    if set(C1) != set(C2):
        for x, y in ((n1, n2), (n2, n1)):
            for Dy in y[1]:
                if not any(Dy <= Dx for Dx in x[1]):
                    l = min(Dy)
                    Dx = class_of(x[1], l)
                    c = [0 if j in Dx else 1 for j in range(seq.n)]
                    T = [BLANK] + colour_tree(seq, seq.WG[0], c)
                    pred = {id(x): False, id(y): True}
                    return 'a', T, (pred[id(n1)], pred[id(n2)])
        raise AssertionError('case (a) not found')
    C = C1
    k1, k2 = contents(n1), contents(n2)
    if set(k1.values()) != set(k2.values()):
        for x, y, kx, ky in ((n1, n2, k1, k2), (n2, n1, k2, k1)):
            for Bp, cont in ky.items():
                if not any(cx <= cont for cx in kx.values()):
                    c = split_colouring(seq, C, Bp)
                    T = [BLANK] + colour_stars(seq, c)
                    pred = {id(x): True, id(y): False}
                    return 'b', T, (pred[id(n1)], pred[id(n2)])
        raise AssertionError('case (b) not found')
    # (c)
    for x, y, kx, ky in ((n1, n2, k1, k2), (n2, n1, k2, k1)):
        phi = {}
        for S, cont in kx.items():
            phi[S] = [S2 for S2, cont2 in ky.items() if cont2 == cont][0]
        sx = {j: B for B in x[0] for j in B}
        sy = {j: B for B in y[0] for j in B}
        for D in C:
            if len(D) != 1:
                continue
            l = min(D)
            S, Sp = sx[l], sy[l]
            if Sp == phi[S]:
                continue
            Dm = sorted(ky[Sp], key=sorted)[0]
            m = min(Dm)
            c = split_colouring(seq, C, S)
            two = [[('s', -seq.sign[l], l, colour(c[l])), ('s', -seq.sign[m], m, colour(c[m]))]]
            T = [BLANK] + two + colour_stars(seq, c, [j for j in range(seq.n) if j not in (l, m)])
            pred = {id(x): True, id(y): False}
            return 'c', T, (pred[id(n1)], pred[id(n2)])
    raise AssertionError('case (c) not found')


def run_pairs(seq, pairs, stats, verbose=3):
    L = set(range(seq.n))
    cache = {}
    for n1, n2 in pairs:
        case, T, pred = separate(seq, n1, n2)
        stats['pairs'] += 1
        stats['case ' + case] += 1
        u = in_universe(T, L)
        o1, V1 = orthogonal(L, T, net_constellation(seq, n1))
        o2, V2 = orthogonal(L, T, net_constellation(seq, n2))
        if V1.general or V2.general:
            stats['general cycle search used'] += 1
        if not u:
            stats['FAIL test not in U'] += 1
        if (o1, o2) != pred:
            stats['FAIL verdict differs from prediction'] += 1
        if o1 == o2:
            stats['FAIL not separated'] += 1
            if stats['FAIL not separated'] <= verbose:
                print('NOT SEPARATED', seq.fs, n1, n2, case, V1.comp_info, V2.comp_info, flush=True)
    return stats
