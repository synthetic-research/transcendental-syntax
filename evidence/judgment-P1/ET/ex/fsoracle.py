"""Agent TS: the FinSet adequacy oracle. Independent of the stellar code: it never imports vh or
tsgen. Types are read only for their shape; points are integers 0..n-1 in the canonical order
(left summand first; pairs lexicographic). The family is given by its description in the brief:
A(a) has 2 points, A(b) has 1; E = A(a) + A(b); p sends the A(a)-points to a and the A(b)-point
to b. B's points: 0 = a, 1 = b.
"""
import itertools


def card(ty):
    if ty == ('1',):
        return 1
    if ty[0] == '+':
        return card(ty[1]) + card(ty[2])
    if ty[0] == 'x':
        return card(ty[1]) * card(ty[2])
    raise ValueError(ty)


A_SIZES = {0: 2, 1: 1}            # |A(a)| = 2, |A(b)| = 1
E_CARD = A_SIZES[0] + A_SIZES[1]
P_BAR = [0] * A_SIZES[0] + [1] * A_SIZES[1]


def sections(sigma_bar):
    """Number of sections over sigma (a tuple of B-points indexed by the stage's points)."""
    n = 1
    for v in sigma_bar:
        n *= A_SIZES[v]
    return n


def pullback_set(sigma_bar):
    return [(d, e) for d, v in enumerate(sigma_bar) for e in range(E_CARD) if P_BAR[e] == v]


def homs(nx, ny):
    return ny ** nx


def functions(nx, ny):
    return list(itertools.product(range(ny), repeat=nx))


def is_prop_times_const(fibre_sizes):
    nz = [s for s in fibre_sizes if s]
    return len(set(nz)) <= 1
