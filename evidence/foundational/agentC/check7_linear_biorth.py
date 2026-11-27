"""Labelled linear sector under the tree pole: is it bi-orthogonally closed (partition tests)?
Labels: each leaf gets (atom, sign). A partition is linear when each cell splits into pairs of
dual labels (same atom, opposite signs). Bi-orthogonal over all partitions of the leaves.
Searches small sequents and labellings for a non-closed case. Evidence only."""
import sys, itertools
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2])


def linear_cell(cell, lab):
    pos = {}
    for x in cell:
        a, s = lab[x]
        pos.setdefault(a, [0, 0])[s] += 1
    return all(p == m for p, m in pos.values()) and len(cell) >= 2


def orth(A, allP, n):
    return [R for R in allP if all(graph_stats(P, R, n) == (1, 0) for P in A)]


found = 0
for n in range(2, NMAX + 1, 2):
    allP = set_partitions(n)
    for seq in sequents(n):
        T = seq_tests(seq, 'sw')
        acc = [P for P in allP if accepted(profile(P, T, n), 'tree')]
        # labellings with charge 0 over atoms {0,1,2}, up to the obvious symmetry: try all
        for labs in itertools.product([(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)], repeat=n):
            A = [P for P in acc if all(linear_cell(c, labs) for c in P)]
            if not A:
                continue
            Abi = orth(orth(A, allP, n), allP, n)
            if set(Abi) != set(A):
                extra = [P for P in Abi if P not in set(A)]
                names = ['X%d%s' % (a, '' if s == 0 else '^') for (a, s) in labs]
                print(f"n={n}: {show_seq(seq, names)}  linear={len(A)} biorth={len(Abi)}"
                      f"  extra e.g. {[[sorted(x) for x in P] for P in extra[:2]]}")
                found += 1
                break
        if found >= 3:
            break
    if found >= 3:
        break
print("examples found:", found)
