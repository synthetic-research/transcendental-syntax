"""Local axis under the tree pole (switchings), labelled sequents: find sequents provable in two
regimes whose arrow sets differ (arrow differences, not only provability).
Regimes on partitions: none, S1, S2 (S1 + binary cells dual), S2plus (S1 + every cell has a dual
pair), lin (every cell splits into dual pairs). Evidence for L1."""
import sys, itertools
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2])
ATOMS = [('X', 0), ('X', 1), ('Y', 0), ('Y', 1)]


def dual(a, b):
    return a[0] == b[0] and a[1] != b[1]


def reg(name, P, lab):
    if name == 'none':
        return True
    if any(len(c) < 2 for c in P):
        return False
    if name == 'S1':
        return True
    if name == 'S2':
        return all(len(c) != 2 or dual(lab[min(c)], lab[max(c)]) for c in P)
    if name == 'S2plus':
        return all(any(dual(lab[x], lab[y]) for x in c for y in c) for c in P)
    if name == 'lin':
        for c in P:
            cnt = {}
            for x in c:
                cnt.setdefault(lab[x][0], [0, 0])[lab[x][1]] += 1
            if any(p != m for p, m in cnt.values()):
                return False
        return True


PAIRS = [('none', 'S1'), ('S1', 'S2'), ('S2', 'S2plus'), ('S2plus', 'lin')]
found = {p: None for p in PAIRS}
for n in range(1, NMAX + 1):
    for seq in sequents(n):
        T = seq_tests(seq, 'sw')
        acc = [P for P in set_partitions(n) if accepted(profile(P, T, n), 'tree')]
        for labs in itertools.product(ATOMS, repeat=n):
            for (r1, r2) in PAIRS:
                if found[(r1, r2)] is not None:
                    continue
                A1 = {P for P in acc if reg(r1, P, labs)}
                A2 = {P for P in acc if reg(r2, P, labs)}
                if A1 and A2 and A1 != A2:
                    names = [a + ('^' if s else '') for (a, s) in labs]
                    found[(r1, r2)] = (show_seq(seq, names), [[sorted(c) for c in P] for P in sorted(A1 ^ A2, key=repr)][:2],
                                       [[sorted(c) for c in P] for P in sorted(A1 & A2, key=repr)][:1])
for p, v in found.items():
    print(p, '->', v)
