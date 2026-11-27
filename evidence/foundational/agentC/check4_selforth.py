"""Self-orthogonality at the partition level (agent D's Theorem A, abstract analogue).

Literal self-test: G(P, P). Relocation self-test: G(P, phi(P)) for every permutation phi of the
leaves. For each pole and local test (shape level), which P are self-orthogonal?
Predictions [hand]: G(P, P) has (c, b1) = (|P|, n - |P|); G(P, phiP) has c - b1 = -E(P).
"""
import sys, itertools
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2])
for n in range(1, NMAX + 1):
    bad_lit = 0
    lit = {(pole, loc): 0 for pole in POLES for loc in LOCAL}
    rel = {(pole, loc): 0 for pole in POLES for loc in LOCAL}
    rel_shapes = {(pole, loc): set() for pole in POLES for loc in LOCAL}
    bad_rel = 0
    perms = list(itertools.permutations(range(n)))
    for P in set_partitions(n):
        c, b = graph_stats(P, P, n)
        if (c, b) != (len(P), n - len(P)):
            bad_lit += 1
        for pole in POLES:
            for loc in LOCAL:
                if LOCAL[loc](P) and POLES[pole](c, b):
                    lit[(pole, loc)] += 1
        seen = set()
        for phi in perms:
            Q = tuple(frozenset(phi[x] for x in blk) for blk in P)
            key = frozenset(Q)
            if key in seen:
                continue
            seen.add(key)
            c2, b2 = graph_stats(P, Q, n)
            if c2 - b2 != -excess(P):
                bad_rel += 1
            for pole in POLES:
                for loc in LOCAL:
                    if LOCAL[loc](P) and POLES[pole](c2, b2):
                        rel[(pole, loc)] += 1
                        rel_shapes[(pole, loc)].add((tuple(sorted(len(x) for x in P)), c2, b2))
    print(f"n={n}: literal identity violations={bad_lit}, relocation identity violations={bad_rel}")
    for pole in POLES:
        print(f"   {pole:8s} literal (none/S1/even): {lit[(pole,'none')]}/{lit[(pole,'S1')]}/{lit[(pole,'even')]}"
              f"   relocation pairs (none/S1/even): {rel[(pole,'none')]}/{rel[(pole,'S1')]}/{rel[(pole,'even')]}"
              f"   S1 cell-size profiles: {sorted(rel_shapes[(pole,'S1')])[:4]}")
