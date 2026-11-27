"""For single formulas A: T1 with b1(G(T1,S)) <= 1 for all S in Sw(A); T2 acyclic against Sw(A^perp).
Distribution of b1(G(T1, T2)).  Also the plain MIX duality lemma (T1 acyclic too) as a check."""
import sys
sys.path.insert(0, sys.argv[1])
from regcore import *
NMAX = int(sys.argv[2])
from collections import Counter
dist = Counter(); mix_bad = 0
for n in range(1, NMAX + 1):
    for A in shapes_canon(n):
        SA = seq_tests((A,), 'sw'); SAd = seq_tests((dual_shape(A),), 'sw')
        T1s = [T for T in set_partitions(n) if all(graph_stats(T, S, n)[1] <= 1 for S in SA)]
        T2s = [T for T in set_partitions(n) if all(graph_stats(T, S, n)[1] == 0 for S in SAd)]
        for T1 in T1s:
            acyc1 = all(graph_stats(T1, S, n)[1] == 0 for S in SA)
            for T2 in T2s:
                b = graph_stats(T1, T2, n)[1]
                dist[b] += 1
                if acyc1 and b > 0:
                    mix_bad += 1
print("b1(G(T1,T2)) distribution:", dict(dist)); print("MIX duality violations:", mix_bad)
