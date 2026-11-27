"""Sanity checks: test counts, Lemma Sw, kappa invariance, and the identity."""
import sys
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 5

for n in range(1, NMAX + 1):
    seqs = sequents(n)
    nP = len(set_partitions(n))
    bad_count = bad_sw = bad_kappa = bad_id = 0
    ntests_sw = ntests_w = 0
    strict = 0
    for seq in seqs:
        kt = seq_kt(seq)
        d = seq_delta(seq)
        Tsw = seq_tests(seq, 'sw')
        Tw = seq_tests(seq, 'wit')
        ntests_sw += len(Tsw)
        ntests_w += len(Tw)
        for Q in Tsw + Tw:
            if len(Q) != n - kt:
                bad_count += 1
        if not set(Tsw) <= set(Tw):
            bad_sw += 1
        if set(Tsw) != set(Tw):
            strict += 1
        for P in set_partitions(n):
            kap = len(P) - kt
            E = excess(P)
            for Q in Tw:
                c, b = graph_stats(P, Q, n)
                if c - b != kap:
                    bad_kappa += 1
                if d != E + 2 * (c - 1) - 2 * b:
                    bad_id += 1
    print(f"n={n}: sequents={len(seqs)} partitions={nP} sw-tests={ntests_sw} wit-tests={ntests_w} "
          f"|Q|!=n-kt:{bad_count} Sw-not-subset-W:{bad_sw} sequents with W != Sw:{strict} "
          f"kappa violations:{bad_kappa} identity violations:{bad_id}")
