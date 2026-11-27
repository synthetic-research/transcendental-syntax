"""Is a local test observable? Per sequent, per pole: is Acc_L = (accepted configurations satisfying
the local test L) equal to its bi-orthogonal, the orthogonality being the pole itself on G(P, R),
R ranging over ALL partitions of the leaves?  If yes, L can be replaced by tests (the quantification
axis absorbs the local test) on that sequent.  Evidence only.
"""
import sys
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2])
FAM = sys.argv[3] if len(sys.argv) > 3 else 'sw'


def orth(A, allP, n, pole):
    f = POLES[pole]
    return [R for R in allP if all(f(*graph_stats(P, R, n)) for P in A)]


for pole in POLES:
    for loc in ('S1', 'even'):
        closed = notclosed = empty = 0
        ex = None
        for n in range(1, NMAX + 1):
            allP = set_partitions(n)
            for seq in sequents(n):
                T = seq_tests(seq, FAM)
                acc = [P for P in allP if accepted(profile(P, T, n), pole)]
                A = [P for P in acc if LOCAL[loc](P)]
                if not A:
                    empty += 1
                    continue
                Aperp = orth(A, allP, n, pole)
                Abi = orth(Aperp, allP, n, pole)
                if set(Abi) == set(A):
                    closed += 1
                else:
                    notclosed += 1
                    extra = [P for P in Abi if P not in set(A)]
                    if ex is None or n < ex[0]:
                        ex = (n, seq, extra[:3], len(A), len(Abi))
        print(f"[{FAM}] {pole:8s} {loc:5s}: sequents with Acc_L nonempty: closed={closed} not closed={notclosed}"
              f" (Acc_L empty: {empty})")
        if ex:
            n, seq, extra, a, b = ex
            print(f"      smallest: {show_seq(seq)}  |Acc_L|={a} |biorth|={b}  extra e.g. {[[sorted(x) for x in P] for P in extra]}")
