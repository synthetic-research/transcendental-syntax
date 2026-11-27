"""Print one small sequent with a fibre of size two (item 5, [computed])."""
import sys
sys.path.insert(0, '.')
from fibres import Seq, pairings, correct, set_partitions

X, Xp, Y, Yp, Z, Zp = ('a', 0, 1), ('a', 0, -1), ('a', 1, 1), ('a', 1, -1), ('a', 2, 1), ('a', 2, -1)
cases = {
  'X^ ⊗ Y^, X, Y, Z, Z^': [('t', Xp, Yp), X, Y, Z, Zp],
  'X, X^, Y, Y^': [X, Xp, Y, Yp],
  'X ⊗ Y, X^, Y^': [('t', X, Y), Xp, Yp],
}
for name, fs in cases.items():
    seq = Seq(fs)
    for pi in pairings(seq):
        n = len(pi)
        bpi = [0] * seq.n
        for b, (p, q) in enumerate(pi):
            bpi[p] = bpi[q] = b
        mixc = correct(seq, bpi, n, tree=False)
        fib = []
        for g in set_partitions(range(n)):
            bo = [0] * seq.n
            for k, grp in enumerate(g):
                for b in grp:
                    p, q = pi[b]
                    bo[p] = bo[q] = k
            if correct(seq, bo, len(g), tree=True):
                fib.append(g)
        print(name, 'k_tensor', seq.kt, 'pairing', pi, 'MLL+MIX-correct', mixc, 'fibre', fib)
