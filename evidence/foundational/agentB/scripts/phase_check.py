"""Sanity check of two phase-semantic equivalences on small commutative monoids (not a proof).

For a commutative monoid (M, *, 1) and a pole B (a subset of M):
  X^perp = {m | for all x in X, m*x in B};  facts = sets equal to their biorthogonal.
  Validity of a one-formula-per-fact sequent: 1 in F1 par ... par Fk, with F par G = (F^perp G^perp)^perp.
Claims checked:
  (MIX)  for all facts F, G: 1 in F and 1 in G  =>  1 in F par G      iff   B*B subset of B
  (WEAK) for all facts F, G: 1 in F            =>  1 in F par G      iff   M*B subset of B
Usage: python3 -I phase_check.py
"""
import itertools


def monoids():
    out = []
    for n in range(1, 6):
        out.append((f"Z{n}", list(range(n)), lambda a, b, n=n: (a + b) % n, 0))
    for k in range(1, 5):
        out.append((f"N<= {k} capped add", list(range(k + 1)), lambda a, b, k=k: min(a + b, k), 0))
    for k in range(2, 5):
        out.append((f"max on 0..{k-1}", list(range(k)), lambda a, b: max(a, b), 0))
        out.append((f"min on 0..{k-1}", list(range(k)), lambda a, b: min(a, b), k - 1))
    out.append(("Z2xZ2", [(a, b) for a in range(2) for b in range(2)],
                lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2), (0, 0)))
    out.append(("{0,1} mult x Z2", [(a, b) for a in range(2) for b in range(2)],
                lambda x, y: (x[0] * y[0], (x[1] + y[1]) % 2), (1, 0)))
    out.append(("Z3 with zero", [0, 1, 2, 'z'],
                lambda a, b: 'z' if 'z' in (a, b) else (a + b) % 3, 0))
    return out


def run():
    total = mix_ok = weak_ok = 0
    for name, M, op, e in monoids():
        idx = {m: i for i, m in enumerate(M)}
        subsets = [frozenset(s) for r in range(len(M) + 1) for s in itertools.combinations(M, r)]
        for B in subsets:
            def perp(X):
                return frozenset(m for m in M if all(op(m, x) in B for x in X))
            facts = sorted({perp(perp(X)) for X in subsets}, key=lambda s: sorted(map(str, s)))
            facts = [F for F in facts if perp(perp(F)) == F]

            def par(F, G):
                FG = frozenset(op(a, b) for a in perp(F) for b in perp(G))
                return perp(FG)
            mix_valid = all((e not in F) or (e not in G) or (e in par(F, G)) for F in facts for G in facts)
            weak_valid = all((e not in F) or (e in par(F, G)) for F in facts for G in facts)
            BB = all(op(a, b) in B for a in B for b in B)
            MB = all(op(m, b) in B for m in M for b in B)
            total += 1
            mix_ok += (mix_valid == BB)
            weak_ok += (weak_valid == MB)
            if mix_valid != BB or weak_valid != MB:
                print("MISMATCH", name, sorted(map(str, B)), mix_valid, BB, weak_valid, MB)
    print(f"poles checked: {total}; MIX equivalence holds in {mix_ok}; weakening equivalence holds in {weak_ok}")


if __name__ == '__main__':
    run()
