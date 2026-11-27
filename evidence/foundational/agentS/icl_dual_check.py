"""Exhaustive partition-level checks for I_cl soundness (agent S, #58 D2, review 23 task 4). Evidence only.
For every formula shape with n leaves (all binary trees, all tensor/par labellings):
  D(F):   Sw(F^perp)^perp == Sw(F)^perp-perp      (the duality; the hard half is <=)
  easy:   Sw(F^perp) is perp to Sw(F)
  GP(F) == Sw(F)^perp-perp                         (I_cl's generic closure), for n <= GPMAX
and for pairs of formulas with n1 + n2 <= PMAX leaves, the product lemma
  (Sw(C1) x Sw(C2))^perp == (Sw(C1)^pp x Sw(C2)^pp)^perp.
Usage: python3 -I icl_dual_check.py NMAX GPMAX PMAX"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import icl_parts as ip

def shapes(n):
    """Formula trees with n leaves, leaves numbered left to right as positive atoms of distinct indices."""
    def build(lo, hi):
        if hi - lo == 1:
            yield ('at', lo, True)
            return
        for mid in range(lo + 1, hi):
            for A in build(lo, mid):
                for B in build(mid, hi):
                    for c in ('t', 'p'):
                        yield (c, A, B)
    yield from build(0, n)

def sw_set(f):
    return {ip.norm(P) for P, r in ip.switchings(f)}

cache_u = {}
def universe(L):
    key = tuple(L)
    if key not in cache_u:
        cache_u[key] = [ip.norm(P) for P in ip.set_partitions(list(L))]
    return cache_u[key]

def main(NMAX, GPMAX, PMAX):
    for n in range(1, NMAX + 1):
        tot = bad_d = bad_easy = bad_gp = 0
        for f in shapes(n):
            L = [p for p, i, s in ip.leaves(f)]
            U = universe(L)
            S, Sd = sw_set(f), sw_set(ip.dual(f))
            Sp = ip.perp(S, L, U)
            Spp = ip.perp(Sp, L, U)
            Sdp = ip.perp(Sd, L, U)
            tot += 1
            if Sdp != Spp:
                bad_d += 1
                print('   D FAILS', f)
            if not Sd <= Sp:
                bad_easy += 1
            if n <= GPMAX and ip.GP(f) != Spp:
                bad_gp += 1
                print('   GP != Sw^pp', f)
        print('n=%d: %d formula shapes; D failures %d; easy-half failures %d; GP==Sw^pp failures %s'
              % (n, tot, bad_d, bad_easy, bad_gp if n <= GPMAX else 'not run'))
    # product lemma on pairs
    tot = bad = 0
    for n1 in range(1, PMAX):
        for n2 in range(1, PMAX - n1 + 1):
            for f1 in shapes(n1):
                for f2 in shapes(n2):
                    L1 = [(0,) + (p,) for p, i, s in ip.leaves(f1)]
                    L2 = [(1,) + (p,) for p, i, s in ip.leaves(f2)]
                    L = L1 + L2
                    U = universe(L)
                    def rel(Q, k):
                        return frozenset(frozenset((k,) + (p,) for p in b) for b in Q)
                    S1 = {rel(Q, 0) for Q in sw_set(f1)}
                    S2 = {rel(Q, 1) for Q in sw_set(f2)}
                    U1, U2 = universe(L1), universe(L2)
                    S1pp = ip.perp(ip.perp(S1, L1, U1), L1, U1)
                    S2pp = ip.perp(ip.perp(S2, L2, U2), L2, U2)
                    prod = {frozenset(a | b) for a in S1 for b in S2}
                    prodpp = {frozenset(a | b) for a in S1pp for b in S2pp}
                    tot += 1
                    if ip.perp(prod, L, U) != ip.perp(prodpp, L, U):
                        bad += 1
                        print('   PRODUCT FAILS', f1, f2)
    print('product lemma: %d pairs with n1 + n2 <= %d; failures %d' % (tot, PMAX, bad))

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
