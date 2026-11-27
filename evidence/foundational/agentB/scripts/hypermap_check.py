"""Check z(sigma tau) = beta1 + c - 2g for permutation pairs, and the example with equal G(P, Q).

G(P, Q): P = cycles of sigma, Q = cycles of tau, one vertex per block, one edge per point.
c = components, beta1 = n - |P| - |Q| + c. The genus g is defined by Walsh's formula
z(sigma) + z(tau) + z(sigma tau) = n + 2c - 2g, so the identity to check is that 2g computed
this way is a non-negative even integer, i.e. that z(sigma tau) <= beta1 + c and has its parity.
Usage: python3 -I hypermap_check.py
"""
import itertools
import random


def cycles(perm):
    n = len(perm)
    seen, out = [False] * n, []
    for i in range(n):
        if not seen[i]:
            c, j = [], i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = perm[j]
            out.append(c)
    return out


def compose(s, t):
    """(s t)(x) = s(t(x))."""
    return [s[t[x]] for x in range(len(s))]


def from_cycles(n, cyc):
    p = list(range(n))
    for c in cyc:
        for k, x in enumerate(c):
            p[x] = c[(k + 1) % len(c)]
    return p


def components(n, s, t):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for x in range(n):
        for y in (s[x], t[x]):
            a, b = find(x), find(y)
            if a != b:
                parent[a] = b
    return len({find(x) for x in range(n)})


def invariants(s, t):
    n = len(s)
    zs, zt, zst = len(cycles(s)), len(cycles(t)), len(cycles(compose(s, t)))
    c = components(n, s, t)
    beta1 = n - zs - zt + c
    two_g = n + 2 * c - zs - zt - zst
    return zst, c, beta1, two_g


def main():
    n = 4
    tau = from_cycles(n, [[0, 1], [2, 3]])
    for name, sig in [("sigma = (0 1 2 3)", from_cycles(n, [[0, 1, 2, 3]])),
                      ("sigma' = (0 2 1 3)", from_cycles(n, [[0, 2, 1, 3]]))]:
        zst, c, beta1, two_g = invariants(sig, tau)
        print(f"{name}, tau = (0 1)(2 3): z(sigma tau) = {zst}, c = {c}, beta1 = {beta1}, 2g = {two_g}")
    # sigma* of the phase report: (0 3 4 1 2 5) on 6 points
    sstar = from_cycles(6, [[0, 3, 4, 1, 2, 5]])
    print("sigma* cycles:", cycles(sstar))
    # Random check of the identity z(sigma tau) = beta1 + c - 2g with 2g even and >= 0.
    random.seed(0)
    bad = 0
    for trial in range(20000):
        m = random.randint(1, 9)
        s = list(range(m)); random.shuffle(s)
        t = list(range(m)); random.shuffle(t)
        zst, c, beta1, two_g = invariants(s, t)
        if two_g < 0 or two_g % 2 or zst != beta1 + c - two_g:
            bad += 1
    print("random trials with a negative or odd 2g:", bad)
    # Exhaustive at n <= 6: does z(sigma tau) = 1 ever occur with beta1 odd?
    for m in range(1, 7):
        odd = 0
        perms = list(itertools.permutations(range(m)))
        for s in perms:
            for t in perms:
                zst, c, beta1, two_g = invariants(list(s), list(t))
                if zst == 1 and (beta1 % 2 or c != 1):
                    odd += 1
        print(f"n = {m}: pairs with one cycle of sigma tau and (beta1 odd or c != 1): {odd}")


if __name__ == '__main__':
    main()
