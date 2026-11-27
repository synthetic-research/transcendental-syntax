"""Agent Q: MLL formulas up to associativity and commutativity (AC-normal forms).

A normal form is a literal ('a', i, s), or ('T', children) / ('P', children) with >= 2 children,
sorted, none with the parent's connective at its top.  binary() gives a right-nested binary
formula in qlib's encoding.  AC-isomorphic formulas are isomorphic objects of S (the
associativity and commutativity isomorphisms are degree-0 linkings), so products are invariant.
"""
import itertools
from functools import lru_cache


def key(F):
    return repr(F)


def size(F):
    return 1 if F[0] == 'a' else sum(size(c) for c in F[1])


def partitions(n, k_min=2, maxpart=None):
    """Integer partitions of n into >= k_min parts, non-increasing."""
    if maxpart is None:
        maxpart = n

    def rec(n, maxp):
        if n == 0:
            yield []
            return
        for p in range(min(n, maxp), 0, -1):
            for rest in rec(n - p, p):
                yield [p] + rest
    for pt in rec(n, maxpart):
        if len(pt) >= k_min:
            yield pt


def gen_all(nmax, atoms):
    """L[n], T[n], Pn[n]: literals, tensor-topped, par-topped normal forms with n leaves."""
    L = {1: [('a', i, s) for i in atoms for s in (1, -1)]}
    T = {1: []}
    Pn = {1: []}
    for n in range(2, nmax + 1):
        L[n] = []
        for top, other in (('T', Pn), ('P', T)):
            res = set()
            for pt in partitions(n):
                # group equal part sizes; choose a multiset of children of each size
                from collections import Counter
                cnt = Counter(pt)
                per = []
                for s, c in sorted(cnt.items()):
                    pool = sorted(L[s] + other[s], key=key)
                    per.append(list(itertools.combinations_with_replacement(pool, c)))
                for choice in itertools.product(*per):
                    ch = tuple(sorted((x for grp in choice for x in grp), key=key))
                    res.add((top, ch))
            if top == 'T':
                T[n] = sorted(res, key=key)
            else:
                Pn[n] = sorted(res, key=key)
    return L, T, Pn


def binary(F):
    if F[0] == 'a':
        return F
    op = 't' if F[0] == 'T' else 'p'
    cs = [binary(c) for c in F[1]]
    out = cs[-1]
    for c in reversed(cs[:-1]):
        out = (op, c, out)
    return out


def normal(A):
    """AC-normal form of a binary formula."""
    if A[0] == 'a':
        return A
    top = 'T' if A[0] == 't' else 'P'
    ch = []
    for B in (A[1], A[2]):
        nb = normal(B)
        if nb[0] == top:
            ch.extend(nb[1])
        else:
            ch.append(nb)
    return (top, tuple(sorted(ch, key=key)))


def show(F):
    if F[0] == 'a':
        nm = 'XYZW'[F[1]]
        return nm if F[2] == 1 else nm + '~'
    sep = ' * ' if F[0] == 'T' else ' | '
    return '(' + sep.join(show(c) for c in F[1]) + ')'


def stats(F):
    """(t, p, {atom: pos - neg})"""
    if F[0] == 'a':
        return 0, 0, {F[1]: F[2]}
    t = p = 0
    b = {}
    for c in F[1]:
        tc, pc, bc = stats(c)
        t += tc
        p += pc
        for a, v in bc.items():
            b[a] = b.get(a, 0) + v
    if F[0] == 'T':
        t += len(F[1]) - 1
    else:
        p += len(F[1]) - 1
    return t, p, {a: v for a, v in b.items() if v != 0}
