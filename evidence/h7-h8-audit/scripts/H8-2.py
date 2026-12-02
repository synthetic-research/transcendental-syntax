"""Checks of the finite claims in H8-2 (issue #58, comment 7340090657).

H8-2 reports no executed computation ("New hand theorems using merged Lean results; no new Lean
verification").  It does state finite facts by hand.  This script computes the ones that can be
computed from the note alone.

My reading of the note's definitions.
* H8-2a: for permutations of an n-set, "n-1 distinct input graph hits determine a given
  candidate uniquely; any subset of <= n-2 specified matches admits two permutations".  A
  "graph hit" at input x is the knowledge of p(x).  For total functions into a set with at
  least two values, n matches are needed.
* H8-2b (rigidity): B a generated sort with n values, T the right-associated product of n copies
  of B, S the permutation tables (each value of B exactly once).  Patterns are built from sorted
  variables (at every sort), the unit, inl/inr and pairs, with every identification of
  same-sort variable occurrences.  Claim: a pattern whose instances all lie in S has a
  singleton instance set; so S has n! classes of typed points.
  Tested for B = 1+1 (n = 2), B = 1+(1+1) and B = (1+1)+1 (n = 3).
* H8-2c: transport p |-> v p u^-1 on bijections; "no global section over independent endpoints
  even on B S_n x B S_n for n >= 2": no p fixed by all (u, v).

Usage: python3 -I scripts/H8-2.py
"""
import itertools
import math
import platform

UNIT = ('1',)


def Sum(a, b):
    return ('+', a, b)


def Prod(a, b):
    return ('x', a, b)


def values(s):
    if s == UNIT:
        return ['*']
    if s[0] == '+':
        return [('inl', v) for v in values(s[1])] + [('inr', v) for v in values(s[2])]
    return [(x, y) for x in values(s[1]) for y in values(s[2])]


def shapes(s):
    out = [('var', s)]
    if s == UNIT:
        out.append(('unit',))
    elif s[0] == '+':
        out += [('inl', p) for p in shapes(s[1])] + [('inr', p) for p in shapes(s[2])]
    else:
        out += [('pair', p, q) for p in shapes(s[1]) for q in shapes(s[2])]
    return out


def occurrences(p, acc):
    if p[0] == 'var':
        acc.append(p[1])
    elif p[0] in ('inl', 'inr'):
        occurrences(p[1], acc)
    elif p[0] == 'pair':
        occurrences(p[1], acc)
        occurrences(p[2], acc)
    return acc


def rgs(k):
    def go(pre, mx):
        if len(pre) == k:
            yield tuple(pre)
            return
        for j in range(mx + 2):
            yield from go(pre + [j], max(mx, j))
    return list(go([], -1))


def inst(p, env, counter):
    if p[0] == 'var':
        i = counter[0]
        counter[0] += 1
        return env[i]
    if p[0] == 'unit':
        return '*'
    if p[0] in ('inl', 'inr'):
        return (p[0], inst(p[1], env, counter))
    return (inst(p[1], env, counter), inst(p[2], env, counter))


def instance_sets(T):
    """Yield the instance set of every pattern at T."""
    for sh in shapes(T):
        occ = occurrences(sh, [])
        by = {}
        for i, s in enumerate(occ):
            by.setdefault(s, []).append(i)
        sorts = list(by)
        for choice in itertools.product(*[rgs(len(by[s])) for s in sorts]):
            names = [None] * len(occ)
            for s, rg in zip(sorts, choice):
                for pos, blk in zip(by[s], rg):
                    names[pos] = (s, blk)
            vs = sorted(set(names), key=repr)
            I = set()
            for vals in itertools.product(*[values(s) for s, _ in vs]):
                e = dict(zip(vs, vals))
                I.add(inst(sh, [e[nm] for nm in names], [0]))
            yield frozenset(I)


def flatten(v, n):
    out = []
    for _ in range(n - 1):
        out.append(v[0])
        v = v[1]
    out.append(v)
    return tuple(out)


def rigidity(name, B, out):
    n = len(values(B))
    T = B
    for _ in range(n - 1):
        T = Prod(B, T)
    perm_tables = {v for v in values(T) if len(set(flatten(v, n))) == n}
    pats = inside = nonsingleton_inside = 0
    classes = set()
    for I in instance_sets(T):
        pats += 1
        if I <= perm_tables:
            inside += 1
            classes.add(I)
            if len(I) != 1:
                nonsingleton_inside += 1
    out.append(f"B = {name} (n = {n}): patterns at T {pats}; with all instances permutation tables {inside}; "
               f"of those, nonsingleton {nonsingleton_inside}; classes (distinct instance sets) {len(classes)}; n! = {math.factorial(n)}")
    return nonsingleton_inside == 0 and len(classes) == math.factorial(n)


def main():
    out = [f"Python {platform.python_version()}", "", "## H8-2a: graph hits determining a permutation"]
    ok_a = True
    for n in range(2, 7):
        perms = list(itertools.permutations(range(n)))
        p = perms[-1]
        # n-1 hits determine p; any n-2 hits leave at least two permutations
        det = all(sum(1 for q in perms if all(q[x] == p[x] for x in xs)) == 1
                  for xs in itertools.combinations(range(n), n - 1))
        amb = all(sum(1 for q in perms if all(q[x] == p[x] for x in xs)) >= 2
                  for k in range(0, n - 1) for xs in itertools.combinations(range(n), k))
        exactly2 = all(sum(1 for q in perms if all(q[x] == p[x] for x in xs)) == 2
                       for xs in itertools.combinations(range(n), n - 2))
        ok_a = ok_a and det and amb and exactly2
        out.append(f"n = {n}: every n-1 hits determine the permutation: {det}; every <= n-2 hits leave at least two: {amb} "
                   f"(exactly two for n-2 hits: {exactly2})")
    funcs = list(itertools.product(range(2), repeat=3))
    f0 = funcs[0]
    need_all = all(sum(1 for g in funcs if all(g[x] == f0[x] for x in xs)) >= 2
                   for k in range(3) for xs in itertools.combinations(range(3), k))
    out.append(f"total functions 3 -> 2: fewer than n matches never determine a table: {need_all}")
    out.append("")
    out.append("## H8-2b: rigidity of permutation tables")
    BOOL = Sum(UNIT, UNIT)
    ok_b = [rigidity("1+1", BOOL, out), rigidity("1+(1+1)", Sum(UNIT, BOOL), out), rigidity("(1+1)+1", Sum(BOOL, UNIT), out)]
    out.append("")
    out.append("## H8-2c: no global section of the path family over independent endpoints")
    ok_c = True
    for n in (2, 3, 4):
        perms = list(itertools.permutations(range(n)))
        mul = lambda p, q: tuple(p[q[i]] for i in range(n))
        inv = lambda p: tuple(sorted(range(n), key=lambda i: p[i]))
        fixed = [p for p in perms if all(mul(mul(v, p), inv(u)) == p for u in perms for v in perms)]
        diag = [p for p in perms if all(mul(mul(u, p), inv(u)) == p for u in perms)]
        ok_c = ok_c and not fixed
        out.append(f"n = {n}: bijections fixed by every (u, v): {len(fixed)}; fixed by the diagonal (u, u): {len(diag)} (the identity is one)")
    out.append("")
    out.append(f"all three groups of claims hold on the cases computed: {ok_a and need_all and all(ok_b) and ok_c}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
