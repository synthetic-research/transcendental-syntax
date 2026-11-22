"""Partition-level check for `c3-v0-components.md` (#58, C3, the reconstructed universe `OU`).

What it does
------------
Leaves are `0..n-1`. A *partition* is a partial partition of the leaves: disjoint non-empty
blocks, not necessarily covering every leaf (a star of a test or member, by the sites of its
right-sign rays). For partitions `P` and `Q`, `G(P, Q)` is the bipartite multigraph with one
vertex per block of each and one edge per leaf in both; `P` and `Q` are *orthogonal* when
`G(P, Q)` is a tree (connected, no cycle; a double edge is a cycle).

For every MLL formula shape `C` with at most `--max-leaves` leaves (all binary trees, every
choice of `(x)` and `|` at each node; literal polarity does not affect partitions):
- `W(C)`: the partitions of the generic witnesses `WitF` (`V0Transport`), one block at a literal,
  unions at `(x)`, at `|` one block of each side fused, every choice of the two blocks;
- `PiT(C) = W(C)^perp`: every partition orthogonal to all of `W(C)`; `PiM(C) = W(C^perp)^perp`;
- **main check**: every `P` in `PiT(C)` and `Q` in `PiM(C)` are orthogonal, except `P = Q = {}`
  at a literal; it also reports the coverage of every pair and that generic witnesses lie in the
  other side's set, and asserts `|W| = #(x)(C) + 1` for every `W` in `W(C)`.

With `--lemmas` it also checks the steps of the hand proof in the note, up to `--lemma-leaves`:
- `PiT(A | B)` is exactly the unions `PA u PB` with `PA` in `PiT(A)`, `PB` in `PiT(B)`;
- the composition lemma: `G(Q, X u Y)` is a tree iff `H(Q, Y)` is a forest and
  `G(Q o Y, X)` is a tree, where `X` and `Y` live on complementary leaf sets and `Q o Y` has one
  (possibly empty) block per component of `H(Q, Y)`;
- the two residual steps of the `|` case: for `Q` in `PiT((A | B)^perp)`, `Q o Y` lies in
  `PiT(A^perp)` (no empty block, at least one block) for every `Y` in `W(B^perp)`, and
  `Q o PA` lies in `PiT(B^perp)` for every `PA` in `PiT(A)`.

With `--control` it reruns the main check with weakened generators (at `|`, only the first
block of each side is fused) and expects failures: the result depends on `WitP`'s every choice
of blocks, and the check is not vacuous.

What it establishes
-------------------
The partition-level statement `PiT(C)` orthogonal to `PiM(C)`, for every formula with at most
`--max-leaves` leaves, by exhaustive enumeration, and the listed lemmas on the cases enumerated.

What it does not establish
--------------------------
- Nothing about payloads: the transfer to `OU` (an admissible pair's link graph is `G(PM, PT)`,
  with `PT` in `PiT(C)` and `PM` in `PiM(C)`) rests on the Lean facts and the by-hand glue
  listed in the note, not on this script.
- Nothing beyond the enumerated sizes. The general statement is the note's hand proof.
- It is not a Lean proof, and it does not decide membership in any behaviour of `OU`.

Usage: `python3 research/c3/tools/components_partitions.py [--max-leaves N] [--lemmas] [--control]
[--lemma-leaves K]`. Defaults `N = 6` (about 15 seconds) and `K = 5`; `N = 7` takes about seven
minutes, `K = 6` under one more. The script exits with status 1 if any check fails.
"""

import argparse
import itertools
import sys
import time


# Formulas: ('A', leaf) | ('T', a, b) for (x) | ('P', a, b) for |.

def formulas(n, start=0):
    if n == 1:
        yield ('A', start)
        return
    for k in range(1, n):
        for a in formulas(k, start):
            for b in formulas(n - k, start + k):
                yield ('T', a, b)
                yield ('P', a, b)


def dual(c):
    if c[0] == 'A':
        return c
    return ('P' if c[0] == 'T' else 'T', dual(c[1]), dual(c[2]))


def show(c):
    if c[0] == 'A':
        return 'X%d' % c[1]
    op = ' (x) ' if c[0] == 'T' else ' | '
    return '(' + show(c[1]) + op + show(c[2]) + ')'


def leaves(c):
    if c[0] == 'A':
        return [c[1]]
    return leaves(c[1]) + leaves(c[2])


def ntensor(c):
    if c[0] == 'A':
        return 0
    return (1 if c[0] == 'T' else 0) + ntensor(c[1]) + ntensor(c[2])


# Partitions: sorted tuples of non-zero bitmasks (blocks).

def witnesses(c, every_block=True):
    """W(C): the partitions of WitF's generic twins. With `every_block=False` (the control),
    a `|` fuses only the first block of each side."""
    if c[0] == 'A':
        return {(1 << c[1],)}
    wa, wb = witnesses(c[1], every_block), witnesses(c[2], every_block)
    out = set()
    for p in wa:
        for q in wb:
            if c[0] == 'T':
                out.add(tuple(sorted(p + q)))
            else:
                for a in (p if every_block else p[:1]):
                    for b in (q if every_block else q[:1]):
                        rest = [x for x in p if x != a] + [y for y in q if y != b]
                        out.add(tuple(sorted(rest + [a | b])))
    return out


def set_partitions(blocks):
    if not blocks:
        yield []
        return
    first, rest = blocks[0], blocks[1:]
    for p in set_partitions(rest):
        yield [first] + p
        for i in range(len(p)):
            yield p[:i] + [first | p[i]] + p[i + 1:]


def partial_partitions(ls):
    out = []
    for k in range(len(ls) + 1):
        for sub in itertools.combinations(ls, k):
            for p in set_partitions([1 << x for x in sub]):
                out.append(tuple(sorted(p)))
    return out


def popc(x):
    return bin(x).count('1')


def support(p):
    s = 0
    for b in p:
        s |= b
    return s


def components_and_beta(p, q):
    """Components and cyclomatic number of G(p, q); blocks may be empty (isolated vertices)."""
    nv = len(p) + len(q)
    ne = sum(popc(b & c) for b in p for c in q)
    parent = list(range(nv))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i, b in enumerate(p):
        for j, c in enumerate(q):
            if b & c:
                ri, rj = find(i), find(len(p) + j)
                if ri != rj:
                    parent[ri] = rj
    comps = len({find(v) for v in range(nv)})
    return comps, ne - nv + comps, find, len(p)


def is_tree(p, q):
    nv = len(p) + len(q)
    if nv == 0:
        return False
    comps, beta, _, _ = components_and_beta(p, q)
    return comps == 1 and beta == 0


def orth(gens, universe):
    return [p for p in universe if all(is_tree(g, p) for g in gens)]


def compose(q, y, side_b):
    """Q o Y: H(Q, Y) has the blocks of Q and of Y as vertices and the leaves of `side_b` in both
    as edges; Q o Y has one block per component of H, the leaves of its Q-blocks outside `side_b`.
    Returns (forest?, list of blocks, possibly 0 for an empty block)."""
    qb = [b & side_b for b in q]
    comps, beta, find, off = components_and_beta(qb, y)
    blocks = {}
    for i, b in enumerate(q):
        r = find(i)
        blocks[r] = blocks.get(r, 0) | (b & ~side_b)
    for j in range(len(y)):
        r = find(off + j)
        blocks.setdefault(r, 0)
    return beta == 0, sorted(blocks.values())


def main_check(nmax):
    bad = []
    for n in range(1, nmax + 1):
        t0 = time.time()
        universe = partial_partitions(list(range(n)))
        full = (1 << n) - 1
        count = pairs = 0
        cover_ok = sanity_ok = True
        for c in formulas(n):
            count += 1
            wt, wm = witnesses(c), witnesses(dual(c))
            assert all(len(x) == ntensor(c) + 1 for x in wt)
            pit, pim = orth(wt, universe), orth(wm, universe)
            if not (set(wt) <= set(pim) and set(wm) <= set(pit)):
                sanity_ok = False
            for p in pit:
                for q in pim:
                    pairs += 1
                    if p or q:
                        if (support(p) | support(q)) != full:
                            cover_ok = False
                        if not is_tree(q, p):
                            bad.append((show(c), p, q))
                    elif c[0] != 'A':
                        bad.append((show(c), p, q))
        print('leaves=%d formulas=%d pairs=%d all-orthogonal=%s coverage=%s witnesses=%s (%.1fs)'
              % (n, count, pairs, not bad, cover_ok, sanity_ok, time.time() - t0))
        sys.stdout.flush()
    return bad


def control_check(nmax):
    """The main check with weakened generators; returns the number of non-orthogonal pairs."""
    total = 0
    for n in range(1, nmax + 1):
        universe = partial_partitions(list(range(n)))
        bad, cyclic, split = 0, 0, 0
        for c in formulas(n):
            pit = orth(witnesses(c, False), universe)
            pim = orth(witnesses(dual(c), False), universe)
            for p in pit:
                for q in pim:
                    if (p or q) and not is_tree(q, p):
                        bad += 1
                        comps, beta, _, _ = components_and_beta(q, p)
                        cyclic += beta > 0
                        split += comps > 1
        print('control leaves=%d non-orthogonal=%d (with a cycle %d, disconnected %d)'
              % (n, bad, cyclic, split))
        total += bad
    return total


def lemma_checks(kmax):
    ok = True
    # F2: PiT(A | B) is the unions.
    for n in range(2, kmax + 1):
        universe = partial_partitions(list(range(n)))
        for c in formulas(n):
            if c[0] != 'P':
                continue
            la, lb = leaves(c[1]), leaves(c[2])
            pa = orth(witnesses(c[1]), partial_partitions(la))
            pb = orth(witnesses(c[2]), partial_partitions(lb))
            unions = {tuple(sorted(x + y)) for x in pa for y in pb}
            if set(orth(witnesses(c), universe)) != unions:
                ok = False
                print('F2 fails at', show(c))
    print('par tests are unions (F2), up to %d leaves: %s' % (kmax, ok))
    # Composition lemma, all splits.
    comp_ok, cases = True, 0
    for n in range(2, kmax + 1):
        universe = partial_partitions(list(range(n)))
        for k in range(1, n):
            la, lb = list(range(k)), list(range(k, n))
            side_b = sum(1 << x for x in lb)
            xs, ys = partial_partitions(la), partial_partitions(lb)
            for q in universe:
                for y in ys:
                    forest, qy = compose(q, y, side_b)
                    for x in xs:
                        cases += 1
                        lhs = is_tree(q, tuple(sorted(x + y)))
                        rhs = forest and len(qy) + len(x) > 0 and is_tree(tuple(qy), x)
                        if lhs != rhs:
                            comp_ok = False
    print('composition lemma, %d cases up to %d leaves: %s' % (cases, kmax, comp_ok))
    # The residual steps of the | case.
    res_ok, steps = True, 0
    for n in range(2, kmax + 1):
        universe = partial_partitions(list(range(n)))
        for c in formulas(n):
            if c[0] != 'P':
                continue
            a, b = c[1], c[2]
            la, lb = leaves(a), leaves(b)
            side_a = sum(1 << x for x in la)
            side_b = sum(1 << x for x in lb)
            pit_ad = set(orth(witnesses(dual(a)), partial_partitions(la)))
            pit_bd = set(orth(witnesses(dual(b)), partial_partitions(lb)))
            pit_a = orth(witnesses(a), partial_partitions(la))
            for q in orth(witnesses(dual(c)), universe):
                for y in witnesses(dual(b)):
                    steps += 1
                    forest, qy = compose(q, y, side_b)
                    if not (forest and qy and 0 not in qy and tuple(qy) in pit_ad):
                        res_ok = False
                for p_a in pit_a:
                    steps += 1
                    forest, qp = compose(q, p_a, side_a)
                    if not (forest and qp and 0 not in qp and tuple(qp) in pit_bd):
                        res_ok = False
    print('residual steps of the | case, %d instances up to %d leaves: %s' % (steps, kmax, res_ok))
    return ok and comp_ok and res_ok


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--max-leaves', type=int, default=6)
    ap.add_argument('--lemmas', action='store_true')
    ap.add_argument('--lemma-leaves', type=int, default=5)
    ap.add_argument('--control', action='store_true')
    args = ap.parse_args()
    bad = main_check(args.max_leaves)
    for item in bad[:20]:
        print('NOT ORTHOGONAL', item)
    good = not bad
    if args.lemmas:
        good = lemma_checks(args.lemma_leaves) and good
    if args.control:
        found = control_check(min(args.max_leaves, 5))
        print('control: weakened generators give %d non-orthogonal pairs (expected > 0)' % found)
        good = good and found > 0
    print('RESULT', 'ok' if good else 'FAILED')
    sys.exit(0 if good else 1)
