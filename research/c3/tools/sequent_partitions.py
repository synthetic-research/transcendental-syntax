"""Partition-level check for `c3-v0-soundness-scope.md` (#58, C3, the reconstructed universe `OU`).

What it does
------------
Leaves are `0..n-1`, `n` even. A *sequent shape* is a list of formula shapes on consecutive
leaves (`components_partitions.formulas`); a *linking* is a perfect matching of the leaves. At
the partition level literal polarity is invisible, and any matching can be typed (give each pair
its own atom), so every matching is tried. Partitions, `G(P, Q)` and orthogonality (`G(P, Q)` a
tree, a double edge a cycle) are `components_partitions`'s; `L` also names the partition of the
leaves into the linking's pairs, which is the star partition of the vehicle (one wire per pair).

- **Danos-Regnier** `DR(G, L)`: every switching graph is a tree. Read on leaves: `G(L, S)` is a
  tree for every union `S = S_1 u ... u S_m` of switching partitions `S_i` of the formulas (a
  switching keeps one premise edge at each par; each component of a switched formula tree holds
  a leaf and is a tree, so contracting it to its leaves keeps components and cycles).
- **Test partitions** of a formula `C`: `PiT(C) = W(C)^perp` over *partial* partitions of its
  leaves, the star partitions that `test_orth` allows for the tests of `C`.
- **Main check** (partition-level soundness): if `DR(G, L)`, then `G(L, P)` is a tree for every
  family `P = P_1 u ... u P_m` with `P_i` in `PiT(C_i)`. Counted over every sequent shape and
  every matching with at most `--max-leaves` leaves.
- **Converse**: if not `DR(G, L)`, some family of switching partitions gives a non-tree, and every
  switching partition lies in `PiT` (checked), so `L` fails against a family of test partitions.
- **Comparison with switchings**, per formula: switching partitions lie in `PiT(C)` (checked up
  to `--max-leaves`); `W(C)` is contained in `O(C)`, the set of *total* partitions orthogonal to
  every switching partition of `C` (Acclavio-Maieli's organisation set `O_C = (P._C)^perp`, CSL
  2020, section 1, as read on #58), and the script counts the formulas where it is a proper subset.
  Up to `--dd-leaves` it also compares, over partial partitions, `W(C)^perp` with `O(C)^perp`, and
  `PiT(C)` with the double orthogonal of the switching partitions, listing the differences.
- **Switchings and witnesses**: every switching partition of `C` lies in `W(C^perp)`, so it is
  the partition of a generic member of `C^perp`, a test of `C`.
- **Pointing**: the leaf-partition reading of DR (each formula's conclusion node contracted into
  its component, no block marked) agrees with DR on the switching graphs themselves, conclusion
  nodes included, for every sequent and matching up to 6 leaves.
- **Lemmas** (`--lemmas`, up to `--lemma-leaves`): the tensor-closure step of the hand proof, for
  `C = A (x) B`: every `P` in `PiT(C)` is orthogonal to `M_1 u M_2` for all `M_1` in `PiT(A)^perp`
  and `M_2` in `PiT(B)^perp`.
- **Control** (`--control`): the main check with `components_partitions`'s weakened generators
  (at a par only the first block of each side is fused, so `PiT` grows); failures are expected,
  so the check is not vacuous.
- **Wide run** (`--wide-leaves M`): the main check and its converse at `M` leaves, on the sequents
  of at least two formulas with at most `--wide-formula-leaves` leaves each.

What it establishes
-------------------
The partition half of the soundness reduction (the vehicle's star partition is orthogonal to the
star partition of every test of the sequent) for every sequent shape and linking with at most
`--max-leaves` leaves, and on the wide run's sequents, by exhaustive enumeration; its converse on
the same cases; and the listed comparisons on the cases enumerated.

What it does not establish
--------------------------
- Nothing about payloads: whether the link equations of `V u T` are jointly solvable (the
  payload half of the note) is not modelled.
- Nothing beyond the enumerated sizes, and nothing about `OU`'s behaviours: that the tests of a
  formula have their star partitions in `PiT(C)` is the Lean fact `test_orth`, not this script.
- It is not a Lean proof.

Usage: `python3 research/c3/tools/sequent_partitions.py [--max-leaves N] [--dd-leaves D]
[--lemmas] [--lemma-leaves K] [--control] [--wide-leaves M] [--wide-formula-leaves F]`.
Defaults: `N = 6`, `D = 5`, `K = 5`, no wide run, `F = 4`. The note's run is
`--max-leaves 6 --dd-leaves 5 --lemmas --lemma-leaves 5 --control --wide-leaves 8`, about 30
seconds. The script exits with status 1 if a check fails: a soundness failure, an unrejected
incorrect linking, a switching partition outside `PiT` or outside `W(C^perp)`, `W(C)` not inside
`O(C)`, `W(C)^perp` differing from `O(C)^perp`, a `PiT` difference from the switchings' double
orthogonal other than the literal's empty partition, a disagreement between the two readings of
DR, a tensor-closure failure, or a vacuous control.
"""

import argparse
import itertools
import sys
import time

from components_partitions import (formulas, dual, show, leaves, witnesses, partial_partitions,
                                   is_tree, orth)


def switchings(c):
    """The pairs (leaf partition, root block) of the switchings of `c`."""
    if c[0] == 'A':
        b = 1 << c[1]
        return {((b,), b)}
    out = set()
    for pa, ra in switchings(c[1]):
        for pb, rb in switchings(c[2]):
            if c[0] == 'T':
                rest = [x for x in pa if x != ra] + [y for y in pb if y != rb]
                out.add((tuple(sorted(rest + [ra | rb])), ra | rb))
            else:
                blocks = tuple(sorted(pa + pb))
                out.add((blocks, ra))
                out.add((blocks, rb))
    return out


def switching_parts(c):
    return sorted({p for p, _ in switchings(c)})


def compositions(n):
    if n == 0:
        yield []
        return
    for k in range(1, n + 1):
        for rest in compositions(n - k):
            yield [k] + rest


def sequents(n, min_formulas=1, max_formula_leaves=None):
    for comp in compositions(n):
        if len(comp) < min_formulas or (max_formula_leaves and max(comp) > max_formula_leaves):
            continue
        starts = [sum(comp[:i]) for i in range(len(comp))]
        for fs in itertools.product(*[list(formulas(k, s)) for k, s in zip(comp, starts)]):
            yield list(fs)


def matchings(ls):
    if not ls:
        yield []
        return
    a = ls[0]
    for i in range(1, len(ls)):
        rest = ls[1:i] + ls[i + 1:]
        for m in matchings(rest):
            yield [(a, ls[i])] + m


def link_part(m):
    return tuple(sorted((1 << a) | (1 << b) for a, b in m))


def union(parts):
    out = []
    for p in parts:
        out += list(p)
    return tuple(sorted(out))


_pit = {}


def pit(c, every_block=True):
    key = (c, every_block)
    if key not in _pit:
        _pit[key] = orth(witnesses(c, every_block), partial_partitions(leaves(c)))
    return _pit[key]


def main_check(nmax, every_block=True, nmin=2, min_formulas=1, max_formula_leaves=None):
    """Returns (DR-correct pairs, families checked, failures, DR-incorrect linkings, of which
    rejected by a switching family)."""
    failures = []
    total_correct = total_fams = total_incorrect = total_rejected = 0
    for n in range(nmin, nmax + 1, 2):
        t0 = time.time()
        correct = fams = incorrect = rejected = nseq = 0
        ms = [(m, link_part(m)) for m in matchings(list(range(n)))]
        for seq in sequents(n, min_formulas, max_formula_leaves):
            nseq += 1
            sws = [switching_parts(c) for c in seq]
            pits = [pit(c, every_block) for c in seq]
            sw_unions = [union(x) for x in itertools.product(*sws)]
            fam_unions = None
            pit_sets = [set(x) for x in pits]
            sw_in_pit = all(set(x) <= y for x, y in zip(sws, pit_sets))
            for m, lp in ms:
                if all(is_tree(lp, s) for s in sw_unions):
                    correct += 1
                    if fam_unions is None:
                        fam_unions = [union(x) for x in itertools.product(*pits)]
                    for p in fam_unions:
                        fams += 1
                        if not is_tree(lp, p):
                            failures.append(([show(c) for c in seq], m, p))
                else:
                    incorrect += 1
                    # a failing switching family, each part a test partition of its formula
                    rejected += sw_in_pit
        tag = '' if every_block else ' (control)'
        print('leaves=%d sequents=%d DR-correct=%d families=%d failures=%d DR-incorrect=%d%s'
              ' (%.1fs)' % (n, nseq, correct, fams, len(failures), incorrect, tag,
                            time.time() - t0))
        sys.stdout.flush()
        total_correct += correct
        total_fams += fams
        total_incorrect += incorrect
        total_rejected += rejected
    return total_correct, total_fams, failures, total_incorrect, total_rejected


def graph_dr(seq, m, n):
    """Danos-Regnier on the switching graphs themselves: a vertex per leaf and per connective
    node, the conclusions included; a tensor keeps both premise edges, a par one; the axiom links
    are the pairs of `m`. Every switching graph a tree."""
    fixed, pars, count = [], [], [n]

    def build(c):
        if c[0] == 'A':
            return c[1]
        a, b = build(c[1]), build(c[2])
        v = count[0]
        count[0] += 1
        if c[0] == 'T':
            fixed.extend([(v, a), (v, b)])
        else:
            pars.append((v, a, b))
        return v

    for c in seq:
        build(c)
    nv = count[0]
    for choice in itertools.product((1, 2), repeat=len(pars)):
        edges = fixed + [(v, x[ch - 1]) for (v, *x), ch in zip(pars, choice)] + list(m)
        if len(edges) != nv - 1:
            return False
        parent = list(range(nv))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for a, b in edges:
            ra, rb = find(a), find(b)
            if ra == rb:
                return False
            parent[ra] = rb
    return True


def graph_check(nmax):
    """Leaf-partition DR (`G(L, S)` over unions of switching partitions, the formulas' conclusion
    nodes contracted into their components, no block pointed) against `graph_dr`."""
    agree = disagree = 0
    for n in range(2, nmax + 1, 2):
        ms = [(m, link_part(m)) for m in matchings(list(range(n)))]
        for seq in sequents(n):
            sw_unions = [union(x) for x in itertools.product(*[switching_parts(c) for c in seq])]
            for m, lp in ms:
                if all(is_tree(lp, s) for s in sw_unions) == graph_dr(seq, m, n):
                    agree += 1
                else:
                    disagree += 1
    print('unpointed leaf-partition DR = graph DR with conclusion nodes, up to %d leaves: '
          '%d agree, %d disagree' % (nmax, agree, disagree))
    return disagree == 0


def switching_witness_check(nmax):
    """Every switching partition of `C` is a generic witness partition of `C^perp`."""
    ok = True
    count = 0
    for n in range(1, nmax + 1):
        for c in formulas(n):
            count += 1
            if not set(switching_parts(c)) <= set(witnesses(dual(c))):
                ok = False
                print('a switching partition is not in W(C^perp) at', show(c))
    print('switching partitions of C lie in W(C^perp), %d formulas up to %d leaves: %s'
          % (count, nmax, ok))
    return ok


def fmt(p):
    return '{' + ' '.join('[' + ','.join(str(i) for i in range(16) if b >> i & 1) + ']'
                          for b in p) + '}'


def sanity_check(nmax, ddmax):
    ok = True
    proper = []
    dd_eq = 0
    dd_diff = []
    wo_eq = 0
    wo_diff = []
    for n in range(1, nmax + 1):
        universe = partial_partitions(list(range(n)))
        full = (1 << n) - 1
        total = [p for p in universe if sum(p) == full]
        for c in formulas(n):
            sw = switching_parts(c)
            w = set(witnesses(c))
            org = {p for p in total if all(is_tree(s, p) for s in sw)}
            if not w <= org:
                ok = False
                print('W(C) not inside O(C) at', show(c))
            elif w != org:
                proper.append((show(c), len(w), len(org)))
            pt = set(pit(c))
            if not set(sw) <= pt:
                ok = False
                print('a switching partition is not a test partition at', show(c))
            if n <= ddmax:
                if set(orth(sorted(w), universe)) == set(orth(sorted(org), universe)):
                    wo_eq += 1
                else:
                    wo_diff.append(show(c))
                dd = set(orth(orth(sw, universe), universe))
                if dd == pt:
                    dd_eq += 1
                else:
                    dd_diff.append((show(c), sorted(fmt(x) for x in pt - dd),
                                    sorted(fmt(x) for x in dd - pt)))
    print('switching partitions of C lie in PiT(C), and W(C) lies in O(C), up to %d leaves: %s'
          % (nmax, ok))
    print('W(C) is a proper subset of O(C) for %d formulas up to %d leaves; smallest:'
          % (len(proper), nmax), proper[:3])
    print('W(C)^perp = O(C)^perp over partial partitions, up to %d leaves: %d formulas; '
          'differs: %d %s' % (ddmax, wo_eq, len(wo_diff), wo_diff[:3]))
    print('PiT(C) = (switching partitions)^perp^perp up to %d leaves: %d formulas; differs: %d'
          % (ddmax, dd_eq, len(dd_diff)))
    for d in dd_diff[:6]:
        print('  differs at %s: in PiT only %s, in the double orthogonal only %s' % d)
    # The only difference allowed is the literal's empty partition (`empty_gensTestO`).
    only_literal = all(d[0].startswith('X') and d[1] == ['{}'] and not d[2] for d in dd_diff)
    return ok and only_literal and not wo_diff


def lemma_checks(kmax):
    ok, cases = True, 0
    for n in range(2, kmax + 1):
        for c in formulas(n):
            if c[0] != 'T':
                continue
            a, b = c[1], c[2]
            m1s = orth(pit(a), partial_partitions(leaves(a)))
            m2s = orth(pit(b), partial_partitions(leaves(b)))
            for p in pit(c):
                for m1 in m1s:
                    for m2 in m2s:
                        cases += 1
                        if not is_tree(p, union([m1, m2])):
                            ok = False
                            print('tensor closure fails at', show(c), p, m1, m2)
    print('tensor closure, %d cases up to %d leaves: %s' % (cases, kmax, ok))
    return ok


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--max-leaves', type=int, default=6)
    ap.add_argument('--dd-leaves', type=int, default=5)
    ap.add_argument('--lemmas', action='store_true')
    ap.add_argument('--lemma-leaves', type=int, default=5)
    ap.add_argument('--control', action='store_true')
    ap.add_argument('--wide-leaves', type=int, default=0,
                    help='also run the main check at this many leaves, restricted to sequents of '
                         'at least two formulas of at most --wide-formula-leaves leaves each')
    ap.add_argument('--wide-formula-leaves', type=int, default=4)
    args = ap.parse_args()
    good = sanity_check(args.max_leaves, min(args.dd_leaves, args.max_leaves))
    good = switching_witness_check(args.max_leaves) and good
    good = graph_check(min(args.max_leaves, 6)) and good
    correct, fams, failures, incorrect, rejected = main_check(args.max_leaves)
    for item in failures[:20]:
        print('NOT A TREE', item)
    print('soundness: %d DR-correct linkings, %d test families, %d failures'
          % (correct, fams, len(failures)))
    print('converse: %d DR-incorrect linkings, %d fail against a family of switching partitions '
          'that are test partitions' % (incorrect, rejected))
    good = good and not failures and rejected == incorrect
    if args.wide_leaves:
        wc, wf, wfail, wi, wr = main_check(args.wide_leaves, nmin=args.wide_leaves, min_formulas=2,
                                           max_formula_leaves=args.wide_formula_leaves)
        for item in wfail[:20]:
            print('NOT A TREE', item)
        print('wide: %d leaves, at least two formulas of at most %d leaves: %d DR-correct '
              'linkings, %d test families, %d failures; %d DR-incorrect, %d fail against test '
              'partitions' % (args.wide_leaves, args.wide_formula_leaves, wc, wf, len(wfail), wi,
                              wr))
        good = good and not wfail and wr == wi
    if args.lemmas:
        good = lemma_checks(args.lemma_leaves) and good
    if args.control:
        _, cfams, cfail, _, _ = main_check(min(args.max_leaves, 6), every_block=False)
        print('control: weakened generators give %d failing families of %d (expected > 0)'
              % (len(cfail), cfams))
        good = good and len(cfail) > 0
    print('RESULT', 'ok' if good else 'FAILED')
    sys.exit(0 if good else 1)
