"""Blind reproduction of the computations reported in H8-5 (issue #58, comment 7340614515),
section H8-5e, "Actual executed regression checks / limitations".

My reading of the note's definitions (H8-5b, c, e).

For a finite group H of order n with identity e, a table is any function P : H -> H (n^n
"ambient tables").
* Regular guards (H8-5b): one forbidden partial assignment (P(e) = a, P(h) = b) for each
  h != e, each a, and each b != a h.  A table is admitted by them iff it matches none.
* Endpoints f, g range over the automorphisms of H.  Unary guards for (f, g): P(e) = a whenever
  a f(h) != g(h) a for some h.  MY CONVENTION for "guards per pair": the regular guards plus the
  unary guards deduplicated by a (the note allows "one per failing (a,h) or deduplicate"); the
  count with one guard per failing (a, h) is also printed.
* A "cell" for (f, g) is a table admitted by the regular and the unary guards.  The comparison
  is with the naturality formula: the admitted tables are exactly the left translations L_a with
  a f(h) = g(h) a for all h.
* Minimal C2 fixture (line 34): B = 1 + 1, T = B x B; patterns are built from sorted variables,
  the unit, inl/inr and pairs; a pattern is admitted iff no instance is (0,0) or (1,1).
* Graph probes: "P(x) = y".  Translations of C2: the identity and the swap.

Extra, not claimed by the note (it says the variable-endpoint constraints are "hand-proved"):
H8-5c's constraints 1-4 on triples (F, G, P) of tables, brute-forced for C2 and C3.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-5.py
"""
import itertools
import platform


def cyclic(n):
    return list(range(n)), (lambda a, b: (a + b) % n), 0


def s3():
    el = list(itertools.permutations(range(3)))
    return el, (lambda p, q: tuple(p[q[i]] for i in range(3))), (0, 1, 2)


def census(name, elems, mul, e, out, full_pairs=True):
    n = len(elems)
    idx = {h: i for i, h in enumerate(elems)}
    autos = []
    for img in itertools.permutations(elems):
        f = dict(zip(elems, img))
        if all(f[mul(a, b)] == mul(f[a], f[b]) for a in elems for b in elems):
            autos.append(f)
    reg_guards = {(a, h, b) for h in elems if h != e for a in elems for b in elems if b != mul(a, h)}
    by_a = {}
    for a, h, b in reg_guards:
        by_a.setdefault(a, []).append((idx[h], b))
    tables = 0
    regular = []
    reg_iff = True
    ie = idx[e]
    for P in itertools.product(elems, repeat=n):
        tables += 1
        hit = any(P[ih] == b for ih, b in by_a.get(P[ie], []))
        is_translation = all(P[idx[h]] == mul(P[ie], h) for h in elems)
        if (not hit) != is_translation:
            reg_iff = False
        if not hit:
            regular.append(P)
    total_cells = 0
    max_guards = max_guards_nodedup = 0
    formula_ok = True
    per_pair = {}
    for fi, f in enumerate(autos):
        for gi, g in enumerate(autos):
            failing_pairs = [(a, h) for a in elems for h in elems if mul(a, f[h]) != mul(g[h], a)]
            failing = {a for a, _ in failing_pairs}
            max_guards = max(max_guards, len(reg_guards) + len(failing))
            max_guards_nodedup = max(max_guards_nodedup, len(reg_guards) + len(failing_pairs))
            # every ambient table: admitted iff no regular guard and no unary guard matches
            admitted = [P for P in regular if P[ie] not in failing]
            natural = [tuple(mul(a, h) for h in elems) for a in elems
                       if all(mul(a, f[h]) == mul(g[h], a) for h in elems)]
            if sorted(admitted, key=repr) != sorted(natural, key=repr):
                formula_ok = False
            per_pair[(fi, gi)] = len(admitted)
            total_cells += len(admitted)
    ident = next(i for i, f in enumerate(autos) if all(f[h] == h for h in elems))
    centre = [a for a in elems if all(mul(a, h) == mul(h, a) for h in elems)]
    mixed_empty = all(v == 0 for (fi, gi), v in per_pair.items() if fi != gi)
    out.append(f"{name}: order {n}; ambient tables {tables}; regular guards {len(reg_guards)} (n(n-1)^2 = {n * (n - 1) ** 2}); "
               f"tables admitted by the regular guards {len(regular)}, and 'admitted iff a left translation' holds for every ambient table: {reg_iff}; "
               f"automorphisms {len(autos)}; endpoint pairs {len(autos) ** 2}; cells in total {total_cells}; "
               f"cells at (id, id) {per_pair[(ident, ident)]} (centre has order {len(centre)}); "
               f"max guards per pair {max_guards} (deduplicated) / {max_guards_nodedup} (one per failing (a, h)); "
               f"admitted = naturality formula for every pair: {formula_ok}; all mixed pairs empty: {mixed_empty}; "
               f"candidate (table, pair) combinations {tables * len(autos) ** 2}")
    return dict(tables=tables, guards=len(reg_guards), regular=len(regular), autos=len(autos), pairs=len(autos) ** 2,
                cells=total_cells, maxg=max_guards, ok=reg_iff and formula_ok, mixed_empty=mixed_empty,
                triples=tables * len(autos) ** 2)


def variable_endpoints(name, elems, mul, e, out):
    """H8-5c's constraints 1-4 on (F, G, P), by brute force over all triples of tables."""
    n = len(elems)
    idx = {h: i for i, h in enumerate(elems)}
    tabs = list(itertools.product(elems, repeat=n))

    def auto_ok(F):      # constraints 1 and 2: injective and multiplicative
        return len(set(F)) == n and all(F[idx[mul(x, y)]] == mul(F[idx[x]], F[idx[y]]) for x in elems for y in elems)
    good_F = [F for F in tabs if auto_ok(F)]
    regular = [P for P in tabs if all(P[idx[h]] == mul(P[idx[e]], h) for h in elems)]   # constraint 3
    admitted = 0
    expected = 0
    for F in tabs:
        for G in tabs:
            for P in tabs:
                ok = (F in good_F) and (G in good_F) and (P in regular) and \
                    all(mul(P[idx[e]], F[idx[h]]) == mul(G[idx[h]], P[idx[e]]) for h in elems)   # constraint 4
                admitted += ok
    for F in good_F:
        for G in good_F:
            expected += sum(1 for a in elems if all(mul(a, F[idx[h]]) == mul(G[idx[h]], a) for h in elems))
    out.append(f"{name}: triples of tables {len(tabs) ** 3}; admitted by constraints 1-4: {admitted}; "
               f"triples (f, g, L_a) with a natural: {expected}")
    return admitted == expected


def minimal_c2(out):
    UNIT, B = ('1',), ('+', ('1',), ('1',))
    T = ('x', B, B)

    def values(s):
        if s == UNIT:
            return ['*']
        if s[0] == '+':
            return [('inl', v) for v in values(s[1])] + [('inr', v) for v in values(s[2])]
        return [(x, y) for x in values(s[1]) for y in values(s[2])]

    def shapes(s):
        res = [('var', s)]
        if s == UNIT:
            res.append(('unit',))
        elif s[0] == '+':
            res += [('inl', p) for p in shapes(s[1])] + [('inr', p) for p in shapes(s[2])]
        else:
            res += [('pair', p, q) for p in shapes(s[1]) for q in shapes(s[2])]
        return res

    def occ(p, acc):
        if p[0] == 'var':
            acc.append(p[1])
        elif p[0] in ('inl', 'inr'):
            occ(p[1], acc)
        elif p[0] == 'pair':
            occ(p[1], acc)
            occ(p[2], acc)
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

    zero, one = ('inl', '*'), ('inr', '*')
    bad = {(zero, zero), (one, one)}
    pats = admitted = 0
    admitted_sets = set()
    generic_rejected = diagonal_rejected = None
    for sh in shapes(T):
        o = occ(sh, [])
        by = {}
        for i, s in enumerate(o):
            by.setdefault(s, []).append(i)
        sorts = list(by)
        for choice in itertools.product(*[rgs(len(by[s])) for s in sorts]):
            names = [None] * len(o)
            for s, rg in zip(sorts, choice):
                for pos, blk in zip(by[s], rg):
                    names[pos] = (s, blk)
            var_list = sorted(set(names), key=repr)
            I = set()
            for vals in itertools.product(*[values(s) for s, _ in var_list]):
                env_by_var = dict(zip(var_list, vals))
                I.add(inst(sh, [env_by_var[nm] for nm in names], [0]))
            pats += 1
            ok = not (I & bad)
            if ok:
                admitted += 1
                admitted_sets.add(frozenset(I))
            if sh == ('pair', ('var', B), ('var', B)):
                if names[0] == names[1]:
                    diagonal_rejected = not ok
                else:
                    generic_rejected = not ok
    sets = sorted(tuple(sorted(('0' if a == zero else '1', '0' if b == zero else '1') for a, b in I)) for I in admitted_sets)
    out.append(f"minimal C2 fixture: patterns at B x B {pats}; admitted {admitted}; their instance sets {sets}; "
               f"generic tuple (v, w) rejected: {generic_rejected}; diagonal (v, v) rejected: {diagonal_rejected}")
    probes = [(x, y) for x in range(2) for y in range(2)]
    ident, swap = (0, 1), (1, 0)
    pos_both = [pr for pr in probes if ident[pr[0]] == pr[1] and swap[pr[0]] == pr[1]]
    neg_both = [pr for pr in probes if ident[pr[0]] != pr[1] and swap[pr[0]] != pr[1]]
    out.append(f"graph probes true of both translations: positive {len(pos_both)}; negative {len(neg_both)}")
    return sets, generic_rejected, diagonal_rejected, len(pos_both), len(neg_both)


def main():
    out = [f"Python {platform.python_version()}", "", "## Table / regularity census"]
    r1 = census("trivial", *cyclic(1), out)
    r2 = census("C2", *cyclic(2), out)
    r3 = census("C3", *cyclic(3), out)
    r6 = census("S3", *s3(), out)
    out.append("")
    out.append("## Minimal C2 fixture")
    mc = minimal_c2(out)
    out.append("")
    out.append("## Extra (not claimed as run by the note): variable endpoints, H8-5c")
    ve = [variable_endpoints("C2", *cyclic(2), out), variable_endpoints("C3", *cyclic(3), out)]
    out.append("")
    out.append("## Comparison with H8-5 as posted")
    rep = [
        ("C2: ambient tables, regular guards, admitted cells", [4, 2, 2], [r2['tables'], r2['guards'], r2['cells']]),
        ("C3: tables, regular guards, endpoint pairs, cells, max guards per pair", [27, 12, 4, 6, 15],
         [r3['tables'], r3['guards'], r3['pairs'], r3['cells'], r3['maxg']]),
        ("C3: mixed endpoints empty", True, r3['mixed_empty']),
        ("S3: tables, regular guards, endpoint pairs, cells, max guards per pair", [46656, 150, 36, 36, 155],
         [r6['tables'], r6['guards'], r6['pairs'], r6['cells'], r6['maxg']]),
        ("S3 candidate triples", 1679616, r6['triples']),
        ("admitted tables agree with the naturality formula; regularity on all ambient tables", True,
         all(r['ok'] for r in (r1, r2, r3, r6))),
        ("minimal C2 fixture: identity (0,1) and swap (1,0) admitted", [(('0', '1'),), (('1', '0'),)], mc[0]),
        ("generic tuple and diagonal rejected", [True, True], [mc[1], mc[2]]),
        ("no positive / no negative graph probe true of both translations", [0, 0], [mc[3], mc[4]]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    out.append(f"extra: variable-endpoint constraints admit exactly the triples (f, g, L_a) for C2 and C3: {ve}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
