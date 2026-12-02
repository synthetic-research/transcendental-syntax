"""Blind reproduction of the computations reported in H8-7 (issue #58, comment 7340899342),
section "Executed verification and next gate".

My reading of the note's definitions (H8-7a, b, f, g).

* Objects (A, S): A the two-value ambient {0, 1}, S any of its four subsets.  A morphism
  (A, S) -> (A, T) is a total Boolean table f : 2 -> 2 with f(S) inside T, modulo f ~_S g iff f
  and g agree on S.  A "compositional congruence comparison" is one tuple
  (S, T, U, f, f', g, g') with f ~_S f' and g ~_T g'; the check is g f ~_S g' f'.
* Hom-cardinality: the number of ~_S classes from S to T is |T|^|S| (0^0 = 1).
* "No fixed ambient representative of empty -> Boolean under swap": no total table f with
  swap . f = f (H8-7b; the note's E has ambient 1, the executed check says "two-value ambient";
  I test both ambients).
* Total of A_eps over B^2 C2 (H8-7f): one object; 1-cells a in C2; a 2-cell a => b labelled
  theta iff a = b + eps*theta.  Vertical composition adds labels; horizontal composition adds
  1-cells and labels.  pi_1 = 1-cells modulo 2-cells; pi_2 = 2-cells from the identity 1-cell
  to itself.
* Endpoint fibre (H8-7g): P(B^2 C2) has 1-cells alpha in C2 and 2-cells (xi, zeta) from alpha
  to alpha + xi - zeta; the fibre of the endpoint map over a pair of points keeps the cells
  with xi = zeta = 0.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-7.py
"""
import itertools
import platform


def main():
    out = [f"Python {platform.python_version()}", "", "## Restricted quotient on the two-value ambient"]
    pts = (0, 1)
    subsets = [frozenset(s) for s in ([], [0], [1], [0, 1])]
    tables = list(itertools.product(pts, repeat=2))
    valid = lambda f, S, T: all(f[x] in T for x in S)
    eq = lambda f, g, S: all(f[x] == g[x] for x in S)
    comp = lambda g, f: tuple(g[f[x]] for x in pts)
    n = fails = 0
    card_ok = True
    cards = {}
    for S in subsets:
        for T in subsets:
            homs = [f for f in tables if valid(f, S, T)]
            classes = {tuple(f[x] for x in sorted(S)) for f in homs}
            cards[(len(S), len(T))] = len(classes)
            if len(classes) != len(T) ** len(S):
                card_ok = False
            for U in subsets:
                homs2 = [g for g in tables if valid(g, T, U)]
                for f in homs:
                    for f2 in homs:
                        if eq(f, f2, S):
                            for g in homs2:
                                for g2 in homs2:
                                    if eq(g, g2, T):
                                        n += 1
                                        if not valid(comp(g, f), S, U) or not eq(comp(g, f), comp(g2, f2), S):
                                            fails += 1
    out.append(f"subsets {len(subsets)}; total Boolean tables {len(tables)}; congruence comparisons {n} (failures {fails})")
    out.append(f"classes by (|S|, |T|): {sorted(cards.items())}; equal to |T|^|S| everywhere: {card_ok}")
    swap = (1, 0)
    fixed2 = [f for f in tables if comp(swap, f) == f]
    fixed1 = [y for y in pts if swap[y] == y]      # ambient 1: a total function from a singleton is one value
    out.append(f"ambient representatives fixed by the swap: two-value source {len(fixed2)}; one-value source {len(fixed1)}; "
               f"restricted arrows empty -> full Boolean: {cards[(0, 2)]}")

    out.append("")
    out.append("## Totals of A_eps over B^2 C2")
    tot = {}
    for eps in (0, 1):
        cells = [(a, th) for a in range(2) for th in range(2)]
        tgt = lambda c, eps=eps: (c[0] - eps * c[1]) % 2
        nv = nh = bad = 0
        for c1 in cells:
            for c2 in cells:
                if c2[0] == tgt(c1):
                    nv += 1
                    if tgt((c1[0], (c1[1] + c2[1]) % 2)) != tgt(c2):
                        bad += 1
                nh += 1
                if tgt(((c1[0] + c2[0]) % 2, (c1[1] + c2[1]) % 2)) != (tgt(c1) + tgt(c2)) % 2:
                    bad += 1
        comp1 = {0: 0, 1: 1}
        for c in cells:
            a, b = comp1[c[0]], comp1[tgt(c)]
            if a != b:
                comp1 = {k: (a if v == b else v) for k, v in comp1.items()}
        between = {(a, b): sum(1 for c in cells if c[0] == a and tgt(c) == b) for a in range(2) for b in range(2)}
        tot[eps] = (len(cells), nv, nh, bad, len(set(comp1.values())), between[(0, 0)])
        out.append(f"eps = {eps}: 2-cells {len(cells)}; 2-cells by (source, target) {sorted(between.items())}; "
                   f"vertical closure checks {nv}, horizontal {nh}, failures {bad}; "
                   f"pi_1 order {tot[eps][4]}, pi_2 order {tot[eps][5]}")

    out.append("")
    out.append("## Endpoint fibre of P(B^2 C2)")
    cells = [(al, xi, ze) for al in range(2) for xi in range(2) for ze in range(2)]
    fibre = [c for c in cells if c[1] == 0 and c[2] == 0]
    ones = sorted({c[0] for c in fibre})
    only_id = all((c[0] + c[1] - c[2]) % 2 == c[0] for c in fibre) and len(fibre) == len(ones)
    out.append(f"1-cells {len(ones)}; 2-cells in the fibre {len(fibre)}; all of them identities: {only_id}")

    out.append("")
    out.append("## Comparison with H8-7 as posted")
    rep = [
        ("subsets of the two-value ambient", 4, len(subsets)),
        ("compositional congruence comparisons", 2040, n),
        ("congruence holds", 0, fails),
        ("hom-cardinality formula |T|^|S| (incl. empty)", True, card_ok),
        ("no fixed ambient representative under swap", 0, len(fixed2) + len(fixed1)),
        ("each total has 4 2-cells", [4, 4], [tot[0][0], tot[1][0]]),
        ("pi_1/pi_2 orders", [(2, 2), (1, 1)], [tot[0][4:6], tot[1][4:6]]),
        ("closure holds", 0, tot[0][3] + tot[1][3]),
        ("endpoint fibre: two 1-cells, only identity 2-cells", [2, True], [len(ones), only_id]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
