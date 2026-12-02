"""Blind reproduction of the computations reported in H8-6 (issue #58, comment 7340782341),
section "Executed checks and correction of evidence".

My reading of the note's definitions.

Replay of H8-5 (the details are in scripts/H8-5.py): for H in {trivial, C2, C3, S3},
* automorphisms of H;
* regular guards: forbidden (P(e) = a, P(h) = b) for h != e and b != a h;
* regular tables: tables P : H -> H matched by no regular guard;
* total cells: over all pairs (f, g) of automorphisms, the regular tables L_a with
  a f(h) = g(h) a for all h ("endpoint comparison").

H8-6c: G = B^2 C2; P(G) has one object, square 1-cells alpha in C2, and a 2-cell alpha => beta
is a pair (xi, zeta) with xi + alpha = beta + zeta.
* Vertical composition adds (xi, zeta) componentwise; horizontal composition adds the squares
  and the pairs.  "Closure" = the composite of enumerated cells is an enumerated cell with the
  right source and target.
* The motive C sends (xi, zeta) to xi - zeta ("additive 2-action": additive under both
  compositions, zero on the diagonal r(xi) = (xi, xi)).
* Lift: 2-cells out of the square 0 with boundary (xi, zeta) = (0, 1); in the strict-square
  version only alpha = 0 exists.
* Section actions: t = (t_0, t_1) with t_0 = 0 ("normalised": two candidates); valid iff
  t_(alpha+beta) = t_alpha + t_beta and t_beta = t_alpha + (xi - zeta) for every 2-cell.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-6.py
"""
import itertools
import platform


def cyclic(n):
    return list(range(n)), (lambda a, b: (a + b) % n), 0


def s3():
    el = list(itertools.permutations(range(3)))
    return el, (lambda p, q: tuple(p[q[i]] for i in range(3))), (0, 1, 2)


def census(elems, mul, e):
    n = len(elems)
    idx = {h: i for i, h in enumerate(elems)}
    autos = []
    for img in itertools.permutations(elems):
        f = dict(zip(elems, img))
        if all(f[mul(a, b)] == mul(f[a], f[b]) for a in elems for b in elems):
            autos.append(f)
    guards = [(a, h, b) for h in elems if h != e for a in elems for b in elems if b != mul(a, h)]
    regular = [P for P in itertools.product(elems, repeat=n)
               if not any(P[idx[e]] == a and P[idx[h]] == b for a, h, b in guards)]
    cells = 0
    for f in autos:
        for g in autos:
            cells += sum(1 for P in regular if all(mul(P[idx[e]], f[h]) == mul(g[h], P[idx[e]]) for h in elems))
    return len(autos), len(guards), len(regular), cells


def main():
    out = [f"Python {platform.python_version()}", "", "## Replay of the H8-5 census"]
    groups = [("trivial", cyclic(1)), ("C2", cyclic(2)), ("C3", cyclic(3)), ("S3", s3())]
    cen = []
    for name, (el, mul, e) in groups:
        c = census(el, mul, e)
        cen.append(c)
        out.append(f"{name}: automorphisms {c[0]}; regular guards {c[1]}; regular tables {c[2]}; total cells {c[3]}")

    out.append("")
    out.append("## P(B^2 C2)")
    cells = [(al, xi, ze) for al in range(2) for xi in range(2) for ze in range(2)]
    tgt = lambda c: (c[0] + c[1] - c[2]) % 2
    cset = set(cells)
    w = lambda c: (c[1] - c[2]) % 2
    nv = nh = bad = 0
    for c1 in cells:
        for c2 in cells:
            if c2[0] == tgt(c1):                                 # vertical: c1 then c2
                nv += 1
                comp = (c1[0], (c1[1] + c2[1]) % 2, (c1[2] + c2[2]) % 2)
                if comp not in cset or tgt(comp) != tgt(c2) or w(comp) != (w(c1) + w(c2)) % 2:
                    bad += 1
            nh += 1                                              # horizontal: any two cells
            comp = ((c1[0] + c2[0]) % 2, (c1[1] + c2[1]) % 2, (c1[2] + c2[2]) % 2)
            if comp not in cset or tgt(comp) != (tgt(c1) + tgt(c2)) % 2 or w(comp) != (w(c1) + w(c2)) % 2:
                bad += 1
    diag_zero = all(w((al, xi, xi)) == 0 for al in range(2) for xi in range(2))
    out.append(f"2-cells {len(cells)}; vertical composites checked {nv}; horizontal composites checked {nh}; "
               f"closure or additivity failures {bad}; the 2-action vanishes on the diagonal: {diag_zero}")
    lifts = [c for c in cells if c[0] == 0 and (c[1], c[2]) == (0, 1)]
    strict = [c for c in lifts if tgt(c) == 0]
    out.append(f"lifts of the endpoint 2-cell (0,1) from the square 0: {len(lifts)}, with target {[tgt(c) for c in lifts]}; "
               f"in the strict-square version: {len(strict)}")
    cands = [(0, t1) for t1 in range(2)]
    good = [t for t in cands
            if all(t[(a + b) % 2] == (t[a] + t[b]) % 2 for a in range(2) for b in range(2))
            and all(t[tgt(c)] == (t[c[0]] + w(c)) % 2 for c in cells)]
    out.append(f"candidate normalised section actions {len(cands)}; valid {good}")

    out.append("")
    out.append("## Comparison with H8-6 as posted")
    rep = [
        ("automorphisms (trivial, C2, C3, S3)", [1, 1, 2, 6], [c[0] for c in cen]),
        ("regular guards", [0, 2, 12, 150], [c[1] for c in cen]),
        ("regular tables", [1, 2, 3, 6], [c[2] for c in cen]),
        ("total cells", [1, 2, 6, 36], [c[3] for c in cen]),
        ("P(B^2 C2) 2-cells", 8, len(cells)),
        ("vertical/horizontal closure and additive 2-action hold", 0, bad),
        ("unique lift of (0,1) from 0", 1, len(lifts)),
        ("both candidate section actions enumerated; unique valid one", [2, [(0, 1)]], [len(cands), good]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
