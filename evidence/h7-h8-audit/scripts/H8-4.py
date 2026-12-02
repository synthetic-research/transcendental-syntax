"""Blind reproduction of the computations reported in H8-4 (issue #58, comment 7340443853),
end of section H8-4c, "Executed exhaustive finite Python checks".

My reading of the note's definitions (H8-4a, b, c).

H is a finite group; L_h(x) = h x, R_h(x) = x h; f, g automorphisms of H.
* A 2-cell f => g is a table P : H -> H with P R_h = R_h P for every h and
  P L_f(h) = L_g(h) P for every h.
  MY CONVENTION: the displayed equations are read with ordinary function composition (the right
  factor acts first).  The note says "categorical order (... first map first)", but only the
  ordinary reading gives the consequence it states, a f(h) = g(h) a.  Both readings are
  counted.
* "Centralizer recognition among all permutations": a permutation P of the set H commutes with
  every R_h iff P = L_a, a = P(e).  I also test all functions H -> H ("No invertibility premise").
* Vertical composite of a then a' is a'a.  Horizontal composite of b : g => g' after
  a : f => f' has component b g(a) = g'(a) b and action Q g P g^-1 = L_(b g(a)); its source and
  target are g f and g' f'.
* Interchange: for vertically composable (a, a') and (b, b'), (b'b) g(a'a) against
  (b' g'(a')) (b g(a)); one check per pair of vertically composable pairs.
* Centre, and outer classes = automorphisms modulo inner ones (= automorphisms modulo "joined
  by a 2-cell").
* C3: whiskering by the inversion i sends the 2-loop +1 to i(+1).

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-4.py
"""
import itertools
import platform


def cyclic(n):
    return list(range(n)), (lambda a, b: (a + b) % n), 0


def s3():
    el = list(itertools.permutations(range(3)))
    return el, (lambda p, q: tuple(p[q[i]] for i in range(3))), (0, 1, 2)


def analyse(name, elems, mul, e, out):
    n = len(elems)
    idx = {h: i for i, h in enumerate(elems)}
    inv = {a: next(b for b in elems if mul(a, b) == e) for a in elems}
    autos = []
    for img in itertools.permutations(elems):
        f = dict(zip(elems, img))
        if all(f[mul(a, b)] == mul(f[a], f[b]) for a in elems for b in elems):
            autos.append(f)
    key = lambda f: tuple(f[h] for h in elems)
    centre = [a for a in elems if all(mul(a, h) == mul(h, a) for h in elems)]
    L = lambda a: tuple(mul(a, x) for x in elems)
    R = lambda h: tuple(mul(x, h) for x in elems)
    comp = lambda P, Q: tuple(P[idx[Q[i]]] for i in range(n))          # P after Q
    # centraliser recognition
    perms_ok = funcs_ok = True
    n_perm = n_func = 0
    rs = [R(h) for h in elems]
    translations = {L(a) for a in elems}
    for P in itertools.permutations(elems):
        n_perm += 1
        if all(comp(P, r) == comp(r, P) for r in rs) != (P in translations):
            perms_ok = False
    if n <= 6:
        for P in itertools.product(elems, repeat=n):
            n_func += 1
            if all(comp(P, r) == comp(r, P) for r in rs) != (P in translations):
                funcs_ok = False
    # 2-cells: recognised tables for each (f, g), under both readings of the second family
    cells = []
    alt_cells = 0
    second_ok = True
    for f in autos:
        for g in autos:
            for a in elems:
                P = L(a)
                rec = all(comp(P, L(f[h])) == comp(L(g[h]), P) for h in elems)
                nat = all(mul(a, f[h]) == mul(g[h], a) for h in elems)
                if rec != nat:
                    second_ok = False
                if rec:
                    cells.append((key(f), key(g), a))
                alt_cells += all(comp(L(f[h]), P) == comp(P, L(g[h])) for h in elems)   # "first map first"
    by_pair = {}
    for fk, gk, a in cells:
        by_pair.setdefault((fk, gk), []).append(a)
    # outer classes
    cls = {key(f): key(f) for f in autos}
    for fk, gk, _ in cells:
        if cls[fk] != cls[gk]:
            x, y = cls[fk], cls[gk]
            cls = {k: (x if v == y else v) for k, v in cls.items()}
    outer = len(set(cls.values()))
    adict = {key(f): f for f in autos}
    # horizontal source/target and action formulas, all pairs of cells
    nhz = hz_fail = 0
    for fk, f1k, a in cells:
        for gk, g1k, b in cells:
            nhz += 1
            g, g1, f, f1 = adict[gk], adict[g1k], adict[fk], adict[f1k]
            c = mul(b, g[a])
            ok = c == mul(g1[a], b)
            gf = {h: g[f[h]] for h in elems}
            g1f1 = {h: g1[f1[h]] for h in elems}
            ok = ok and all(mul(c, gf[h]) == mul(g1f1[h], c) for h in elems)
            ginv = tuple(next(x for x in elems if g[x] == y) for y in elems)     # the table of g^-1
            gt = key(g)
            ok = ok and comp(comp(comp(L(b), gt), L(a)), ginv) == L(c)
            if not ok:
                hz_fail += 1
    # interchange
    nic = ic_fail = 0
    for f in autos:
        for a in elems:
            for a2 in elems:
                for g in autos:
                    for b in elems:
                        g1 = {h: mul(mul(b, g[h]), inv[b]) for h in elems}
                        for b2 in elems:
                            nic += 1
                            if mul(mul(b2, b), g[mul(a2, a)]) != mul(mul(b2, g1[a2]), mul(b, g[a])):
                                ic_fail += 1
    sizes = sorted(len(v) for v in by_pair.values())
    out.append(f"{name}: automorphisms {len(autos)}; 2-cells {len(cells)} (alternative composition order: {alt_cells}); "
               f"centre {len(centre)}; outer classes {outer}; pairs of automorphisms joined by a 2-cell {len(by_pair)} of {len(autos) ** 2}, "
               f"cells per joined pair {sorted(set(sizes))}")
    out.append(f"   centraliser recognition: permutations tested {n_perm}, holds {perms_ok}; all functions tested {n_func}, holds {funcs_ok}; "
               f"second family iff a f(h) = g(h) a: {second_ok}")
    out.append(f"   horizontal source/target/action formulas: cell pairs {nhz}, failures {hz_fail}; interchange checks {nic}, failures {ic_fail}")
    return dict(autos=len(autos), cells=len(cells), centre=len(centre), outer=outer, nic=nic,
                fails=hz_fail + ic_fail + (not perms_ok) + (not funcs_ok) + (not second_ok),
                joined=len(by_pair), per=sorted(set(sizes)))


def main():
    out = [f"Python {platform.python_version()}", ""]
    r2 = analyse("C2", *cyclic(2), out)
    r3 = analyse("C3", *cyclic(3), out)
    r6 = analyse("S3", *s3(), out)
    out.append("")
    # fixtures of H8-4c
    ident, swap = (0, 1), (1, 0)
    out.append(f"C2 fixture: graph probe (e, s) is {ident[0] == 1} of the identity and {swap[0] == 1} of the swap")
    inv3 = lambda x: (-x) % 3
    out.append(f"C3 fixture: whiskering by inversion sends the translation +1 to the translation +{inv3(1)}; "
               f"the probe (input 0, output 1) is {(0 + 1) % 3 == 1} of +1 and {(0 + inv3(1)) % 3 == 1} of its image")
    out.append("")
    out.append("## Comparison with H8-4 as posted")
    rep = [
        ("automorphisms C2/C3/S3", [1, 2, 6], [r2['autos'], r3['autos'], r6['autos']]),
        ("2-cells", [2, 6, 36], [r2['cells'], r3['cells'], r6['cells']]),
        ("centre sizes", [2, 3, 1], [r2['centre'], r3['centre'], r6['centre']]),
        ("outer class counts", [1, 2, 1], [r2['outer'], r3['outer'], r6['outer']]),
        ("interchange checks", [16, 324, 46656], [r2['nic'], r3['nic'], r6['nic']]),
        ("all checks pass", 0, r2['fails'] + r3['fails'] + r6['fails']),
        ("C3 centre action nontrivial", True, inv3(1) != 1),
        ("C3: 2-cells only between identical automorphisms (H8-4c)", 2, r3['joined']),
        ("S3: any pair of automorphisms joined by exactly one 2-cell (H8-4c)", [36, [1]], [r6['joined'], r6['per']]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
