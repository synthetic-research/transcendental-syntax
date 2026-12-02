"""Blind reproduction of the computations reported in H8-11 (issue #58, comment 7341506716),
section "Actual execution and next gate".

My reading of the note's definitions (H8-11a, b, e, f).

Fixture 1 (H8-11e, first paragraph): V = B^2 C3, fibre BC3, theta |-> eps*theta, W = BS3.
* H: objects = strict functors BC3 -> BS3 = homomorphisms q : C3 -> S3; 1-cells m : q => r =
  elements m of S3 with r(h) m = m q(h) for all h; W is locally discrete, so no modifications
  beyond identities.
* U: objects q; 1-cells m (the base 1-cell is the identity); a 2-cell over theta from m to n
  exists (uniquely) iff m = n H(theta)_q, with H(theta)_q = q(j_theta), j_theta = -eps*theta
  (H8-11a).  So a "U cell" is a pair (m, theta), with target n = m q(eps*theta).
* Vertical closure: for composable (m, theta), (n, theta'), the pair (m, theta + theta') has the
  second cell's target.  Horizontal closure: for m : q => r and l : r => t with cells over
  theta, phi, the pair (l m, phi + theta) has target (target of l)(target of m).
* Evaluation (H8-11b): the arrow ((id, m), h) goes to r(h) m; for a 2-cell from ((id, m), h) to
  ((id, n), k) (h = k + eps*theta) the two evaluated arrows must be equal (W has only identity
  2-cells).
* Decoder: S3 on three letters plus a fixed fourth value; the fibre at q is Fix(im q).
  THE NOTE DOES NOT SAY WHAT A "DECODER TRANSPORT COMPARISON" IS.  I count two candidate
  decompositions and report both.
* Global names: q with H(theta)_q the identity for every theta.

Fixture 2 (H8-11f): compositor c(g, h) = a*g*h on C2; "8 triples" = the cocycle law on all
(g, h, k); trivialisations = normalised cochains b with c(g, h) = b(g) + b(h) - b(g + h).

Fixture 3 (H8-11e, second paragraph): V = W = B^2 C2, fibre BC2, theta |-> eps*theta.
H has one object, one 1-cell and the modifications lambda in C2; U's 2-cells are (theta, lambda).
The total of E' over U has arrows h in C2 and 2-cells (h, theta, lambda) with target
h - eps*theta; e sends a cell to lambda.  The name n_r sends theta to (theta, r*theta).

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-11.py
"""
import itertools
import platform

S3 = list(itertools.permutations(range(3)))
ID = (0, 1, 2)


def mul(p, q):
    """p after q."""
    return tuple(p[q[i]] for i in range(3))


def inv(p):
    r = [0] * 3
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def main():
    out = [f"Python {platform.python_version()}", "", "## Fixture 1: V = B^2 C3, fibre BC3, W = BS3"]
    # homomorphisms C3 -> S3, as tuples (q(0), q(1), q(2))
    homs = []
    for g in S3:
        q = (ID, g, mul(g, g))
        if all(mul(q[a], q[b]) == q[(a + b) % 3] for a in range(3) for b in range(3)):
            homs.append(q)
    trans = [(qi, ri, m) for qi, q in enumerate(homs) for ri, r in enumerate(homs) for m in S3
             if all(mul(r[h], m) == mul(m, q[h]) for h in range(3))]
    out.append(f"functors (homomorphisms C3 -> S3): {len(homs)}; natural transformations: {len(trans)}")
    # isomorphism classes of functors (objects of H joined by a transformation)
    cls = list(range(len(homs)))
    for qi, ri, _ in trans:
        if cls[qi] != cls[ri]:
            a, b = cls[qi], cls[ri]
            cls = [a if x == b else x for x in cls]
    out.append(f"isomorphism classes of functors: {len(set(cls))}; transformations by (source, target): "
               f"{sorted({(qi, ri): sum(1 for t in trans if t[:2] == (qi, ri)) for qi, ri, _ in trans}.items())}")
    fix = [sum(1 for x in range(3) if all(q[h][x] == x for h in range(3))) + 1 for q in homs]
    out.append(f"fibre sizes Fix(im q) on three letters plus one fixed value: {fix}")
    per_eps = {}
    for eps in (0, 1):
        def target(cell):
            (qi, ri, m), th = cell
            return (qi, ri, mul(m, homs[qi][(eps * th) % 3]))
        tset = set(trans)
        cells = [(t, th) for t in trans for th in range(3)]
        assert all(target(c) in tset for c in cells)
        from_obj = {}
        for t in trans:
            from_obj.setdefault(t[0], []).append(t)
        nv = nvf = nh = nhf = 0
        for (m, th) in cells:
            n = target((m, th))
            for th2 in range(3):
                nv += 1
                if target((m, (th + th2) % 3)) != target((n, th2)):
                    nvf += 1
            for l in from_obj[m[1]]:
                for ph in range(3):
                    nh += 1
                    lm = (m[0], l[1], mul(l[2], m[2]))
                    assert lm in tset
                    l2 = target((l, ph))
                    want = (m[0], l[1], mul(l2[2], n[2]))
                    if target((lm, (ph + th) % 3)) != want:
                        nhf += 1
        ne = nef = 0
        for (m, th) in cells:
            n = target((m, th))
            r = homs[m[1]]
            for h in range(3):
                k = (h - eps * th) % 3
                ne += 1
                if mul(r[h], m[2]) != mul(r[k], n[2]):
                    nef += 1
        # decoder transport: two candidate readings
        pts = [0, 1, 2, 3]
        act = lambda s, x: x if x == 3 else s[x]
        fixed = lambda q, x: all(act(q[h], x) == x for h in range(3))
        a_transport = a_fail = 0   # m carries Fix(q) into Fix(r)
        for (qi, ri, m) in trans:
            for x in pts:
                if fixed(homs[qi], x):
                    a_transport += 1
                    if not fixed(homs[ri], act(m, x)):
                        a_fail += 1
        b_agree = b_fail = 0       # 2-cell-related m, n agree on fixed values
        for (m, th) in cells:
            n = target((m, th))
            for x in pts:
                if fixed(homs[m[0]], x):
                    b_agree += 1
                    if act(m[2], x) != act(n[2], x):
                        b_fail += 1
        c_all = c_fail = 0         # every m, every point, both directions of "x fixed iff m x fixed"
        for (qi, ri, m) in trans:
            for x in pts:
                for direction in (0, 1):
                    c_all += 1
                    lhs, rhs = fixed(homs[qi], x), fixed(homs[ri], act(m, x))
                    if (direction == 0 and lhs and not rhs) or (direction == 1 and rhs and not lhs):
                        c_fail += 1
        names = sum(1 for q in homs if all(q[(-eps * th) % 3] == ID for th in range(3)))
        per_eps[eps] = dict(cells=len(cells), nv=nv, nh=nh, ne=ne, names=names,
                            dec_a=a_transport, dec_b=b_agree, dec_c=c_all,
                            fails=nvf + nhf + nef + a_fail + b_fail + c_fail)
        out.append(f"eps = {eps}: U 1-cells {len(trans)}; U cells {len(cells)}; vertical closure {nv} (failures {nvf}); "
                   f"horizontal closure {nh} (failures {nhf}); evaluation comparisons {ne} (failures {nef}); global names {names}")
        out.append(f"   decoder transport, candidate readings: (A) m carries Fix(q) into Fix(r): {a_transport}; "
                   f"(B) 2-cell-related m, n agree on Fix(q): {b_agree}; A + B = {a_transport + b_agree}; "
                   f"(C) 18 transformations x 4 points x 2 directions = {c_all}; failures {a_fail + b_fail + c_fail}")
    out.append("")
    out.append("## Fixture 2: weak cocycle on C2")
    triv = []
    ntriples = 0
    for a in (0, 1):
        c = lambda g, h, a=a: (a * g * h) % 2
        n = 0
        for g, h, k in itertools.product(range(2), repeat=3):
            n += 1
            assert (c(h, k) + c(g, (h + k) % 2) - c(g, h) - c((g + h) % 2, k)) % 2 == 0
        ntriples = n
        cnt = 0
        for b1 in (0, 1):
            b = (0, b1)
            if all(c(g, h) == (b[g] + b[h] - b[(g + h) % 2]) % 2 for g in range(2) for h in range(2)):
                cnt += 1
        triv.append(cnt)
    out.append(f"cocycle law on {ntriples} triples holds for a = 0 and a = 1; candidate normalised cochains 2; "
               f"trivialisations: a = 0: {triv[0]}; a = 1: {triv[1]}")
    out.append("")
    out.append("## Fixture 3: V = W = B^2 C2, fibre BC2")
    f3 = {}
    for eps in (0, 1):
        cells = [(h, th, lam) for h in range(2) for th in range(2) for lam in range(2)]
        tgt = lambda c: (c[0] - eps * c[1]) % 2
        for r in (0, 1):
            nh = fails = 0
            for c1 in cells:
                for c2 in cells:
                    nh += 1
                    comp = ((c1[0] + c2[0]) % 2, (c1[1] + c2[1]) % 2, (c1[2] + c2[2]) % 2)
                    if tgt(comp) != (tgt(c1) + tgt(c2)) % 2:
                        fails += 1
                    if comp[2] != (c1[2] + c2[2]) % 2:      # e is additive
                        fails += 1
            # the name n_r : theta -> (theta, r*theta) and beta_r = e n_r+ on the base-labelled cells
            base = [(h, th) for h in range(2) for th in range(2)]
            add_ok = all((r * ((t1 + t2) % 2)) % 2 == (r * t1 + r * t2) % 2 for (_, t1) in base for (_, t2) in base)
            in_total = all((h, th, (r * th) % 2) in cells for (h, th) in base)
            f3[(eps, r)] = (len(cells), nh, fails, add_ok and in_total)
            out.append(f"(eps, r) = ({eps}, {r}): total cells {len(cells)}; horizontal closure comparisons {nh} (failures {fails}); "
                       f"name action theta -> r*theta additive and landing in the total: {add_ok and in_total}")
    out.append("")
    out.append("## Comparison with H8-11 as posted")
    rep = [
        ("functors C3 -> S3", 3, len(homs)),
        ("transformations", 18, len(trans)),
        ("U cells per eps", [54, 54], [per_eps[0]['cells'], per_eps[1]['cells']]),
        ("vertical closure per eps", [162, 162], [per_eps[0]['nv'], per_eps[1]['nv']]),
        ("horizontal closure per eps", [972, 972], [per_eps[0]['nh'], per_eps[1]['nh']]),
        ("evaluation comparisons per eps", [162, 162], [per_eps[0]['ne'], per_eps[1]['ne']]),
        ("decoder transport comparisons per eps (reading A + B)", [144, 144],
         [per_eps[0]['dec_a'] + per_eps[0]['dec_b'], per_eps[1]['dec_a'] + per_eps[1]['dec_b']]),
        ("decoder transport comparisons per eps (reading C)", [144, 144], [per_eps[0]['dec_c'], per_eps[1]['dec_c']]),
        ("global names, eps = 0 vs 1", [3, 1], [per_eps[0]['names'], per_eps[1]['names']]),
        ("fibre sizes", [4, 1, 1], sorted(fix, reverse=True)),
        ("weak cocycle triples", 8, ntriples),
        ("trivialisations trivial / nontrivial", [2, 0], triv),
        ("higher C2 fixture: total cells per (eps, r)", [8] * 4, [f3[k][0] for k in sorted(f3)]),
        ("higher C2 fixture: horizontal closure comparisons per (eps, r)", [64] * 4, [f3[k][1] for k in sorted(f3)]),
        ("all assertions pass", 0, per_eps[0]['fails'] + per_eps[1]['fails'] + sum(f3[k][2] for k in f3)),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
