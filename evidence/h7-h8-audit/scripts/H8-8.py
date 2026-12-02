"""Blind reproduction of the computations reported in H8-8 (issue #58, comment 7341062699),
section H8-8f, "Actual container Python this turn".

My reading of the note's definitions (H8-8b, d; H8-7; H8-6c).

Fixture (H8-8d): Gamma = B^2 C_n, A_e with fibre BC_n, identity 1-action, theta |-> e*theta;
B constant BC_m (or BS3).  The Pi fibre is Fun(BC_n, target): its objects are homomorphisms r.
The induced 2-action at r is P(theta)_r = r(j), j = -e*theta (H8-8b's j = A(v^-1)(A(theta)^-1);
B(q) = id for constant B).
* "Additivity check" = P(theta + theta')_r = P(theta)_r P(theta')_r, one per (r, theta, theta').
* "Global homs" = r with P(theta)_r the identity for all theta.  Independent count (the note's
  "independent check"): homomorphisms that are constant on base-2-related 1-cells of the total.
* For the target S3: "modifications" = natural isomorphisms between homomorphisms (conjugators
  m with m q(h) = r(h) m); "naturality" = P(theta)_r m = m P(theta)_q, one per (m, theta).
  THE NOTE GIVES ONLY THE TOTAL "81 naturality/additivity checks"; my split is 54 + 27.

Rerun of H8-7 (my reading; the details are in scripts/H8-7.py):
* objects (A, S) with A the two-value ambient and S any of its 4 subsets; a morphism S -> T is
  a total table f : 2 -> 2 with f(S) inside T, modulo agreement on S.  A "congruence
  comparison" = one (S, T, U, f, f', g, g') with f ~_S f' and g ~_T g': check g f ~_S g' f'.
* the comprehension totals of B^2 C2 with fibre BC2: 1-cells a in C2; 2-cells (a, theta) with
  target a - e*theta.  pi_1 = 1-cells modulo 2-cells; pi_2 = 2-cells from the identity 1-cell
  to itself.
Rerun of H8-6: P(B^2 C2): 1-cells alpha in C2; 2-cells (alpha, xi, zeta) with target
alpha + xi - zeta; sections t with t_0 = 0, t additive, t_beta = t_alpha + w(xi, zeta) for each
2-cell, where the motive's 2-action is w = xi - zeta or w = 0.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-8.py
"""
import itertools
import platform

S3 = list(itertools.permutations(range(3)))
ID3 = (0, 1, 2)


def smul(p, q):
    return tuple(p[q[i]] for i in range(3))


def cyclic_case(n, m, out):
    homs = [r for r in itertools.product(range(m), repeat=n)
            if r[0] == 0 and all(r[(a + b) % n] == (r[a] + r[b]) % m for a in range(n) for b in range(n))]
    res = {}
    for e in (0, 1):
        P = lambda r, th: r[(-e * th) % n]
        checks = fails = 0
        for r in homs:
            for t1 in range(n):
                for t2 in range(n):
                    checks += 1
                    if P(r, (t1 + t2) % n) != (P(r, t1) + P(r, t2)) % m:
                        fails += 1
        glob = [r for r in homs if all(P(r, th) == 0 for th in range(n))]
        # independent: strict functors to BC_m killing base-2-related 1-cells (h ~ h - e*theta)
        indep = [r for r in homs if all(r[h] == r[(h - e * th) % n] for h in range(n) for th in range(n))]
        res[e] = (checks, fails, len(glob), len(indep))
    out.append(f"C{n} -> C{m}: homs {len(homs)}; additivity checks per e {res[0][0]} (failures {res[0][1] + res[1][1]}); "
               f"global homs e = 0: {res[0][2]}, e = 1: {res[1][2]}; independent count {res[0][3]}, {res[1][3]}")
    return len(homs), res


def s3_case(out):
    homs = []
    for g in S3:
        q = (ID3, g, smul(g, g))
        if all(smul(q[a], q[b]) == q[(a + b) % 3] for a in range(3) for b in range(3)):
            homs.append(q)
    mods = [(qi, ri, m) for qi, q in enumerate(homs) for ri, r in enumerate(homs) for m in S3
            if all(smul(m, q[h]) == smul(r[h], m) for h in range(3))]
    res = {}
    for e in (0, 1):
        P = lambda q, th: q[(-e * th) % 3]
        nat = natf = add = addf = 0
        for (qi, ri, m) in mods:
            for th in range(3):
                nat += 1
                if smul(P(homs[ri], th), m) != smul(m, P(homs[qi], th)):
                    natf += 1
        for q in homs:
            for t1 in range(3):
                for t2 in range(3):
                    add += 1
                    if P(q, (t1 + t2) % 3) != smul(P(q, t1), P(q, t2)):
                        addf += 1
        glob = sum(1 for q in homs if all(P(q, th) == ID3 for th in range(3)))
        res[e] = (nat, add, natf + addf, glob)
    out.append(f"C3 -> S3: homs {len(homs)}; modifications {len(mods)}; per e: naturality checks {res[0][0]}, additivity checks {res[0][1]}, "
               f"total {res[0][0] + res[0][1]} (failures {res[0][2] + res[1][2]}); global homs e = 0: {res[0][3]}, e = 1: {res[1][3]}")
    return len(homs), len(mods), res


def h87(out):
    pts = (0, 1)
    subsets = [frozenset(s) for s in ([], [0], [1], [0, 1])]
    tables = list(itertools.product(pts, repeat=2))
    valid = lambda f, S, T: all(f[x] in T for x in S)
    eq = lambda f, g, S: all(f[x] == g[x] for x in S)
    comp = lambda g, f: tuple(g[f[x]] for x in pts)
    n = fails = 0
    card_ok = True
    for S in subsets:
        for T in subsets:
            homs = [f for f in tables if valid(f, S, T)]
            classes = {tuple(f[x] for x in sorted(S)) for f in homs}
            if len(classes) != len(T) ** len(S):
                card_ok = False
            for U in subsets:
                homs2 = [g for g in tables if valid(g, T, U)]
                for f in homs:
                    for f2 in homs:
                        if not eq(f, f2, S):
                            continue
                        for g in homs2:
                            for g2 in homs2:
                                if not eq(g, g2, T):
                                    continue
                                n += 1
                                if not eq(comp(g, f), comp(g2, f2), S):
                                    fails += 1
    swap = (1, 0)
    fixed_reps = [f for f in tables if comp(swap, f) == f]
    out.append(f"H8-7 rerun: congruence comparisons {n} (failures {fails}); hom-cardinality |T|^|S| holds: {card_ok}; "
               f"ambient tables fixed by the swap: {len(fixed_reps)}")
    tot = {}
    for e in (0, 1):
        cells = [(a, th) for a in range(2) for th in range(2)]
        tgt = lambda c, e=e: (c[0] - e * c[1]) % 2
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
        pi1 = len(set(comp1.values()))
        pi2 = sum(1 for c in cells if c[0] == 0 and tgt(c) == 0)
        tot[e] = (len(cells), nv, nh, bad, pi1, pi2)
        out.append(f"   total of A_{e}: 2-cells {len(cells)}; vertical closure checks {nv}; horizontal closure checks {nh}; "
                   f"failures {bad}; (pi_1, pi_2) orders ({pi1}, {pi2})")
    return n, fails, card_ok, len(fixed_reps), tot


def h86(out):
    cells = [(al, xi, ze) for al in range(2) for xi in range(2) for ze in range(2)]
    tgt = lambda c: (c[0] + c[1] - c[2]) % 2
    lifts = [c for c in cells if c[0] == 0 and (c[1], c[2]) == (0, 1)]
    strict_lifts = [c for c in lifts if tgt(c) == 0]
    sections = {}
    for name, w in (("xi - zeta", lambda c: (c[1] - c[2]) % 2), ("zero", lambda c: 0)):
        good = []
        for t1 in range(2):
            t = (0, t1)
            if all(t[(a + b) % 2] == (t[a] + t[b]) % 2 for a in range(2) for b in range(2)) and \
               all(t[tgt(c)] == (t[c[0]] + w(c)) % 2 for c in cells):
                good.append(t)
        sections[name] = good
    out.append(f"H8-6 rerun: path 2-cells {len(cells)}; lifts of the endpoint 2-cell (0,1) from the square 0: "
               f"{[(c, 'to', tgt(c)) for c in lifts]}; lifts in the strict-square version: {len(strict_lifts)}; "
               f"normalised sections for the 2-action xi - zeta: {sections['xi - zeta']}; for the zero 2-action: {sections['zero']}")
    return len(cells), lifts, [tgt(c) for c in lifts], sections


def main():
    out = [f"Python {platform.python_version()}", "", "## Cyclic sources and targets"]
    cyc = [cyclic_case(n, m, out) for n, m in ((2, 2), (2, 3), (3, 2), (3, 3))]
    s3 = s3_case(out)
    out.append("")
    out.append("## Reruns")
    r87 = h87(out)
    r86 = h86(out)
    out.append("")
    out.append("## Comparison with H8-8 as posted")
    rep = [
        ("additivity checks per e (C2->C2, C2->C3, C3->C2, C3->C3)", [8, 4, 9, 27], [c[1][0][0] for c in cyc]),
        ("global hom counts at e = 0", [2, 1, 1, 3], [c[1][0][2] for c in cyc]),
        ("global hom counts at e = 1", [1, 1, 1, 1], [c[1][1][2] for c in cyc]),
        ("C3 -> S3 homs, modifications", [3, 18], [s3[0], s3[1]]),
        ("C3 -> S3 naturality/additivity checks per e (my split 54 + 27)", 81, s3[2][0][0] + s3[2][0][1]),
        ("C3 -> S3 global count e = 0, e = 1", [3, 1], [s3[2][0][3], s3[2][1][3]]),
        ("H8-7's restriction-congruence comparisons", 2040, r87[0]),
        ("comprehension totals: 2-cells each", [4, 4], [r87[4][0][0], r87[4][1][0]]),
        ("vertical / horizontal closure checks", [8, 16], [r87[4][0][1], r87[4][0][2]]),
        ("pi orders e = 0, e = 1", [(2, 2), (1, 1)], [r87[4][0][4:6], r87[4][1][4:6]]),
        ("H8-6 path 2-cells", 8, r86[0]),
        ("unique lift of (0,1) from 0, to 1", [1, [1]], [len(r86[1]), r86[2]]),
        ("normalised sections zero-action / (xi - zeta)-action", [[(0, 0)], [(0, 1)]], [r86[3]['zero'], r86[3]['xi - zeta']]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
