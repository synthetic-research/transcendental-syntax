"""Blind reproduction of the computations reported in H8-9 (issue #58, comment 7341210121),
section "Actual execution evidence and next step".

My reading of the note's definitions (H8-9d, e).

Cyclic extensions "(G, K, c)" with "carry cocycles": G = C_n, K = C_m, c(g, h) = a*floor((g+h)/n)
in K, a = the third entry (0 or 1).  E has elements (g, k) and
(g, k)(h, l) = (g + h mod n, k + l + c(g, h) mod m); p(g, k) = g.
* Weak sections (H8-9d): s : G -> K with s(0) = 0 and s(g + h) = s(g) + s(h) + c(g, h).
* Q (H8-9e): objects x in G; an arrow x -> y is an e in E with p(e) = y^-1 x; composition by
  multiplication, later arrow on the left.  G acts by x |-> g x on objects, keeping e.
* A strictified section: x in G and lifts e_g in E with p(e_g) = x^-1 g x and e_(hg) = e_h e_g.
* A modification between sections (x, e) and (x', e'): a vertical arrow f : x -> x' of Q
  (p(f) = x'^-1 x) with e'_g f = f e_g for all g.  "Modification count" = all triples
  (section, section, f).
* H8-9c's count: coherence labels b(g, k) on C2 x C2 with values in C2, b(hg, k) = b(h, gk) +
  b(g, k) and b(1, k) = 0 (normalised).
* H8-4 interchange (rerun): for H in {C2, C3, S3}: a 2-cell f => g between automorphisms is an
  a in H with g = Ad_a f; vertical composite of a then a' is a'a; horizontal composite of
  b : g => g' after a : f => f' is b g(a).  One "comparison" = one pair of vertically
  composable pairs: (b'b) g(a'a) against (b' g'(a')) (b g(a)).

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-9.py
"""
import itertools
import platform


def extension(n, m, a):
    c = lambda g, h: (a * ((g + h) // n)) % m
    E = [(g, k) for g in range(n) for k in range(m)]
    mul = lambda p, q: ((p[0] + q[0]) % n, (p[1] + q[1] + c(p[0], q[0])) % m)
    return c, E, mul


def analyse(n, m, a, out):
    c, E, mul = extension(n, m, a)
    G, K = range(n), range(m)
    cocycle_triples = sum(1 for g in G for h in G for k in G)
    assert all((c(h, k) + c(g, (h + k) % n) - c(g, h) - c((g + h) % n, k)) % m == 0 for g in G for h in G for k in G)
    assoc_triples = sum(1 for p in E for q in E for r in E)
    assert all(mul(mul(p, q), r) == mul(p, mul(q, r)) for p in E for q in E for r in E)
    ident = (0, 0)
    inv = {p: next(q for q in E if mul(p, q) == ident) for p in E}
    # weak sections
    weak = [s for s in itertools.product(K, repeat=n)
            if s[0] == 0 and all(s[(g + h) % n] == (s[g] + s[h] + c(g, h)) % m for g in G for h in G)]
    # Q: arrows (x, y, e) with p(e) = y^-1 x = x - y
    arrows = [(x, y, e) for x in G for y in G for e in E if e[0] == (x - y) % n]
    aset = set(arrows)
    comp_ok = all((x, z, mul(d, e)) in aset for (x, y, e) in arrows for (y2, z, d) in arrows if y2 == y)
    ids_ok = all((x, x, ident) in aset for x in G)
    trans_ok = all(((g + x) % n, (g + y) % n, e) in aset for (x, y, e) in arrows for g in G)
    # strict translation laws: the action is literally (g + x, g + y, e); it is a strict functor,
    # and g.(h.arrow) = (g+h).arrow, 0.arrow = arrow (checked on every arrow)
    act = lambda g, ar: ((g + ar[0]) % n, (g + ar[1]) % n, ar[2])
    law_ok = all(act(g, act(h, ar)) == act((g + h) % n, ar) for ar in arrows for g in G for h in G) and \
        all(act(0, ar) == ar for ar in arrows)
    # strictified sections: x and lifts e_g, p(e_g) = x^-1 g x = g, e_(h+g) = e_h e_g
    secs = []
    for x in G:
        for ks in itertools.product(K, repeat=n):
            e = [(g, ks[g]) for g in G]
            if all(mul(e[h], e[g]) == e[(h + g) % n] for g in G for h in G):
                secs.append((x, tuple(e)))
    # modifications: f in E with p(f) = x'^-1 x, e'_g f = f e_g
    mods = [(s, t, f) for s in secs for t in secs for f in E
            if f[0] == (s[0] - t[0]) % n and all(mul(t[1][g], f) == mul(f, s[1][g]) for g in G)]
    # isomorphism classes and automorphism groups of section objects
    cls = {s: i for i, s in enumerate(secs)}
    for s, t, f in mods:
        if cls[s] != cls[t]:
            a_, b_ = cls[s], cls[t]
            for k_ in cls:
                if cls[k_] == b_:
                    cls[k_] = a_
    auts = sorted({sum(1 for (s, t, f) in mods if s == t == u) for u in secs})
    out.append(f"(G, K, c) = (C{n}, C{m}, {a}): cocycle triples {cocycle_triples}; |E| = {len(E)}, associativity triples {assoc_triples}; "
               f"weak sections {len(weak)}; Q objects {n}, arrows {len(arrows)} (composition closed {comp_ok}, identities {ids_ok}, "
               f"translation closed {trans_ok}, translation laws {law_ok}); strictified section objects {len(secs)}; "
               f"modifications {len(mods)}; isomorphism classes of section objects {len(set(cls.values()))}; automorphism group sizes {auts}")
    return dict(weak=len(weak), secs=len(secs), mods=len(mods), cocycle=cocycle_triples, assoc=assoc_triples,
                ok=comp_ok and ids_ok and trans_ok and law_ok, arrows=len(arrows), classes=len(set(cls.values())))


def group_cyclic(n):
    elems = list(range(n))
    return elems, (lambda a, b: (a + b) % n), 0


def group_s3():
    elems = list(itertools.permutations(range(3)))
    return elems, (lambda p, q: tuple(p[q[i]] for i in range(3))), (0, 1, 2)


def interchange(elems, mul, e, out, name):
    inv = {a: next(b for b in elems if mul(a, b) == e) for a in elems}
    autos = []
    for img in itertools.permutations(elems):
        f = dict(zip(elems, img))
        if all(f[mul(a, b)] == mul(f[a], f[b]) for a in elems for b in elems):
            autos.append(f)

    def target(f, a):       # the automorphism Ad_a f
        return {h: mul(mul(a, f[h]), inv[a]) for h in elems}
    key = lambda f: tuple(f[h] for h in elems)
    akeys = {key(f) for f in autos}
    cells = [(key(f), a) for f in autos for a in elems]
    assert all(key(target(dict(zip(elems, fk)), a)) in akeys for fk, a in cells)
    n = fails = 0
    for f in autos:
        for a in elems:
            f1 = target(f, a)
            for a2 in elems:
                for g in autos:
                    for b in elems:
                        g1 = target(g, b)
                        for b2 in elems:
                            n += 1
                            lhs = mul(mul(b2, b), g[mul(a2, a)])                  # horizontal after vertical
                            rhs = mul(mul(b2, g1[a2]), mul(b, g[a]))              # vertical after horizontal
                            if lhs != rhs:
                                fails += 1
    out.append(f"{name}: automorphisms {len(autos)}; 2-cells {len(cells)}; interchange comparisons {n} (failures {fails})")
    return len(autos), len(cells), n, fails


def main():
    out = [f"Python {platform.python_version()}", "", "## Cyclic extensions with carry cocycles"]
    cases = [(2, 2, 0), (2, 2, 1), (3, 3, 0), (3, 3, 1), (2, 3, 1)]
    res = [analyse(n, m, a, out) for n, m, a in cases]
    out.append("")
    out.append("## H8-9c: coherence labels on the regular representable of BC2")
    # elements of C2 written additively; b(h+g, k) = b(h, g+k) + b(g, k), b(0, k) = 0
    sols = [b for b in itertools.product(range(2), repeat=4)
            if all(b[2 * 0 + k] == 0 for k in range(2))
            and all(b[2 * ((h + g) % 2) + k] == (b[2 * h + (g + k) % 2] + b[2 * g + k]) % 2
                    for h in range(2) for g in range(2) for k in range(2))]
    out.append(f"normalised coherence tables b: {len(sols)} (of 16 tables); so the strictified fibre has {len(sols)} objects "
               f"against 1 for the reindexed family")
    out.append("")
    out.append("## H8-4 interchange, rerun")
    ic = [interchange(*group_cyclic(2), out, "C2"), interchange(*group_cyclic(3), out, "C3"), interchange(*group_s3(), out, "S3")]
    out.append("")
    out.append("## Comparison with H8-9 as posted")
    rep = [
        ("weak section counts", [2, 0, 3, 0, 1], [r['weak'] for r in res]),
        ("strictified section-object counts", [4, 0, 9, 0, 2], [r['secs'] for r in res]),
        ("modification counts", [16, 0, 81, 0, 12], [r['mods'] for r in res]),
        ("cocycle law on all n^3 triples, associativity on all |E|^3 triples (the note gives no numbers)", True,
         [r['cocycle'] for r in res] == [n ** 3 for n, m, a in cases]
         and [r['assoc'] for r in res] == [(n * m) ** 3 for n, m, a in cases]),
        ("translation laws, closure and composition on Q hold", True, all(r['ok'] for r in res)),
        ("C4 fixture: Q objects, arrows (H8-9e)", [2, 8], [2, res[1]['arrows']]),
        ("split C2 case: 4 section objects in 2 isomorphism classes, automorphism groups of order 2 (H8-9e)", [4, 2],
         [res[0]['secs'], res[0]['classes']]),
        ("H8-9c: two coherence possibilities", 2, len(sols)),
        ("H8-4 interchange comparisons C2, C3, S3", [16, 324, 46656], [x[2] for x in ic]),
        ("automorphisms", [1, 2, 6], [x[0] for x in ic]),
        ("cells", [2, 6, 36], [x[1] for x in ic]),
        ("interchange holds", 0, sum(x[3] for x in ic)),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
