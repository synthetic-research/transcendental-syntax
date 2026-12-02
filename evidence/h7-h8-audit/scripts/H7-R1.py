"""Checks of the counts stated in H7-R1 (issue #58, comment 7328314365), sections R1b, c, d.

H7-R1 reports no executed computation ("New hand obstructions and proof targets").  Its counts
are stated in a comparison model that the note describes; this script computes them in that
model.  It does not run stellar execution: the model's premise (one residual star per compatible
pair of stars, with the composed relation) is the note's citation of "HD2e/#496 per-star
adequacy" and is taken as given.

The model (my reading of R1c):
* an arrow f : A -> B is a list of stars; star k carries a relation R_k on V_A x V_B;
  W(f) = {(k, x, y) : R_k(x, y)};
* the cut E of f then g has one star per pair (k, j) with a compatible middle value, carrying
  the composed relation; W(E) = {(k, j, x, z) : some y with R_k(x, y) and S_j(y, z)};
* "full histories" of f; g = the fibre product W(f) x_B W(g); loss l(f, g) = histories - |W(E)|;
* the candidate trefoil: l(f, g) + l(g.f, h) = l(g, h) + l(f, h.g)  (g.f = f then g);
* the second candidate m(f, g) = the number of compatible pairs of stars, with the trefoil
  m(pq, r) + m(p, q) = m(p, qr) + m(q, r) read as m(q.p, r) + m(p, q) = m(p, r.q) + m(q, r).

Fixture: f : 1 -> 2 one star with a fresh Boolean output; g : 2 -> 1 one star with a generic
input; h : 1 -> 2 as f.  Second fixture on 2: i = the generic identity (one star), s = the split
identity (two stars).

R1d's identity: |H123| - |W123| = sum over e in W12 of (n12(e) - 1) d3(e) + (|W12 x W3| - |W123|).
R1b: the constants c_a, c_b on 2 do not commute.

Usage: python3 -I scripts/H7-R1.py
"""
import itertools
import platform

ONE = ['*']
TWO = ['a', 'b']


def W(f):
    return [(k, x, y) for k, R in enumerate(f) for (x, y) in sorted(R)]


def cut(f, g):
    """f then g: one star per compatible pair, with the composed relation."""
    out = []
    for R in f:
        for S in g:
            comp = {(x, z) for (x, y) in R for (y2, z) in S if y2 == y}
            if comp:
                out.append(comp)
    return out


def histories(f, g):
    return sum(1 for (k, x, y) in W(f) for (j, y2, z) in W(g) if y2 == y)


def loss(f, g):
    return histories(f, g) - len(W(cut(f, g)))


def m(f, g):
    return len(cut(f, g))


def main():
    out = [f"Python {platform.python_version()}", "", "## R1c: the witness-loss count"]
    f = [{('*', 'a'), ('*', 'b')}]
    g = [{('a', '*'), ('b', '*')}]
    h = [{('*', 'a'), ('*', 'b')}]
    gf, hg = cut(f, g), cut(g, h)
    rows = [("f ; g", f, g), ("(g.f) ; h", gf, h), ("g ; h", g, h), ("f ; (h.g)", f, hg)]
    vals = {}
    for name, p, q in rows:
        vals[name] = (histories(p, q), len(W(cut(p, q))), loss(p, q))
        out.append(f"{name}: full histories {vals[name][0]}; residual records {vals[name][1]}; loss {vals[name][2]}")
    lhs = vals["f ; g"][2] + vals["(g.f) ; h"][2]
    rhs = vals["g ; h"][2] + vals["f ; (h.g)"][2]
    out.append(f"trefoil: l(f,g) + l(g.f,h) = {lhs}; l(g,h) + l(f,h.g) = {rhs}; equal: {lhs == rhs}")
    out.append(f"stars: g.f {len(gf)}, h.g {len(hg)}, whole composite {len(cut(gf, h))} and {len(cut(f, hg))}; "
               f"final endpoint records {len(W(cut(gf, h)))} and {len(W(cut(f, hg)))}")

    out.append("")
    out.append("## R1c: the compatible-pair count")
    i = [{('a', 'a'), ('b', 'b')}]
    s = [{('a', 'a')}, {('b', 'b')}]
    mi = dict(m_ii=m(i, i), m_ii_s=m(cut(i, i), s), m_i_si=m(i, cut(i, s)), m_is=m(i, s))
    out.append(f"m(i,i) = {mi['m_ii']}; m(i.i, s) = {mi['m_ii_s']}; m(i, s.i) = {mi['m_i_si']}; m(i,s) = {mi['m_is']}; "
               f"trefoil sides {mi['m_ii_s'] + mi['m_ii']} and {mi['m_i_si'] + mi['m_is']}")

    out.append("")
    out.append("## R1d: the accounting identity")
    def identity(f1, f2, f3):
        E12 = cut(f1, f2)
        w12 = W(E12)
        # n12(e): compatible middle values over the record e = (pair key, x, z)
        keys = [(k, j) for k, R in enumerate(f1) for j, S in enumerate(f2)
                if any(y == y2 for (_, y) in R for (y2, _) in S)]
        n12 = {}
        for idx, (k, j) in enumerate(keys):
            for (x, y) in f1[k]:
                for (y2, z) in f2[j]:
                    if y == y2:
                        n12[(idx, x, z)] = n12.get((idx, x, z), 0) + 1
        d3 = lambda e: sum(1 for (_, z2, _) in W(f3) if z2 == e[2])
        H123 = sum(1 for (k, x, y) in W(f1) for (j, y2, z) in W(f2) for (l, z2, w) in W(f3) if y == y2 and z == z2)
        W123 = len(W(cut(E12, f3)))
        prod = sum(d3(e) for e in w12)
        return H123 - W123 == sum((n12[e] - 1) * d3(e) for e in w12) + (prod - W123), H123, W123
    ok1, H123, W123 = identity(f, g, h)
    out.append(f"fixture f, g, h: |H123| = {H123}, |W123| = {W123}; identity holds: {ok1}")
    # every triple of arrows with at most two stars on two-point sets whose stars are nonempty relations
    rels = [frozenset(p for p, b in zip([(x, y) for x in TWO for y in TWO], bits) if b)
            for bits in itertools.product((0, 1), repeat=4) if any(bits)]
    arrows = [[set(r)] for r in rels] + [[set(r1), set(r2)] for r1 in rels for r2 in rels]
    tested = bad = 0
    for f1 in arrows[:60]:
        for f2 in arrows[:60]:
            for f3 in arrows[:15]:
                tested += 1
                if not identity(f1, f2, f3)[0]:
                    bad += 1
    out.append(f"further triples of arrows on two-point sets tested {tested}; failures {bad}")

    out.append("")
    out.append("## R1b")
    ca = [{('a', 'a'), ('b', 'a')}]
    cb = [{('a', 'b'), ('b', 'b')}]
    rel = lambda arrow: set().union(*arrow)
    out.append(f"c_a after c_b = c_a: {rel(cut(cb, ca)) == rel(ca)}; c_b after c_a = c_b: {rel(cut(ca, cb)) == rel(cb)}; "
               f"they differ: {rel(cut(cb, ca)) != rel(cut(ca, cb))}")

    out.append("")
    out.append("## Comparison with H7-R1 as posted")
    rep = [
        ("f;g: histories, residual, loss", (2, 1, 1), vals["f ; g"]),
        ("(g.f);h", (2, 2, 0), vals["(g.f) ; h"]),
        ("g;h", (4, 4, 0), vals["g ; h"]),
        ("f;(h.g)", (4, 2, 2), vals["f ; (h.g)"]),
        ("trefoil would assert 1 = 2", [1, 2], [lhs, rhs]),
        ("m(i,i), m(i.i,s), m(i,s.i), m(i,s)", [1, 2, 2, 2], [mi['m_ii'], mi['m_ii_s'], mi['m_i_si'], mi['m_is']]),
        ("3 != 4", [3, 4], [mi['m_ii_s'] + mi['m_ii'], mi['m_i_si'] + mi['m_is']]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
