"""Blind reproduction of the computations reported in H8-12 (issue #58, comment 7341647813),
section "Executed tests / evidence and next gate".

My reading of the note's definitions.

First script (H8-12e): G = C2 x C2, elements (g, x) = (base, fibre), coefficients C2.
* Candidates: all 2-cochains c : G x G -> C2 with normal units c(p, 0) = c(0, p) = 0
  ("nine bits": the 3 x 3 pairs of nonzero elements).
* Cocycles: c(k, h) + c(l, kh) = c(l, k) + c(lk, h).
* Normalisation: b(g, x) = c((0, x), (g, 0)), c_N = c + delta b,
  (delta b)(p, q) = b(p) + b(q) + b(pq) (signs are immaterial over F2).
* "Table decomposition": c_N((g,x),(h,y)) = a*x*y + m*g*y + t*g*h with a = c_N((0,1),(0,1)),
  m = c_N((1,0),(0,1)), t = c_N((1,0),(1,0)); "reconstruction": c = c_N + delta b.
* "Four factorwise homomorphisms": phi = (s1, s2) with s1, s2 in {identity, zero} acting on the
  base and the fibre factor; the comparison is N(c . (phi x phi)) = (N c) . (phi x phi)
  (H8-12c: N(beta sigma+) = (N beta) sigma+).  My reading: the note's sigma+ only reindexes the
  base; I take both factors because it says "four factorwise homomorphisms".

Second script (H8-12f): Gamma = B^2 C2, fibre BC2, theta |-> eps*theta; fibre cocycle
c(h, i) = a*h*i.
* The extension E_a = C2 x C2 with (h, z)(i, w) = (h + i, z + w + a*h*i): associativity on all
  triples; splittings = homomorphisms C2 -> E_a over the identity.
* The total has arrows h in C2 and a 2-cell over theta from h to h - eps*theta.  A normalised
  action assigns a value in C2 to each of the two nonidentity 2-cells (theta = 1 at h = 0, 1).
  Vertical law: L(h, t + t') = L(h, t) + L(h - eps*t, t'); horizontal law (H8-12f, "horizontal
  naturality"): c(g', f') + L(g, t2) + L(f, t1) = L(gf, t2 + t1) + c(g, f).

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-12.py
"""
import itertools
import platform

G = [(g, x) for g in range(2) for x in range(2)]


def add(p, q):
    return ((p[0] + q[0]) % 2, (p[1] + q[1]) % 2)


def is_cocycle(c):
    return all((c[(k, h)] + c[(l, add(k, h))] + c[(l, k)] + c[(add(l, k), h)]) % 2 == 0
               for h in G for k in G for l in G)


def delta(b):
    return {(p, q): (b[p] + b[q] + b[add(p, q)]) % 2 for p in G for q in G}


def plus(c, d):
    return {k: (c[k] + d[k]) % 2 for k in c}


def norm_cochain(c):
    return {(g, x): c[((0, x), (g, 0))] for (g, x) in G}


def normalise(c):
    return plus(c, delta(norm_cochain(c)))


def key(c):
    return tuple(sorted(c.items()))


def main():
    out = [f"Python {platform.python_version()}", "", "## First script: C2 x C2"]
    nz = [p for p in G if p != (0, 0)]
    free = [(p, q) for p in nz for q in nz]
    cands = 0
    cocycles = []
    for vals in itertools.product(range(2), repeat=len(free)):
        cands += 1
        c = {(p, q): 0 for p in G for q in G}
        c.update(zip(free, vals))
        if is_cocycle(c):
            cocycles.append(c)
    out.append(f"free bits {len(free)}; candidates {cands}; cocycles {len(cocycles)}")

    forms = {}
    decomp_ok = recon_ok = idem = True
    triples = set()
    for c in cocycles:
        cn = normalise(c)
        a, m, t = cn[((0, 1), (0, 1))], cn[((1, 0), (0, 1))], cn[((1, 0), (1, 0))]
        triples.add((a, m, t))
        if any(cn[((g, x), (h, y))] != (a * x * y + m * g * y + t * g * h) % 2 for (g, x) in G for (h, y) in G):
            decomp_ok = False
        if plus(cn, delta(norm_cochain(c))) != c:
            recon_ok = False
        if normalise(cn) != cn:
            idem = False
        forms.setdefault(key(cn), []).append(c)
    per_form = sorted(len(v) for v in forms.values())
    out.append(f"normal forms {len(forms)}; triples (a, m, t) hit {len(triples)}; original tables per normal form {per_form}")
    # normalised coboundaries
    cobs = set()
    n1 = 0
    for vals in itertools.product(range(2), repeat=3):
        n1 += 1
        b = {(0, 0): 0}
        b.update(zip(nz, vals))
        cobs.add(key(delta(b)))
    out.append(f"normalised 1-cochains {n1}; distinct coboundaries {len(cobs)}; "
               f"the two cocycles over each normal form differ by a nonzero coboundary: "
               f"{all(key(plus(v[0], v[1])) in cobs and plus(v[0], v[1]) != {k: 0 for k in v[0]} for v in forms.values())}")
    out.append(f"table decompositions a*x*y + m*g*y + t*g*h hold: {decomp_ok}; reconstructions c = c_N + delta b hold: {recon_ok}; N idempotent: {idem}")
    # cohomology classes
    classes = {}
    for c in cocycles:
        rep = min(key(plus(c, dict(d))) for d in cobs)
        classes.setdefault(rep, []).append(c)
    one_form_each = all(len({key(normalise(c)) for c in v}) == 1 for v in classes.values())
    out.append(f"cohomology classes among the cocycles: {len(classes)} (so H^2(C2 x C2; C2) has {len(classes)} elements); "
               f"each class has exactly one normal form: {one_form_each}; distinct normal forms are never cohomologous: "
               f"{len({key(normalise(v[0])) for v in classes.values()}) == len(classes)}")
    # normalisation / substitution comparisons
    homs = [(s1, s2) for s1 in (1, 0) for s2 in (1, 0)]
    ncomp = nfail = 0
    for c in cocycles:
        for s1, s2 in homs:
            phi = lambda p: ((s1 * p[0]) % 2, (s2 * p[1]) % 2)
            pull = lambda d: {(p, q): d[(phi(p), phi(q))] for p in G for q in G}
            ncomp += 1
            pc = pull(c)
            assert is_cocycle(pc)
            if normalise(pc) != pull(normalise(c)):
                nfail += 1
    out.append(f"normalisation/substitution comparisons (cocycles x factorwise homomorphisms): {ncomp}; failures {nfail}")
    base_only = sum(1 for c in cocycles for s1 in (1, 0))
    out.append(f"   (with base-only substitutions sigma+ = sigma x id the count would be {base_only})")

    out.append("")
    out.append("## Second script: the higher context B^2 C2 with fibre BC2")
    counts, assoc_counts, splits = [], [], []
    recon2 = True
    for eps in (0, 1):
        for a in (0, 1):
            c = [[(a * h * i) % 2 for i in range(2)] for h in range(2)]
            E = [(h, z) for h in range(2) for z in range(2)]
            mul = lambda p, q: ((p[0] + q[0]) % 2, (p[1] + q[1] + c[p[0]][q[0]]) % 2)
            ntr = sum(1 for p in E for q in E for r in E)
            assert all(mul(mul(p, q), r) == mul(p, mul(q, r)) for p in E for q in E for r in E)
            assoc_counts.append(ntr)
            nsplit = sum(1 for z in itertools.product(range(2), repeat=2)
                         if all(mul((s, z[s]), (t, z[t])) == ((s + t) % 2, z[(s + t) % 2]) for s in range(2) for t in range(2)))
            splits.append(nsplit)
            valid = 0
            for l0, l1 in itertools.product(range(2), repeat=2):
                L = {(0, 0): 0, (1, 0): 0, (0, 1): l0, (1, 1): l1}
                ok = all(L[(h, (t + t2) % 2)] == (L[(h, t)] + L[((h - eps * t) % 2, t2)]) % 2
                         for h in range(2) for t in range(2) for t2 in range(2))
                ok = ok and all((c[(g - eps * t2) % 2][(f - eps * t1) % 2] + L[(g, t2)] + L[(f, t1)]) % 2
                                == (L[((g + f) % 2, (t2 + t1) % 2)] + c[g][f]) % 2
                                for f in range(2) for g in range(2) for t1 in range(2) for t2 in range(2))
                valid += ok
            counts.append(valid)
            out.append(f"(eps, a) = ({eps}, {a}): extension associativity triples {ntr} (all hold); "
                       f"splittings of E_a -> C2: {nsplit}; normalised actions tested 4; valid {valid}")
    out.append("")
    out.append("## Comparison with H8-12 as posted")
    rep = [
        ("normal-unit 2-cochain candidates", 512, cands),
        ("cocycles", 16, len(cocycles)),
        ("normal forms (triples)", 8, len(forms)),
        ("original tables per triple", [2] * 8, per_form),
        ("distinct coboundaries", 2, len(cobs)),
        ("decomposition and reconstruction assertions pass", True, decomp_ok and recon_ok),
        ("normalisation/substitution comparisons", 64, ncomp),
        ("normalisation/substitution comparisons pass", 0, nfail),
        ("extension associativity triples per (eps, a)", [64] * 4, assoc_counts),
        ("splittings, a = 0 vs a = 1", [2, 0], [splits[0], splits[1]]),
        ("valid actions for (eps,a) = (0,0),(0,1),(1,0),(1,1)", [2, 2, 2, 0], counts),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
