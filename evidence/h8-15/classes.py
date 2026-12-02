"""How many of H8-15's valid records are distinct up to equivalence?

The structures. A valid record determines a normal pseudofunctor from the fixture's total 2-groupoid to B^2 C3 (one object,
one 1-cell, C3 of 2-cells): a compositor C(g, f) and a 2-cell action L(f, theta), by reproduce.py's `C` and `L`. "Normal":
C(g, f) = 0 when g or f is an identity, and L(f, theta) = 0 when theta is an identity. Z is the space of such (C, L) that
satisfy laws P1-P3 of reproduce.py, here written on abstract variables.

The gauge transformations. Since the target has one object and one 1-cell, a pseudonatural transformation between two such
pseudofunctors has identity components at objects, so it is an ICON: one 2-cell phi(f) in C3 for each 1-cell f, with
    C'(g, f) = C(g, f) + phi(g) + phi(f) - phi(gf),        L'(f, theta) = L(f, theta) - (phi(f') - phi(f))   for theta : f => f'.
The sign of the second line is forced by law P3 (the script checks it). Normality is preserved exactly when phi vanishes on the
identity 1-cells, and only such phi are used. B is the space of these coboundaries; two structures are equivalent iff they
differ by an element of B. So the classes are Z / B, which is H^2 of the total 2-groupoid with coefficients in C3.

What is NOT computed here: the automorphisms of a structure. They are in groupoid.py, which separates the icons that fix a
structure (Z^1) from those that are trivial up to a modification (B^1); H^1 = Z^1 / B^1.

The equivalence is of the pseudofunctors, by any icon. It is not required that the icon keep a record in H8-13's record
format: the records span a 4-dimensional subspace of Z in fixture 1, and Z has dimension 6.
Usage: python3 -I classes.py"""
import importlib.util, pathlib
here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("reproduce", here / "reproduce.py")
R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
P = 3; Lin = R.Lin

def rank(rows, n):
    rows = [r[:] for r in rows]; rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % P), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 if rows[rk][col] % P == 1 else 2
        rows[rk] = [(x * inv) % P for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % P:
                f = rows[i][col]; rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def vec(form, idx, n):
    assert form.k == 0
    v = [0] * n
    for name, c in form.c.items(): v[idx[name]] = c % P
    return v

def analyse(S, title):
    A = S.A; arrows = S.total_arrows(); cells2 = S.cells2()
    out = {}
    for f in arrows: out.setdefault(f[0], []).append(f)
    tgt = lambda f: A.tgt(f[2])
    is_id = lambda f: f[1] == S.unit1 and A.is_id(f[2])
    # abstract variables: C on composable pairs, L on (1-cell, 2-cell over its base 1-cell)
    Cv = lambda g, f: Lin.var(('C', g, f)); Lv = lambda f, th: Lin.var(('L', f, th))
    cvars = [('C', g, f) for f in arrows for g in out[tgt(f)]]
    lvars = [('L', f, th) for f in arrows for th in cells2 if th[0] == f[1]]
    names = cvars + lvars; idx = {x: i for i, x in enumerate(names)}; n = len(names)
    laws = []
    for f in arrows:
        for g in out[tgt(f)]:
            for m in out[tgt(g)]:
                laws.append(Cv(g, f) + Cv(m, S.t_comp(g, f)) - Cv(m, g) - Cv(S.t_comp(m, g), f))
    for f in arrows:
        for th in [c for c in cells2 if c[0] == f[1]]:
            f2 = S.t_cell_target(f, th)
            for eta in [c for c in cells2 if c[0] == f2[1]]:
                laws.append(Lv(f, (th[0], (eta[1] + th[1]) % P)) - Lv(f, th) - Lv(f2, eta))
    for f in arrows:
        for g in out[tgt(f)]:
            for th in [c for c in cells2 if c[0] == f[1]]:
                for eta in [c for c in cells2 if c[0] == g[1]]:
                    f2, g2 = S.t_cell_target(f, th), S.t_cell_target(g, eta)
                    gf = S.t_comp(g, f); hc = (S.comp1(g[1], f[1]), (eta[1] + th[1]) % P)
                    laws.append(Cv(g2, f2) + Lv(g, eta) + Lv(f, th) - Lv(gf, hc) - Cv(g, f))
    for f in arrows:                       # normality
        for g in out[tgt(f)]:
            if is_id(f) or is_id(g): laws.append(Cv(g, f))
    for f in arrows:
        laws.append(Lv(f, (f[1], 0)))
    lawrows = [vec(l, idx, n) for l in laws if not l.zero()]
    dimZ = n - rank(lawrows, n)
    # coboundaries of normalised 1-cochains
    free = [f for f in arrows if not is_id(f)]
    def cob(phi, eps):
        v = [0] * n
        for (_, g, f) in cvars:
            v[idx[('C', g, f)]] = (phi.get(g, 0) + phi.get(f, 0) - phi.get(S.t_comp(g, f), 0)) % P
        for (_, f, th) in lvars:
            v[idx[('L', f, th)]] = (eps * (phi.get(S.t_cell_target(f, th), 0) - phi.get(f, 0))) % P
        return v
    def satisfies(v):
        return all(sum(a * b for a, b in zip(row, v)) % P == 0 for row in lawrows)
    good = [eps for eps in (1, -1) if all(satisfies(cob({f: 1}, eps)) for f in free)]
    # By hand, law P3 forces eps = -1 (the coefficient of phi(g') is 1 + eps). Where every 2-cell is an automorphism of its
    # 1-cell, the L-part of a coboundary vanishes and both signs give the same B.
    assert -1 in good, good
    eps = -1
    if 1 in good: assert all(cob({f: 1}, 1) == cob({f: 1}, -1) for f in free)
    Brows = [cob({f: 1}, eps) for f in free]; dimB = rank(Brows, n)
    # the records
    coords = S.coordinates(); cidx = {x: i for i, x in enumerate(coords)}
    lf = R.compile_forms(S.local_laws(), coords)
    M = [[0] * len(coords) for _ in lf]
    for r, (ix, cf, k) in zip(M, lf):
        for i, c in zip(ix, cf): r[i] = c % P
    # kernel basis of the record laws
    rows = [r[:] for r in M]; piv_cols = []; rk = 0
    for col in range(len(coords)):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % P), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 if rows[rk][col] % P == 1 else 2
        rows[rk] = [(x * inv) % P for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % P:
                f = rows[i][col]; rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        piv_cols.append(col); rk += 1
    kb = []
    for fc in [c for c in range(len(coords)) if c not in piv_cols]:
        v = [0] * len(coords); v[fc] = 1
        for i, pc in enumerate(piv_cols): v[pc] = (-rows[i][fc]) % P
        kb.append(v)
    def T(r):                               # a record's (C, L)
        val = lambda form: (form.k + sum(c * r[cidx[nm]] for nm, c in form.c.items())) % P
        v = [0] * n
        for (_, g, f) in cvars: v[idx[('C', g, f)]] = val(S.C(g, f))
        for (_, f, th) in lvars: v[idx[('L', f, th)]] = val(S.L(f, th))
        return v
    TK = [T(v) for v in kb]
    assert all(satisfies(v) for v in TK), "a valid record's (C, L) is not a normalised cocycle"
    rTK = rank(TK, n); rBoth = rank(TK + Brows, n)
    hit = rBoth - dimB
    print(title)
    print(f"  total 2-groupoid: {len(set(f[0] for f in arrows))} objects, {len(arrows)} 1-cells, {len(lvars)} (1-cell, 2-cell) pairs; eps = {eps}")
    print(f"  normalised cocycles Z: dimension {dimZ}; coboundaries B: dimension {dimB}; classes H = Z/B: dimension {dimZ - dimB}, so {P ** (dimZ - dimB)} classes")
    print(f"  valid records: dimension {len(kb)} ({P ** len(kb)} records); their (C, L): dimension {rTK}; classes they reach: dimension {hit}, so {P ** hit}")
    for v, tv in zip(kb, TK):
        kinds = sorted({coords[i][0] for i, x in enumerate(v) if x})
        print(f"    kernel line on {kinds}: a coboundary: {rank(Brows + [tv], n) == dimB}")

analyse(R.fixture1(), "Fixture 1")
analyse(R.fixture1(z_thetas=(1, 2)), "Fixture 1, 14-coordinate variant")
analyse(R.fixture2(), "Fixture 2")
