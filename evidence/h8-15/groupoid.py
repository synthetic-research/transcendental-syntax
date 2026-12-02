"""The whole 2-groupoid of structures, not only its classes: for normal pseudofunctors from the total 2-groupoid to B^2 C3,
objects are normalised cocycles (Z^2), 1-cells are icons (normalised 1-cochains phi, acting by the coboundary), 2-cells are
modifications (0-cochains psi on objects, with phi' - phi = psi(tgt) - psi(src)). Its homotopy groups are H^2, H^1, H^0.
Note the difference between Z^1 and H^1. Z^1 is the group of icons that fix a structure: its automorphisms in the groupoid whose
morphisms are icons. H^1 = Z^1 / B^1 is what is left after identifying icons that differ by a modification. H^1 = 0 says that
every automorphism is trivial UP TO A MODIFICATION, not that there is none: in fixture 1, Z^1 has three elements.
Also: how much each family of local laws contributes to the rank of H8-15b's system.
Usage: python3 -I groupoid.py"""
import importlib.util, pathlib
here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("reproduce", here / "reproduce.py")
R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
P = 3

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

def h1_h0(S, title):
    A = S.A; arrows = S.total_arrows(); cells2 = S.cells2()
    out = {}
    for f in arrows: out.setdefault(f[0], []).append(f)
    tgt = lambda f: A.tgt(f[2])
    is_id = lambda f: f[1] == S.unit1 and A.is_id(f[2])
    free = [f for f in arrows if not is_id(f)]; fi = {f: i for i, f in enumerate(free)}; n = len(free)
    val = lambda f: None if is_id(f) else fi[f]
    rows = []                                  # delta^1 phi = 0: phi(g) + phi(f) - phi(gf) = 0, and phi(f') - phi(f) = 0
    for f in arrows:
        for g in out[tgt(f)]:
            r = [0] * n
            for h, c in ((g, 1), (f, 1), (S.t_comp(g, f), -1)):
                if val(h) is not None: r[val(h)] = (r[val(h)] + c) % P
            rows.append(r)
        for th in [c for c in cells2 if c[0] == f[1]]:
            r = [0] * n
            for h, c in ((S.t_cell_target(f, th), 1), (f, -1)):
                if val(h) is not None: r[val(h)] = (r[val(h)] + c) % P
            rows.append(r)
    dimZ1 = n - rank(rows, n)
    objs = sorted(set(f[0] for f in arrows)); oi = {x: i for i, x in enumerate(objs)}
    B1 = []
    for x in objs:                             # delta^0 of the indicator of x: psi(tgt f) - psi(src f)
        B1.append([((1 if tgt(f) == x else 0) - (1 if f[0] == x else 0)) % P for f in free])
    dimB1 = rank(B1, n)
    dimH0 = len(objs) - dimB1                  # locally constant functions
    print(f"{title}: icons fixing a structure (Z^1): dimension {dimZ1}; of them, trivial up to modification (B^1): {dimB1}; "
          f"H^1 = {dimZ1 - dimB1}, so {P ** (dimZ1 - dimB1)} automorphism class(es) of each structure; H^0: dimension {dimH0}")

def by_family(S, title):
    coords = S.coordinates(); n = len(coords); idx = {c: i for i, c in enumerate(coords)}
    laws = S.local_laws(); fams = []
    for fam, _ in laws:
        if fam not in fams: fams.append(fam)
    def rows_of(keep):
        out = []
        for fam, form in laws:
            if fam in keep and not form.zero():
                r = [0] * n
                for nm, c in form.c.items(): r[idx[nm]] = c % P
                out.append(r)
        return out
    full = rank(rows_of(set(fams)), n)
    kinds = {fam: sorted({nm[0] for f2, form in laws if f2 == fam for nm in form.c}) for fam in fams}
    print(f"{title}: rank {full} of {n}")
    for fam in fams:
        alone = rank(rows_of({fam}), n); without = rank(rows_of(set(fams) - {fam}), n)
        print(f"    {fam:14s} touches {kinds[fam]}: rank alone {alone}; rank lost if removed {full - without}")
    single = {fam for fam in fams if len(kinds[fam]) <= 1}
    print(f"    laws touching one kind only {sorted(single)}: rank {rank(rows_of(single), n)}; so the laws that couple kinds add {full - rank(rows_of(single), n)}")

for S, t in ((R.fixture1(), "Fixture 1"), (R.fixture2(), "Fixture 2")):
    h1_h0(S, t)
for S, t in ((R.fixture1(), "Fixture 1"), (R.fixture2(), "Fixture 2")):
    by_family(S, t)
