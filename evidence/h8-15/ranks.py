"""Ranks over F_3 of H8-15's two constraint systems, on the fixtures of reproduce.py.
Checks the claim that both systems are homogeneous linear over F_3, that the admitted counts are 3^(n - rank),
and compares the two systems' row spaces directly (equal row spaces <=> equal solution sets, for homogeneous systems).
Usage: python3 -I ranks.py"""
import importlib.util, pathlib
here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("reproduce", here / "reproduce.py")
R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
P = 3

def matrix(forms, n):
    rows = []
    for ix, cf, k in forms:
        row = [0] * n
        for i, v in zip(ix, cf):
            row[i] = v % P
        rows.append(row)
    return rows

def rank(rows, n):
    rows = [r[:] for r in rows]; rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % P), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 if rows[rk][col] % P == 1 else 2          # 2 * 2 = 1 mod 3
        rows[rk] = [(x * inv) % P for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % P:
                f = rows[i][col]
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def report(S, expect):
    coords = S.coordinates(); n = len(coords)
    lf = R.compile_forms(S.local_laws(), coords); tf = R.compile_forms(S.total_laws(), coords)
    inhom = sum(1 for f in lf + tf if f[2] % P)
    ml, mt = matrix(lf, n), matrix(tf, n)
    rl, rt, rs = rank(ml, n), rank(mt, n), rank(ml + mt, n)
    print(f"{S.name[:60]}…")
    print(f"  coordinates {n}; distinct forms: local {len(lf)}, total {len(tf)}; forms with a nonzero constant: {inhom}")
    print(f"  rank over F_3: local {rl}, total {rt}, both stacked {rs}; same row space: {rl == rt == rs}")
    print(f"  solutions 3^(n - rank) = 3^{n - rl} = {P ** (n - rl)}; reproduced count {expect}; agree: {P ** (n - rl) == expect}")
    by_kind = {}
    for c in coords: by_kind[c[0]] = by_kind.get(c[0], 0) + 1
    print(f"  coordinates by kind: {by_kind}")
    return coords, lf

c1, lf1 = report(R.fixture1(), 81)
report(R.fixture1(z_thetas=(1, 2)), 81)
report(R.fixture2(), 9)
D = R.fixture1_restricted(); dc = D.coordinates(); df = R.compile_forms(D.local_laws(), dc)
rd = rank(matrix(df, len(dc)), len(dc))
print(f"restriction: Δ-coordinates {len(dc)}, rank {rd}, valid Δ-records 3^{len(dc) - rd} = {P ** (len(dc) - rd)}")
# the restriction map on solution spaces is the coordinate projection; its fibre dimension is dim ker(Γ) - dim image
pos = {x: i for i, x in enumerate(c1)}
keep = [pos[x] for x in dc]
# dim of image of ker(Γ-system) under projection = n_Δ - rank of (Γ-system's row space restricted ...): compute by brute force on a kernel basis
def kernel_basis(rows, n):
    # reduced row echelon, then free columns
    rows = [r[:] for r in rows]; piv_cols = []; rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % P), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 if rows[rk][col] % P == 1 else 2
        rows[rk] = [(x * inv) % P for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % P:
                f = rows[i][col]; rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        piv_cols.append(col); rk += 1
    free = [c for c in range(n) if c not in piv_cols]; basis = []
    for fc in free:
        v = [0] * n; v[fc] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = (-rows[i][fc]) % P
        basis.append(v)
    return basis
kb = kernel_basis(matrix(lf1, len(c1)), len(c1))
img = [[v[i] for i in keep] for v in kb]
ri = rank(img, len(dc))
print(f"  kernel of fixture 1: dimension {len(kb)}; image under restriction: dimension {ri}; fibre dimension {len(kb) - ri}, so 3^{len(kb) - ri} = {P ** (len(kb) - ri)} lifts each; surjective onto valid Δ-records: {ri == len(dc) - rd}")
print("  a kernel basis of fixture 1, by coordinate:")
for v in kb:
    print("   ", {str(c1[i]): x for i, x in enumerate(v) if x})
S2 = R.fixture2(); c2 = S2.coordinates(); lf2 = R.compile_forms(S2.local_laws(), c2)
print("  a kernel basis of fixture 2, by coordinate:")
for v in kernel_basis(matrix(lf2, len(c2)), len(c2)):
    print("   ", {str(c2[i]): x for i, x in enumerate(v) if x})
S1v = R.fixture1(z_thetas=(1, 2)); c1v = S1v.coordinates(); lf1v = R.compile_forms(S1v.local_laws(), c1v)
print("  a kernel basis of fixture 1's 14-coordinate variant:")
for v in kernel_basis(matrix(lf1v, len(c1v)), len(c1v)):
    print("   ", {str(c1v[i]): x for i, x in enumerate(v) if x})
