"""Run F3's two counterexamples through the sources' executor (TFa-vh.py).

Usage: python3 -I ce_check.py PATH_TO_TFa-vh.py
"""
import importlib.util, sys
spec = importlib.util.spec_from_file_location("vh", sys.argv[1])
vh = importlib.util.module_from_spec(spec)
sys.modules["vh"] = vh
spec.loader.exec_module(vh)
ray, hat, L, Rr = vh.ray, vh.hat, vh.L, vh.Rr
a, b = hat("a"), hat("b")

def report(name, M, T, TY):
    X = list(M) + list(T)
    side = [0] * len(M) + [1] * len(T)
    P = vh.partners(X, TY, "Dc")
    res, info = vh.verdict(M, T, TY, VB=10, detail=True)
    alt, _ = vh.splits(X, side, TY)
    ds, ov = vh.diagrams(X, P, 10)
    print(f"== {name}: typed={vh.typed(X, TY)} h3c={vh.h3c_ok(X, side, TY, P)} verdict={res} info={info}")
    print(f"   alternatives (star -> split): {alt}")
    for verts, links in ds:
        labels = [("S",) + tuple(alt[i]) if i in alt else ("X", i) for i in verts]
        rep = len(labels) != len(set(labels))
        print(f"   diagram stars={list(verts)} links={len(links)} replicating={rep}")

# CE1: {d:B, d':B, y R00}; M = [+d(a),-y(l),-y(r)] + [+d(b),-y(l),-y(r)], T = [+d'(a),+y(l)] + [+d'(b),+y(r)]
report("CE1 (no replication on a forest skeleton)",
       [[ray(+1, "d", a), ray(-1, "y", L), ray(-1, "y", Rr)], [ray(+1, "d", b), ray(-1, "y", L), ray(-1, "y", Rr)]],
       [[ray(+1, "dp", a), ray(+1, "y", L)], [ray(+1, "dp", b), ray(+1, "y", Rr)]],
       {"d": "B", "dp": "B"})
# CE2: {d:B, y R00}; M = [+d(a),-y(l)] + [+d(b),-y(r)], T = [+y(l)]
report("CE2 (single shadow on a tree skeleton)",
       [[ray(+1, "d", a), ray(-1, "y", L)], [ray(+1, "d", b), ray(-1, "y", Rr)]],
       [[ray(+1, "y", L)]],
       {"d": "B"})
