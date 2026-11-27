"""Check verifier V's local pair-selection lemma (evidence only):
for a one-variable object in Des(Gamma) with a star holding leaves lam, lam' that are not a dual
pair of one atom, choose v making both leaves tensor nodes of Gamma[v]; then split_v(Phi) + G has a
cyclic component for EVERY generic test G of Gamma[v] (so Phi fails every such test).
We check cyclicity of the dependency graph component of sigma_l directly (union-find on links)."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcheck import designs, fmt, CASES
from vmodel import anchored_success

def in_des(G, phi):
    # untyped Des: generic tests only (the typing is not used by the local lemma)
    for blocks, root in seq_structs(G):
        T = build_test(G, blocks, root, payload_generic(G))
        verdict, n, hit, rep = anchored_success(Const(phi + T), len(phi) + len(T) + 2, require_h3=True)
        if verdict is not True:
            return (False, None)
    return (True, None)
from vmodel import Const
from vformulas import seq_leaves, seq_structs, build_test, payload_generic, split, inst, atoms_of

def one_var(phi):
    return all(len({r[3] for r in st if r[0] == 's'}) == 1 for st in phi)

def component_cyclic(K, start):
    # dependency multigraph on stars: count vertices and edges of the component of `start`
    edges = set()
    for (i, p), ps in K.partners.items():
        for (j, q) in ps:
            edges.add(tuple(sorted([(i, p), (j, q)])))
    adj = {}
    for (a, b) in edges:
        adj.setdefault(a[0], []).append(b[0]); adj.setdefault(b[0], []).append(a[0])
    seen = {start}; stack = [start]
    while stack:
        u = stack.pop()
        for w in adj.get(u, []):
            if w not in seen:
                seen.add(w); stack.append(w)
    ne = sum(1 for (a, b) in edges if a[0] in seen)
    return ne >= len(seen)   # connected component with |E| >= |V| has a cycle

def check(G, name):
    info = {lf: (i, pos) for lf, i, pos in seq_leaves(G)}
    n_obj = n_ok = 0
    for phi in designs(G):
        if not one_var(phi) or not in_des(G, phi)[0]:
            continue
        for si, st in enumerate(phi):
            lfs = [r[2] for r in st]
            bad = None
            for l1, l2 in itertools.combinations(lfs, 2):
                (i1, p1), (i2, p2) = info[l1], info[l2]
                if not (i1 == i2 and p1 != p2):
                    bad = (l1, l2); break
            if bad is None:
                continue
            (i1, p1), (i2, p2) = info[bad[0]], info[bad[1]]
            v = {i: 't' for i in atoms_of(G)}
            v[i1] = 't' if p1 else 'p'
            if i2 != i1:
                v[i2] = 't' if p2 else 'p'
            elif (p1 != p2):
                raise RuntimeError('unreachable')
            Gv = [inst(f, v) for f in G]
            n_obj += 1
            allcyc = True
            for blocks, root in seq_structs(Gv):
                T = build_test(Gv, blocks, root, payload_generic(Gv))
                K = Const(split(phi) + T)
                if not component_cyclic(K, 2 * si):
                    allcyc = False
                    print('  NO CYCLE', name, fmt(phi), v, blocks, root)
                    break
            n_ok += allcyc
            break
    print(name, 'one-variable designs with a non-dual pair:', n_obj, 'cyclic against every generic test:', n_ok)

if __name__ == '__main__':
    for c in sys.argv[1:]:
        check(CASES[c], c)
