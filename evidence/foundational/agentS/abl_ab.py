"""Ablations 2(a) and 2(b) for PI-anchor (agent S, #58 D2). Evidence only.

Uses verifier V's model (copied into vlib/): R01, strict anchored pole, generated tests
(interpretation I), generic payloads.
  (a) relocation without markers, or with unifiable markers;
  (b) instantiation per occurrence instead of per atom.
For each object (MLL nets on small sequents) report the first failing (v, test) or 'pass'.
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, anchored_success, V, C, dot
from vformulas import (seq_leaves, inst, seq_structs, build_test, payload_generic,
                       relocate, all_v)

ML_OK, MR_OK = dot(C('r'), C('l')), dot(C('r'), C('r'))

def relocate_with(stars, ml, mr):
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's':
                (k, path) = r[2]
                d = path[-1]
                m = ml if d == 'l' else mr
                ns.append(('s', r[1], (k, path[:-1]), r[3] if m is None else dot(m, r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def inst_occ(f, w, path=()):
    """Per-occurrence instantiation: w maps a leaf path (within formula) to 't'/'p'."""
    if f[0] == 'at':
        return (w[path], f, f)
    return (f[0], inst_occ(f[1], w, path + ('l',)), inst_occ(f[2], w, path + ('r',)))

def leaf_paths(f, path=()):
    if f[0] == 'at':
        return [path]
    return leaf_paths(f[1], path + ('l',)) + leaf_paths(f[2], path + ('r',))

def run(G, phi, instances, reloc, label):
    for tag, Gv in instances:
        for blocks, root in seq_structs(Gv):
            T = build_test(Gv, blocks, root, payload_generic(Gv))
            U = Const(phi + reloc(T))
            verdict, n, hit, rep = anchored_success(U, 2 * len(phi) + len(T) + 2)
            if verdict is not True:
                return f"{label}: FAIL at {tag}, test blocks={blocks} root={root}: classes={n} hit={hit}"
    return f"{label}: pass"

def uniform_instances(G):
    for v in all_v(G):
        yield (f"v={v}", [inst(f, v) for f in G])

def occurrence_instances(G):
    per = [leaf_paths(f) for f in G]
    slots = [(k, p) for k, ps in enumerate(per) for p in ps]
    for combo in itertools.product('tp', repeat=len(slots)):
        w = {}
        for (k, p), c in zip(slots, combo):
            w.setdefault(k, {})[p] = c
        yield (f"w={combo}", [inst_occ(f, w[k]) for k, f in enumerate(G)])

X, Xp, Y, Yp = ('at', 0, True), ('at', 0, False), ('at', 1, True), ('at', 1, False)
x, y = V('x'), V('y')
cases = {
    'id |- X, X^p': ([X, Xp], [[('s', +1, (0, ()), x), ('s', -1, (1, ()), x)]]),
    'id |- X par X^p': ([('p', X, Xp)], [[('s', +1, (0, ('l',)), x), ('s', -1, (0, ('r',)), x)]]),
    'net |- X(x)Y, X^p, Y^p': ([('t', X, Y), Xp, Yp],
                               [[('s', +1, (0, ('l',)), x), ('s', -1, (1, ()), x)],
                                [('s', +1, (0, ('r',)), y), ('s', -1, (2, ()), y)]]),
}
for name, (G, phi) in cases.items():
    print('==', name)
    print(run(G, phi, uniform_instances(G), lambda T: relocate_with(T, ML_OK, MR_OK), 'markers, uniform  '))
    print(run(G, phi, uniform_instances(G), lambda T: relocate_with(T, None, None), 'no markers        '))
    print(run(G, phi, uniform_instances(G), lambda T: relocate_with(T, dot(C('r'), V('Zm')), MR_OK), 'unifiable markers '))
    print(run(G, phi, occurrence_instances(G), lambda T: relocate_with(T, ML_OK, MR_OK), 'per occurrence    '))
