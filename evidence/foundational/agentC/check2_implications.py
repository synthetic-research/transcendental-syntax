"""Pole => local implications, provability comparisons, and measured observation (weight).

(i)  connected poles: every singleton cell sits at a leaf whose parent is a tensor (n >= 2);
(ii) acyclic poles: no cell meets both sides of a tensor node;
(iii) provable shapes: tree vs forest, per local test (shape level);
(iv) weight w(P) = 2|P| - n is constant on accepted arrows of a sequent exactly when kappa is.
"""
import sys, pickle
sys.path.insert(0, sys.argv[1])
from regcore import *

data = pickle.load(open(sys.argv[2], 'rb'))


def leaf_info(seq):
    """parent op of each leaf (None for a root atom) and, per tensor node, (left leaves, right leaves)."""
    parent = []
    tens = []

    def walk(s, off, par):
        if s == 'L':
            parent.append(par)
            return [off]
        op, a, b = s
        la = walk(a, off, op)
        lb = walk(b, off + nleaves(a), op)
        if op == 'T':
            tens.append((set(la), set(lb)))
        return la + lb

    off = 0
    for s in seq:
        walk(s, off, None)
        off += nleaves(s)
    return parent, tens


viol_i = {fam: 0 for fam in ('sw', 'wit')}
viol_ii = {fam: 0 for fam in ('sw', 'wit')}
conv_ii = {fam: 0 for fam in ('sw', 'wit')}
for seq, rows in data.items():
    n = seq_n(seq)
    parent, tens = leaf_info(seq)
    for (P, psw, pw) in rows:
        straddle = any((b & L) and (b & R) for b in P for (L, R) in tens)
        for fam, prof in (('sw', psw), ('wit', pw)):
            if n >= 2 and all(c == 1 for (c, b) in prof):
                for b in P:
                    if len(b) == 1 and parent[next(iter(b))] != 'T':
                        viol_i[fam] += 1
            if all(b == 0 for (c, b) in prof) and straddle:
                viol_ii[fam] += 1
print("(i) singleton cells away from tensor parents under connected poles:", viol_i)
print("(ii) straddling cells under acyclic poles:", viol_ii)

# (iii) provable sequent shapes
print()
for loc in LOCAL:
    prov = {}
    for pole in POLES:
        prov[pole] = {seq for seq, rows in data.items()
                      if any(LOCAL[loc](P) and accepted(psw, pole) for (P, psw, pw) in rows)}
    print(f"local={loc:5s}: #provable sequents per pole:", {p: len(s) for p, s in prov.items()})
    print(f"   forest-provable but not tree-provable: {len(prov['forest'] - prov['tree'])};"
          f" tree but not forest: {len(prov['tree'] - prov['forest'])}")
    ex = sorted(prov['forest'] - prov['tree'], key=lambda s: (seq_n(s), repr(s)))[:3]
    for s in ex:
        print("     e.g.", show_seq(s))

# (iv) weight per sequent among accepted arrows
print()
for pole in POLES:
    multi = 0
    for seq, rows in data.items():
        ws = {2 * len(P) - seq_n(seq) for (P, psw, pw) in rows if LOCAL['S1'](P) and accepted(psw, pole)}
        if len(ws) > 1:
            multi += 1
    print(f"{pole:8s}: sequents (S1) whose accepted arrows have more than one weight: {multi}")
