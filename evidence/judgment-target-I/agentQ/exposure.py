"""Agent Q: for |S(X,P)| = 1, S(P,X) non-empty, P != X (x) R (one atom, <= nmax leaves):
does the AC par-ancestor Pi0 of x0's tensor have a positive literal X among its children
(the simplest exposure)?  More generally: is some positive literal != x0 reachable from a par
ancestor of x0 through pars only (OUT-exposure)?  List those without exposure."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow, normal
nmax = int(sys.argv[1])
Lf, Tf, Pf = gen_all(nmax, (0,))

def leaves_ac(F, path=()):
    """yield (leaf literal, path of (node, child index)) in the AC tree, left to right as in binary(F)"""
    if F[0] == 'a':
        yield F, path; return
    for i, c in enumerate(F[1]):
        yield from leaves_ac(c, path + ((F, i),))

def par_reachable_pos(F):
    """positive literals reachable from F's root through par nodes only (F itself a par or literal)"""
    if F[0] == 'a': return 1 if F[2] == 1 else 0
    if F[0] == 'P': return sum(par_reachable_pos(c) for c in F[1])
    return 0

summ = Counter(); noexp = []
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        if F[0] == 'T' and ('a', 0, 1) in F[1]: continue        # P = X (x) R: handled
        P = binary(F)
        hXP = hom(X, P)
        if len(hXP) != 1 or not hom(P, X): continue
        D = hXP[0]
        Dmap = {}
        for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
        x0 = Dmap[0] - 1
        lv = list(leaves_ac(F))
        lit, path = lv[x0]
        # par ancestors of x0 (AC), and their non-spine children
        exposed = False
        for depth, (node, idx) in enumerate(path):
            if node[0] == 'P':
                for j, c in enumerate(node[1]):
                    if j != idx and par_reachable_pos(c) > 0:
                        exposed = True
        summ[('OUT-exposure', exposed)] += 1
        if not exposed: noexp.append(ashow(F))
print(dict(summ)); print(noexp[:15])
