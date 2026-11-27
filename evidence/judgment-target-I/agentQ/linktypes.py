"""Agent Q: classify the internal links of a correct net on |- c, Theta (c a literal conclusion):
good (the end with c's sign is nearer to c in every switching), anti (the other end always nearer),
mixed.  Uses the switching partitions of qlib.Seq: in a switching, the leaf partition into
components of the formula forest; the links make a tree on components.
Test (M): if every internal link of Delta: X -> P is mixed, then every t: P -> X has a good link,
and (M1) its link at x0* is good."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow


def near_end(seq, part, links, c, link):
    """In the switching with leaf partition `part`, the tree on components with the links as edges.
    Return the end of `link` nearer to the leaf c."""
    ncomp = max(part) + 1
    adj = {i: [] for i in range(ncomp)}
    for (p, q) in links:
        if (p, q) == link: continue
        adj[part[p]].append(part[q]); adj[part[q]].append(part[p])
    # component-graph without the link: find the side of c
    seen = {part[c]}; st = [part[c]]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    p, q = link
    if part[p] in seen and part[q] not in seen: return p
    if part[q] in seen and part[p] not in seen: return q
    raise AssertionError('not a tree')


def classify(seq, links, c):
    """links: list of (pos, neg); c: the conclusion leaf.  Returns {link: 'good'|'anti'|'mixed'}."""
    sc = seq.sign[c]
    res = {}
    for L in links:
        if c in L: continue
        ends = set()
        for part in seq.parts:
            e = near_end(seq, part, links, c, L)
            ends.add(seq.sign[e] == sc)
        res[L] = 'good' if ends == {True} else ('anti' if ends == {False} else 'mixed')
    return res


if __name__ == '__main__':
    nmax = int(sys.argv[1])
    Lf, Tf, Pf = gen_all(nmax, (0,))
    summ = Counter(); ex = {}
    for n in range(3, nmax + 1):
        for F in Lf[n] + Tf[n] + Pf[n]:
            t_, p_, b = stats(F)
            if t_ - p_ != 0 or b != {0: 1}: continue
            P = binary(F)
            hXP, hPX = hom(X, P), hom(P, X)
            if not hXP or not hPX: continue
            sD = Seq([Xd, P]); sT = Seq([dual(P), X])
            for D in hXP:
                cD = classify(sD, list(D), 0)
                Dmap = {}
                for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
                x0 = Dmap[0] - 1
                kinds = set(cD.values())
                for t in hPX:
                    cT = classify(sT, list(t), n)
                    tgood = 'good' in cT.values()
                    # link of t at x0* (leaf x0 of P^perp has index x0)
                    L1 = [l for l in t if x0 in l][0]
                    in1 = cT.get(L1) == 'good'
                    key = ('Delta kinds', tuple(sorted(kinds)), 't has good', tgood, 'IN(1)', in1)
                    summ[key] += 1; ex.setdefault(key, ashow(F))
    for kk in sorted(summ, key=str): print(summ[kk], kk, ex[kk])
