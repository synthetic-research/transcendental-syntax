"""Agent N: what dropping AtMostOnePartner (H3) at the duplicator's input sites does (evidence only).

d_fan: for each leaf j, two wires at the same input site ('k', j), one towards each copy:
  [-s_j ('k',j)(x), +s_j ('o1',j)(x)] and [-s_j ('k',j)(y), +s_j ('o2',j)(y)].
d_mark: the same with side markers in the input payloads: l.x for copy 1, r.y for copy 2
  (the markers of PI-anchor's relocation pi_v).
In a + K + d the wiring's ray at ('k', j) then has two partners, so a + K + d leaves R00's universe.
Classes are enumerated by agent M's brute-force enumerator (diagrams.py, no H3 assumed), and each
class's residual is compared with the separate copies rho1 a + rho2 a up to ~E.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
import stellar as M
import diagrams
from a1 import Setting, canon, resolve
import mll

L, R = M.colour(0), M.colour(1)


def residuals(X, cls, frozen):
    out = []
    for labels, edges in cls:
        sub = {}
        for (v, p), (w, q) in edges:
            assert M.unify_into(M.scope(X[labels[v]][p][3], v), M.scope(X[labels[w]][q][3], w), sub)
        used = {a for e in edges for a in e}
        star = []
        for v, k in enumerate(labels):
            for p, r in enumerate(X[k]):
                if (v, p) in used or r[0] == 'p' or r[2] in frozen:
                    continue
                star.append((r[2], r[1], resolve(M.scope(r[3], v), sub)))
        out.append(star)
    return out


def fan(S, marked):
    d = []
    for j in range(S.n):
        x, y = ('v', 'x'), ('v', 'y')
        px = ('f', '.', (L, x)) if marked else x
        py = ('f', '.', (R, y)) if marked else y
        d.append([('s', -S.s[j], ('k', j), px), ('s', S.s[j], ('o1', j), x)])
        d.append([('s', -S.s[j], ('k', j), py), ('s', S.s[j], ('o2', j), y)])
    return d


def run(A, vmax):
    S = Setting(A)
    print('Sector |- %s, %d members' % (mll.show(A), len(S.members)))
    for marked in (False, True):
        for idx, a in enumerate(S.members):
            X = a + S.K + fan(S, marked)
            edges, partners = M.links(X)
            maxp = max(partners.values())
            cls, alld = diagrams.classes_upto(X, vmax)
            res = residuals(X, cls, S.frozen)
            classes_per_star = Counter(frozenset(r[0][0] for r in st) for st in res)
            print('  %s member %d (stars %s): max partners %d; %d classes; separate copies: %s'
                  % ('marked' if marked else 'plain ', idx,
                     [sorted(r[2][1] for r in st if r[0] == 's') for st in a], maxp, len(cls),
                     canon(res) == S.target[idx]))
            if canon(res) != S.target[idx]:
                kinds = Counter(tuple(sorted({r[0][0] for r in st})) for st in res)
                print('      residual stars by copies used:', dict(kinds))


if __name__ == '__main__':
    X, Xn = ('a', 0, 1), ('a', 0, -1)
    run(('p', ('p', Xn, Xn), ('t', X, X)), 6)
    run(('p', Xn, ('p', Xn, X)), 8)
