"""Agent P, check D (P3, evidence only): the action of arrows on realisers by the wired cut, up to ~E.

wired(gamma, f): gamma a member of |- C (C at sites Lw), f a member of |- C^perp, U (C^perp at Lw').
The wired cut = frozenCut(Lw', frozenCut(Lw, gamma, wiring), f) (LocalisedStellar.WiredCut); here each
frozen cut is executed (residuals of the classes), and the rays left at the frozen sites are dropped,
which is their erasure (a frozen ray is plain, so ~E forgets it). Plain rays are dropped at the end:
the result is the erased form E(.), compared up to presentation.

Checks: (1) the realiser emptyset of X^perp: id . emptyset is one star [-w'(x)] (naive_cut_execution);
(2) the admissible hull h(g) = id . g on realisers of X^perp; (3) F . g == F . h(g) for sign-tested
F (the S-contextual identity is the kernel of h), on samples.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from stellar import evaluate, links, components, scope, unify_into, solvable
from disp import subst, canon_star
from terms_util import dot, V, LL, RR, terms, unifies


def execute(X, L):
    """The residuals of the classes of X (H3, finitely many classes assumed and checked)."""
    Vd = evaluate(X, L)
    assert Vd.amop and Vd.finite, ('not linear', Vd.comp_info)
    edges, _ = links(X)
    out = []
    for comp in components(len(X), edges):
        cs = set(comp)
        ce = [e for e in edges if e[0][0] in cs]
        if len(ce) != len(comp) - 1:
            continue  # cyclic with no correct cover: no class (finiteness was checked)
        sub = {}
        ok = True
        for (i, p), (j, q) in ce:
            if not unify_into(scope(X[i][p][3], i), scope(X[j][q][3], j), sub):
                ok = False
                break
        if not ok:
            continue
        used = {(i, p) for e in ce for (i, p) in e}
        free = []
        for i in comp:
            for p, r in enumerate(X[i]):
                if (i, p) in used:
                    continue
                if r[0] == 's':
                    free.append(('s', r[1], r[2], subst(scope(r[3], i), sub)))
                else:
                    free.append(('p', subst(scope(r[1], i), sub)))
        out.append(free)
    return out


def drop_sites(X, sites):
    return [[r for r in s if not (r[0] == 's' and r[2] in sites)] for s in X]


def erase_plain(X):
    return [[r for r in s if r[0] == 's'] for s in X]


def wired(gamma, f, wires, Lw, Lw2, Lall):
    """wires: list of (leaf at w, sign there, leaf at w'): the wire [sign leaf_w, -sign leaf_w']."""
    W = [[('s', sg, a, V(0)), ('s', -sg, b, V(0))] for (a, sg, b) in wires]
    step1 = drop_sites(execute(gamma + W, Lall), Lw)
    step2 = drop_sites(execute(step1 + f, Lall), Lw2)
    return erase_plain(step2)


def canon_con(X):
    return tuple(sorted(repr(canon_star(s)) for s in X))


# Realisers of X^perp at leaf 0 (the member sign there is -); C^perp = X at leaf 1; context leaves 2..
# wire at the cut: + at leaf 0 (to meet the member's -0), - at leaf 1 (to meet f's +1).
wires = [(0, 1, 1)]
Lall = set(range(10))
idf = [[('s', 1, 1, V(0)), ('s', -1, 2, V(0))]]      # the axiom |- X, X^perp at leaves 1, 2


def h(g):
    return wired(g, idf, wires, {0}, {1}, Lall)


empty = []
print('(1) id . emptyset =', h(empty), ' (one star [-2(x)]: Lean naive_cut_execution, relocated)')
IY = dot(RR, V(9))
us = [u for u in terms(1, 2) if unifies(u, IY)]
reals = [empty] + [[[('s', -1, 0, u)]] for u in us]
reals += [[[('s', -1, 0, u), ('s', 1, 0, v)]] for u in us for v in [LL, dot(LL, V(0))] if not unifies(u, v)]
print('(2) sample realisers of X^perp:', len(reals))
for g in reals[:3] + reals[-3:]:
    print('    g =', g, ' h(g) =', h(g))

# sign-tested arrows X^perp -> U, as members of |- X, U (X at leaf 1), relocated outputs at 2..
Fs = {
    'axiom (U = X^perp)': [[('s', 1, 1, V(0)), ('s', -1, 2, V(0))]],
    'U = X^perp (x) (Y par Y^perp)': [[('s', 1, 1, V(0)), ('s', -1, 2, V(0))],
                                      [('s', 1, 3, V(1)), ('s', -1, 4, V(1))]],
    'lone leaf, U = Y^perp par Y': [[('s', 1, 1, V(5)), ('s', -1, 2, V(6)), ('s', 1, 3, V(6))]],
}
# NB the third is |- X, Y^perp par Y with the X leaf lone: a G-net (tensor-free sequent, one star).
def relocate(X, a, b):
    return [[(r[0], r[1], b, r[3]) if r[0] == 's' and r[2] == a else r for r in s] for s in X]


for name, F in Fs.items():
    same = all(canon_con(wired(g, F, wires, {0}, {1}, Lall)) ==
               canon_con(wired(relocate(h(g), 2, 0), F, wires, {0}, {1}, Lall)) for g in reals)
    distinct = len({canon_con(wired(g, F, wires, {0}, {1}, Lall)) for g in reals})
    print('(3)', name, ': F.g == F.h(g) on the sample:', same, '; distinct F.g:', distinct)
hs = {canon_con(h(g)) for g in reals}
gs = {canon_con(erase_plain(g)) for g in reals}
print('    distinct g up to ~E:', len(gs), '; distinct h(g):', len(hs))
