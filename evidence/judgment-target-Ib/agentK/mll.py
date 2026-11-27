"""Agent N: cut-free MLL proof nets without units, as linkings, for evidence only.

Formulas as in agent M's gnets.py: ('a', i, s) a literal (s = +1 for X_i, -1 for X_i^perp),
('t', A, B) a tensor, ('p', A, B) a par. A sequent is a list of formulas; its leaves are numbered
left to right across the formulas. A linking is a perfect matching of the leaves into dual pairs
{X_i, X_i^perp}; it is correct when every Danos-Regnier switching graph is a tree (MLL without MIX).

Unary arrows A -> B are linkings of [dual(A), B]; composition is the cut along B, computed by
following paths (MLL cut elimination on linkings). Degree-0 sign-tested arrows up to ~E are
exactly these (linkingToErased_bijective, linkingToErased_comp [Lean main]).
"""
import itertools


def dual(F):
    if F[0] == 'a':
        return ('a', F[1], -F[2])
    return ('p' if F[0] == 't' else 't', dual(F[1]), dual(F[2]))


def lits(F):
    if F[0] == 'a':
        return [(F[1], F[2])]
    return lits(F[1]) + lits(F[2])


def nleaves(F):
    return 1 if F[0] == 'a' else nleaves(F[1]) + nleaves(F[2])


def tensors(F):
    return 0 if F[0] == 'a' else (F[0] == 't') + tensors(F[1]) + tensors(F[2])


def pars(F):
    return 0 if F[0] == 'a' else (F[0] == 'p') + pars(F[1]) + pars(F[2])


def weight(F):
    """c(F) = tensors - pars: the degree of an arrow A -> B is c(A) - c(B)."""
    return tensors(F) - pars(F)


def defect(fs):
    return sum(nleaves(F) for F in fs) - 2 * (sum(tensors(F) for F in fs) + 1)


def show(F):
    if F[0] == 'a':
        return ('X%d' % F[1]) + ('' if F[2] == 1 else '^')
    return '(' + show(F[1]) + (' * ' if F[0] == 't' else ' | ') + show(F[2]) + ')'


class Seq:
    def __init__(self, fs):
        self.fs = list(fs)
        self.off, self.lit = [], []
        for F in self.fs:
            self.off.append(len(self.lit))
            self.lit += lits(F)
        self.n = len(self.lit)
        self.nodes = 0
        self.fixed = []       # tensor edges
        self.parc = []        # (par node, left child, right child)
        self.leafnode = {}
        counter = [0]
        for F in self.fs:
            self._build(F, counter)
        self.ntensor = sum(tensors(F) for F in self.fs)

    def _build(self, F, counter):
        if F[0] == 'a':
            v = self.nodes
            self.nodes += 1
            self.leafnode[counter[0]] = v
            counter[0] += 1
            return v
        l = self._build(F[1], counter)
        r = self._build(F[2], counter)
        v = self.nodes
        self.nodes += 1
        if F[0] == 't':
            self.fixed += [(v, l), (v, r)]
        else:
            self.parc.append((v, l, r))
        return v

    def linkings(self):
        """All perfect matchings of dual literals, as frozensets of frozenset pairs."""
        groups = {}
        for j, (i, s) in enumerate(self.lit):
            groups.setdefault(i, ([], []))[0 if s == 1 else 1].append(j)
        for i, (P, N) in groups.items():
            if len(P) != len(N):
                return
        atoms = sorted(groups)
        perms = [list(itertools.permutations(groups[i][1])) for i in atoms]
        for choice in itertools.product(*perms):
            pairs = []
            for i, perm in zip(atoms, choice):
                pairs += [frozenset((a, b)) for a, b in zip(groups[i][0], perm)]
            yield frozenset(pairs)

    def correct(self, L):
        """Danos-Regnier: every switching graph is a tree."""
        ax = [tuple(self.leafnode[x] for x in pr) for pr in L]
        V = self.nodes
        E = len(self.fixed) + len(ax) + len(self.parc)
        if E != V - 1:
            return False
        for choice in itertools.product((1, 2), repeat=len(self.parc)):
            par = list(range(V))

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x
            ok = True
            for a, b in itertools.chain(self.fixed, ax,
                                        ((p[0], p[c]) for p, c in zip(self.parc, choice))):
                ra, rb = find(a), find(b)
                if ra == rb:
                    ok = False
                    break
                par[ra] = rb
            if not ok:
                return False
        return True

    def nets(self):
        return [L for L in self.linkings() if self.correct(L)]


def partner(L):
    d = {}
    for pr in L:
        a, b = tuple(pr)
        d[a], d[b] = b, a
    return d


def cut(S1, L1, i, S2, L2, j):
    """Cut formula i of S1 against formula j of S2 (S2.fs[j] == dual(S1.fs[i])).
    Returns (S, L): the sequent S1 minus i followed by S2 minus j, and the composed linking.
    Raises if a closed loop (vicious circle) appears."""
    assert S2.fs[j] == dual(S1.fs[i])
    ni = nleaves(S1.fs[i])
    o1, o2 = S1.off[i], S2.off[j]
    p1, p2 = partner(L1), partner(L2)
    new1, new2 = {}, {}
    k = 0
    for x in range(S1.n):
        if not (o1 <= x < o1 + ni):
            new1[x] = k
            k += 1
    for x in range(S2.n):
        if not (o2 <= x < o2 + ni):
            new2[x] = k
            k += 1
    seen_cut = set()

    def follow(side, x):
        # x is a leaf on `side` (1 or 2) that we arrive at by a link; continue until a non-cut leaf
        while True:
            if side == 1:
                if x in new1:
                    return new1[x]
                pos = x - o1
                seen_cut.add(pos)
                side, x = 2, p2[o2 + pos]
            else:
                if x in new2:
                    return new2[x]
                pos = x - o2
                seen_cut.add(pos)
                side, x = 1, p1[o1 + pos]
    pairs = set()
    for x in new1:
        pairs.add(frozenset((new1[x], follow(1, p1[x]))))
    for x in new2:
        pairs.add(frozenset((new2[x], follow(2, p2[x]))))
    if len(seen_cut) != ni:
        raise ValueError('closed loop')
    fs = [F for t, F in enumerate(S1.fs) if t != i] + [F for t, F in enumerate(S2.fs) if t != j]
    return Seq(fs), frozenset(pairs)


def permute(S, L, order):
    """Reorder the formulas of S: the new formula t is the old formula order[t]."""
    fs = [S.fs[o] for o in order]
    T = Seq(fs)
    mp = {}
    for t, o in enumerate(order):
        for k in range(nleaves(S.fs[o])):
            mp[S.off[o] + k] = T.off[t] + k
    return T, frozenset(frozenset(mp[x] for x in pr) for pr in L)


# ---- unary arrows -------------------------------------------------------------------------

def hom(A, B):
    S = Seq([dual(A), B])
    return S, S.nets()


def comp(A, B, C, f, g):
    """g o f for f: A -> B and g: B -> C, as linkings."""
    S1, S2 = Seq([dual(A), B]), Seq([dual(B), C])
    _, L = cut(S1, f, 1, S2, g, 0)
    return L


def ident(A):
    n = nleaves(A)
    return frozenset(frozenset((k, n + k)) for k in range(n))


def crossing(A, f):
    """Number of links of f: A -> B between the input A^perp and the output B."""
    n = nleaves(A)
    return sum(1 for pr in f if len([x for x in pr if x < n]) == 1)
