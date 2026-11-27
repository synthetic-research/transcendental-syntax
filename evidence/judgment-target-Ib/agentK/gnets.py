"""Agent M: sequents, dual witness families and G-nets (P, C), from the Lean definitions.

- Formulas: ('a', i, s) a literal (s = +1 for X_i, -1 for X_i^perp); ('t', A, B); ('p', A, B).
- Leaves are numbered left to right; the members' sign at a leaf is s (placedSign: positive at X_i).
- DualWitFamily (CellNetPartitions.lean): one W_C in Wit(C^dual) per formula, united. Wit(C^dual)
  fuses one block of each side at a tensor of C and unites at a par of C.
- A G-net (GNets.lean, structure GNet): a star partition P of the leaves (one star per block),
  a class partition C refining P (one variable per class in each star), with
  (c) VariableClasses: a class sits on one atom and has at most one positive leaf;
  PolarConflict: every star has a class with a positive and a negative leaf;
  (e) Tree(W, P) for every W in DualWitFamily (Orth, PartitionOrthogonality.lean).
"""
import itertools
from stellar import colour


def formulas(maxleaves, atoms):
    F = {1: [('a', i, s) for i in atoms for s in (1, -1)]}
    for n in range(2, maxleaves + 1):
        F[n] = [(c, A, B) for k in range(1, n) for A in F[k] for B in F[n - k] for c in ('t', 'p')]
    return F


def size(A):
    return 1 if A[0] == 'a' else size(A[1]) + size(A[2])


def tensors(A):
    return 0 if A[0] == 'a' else (A[0] == 't') + tensors(A[1]) + tensors(A[2])


class Sequent:
    def __init__(self, fs):
        self.fs = list(fs)
        self.atom, self.sign = [], []
        wits = []
        for A in self.fs:
            wits.append(self._wit(A))
        self.n = len(self.atom)
        self.k = sum(tensors(A) for A in self.fs)
        self.WG = sorted({frozenset().union(*c) for c in itertools.product(*wits)},
                         key=lambda W: sorted(sorted(b) for b in W))
        self.WG = [list(W) for W in self.WG]

    def _wit(self, A):
        if A[0] == 'a':
            j = len(self.atom)
            self.atom.append(A[1])
            self.sign.append(A[2])
            return {frozenset([frozenset([j])])}
        Wl, Wr = self._wit(A[1]), self._wit(A[2])
        if A[0] == 't':   # C = B (x) C': its dual is a par: fuse a block of each side
            return {frozenset((W1 - {b1}) | (W2 - {b2}) | {b1 | b2})
                    for W1 in Wl for W2 in Wr for b1 in W1 for b2 in W2}
        return {W1 | W2 for W1 in Wl for W2 in Wr}  # a par: its dual is a tensor: unite


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def f(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def u(self, a, b):
        ra, rb = self.f(a), self.f(b)
        if ra == rb:
            return False
        self.p[ra] = rb
        return True


def is_tree(W, P, n):
    """G(W, P) for two partitions of the same n leaves: connected and acyclic."""
    V = len(W) + len(P)
    if n != V - 1:
        return False
    iw = {x: i for i, b in enumerate(W) for x in b}
    ip = {x: len(W) + i for i, b in enumerate(P) for x in b}
    uf = UF(V)
    return all(uf.u(iw[x], ip[x]) for x in range(n))


def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def star_partitions(seq):
    """The star partitions satisfying (e)."""
    out = []
    for P in set_partitions(range(seq.n)):
        if len(P) != seq.k + 1:
            continue
        P = [frozenset(b) for b in P]
        if all(is_tree(W, P, seq.n) for W in seq.WG):
            out.append(P)
    return out


def block_classes(seq, block):
    """Class partitions of one star satisfying (c) and PolarConflict."""
    out = []
    for cp in set_partitions(sorted(block)):
        ok, polar = True, False
        for c in cp:
            if len({seq.atom[j] for j in c}) != 1:
                ok = False
                break
            pos = sum(1 for j in c if seq.sign[j] == 1)
            if pos > 1:
                ok = False
                break
            if pos == 1 and len(c) - pos >= 1:
                polar = True
        if ok and polar:
            out.append([frozenset(c) for c in cp])
    return out


def canon(P, C):
    key = lambda b: sorted(b)
    return (tuple(sorted(P, key=key)), tuple(sorted(C, key=key)))


def gnets(seq, linear_only=False):
    res = []
    for P in star_partitions(seq):
        per = [block_classes(seq, b) for b in P]
        for combo in itertools.product(*per):
            C = [c for cp in combo for c in cp]
            if linear_only and not is_linear(seq, C):
                continue
            res.append(canon(P, C))
    return res


def is_linear(seq, C):
    for c in C:
        pos = sum(1 for j in c if seq.sign[j] == 1)
        if not (pos == 1 and len(c) == 2):
            return False
    return True


def net_constellation(seq, net):
    """The stars of the G-net: one star per block, +-leaf(z) with z the class variable."""
    P, C = net
    cls = {j: k for k, c in enumerate(C) for j in c}
    return [[('s', seq.sign[j], j, ('v', cls[j])) for j in sorted(b)] for b in P]


def colour_tree(seq, W, c):
    """T_{W,c}: one star per block of W, with the tests' sign and the constant c(leaf)."""
    return [[('s', -seq.sign[j], j, colour(c[j])) for j in sorted(b)] for b in W]


def colour_stars(seq, c, leaves=None):
    """One one-ray star per leaf (colourStars): [-+leaf(c leaf)]."""
    if leaves is None:
        leaves = range(seq.n)
    return [[('s', -seq.sign[j], j, colour(c[j]))] for j in leaves]
