"""Agent Q: formulas, correct linkings (degree-0 G-nets) and their composition.

Encoding as in agent M's gnets.py:
- ('a', i, s): the literal X_i (s = +1) or X_i^perp (s = -1);
- ('t', A, B): A (x) B;  ('p', A, B): A par B.
Leaves are numbered left to right through the sequent.

At degree 0 a G-net is a correct linking: every star has exactly two leaves, one positive and one
negative on one atom (the polar class), and the tree condition is Danos-Regnier correctness
(treeCondition_iff_correct [Lean main]; agent M's V5). So the arrows of S between objects of equal
t - p are the correct linkings of [A^perp, B], and composition is path composition
(linkingToErased_comp, degreeZeroIso [Lean main]; agent M's phase2 compares it with literal cut
elimination and with static fusion).

Correctness is checked against the switchings: for each switching (one premise per par node) the
formula edges form a forest; the linking is correct iff its links make every switching graph a
tree.  Distinct leaf partitions induced by the switchings are kept once.
"""
import itertools


def lit(i, s=1):
    return ('a', i, s)


X = lit(0, 1)
Xd = lit(0, -1)
Y = lit(1, 1)
Yd = lit(1, -1)


def dual(A):
    if A[0] == 'a':
        return ('a', A[1], -A[2])
    return ('p' if A[0] == 't' else 't', dual(A[1]), dual(A[2]))


def tensor(*As):
    """Right-nested tensor of one or more formulas."""
    if len(As) == 1:
        return As[0]
    return ('t', As[0], tensor(*As[1:]))


def par(*As):
    if len(As) == 1:
        return As[0]
    return ('p', As[0], par(*As[1:]))


def lolli(A, B):
    return ('p', dual(A), B)


def nleaves(A):
    return 1 if A[0] == 'a' else nleaves(A[1]) + nleaves(A[2])


def tp(A):
    if A[0] == 'a':
        return 0, 0
    t1, p1 = tp(A[1])
    t2, p2 = tp(A[2])
    return t1 + t2 + (A[0] == 't'), p1 + p2 + (A[0] == 'p')


def d(A):
    """t - p: the arrow A -> B has defect d(A) - d(B)."""
    t, p = tp(A)
    return t - p


def lits(A, acc=None):
    if acc is None:
        acc = []
    if A[0] == 'a':
        acc.append((A[1], A[2]))
    else:
        lits(A[1], acc)
        lits(A[2], acc)
    return acc


def show(A):
    if A[0] == 'a':
        nm = 'XYZWUV'[A[1]] if A[1] < 6 else 'X%d' % A[1]
        return nm if A[2] == 1 else nm + '~'
    op = '*' if A[0] == 't' else '|'
    return '(' + show(A[1]) + ' ' + op + ' ' + show(A[2]) + ')'


class Seq:
    def __init__(self, fs):
        self.fs = list(fs)
        self.atom, self.sign = [], []
        nodes = []          # (kind, id, left, right)
        nid = [0]
        leafnode = []

        def walk(A):
            if A[0] == 'a':
                me = nid[0]
                nid[0] += 1
                leafnode.append(me)
                self.atom.append(A[1])
                self.sign.append(A[2])
                return me
            l, r = walk(A[1]), walk(A[2])
            me = nid[0]
            nid[0] += 1
            nodes.append((A[0], me, l, r))
            return me
        for A in self.fs:
            walk(A)
        self.n = len(self.atom)
        self.k = sum(1 for nd in nodes if nd[0] == 't')
        self.defect = self.n - 2 * (self.k + 1)
        nv = nid[0]
        pars = [nd for nd in nodes if nd[0] == 'p']
        parts = set()
        for ch in itertools.product((0, 1), repeat=len(pars)):
            choice = {nd[1]: ch[q] for q, nd in enumerate(pars)}
            parent = list(range(nv))

            def f(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x
            for kind, me, l, r in nodes:
                if kind == 't':
                    parent[f(l)] = f(me)
                    parent[f(r)] = f(me)
                else:
                    c = l if choice[me] == 0 else r
                    parent[f(c)] = f(me)
            roots = {}
            lab = []
            for j in range(self.n):
                rt = f(leafnode[j])
                lab.append(roots.setdefault(rt, len(roots)))
            parts.add(tuple(lab))
        self.parts = sorted(parts)
        self.ncomp = [max(p) + 1 for p in self.parts]
        self.pos = {}
        self.neg = {}
        for j in range(self.n):
            (self.pos if self.sign[j] == 1 else self.neg).setdefault(self.atom[j], []).append(j)

    def balanced(self):
        return set(self.pos) == set(self.neg) and all(
            len(self.pos[a]) == len(self.neg[a]) for a in self.pos)


def correct_linkings(seq, limit=None):
    """All correct linkings of a sequent of defect 0, as frozensets of (pos, neg) pairs."""
    if seq.defect != 0 or not seq.balanced():
        return []
    order = sorted((j for a in seq.pos for j in seq.pos[a]))
    S = len(seq.parts)
    out = []
    used = [False] * seq.n

    def rec(idx, ufs, acc):
        if limit is not None and len(out) >= limit:
            return
        if idx == len(order):
            out.append(frozenset(acc))
            return
        a = order[idx]
        for b in seq.neg[seq.atom[a]]:
            if used[b]:
                continue
            new = []
            ok = True
            for s in range(S):
                par_ = ufs[s]
                ca, cb = seq.parts[s][a], seq.parts[s][b]
                while par_[ca] != ca:
                    ca = par_[ca]
                while par_[cb] != cb:
                    cb = par_[cb]
                if ca == cb:
                    ok = False
                    break
                p2 = list(par_)
                p2[ca] = cb
                new.append(p2)
            if not ok:
                continue
            used[b] = True
            acc.append((a, b))
            rec(idx + 1, new, acc)
            acc.pop()
            used[b] = False
    rec(0, [list(range(c)) for c in seq.ncomp], [])
    return out


def is_correct(seq, linking):
    if seq.defect != 0:
        return False
    for s, part in enumerate(seq.parts):
        par_ = list(range(seq.ncomp[s]))
        for a, b in linking:
            ca, cb = part[a], part[b]
            while par_[ca] != ca:
                ca = par_[ca]
            while par_[cb] != cb:
                cb = par_[cb]
            if ca == cb:
                return False
            par_[ca] = cb
    return True


_hom_cache = {}


def hom(A, B):
    """S(A, B) at degree 0: the correct linkings of [A^perp, B] (leaves of A^perp first)."""
    key = (A, B)
    if key not in _hom_cache:
        if d(A) != d(B):
            raise ValueError('not degree 0')
        _hom_cache[key] = correct_linkings(Seq([dual(A), B]))
    return _hom_cache[key]


def compose(A, B, C, f, g):
    """g . f for f: A -> B (linking on [A^perp, B]) and g: B -> C (on [B^perp, C]).
    Path composition through the wires: leaf j of B in f to leaf j of B^perp in g."""
    nA, nB, nC = nleaves(A), nleaves(B), nleaves(C)
    lf, lg = {}, {}
    for a, b in f:
        lf[a] = b
        lf[b] = a
    for a, b in g:
        lg[a] = b
        lg[b] = a
    # f's leaves: 0..nA-1 (A^perp), nA..nA+nB-1 (B). g's leaves: 0..nB-1 (B^perp), nB.. (C).
    out = []
    seen = set()
    ext = [('f', j) for j in range(nA)] + [('g', nB + j) for j in range(nC)]
    for s in ext:
        if s in seen:
            continue
        side, cur = s
        while True:
            if side == 'f':
                nxt = lf[cur]
                if nxt < nA:
                    end = ('f', nxt)
                    break
                side, cur = 'g', nxt - nA          # through the wire, into B^perp
            else:
                nxt = lg[cur]
                if nxt >= nB:
                    end = ('g', nxt)
                    break
                side, cur = 'f', nA + nxt          # through the wire, into B
        seen.add(s)
        seen.add(end)
        ren = lambda v: v[1] if v[0] == 'f' else nA + (v[1] - nB)
        x, y = ren(s), ren(end)
        out.append((x, y))
    # orient each pair (positive, negative) in the composite sequent [A^perp, C]
    sg = Seq([dual(A), C]).sign
    res = []
    for x, y in out:
        res.append((x, y) if sg[x] == 1 else (y, x))
    return frozenset(res)


def identity(A):
    n = nleaves(A)
    sg = Seq([dual(A), A]).sign
    return frozenset((n + j, j) if sg[n + j] == 1 else (j, n + j) for j in range(n))
