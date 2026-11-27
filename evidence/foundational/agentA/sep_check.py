"""Exhaustive checks for M2 (agent A): G-nets as block partitions with variable classes.

A G-net on a sequent is modelled as in the phase report and the Lean definitions:
- blocks partition the leaves; each block is split into variable classes;
- a class sits on one atom index and holds at most one positive leaf;
- every block has a class with a positive and a negative leaf (polar pair);
- Danos-Regnier correctness: every switching graph is a tree (the tree condition, by
  treeCondition_iff_correct on main).

Composition is block fusion along the cut wires: blocks joined through wires merge, variable
classes joined through wires merge, wire ends are removed (IsFusion's specification).

Checked:
1. closure: the fusion of two G-nets is a G-net (a sanity check of this model against main's
   GNet.fuseBlocks_gnet);
2. the block-wire graph of a cut of two G-nets is a forest;
3. closure of the sub-sectors Lin, NoCopy and NoLone under fusion;
4. grade necessity: |q|_1 <= delta and parity for all G-nets; q <= 0 for NoLone; q = 0 and
   delta even for Lin.
Finite checks look for counterexamples; they prove nothing universal.
"""
import itertools
import sys

# ---------- formulas ----------
# ('a', i, s): literal, s = +1 for X_i, -1 for X_i^perp; ('t', F, G); ('p', F, G)

def dual(f):
    if f[0] == 'a':
        return ('a', f[1], -f[2])
    if f[0] == 't':
        return ('p', dual(f[1]), dual(f[2]))
    return ('t', dual(f[1]), dual(f[2]))


def leaves(f, path=()):
    if f[0] == 'a':
        return [(path, (f[1], f[2]))]
    return leaves(f[1], path + (0,)) + leaves(f[2], path + (1,))


def nodes(f, path=()):
    """Connective nodes: (path, kind)."""
    if f[0] == 'a':
        return []
    return [(path, f[0])] + nodes(f[1], path + (0,)) + nodes(f[2], path + (1,))


def tensors(f):
    return sum(1 for _, k in nodes(f) if k == 't')


def formulas(maxleaves, atoms):
    """All formulas with at most maxleaves leaves over the given atoms."""
    by_n = {1: [('a', i, s) for i in atoms for s in (1, -1)]}
    for n in range(2, maxleaves + 1):
        out = []
        for k in range(1, n):
            for a in by_n[k]:
                for b in by_n[n - k]:
                    out.append(('t', a, b))
                    out.append(('p', a, b))
        by_n[n] = out
    return by_n

# ---------- sequents ----------

class Seq:
    def __init__(self, fs):
        self.fs = list(fs)
        self.leaves = []  # (formula index, path, atom, sign)
        for i, f in enumerate(self.fs):
            for p, (a, s) in leaves(f):
                self.leaves.append((i, p, a, s))
        self.n = len(self.leaves)
        self.kt = sum(tensors(f) for f in self.fs)
        self.delta = self.n - 2 * (self.kt + 1)
        self.index = {(l[0], l[1]): j for j, l in enumerate(self.leaves)}
        self.nodes = []
        for i, f in enumerate(self.fs):
            for p, k in nodes(f):
                self.nodes.append((i, p, k))
        self.nindex = {(nd[0], nd[1]): j for j, nd in enumerate(self.nodes)}

    def charge(self):
        q = {}
        for (_, _, a, s) in self.leaves:
            q[a] = q.get(a, 0) + s
        return q


def find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x


def dr_correct(seq, blockof):
    """blockof: leaf index -> block id (0..B-1). Every switching graph is a tree."""
    B = max(blockof) + 1 if blockof else 0
    nb = B
    nn = len(seq.nodes)
    V = nb + nn
    pars = [j for j, nd in enumerate(seq.nodes) if nd[2] == 'p']
    for choice in itertools.product((0, 1), repeat=len(pars)):
        keep = {pars[k]: choice[k] for k in range(len(pars))}
        par = list(range(V))
        edges = 0
        ok = True

        def add(u, v):
            nonlocal edges, ok
            ru, rv = find(par, u), find(par, v)
            edges += 1
            if ru == rv:
                ok = False
            else:
                par[ru] = rv
        # leaf edges
        for j, (i, p, a, s) in enumerate(seq.leaves):
            if p:
                parent = seq.nindex[(i, p[:-1])]
                if parent in keep and keep[parent] != p[-1]:
                    continue
                add(blockof[j], nb + parent)
        for j, (i, p, k) in enumerate(seq.nodes):
            if p:
                parent = seq.nindex[(i, p[:-1])]
                if parent in keep and keep[parent] != p[-1]:
                    continue
                add(nb + j, nb + parent)
        if not ok:
            return False
        roots = {find(par, x) for x in range(V)}
        if len(roots) != 1:
            return False
    return True


def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for k in range(len(part)):
            yield part[:k] + [[first] + part[k]] + part[k + 1:]


def class_partitions(seq, block):
    """Valid class partitions of one block: one atom per class, <= 1 positive, some polar class."""
    out = []
    for cp in set_partitions(block):
        good = True
        polar = False
        for c in cp:
            atoms = {seq.leaves[j][2] for j in c}
            pos = sum(1 for j in c if seq.leaves[j][3] == 1)
            neg = len(c) - pos
            if len(atoms) != 1 or pos > 1:
                good = False
                break
            if pos == 1 and neg >= 1:
                polar = True
        if good and polar:
            out.append([tuple(sorted(c)) for c in cp])
    return out


def gnets(seq):
    """All G-nets: list of (blocks, classes) with blocks a list of tuples, classes a list of tuples."""
    res = []
    for bp in set_partitions(range(seq.n)):
        blockof = [0] * seq.n
        for b, blk in enumerate(bp):
            for j in blk:
                blockof[j] = b
        if not dr_correct(seq, blockof):
            continue
        per_block = [class_partitions(seq, blk) for blk in bp]
        if any(not x for x in per_block):
            continue
        for combo in itertools.product(*per_block):
            classes = [c for cp in combo for c in cp]
            res.append(([tuple(sorted(b)) for b in bp], classes))
    return res

# ---------- sub-sectors ----------

def class_sig(seq, c):
    pos = sum(1 for j in c if seq.leaves[j][3] == 1)
    return pos, len(c) - pos


def is_lin(seq, net):
    return all(class_sig(seq, c) == (1, 1) for c in net[1])


def is_nocopy(seq, net):
    return all(class_sig(seq, c)[1] <= 1 for c in net[1])


def is_nolone(seq, net):
    return all(len(c) >= 2 for c in net[1])

# ---------- composition by fusion ----------

def compose(sa, na, sb, nb_):
    """sa = A :: Gamma, sb = A^perp :: Delta; cut formula index 0 in both.
    Returns (seq on Gamma ++ Delta, net, forest flag)."""
    A = sa.fs[0]
    assert sb.fs[0] == dual(A)
    # global entries: ('a', j) for leaves of sa, ('b', j) for leaves of sb
    blocksA, classesA = na
    blocksB, classesB = nb_
    bofA = {j: k for k, b in enumerate(blocksA) for j in b}
    bofB = {j: k for k, b in enumerate(blocksB) for j in b}
    cofA = {j: k for k, c in enumerate(classesA) for j in c}
    cofB = {j: k for k, c in enumerate(classesB) for j in c}
    nbA, nbB = len(blocksA), len(blocksB)
    ncA, ncB = len(classesA), len(classesB)
    bpar = list(range(nbA + nbB))
    cpar = list(range(ncA + ncB))
    forest = True
    wires = []
    for p, _ in leaves(A):
        ja = sa.index[(0, p)]
        jb = sb.index[(0, p)]
        wires.append((ja, jb))
        ra, rb = find(bpar, bofA[ja]), find(bpar, nbA + bofB[jb])
        if ra == rb:
            forest = False
        else:
            bpar[ra] = rb
        ca, cb = find(cpar, cofA[ja]), find(cpar, ncA + cofB[jb])
        if ca != cb:
            cpar[ca] = cb
    # result sequent Gamma ++ Delta
    rs = Seq(sa.fs[1:] + sb.fs[1:])
    # map surviving leaves
    def newidx(side, j):
        i, p, a, s = (sa if side == 'a' else sb).leaves[j]
        if i == 0:
            return None
        if side == 'a':
            return rs.index[(i - 1, p)]
        return rs.index[(len(sa.fs) - 1 + i - 1, p)]
    comp_blocks = {}
    comp_classes = {}
    for side, s_, bof, cof, boff, coff in (('a', sa, bofA, cofA, 0, 0), ('b', sb, bofB, cofB, nbA, ncA)):
        for j in range(s_.n):
            nj = newidx(side, j)
            if nj is None:
                continue
            comp_blocks.setdefault(find(bpar, boff + bof[j]), []).append(nj)
            comp_classes.setdefault(find(cpar, coff + cof[j]), []).append(nj)
    # vanished components: blocks with all entries removed
    allroots = {find(bpar, x) for x in range(nbA + nbB)}
    vanished = len(allroots) - len(comp_blocks)
    net = ([tuple(sorted(b)) for b in comp_blocks.values()],
           [tuple(sorted(c)) for c in comp_classes.values()])
    return rs, net, forest, vanished


def is_gnet(seq, net):
    blocks, classes = net
    if sorted(j for b in blocks for j in b) != list(range(seq.n)):
        return False
    blockof = [0] * seq.n
    for k, b in enumerate(blocks):
        for j in b:
            blockof[j] = k
    if not dr_correct(seq, blockof):
        return False
    cls_of_block = {}
    for c in classes:
        bs = {blockof[j] for j in c}
        if len(bs) != 1:
            return False
        cls_of_block.setdefault(bs.pop(), []).append(c)
    for k, b in enumerate(blocks):
        cs = cls_of_block.get(k, [])
        polar = False
        for c in cs:
            atoms = {seq.leaves[j][2] for j in c}
            pos, neg = class_sig(seq, c)
            if len(atoms) != 1 or pos > 1:
                return False
            if pos == 1 and neg >= 1:
                polar = True
        if not polar:
            return False
    return True

# ---------- separation (completeness of ~E on the sign-tested sector), abstract model ----------
# A test: optional blank (one isolated correct class), T-stars (sets of leaves), a ground
# payload kappa[leaf] on each covered leaf. Against a G-net (stars, classes): the dependency
# graph is bipartite (member stars, T-stars), one edge per covered leaf. A component with a
# cycle has no class; a tree component is one class, correct iff every variable class is
# kappa-constant on its covered leaves. Orthogonal iff exactly one correct class in total.

def evaluate(seq, net, tstars, kappa, blank):
    blocks, classes = net
    bof = {j: k for k, b in enumerate(blocks) for j in b}
    tof = {j: t for t, ts in enumerate(tstars) for j in ts}
    nb = len(blocks)
    V = nb + len(tstars)
    par = list(range(V))
    edges_in = {}
    for j in range(seq.n):
        if j not in tof:
            continue
        u, v = bof[j], nb + tof[j]
        ru, rv = find(par, u), find(par, v)
        if ru != rv:
            par[ru] = rv
    comp_v = {}
    for x in range(V):
        comp_v.setdefault(find(par, x), []).append(x)
    comp_e = {}
    for j in range(seq.n):
        if j in tof:
            r = find(par, bof[j])
            comp_e[r] = comp_e.get(r, 0) + 1
    count = 1 if blank else 0
    for r, vs in comp_v.items():
        e = comp_e.get(r, 0)
        if e >= len(vs):
            continue  # a cycle: no saturated diagram
        # tree component: correct iff each class meeting it is kappa-constant on covered leaves
        ok = True
        for c in classes:
            if find(par, bof[c[0]]) != r:
                continue
            vals = {kappa[j] for j in c if j in tof}
            if len(vals) > 1:
                ok = False
                break
        if ok:
            count += 1
    return count == 1


def switching_partition(seq):
    """Union over formulas of the all-left switching partition (Q_sigma)."""
    blocks = []
    for i, f in enumerate(seq.fs):
        def q(g, path):
            if g[0] == 'a':
                return [[seq.index[(i, path)]]], [seq.index[(i, path)]]
            Q1, M1 = q(g[1], path + (0,))
            Q2, M2 = q(g[2], path + (1,))
            if g[0] == 't':
                Q = [b for b in Q1 if b != M1] + [b for b in Q2 if b != M2] + [M1 + M2]
                return Q, M1 + M2
            return Q1 + Q2, M1
        Q, _ = q(f, ())
        blocks += Q
    return blocks


def nonlone(net):
    return [c for c in net[1] if len(c) >= 2]


def star_content(net):
    blocks, classes = net
    bof = {j: k for k, b in enumerate(blocks) for j in b}
    cont = {}
    for c in classes:
        if len(c) >= 2:
            cont.setdefault(bof[c[0]], set()).add(c)
    return [frozenset(v) for v in cont.values()]


def kappa_for(seq, consistent_classes, all_classes):
    kappa = {}
    val = 0
    for c in all_classes:
        if c in consistent_classes or len(c) == 1:
            for j in c:
                kappa[j] = val
            val += 1
        else:
            for k, j in enumerate(c):
                kappa[j] = val + (1 if k == 0 else 0)
            val += 2
    return kappa


def separated(seq, n1, n2, W):
    singles = [[j] for j in range(seq.n)]
    # (a) connected failure tests, kappa injective on one member's classes
    for x, y in ((n1, n2), (n2, n1)):
        kappa = {}
        for k, c in enumerate(x[1]):
            for j in c:
                kappa[j] = k
        if evaluate(seq, x, W, kappa, True) != evaluate(seq, y, W, kappa, True):
            return 'a'
    if sorted(n1[1]) != sorted(n2[1]):
        return None  # (a) should have worked
    allc = n1[1]
    # (b) one-ray tests, consistent exactly on a set of non-lone classes
    c1, c2 = set(star_content(n1)), set(star_content(n2))
    if c1 != c2:
        for x, y, cx, cy in ((n1, n2, c1, c2), (n2, n1, c2, c1)):
            for B in cx - cy:
                for A in [B] + [Bp for Bp in cy if Bp < B]:
                    kappa = kappa_for(seq, set(A), allc)
                    if evaluate(seq, x, singles, kappa, False) != evaluate(seq, y, singles, kappa, False):
                        return 'b'
        return None
    # (c) same non-lone content: a lone leaf in different corresponding stars; join it to the other star
    for x, y in ((n1, n2), (n2, n1)):
        bx = {j: k for k, b in enumerate(x[0]) for j in b}
        by = {j: k for k, b in enumerate(y[0]) for j in b}
        for c in allc:
            if len(c) != 1:
                continue
            l = c[0]
            for cc in allc:
                if len(cc) < 2:
                    continue
                m = cc[0]
                # l and m in different stars of x, the same star of y
                if bx[l] != bx[m] and by[l] == by[m]:
                    Sl = {d for d in allc if len(d) >= 2 and bx[d[0]] == bx[l]}
                    kappa = kappa_for(seq, Sl, allc)
                    tst = [[l, m]] + [[j] for j in range(seq.n) if j not in (l, m)]
                    if evaluate(seq, x, tst, kappa, False) != evaluate(seq, y, tst, kappa, False):
                        return 'c'
    return None


def main3():
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    atoms = (0, 1, 2)
    fbyn = formulas(3, atoms)
    allf = [f for n in fbyn for f in fbyn[n]]
    seqs = set()
    frontier = {()}
    for _ in range(maxn):
        new = set()
        for ctx in frontier:
            used = sum(len(leaves(f)) for f in ctx)
            for f in allf:
                if used + len(leaves(f)) <= maxn:
                    new.add(tuple(sorted(ctx + (f,), key=repr)))
        frontier = new - seqs
        seqs |= new
    st = {'pairs': 0, 'a': 0, 'b': 0, 'c': 0, 'none': 0, 'W_not_tree': 0}
    for fs in sorted(seqs, key=repr):
        s = Seq(list(fs))
        if s.delta < 0:
            continue
        nets = gnets(s)
        if len(nets) < 2:
            continue
        W = switching_partition(s)
        for n in nets:
            # sanity: the union with the witness-shaped test is a tree (all classes consistent -> 1 class)
            kappa = {j: 0 for j in range(s.n)}
            ok = evaluate(s, ([tuple(b) for b in n[0]], [tuple(range(s.n))]), W, kappa, False)
            if not ok:
                st['W_not_tree'] += 1
        for n1, n2 in itertools.combinations(nets, 2):
            st['pairs'] += 1
            r = separated(s, n1, n2, W)
            st[r if r else 'none'] += 1
            if not r and st['none'] <= 3:
                print('NOT SEPARATED', fs, n1, n2)
    print('separation stats:', st)


if __name__ == '__main__':
    main3()
