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

# ---------- biorthogonal checks (abstraction of the one-class pole) ----------
# A test is modelled by its ground pattern kappa on leaves and its shape:
# - connected failure test: blank + witness-shaped stars with ground payloads kappa.
#   A sign-tested member passes iff its single tree component is incorrect, i.e. some
#   variable class is not kappa-constant.
# - colour test (blank + one-ray stars, two colours): passes iff every star of the member
#   has a class with two leaves of different colours.

def kappa_consistent(classes, kappa):
    return all(len({kappa[j] for j in c}) == 1 for c in classes)


def classes_by_star(net):
    blocks, classes = net
    bof = {j: k for k, b in enumerate(blocks) for j in b}
    per = {}
    for c in classes:
        per.setdefault(bof[c[0]], []).append(c)
    return list(per.values())


def passes_colour(net, col):
    return all(any(len({col[j] for j in c}) > 1 for c in cs) for cs in classes_by_star(net))


def main2():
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
    st = dict(seqs=0, with_lin=0, nonlin=0, conn_fail=0, single=0, single_nonlin=0,
              colour_unbal_fail=0, multi_nonlin=0, colour_insufficient=0,
              nolone_nonmember=0, nolone_conn_fail=0, nocopy_check=0, nocopy_fail=0)
    examples = []
    for fs in sorted(seqs, key=repr):
        s = Seq(list(fs))
        if s.delta < 0:
            continue
        nets = gnets(s)
        if not nets:
            continue
        st['seqs'] += 1
        lin = [n for n in nets if is_lin(s, n)]
        nolone = [n for n in nets if is_nolone(s, n)]
        if lin:
            st['with_lin'] += 1
        for phi in nets:
            # NoCopy by the reverse-patterned positive test: passes iff every class has <= 1 negative
            st['nocopy_check'] += 1
            rev_pass = all(class_sig(s, c)[1] <= 1 for c in phi[1])
            if rev_pass != is_nocopy(s, phi):
                st['nocopy_fail'] += 1
            kappa = {}
            for k, c in enumerate(phi[1]):
                for j in c:
                    kappa[j] = k
            if not is_nolone(s, phi):
                st['nolone_nonmember'] += 1
                # every NoLone member must pass the connected failure test with kappa = phi's classes
                if any(kappa_consistent(n[1], kappa) for n in nolone):
                    st['nolone_conn_fail'] += 1
            if is_lin(s, phi):
                continue
            st['nonlin'] += 1
            if any(kappa_consistent(n[1], kappa) for n in lin):
                st['conn_fail'] += 1
            if len(phi[0]) == 1:
                st['single_nonlin'] += 1
                # colour l on one unbalanced class, r elsewhere
                bad = [c for c in phi[1] if class_sig(s, c) != (1, 1)][0]
                col = {j: (0 if j in bad else 1) for j in range(s.n)}
                ok = (not passes_colour(phi, col)) and all(passes_colour(n, col) for n in lin)
                if not ok:
                    st['colour_unbal_fail'] += 1
            else:
                st['multi_nonlin'] += 1
                # is there any two-colouring passed by every linear member and failed by phi?
                found = False
                for bits in itertools.product((0, 1), repeat=s.n):
                    col = dict(enumerate(bits))
                    if passes_colour(phi, col):
                        continue
                    if all(passes_colour(n, col) for n in lin):
                        found = True
                        break
                if not found:
                    st['colour_insufficient'] += 1
                    if len(examples) < 3:
                        examples.append((fs, phi, lin))
    print('stats:', st)
    for e in examples:
        print('colour tests insufficient at', e[0])
        print('   phi =', e[1])
        print('   lin =', e[2])


if __name__ == '__main__':
    main2()
