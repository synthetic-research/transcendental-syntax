"""Item 5 [computed]: the forgetful map from linear G-nets to their pairings.

For every sequent with at most MAXN leaves over ATOMS atoms (formulas built from literals with
tensor and par), every pairing pi (each class: one positive and one negative leaf of one atom) and
every grouping P of the pairs into stars:
- P is a linear G-net exactly when every switching graph of the proof structure with axiom
  hyperedges P is a tree (Danos-Regnier; the tree condition, by treeCondition_iff_correct);
- pi is MLL+MIX-correct exactly when every switching graph with the binary axioms pi is acyclic.
Checked: (1) image: a pairing with a nonempty fibre is MLL+MIX-correct; (2) completeness: every
MLL+MIX-correct pairing has a nonempty fibre; (3) count: every member of a fibre has k(tensor)+1
groups; (4) the fibre is exactly the groupings into k+1 groups that are acyclic for every switching;
(5) the group-component criterion: for each switching, the bipartite graph (groups, components of
the switching graph of pi), one edge per pair, is a tree.
Finite checks support the hand proofs; they prove nothing universal.
"""
import itertools
import sys

def dual(f):
    if f[0] == 'a':
        return ('a', f[1], -f[2])
    return ('p' if f[0] == 't' else 't', dual(f[1]), dual(f[2]))

def leaves(f, path=()):
    if f[0] == 'a':
        return [(path, f[1], f[2])]
    return leaves(f[1], path + (0,)) + leaves(f[2], path + (1,))

def nodes(f, path=()):
    if f[0] == 'a':
        return []
    return [(path, f[0])] + nodes(f[1], path + (0,)) + nodes(f[2], path + (1,))

def formulas(maxleaves, atoms):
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

class Seq:
    def __init__(self, fs):
        self.fs = fs
        self.leaves = []
        for i, f in enumerate(fs):
            for p, a, s in leaves(f):
                self.leaves.append((i, p, a, s))
        self.n = len(self.leaves)
        self.nodes = []
        for i, f in enumerate(fs):
            for p, k in nodes(f):
                self.nodes.append((i, p, k))
        self.nindex = {(nd[0], nd[1]): j for j, nd in enumerate(self.nodes)}
        self.kt = sum(1 for nd in self.nodes if nd[2] == 't')
        self.pars = [j for j, nd in enumerate(self.nodes) if nd[2] == 'p']

def find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x

def switching_graph(seq, blockof, nb, keep):
    """Edges of the switching graph: blocks 0..nb-1, nodes nb..nb+len(nodes)-1."""
    edges = []
    for j, (i, p, a, s) in enumerate(seq.leaves):
        if p:
            parent = seq.nindex[(i, p[:-1])]
            if parent in keep and keep[parent] != p[-1]:
                continue
            edges.append((blockof[j], nb + parent))
    for j, (i, p, k) in enumerate(seq.nodes):
        if p:
            parent = seq.nindex[(i, p[:-1])]
            if parent in keep and keep[parent] != p[-1]:
                continue
            edges.append((nb + j, nb + parent))
    return edges

def switchings(seq):
    for choice in itertools.product((0, 1), repeat=len(seq.pars)):
        yield {seq.pars[k]: choice[k] for k in range(len(seq.pars))}

def acyclic_components(V, edges):
    par = list(range(V))
    for u, v in edges:
        ru, rv = find(par, u), find(par, v)
        if ru == rv:
            return None
        par[ru] = rv
    return [find(par, x) for x in range(V)]

def correct(seq, blockof, nb, tree):
    V = nb + len(seq.nodes)
    for keep in switchings(seq):
        comp = acyclic_components(V, switching_graph(seq, blockof, nb, keep))
        if comp is None:
            return False
        if tree and len(set(comp)) != 1:
            return False
    return True

def pairings(seq):
    pos = [j for j, l in enumerate(seq.leaves) if l[3] == 1]
    neg = [j for j, l in enumerate(seq.leaves) if l[3] == -1]
    if len(pos) != len(neg):
        return
    for perm in itertools.permutations(neg):
        if all(seq.leaves[p][2] == seq.leaves[q][2] for p, q in zip(pos, perm)):
            yield list(zip(pos, perm))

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

MAXF = [99]

def run(maxn, atoms):
    by_n = formulas(min(maxn, MAXF[0]), atoms)
    stats = dict(seqs=0, pairings=0, mixcorrect=0, image=0, fibre_sizes={}, members=0)
    fails = []
    seen = set()
    # sequents: multisets of formulas with total leaves <= maxn, at least one formula
    allf = [f for n in by_n for f in by_n[n]]
    def size(f):
        return len(leaves(f))
    def gen(start, total, acc):
        if acc:
            yield list(acc)
        for idx in range(start, len(allf)):
            f = allf[idx]
            if total + size(f) <= maxn:
                acc.append(f)
                yield from gen(idx, total + size(f), acc)
                acc.pop()
    for fs in gen(0, 0, []):
        seq = Seq(fs)
        if seq.n % 2:
            continue
        stats['seqs'] += 1
        for pi in pairings(seq):
            stats['pairings'] += 1
            npairs = len(pi)
            blockof_pi = [0] * seq.n
            for b, (p, q) in enumerate(pi):
                blockof_pi[p] = b
                blockof_pi[q] = b
            mixc = correct(seq, blockof_pi, npairs, tree=False)
            if mixc:
                stats['mixcorrect'] += 1
            fibre = []
            acyc_k1 = []
            for grouping in set_partitions(range(npairs)):
                blockof = [0] * seq.n
                for g, grp in enumerate(grouping):
                    for b in grp:
                        p, q = pi[b]
                        blockof[p] = g
                        blockof[q] = g
                ng = len(grouping)
                if correct(seq, blockof, ng, tree=True):
                    fibre.append(grouping)
                    if ng != seq.kt + 1:
                        fails.append(('count', fs, pi, grouping))
                if ng == seq.kt + 1 and correct(seq, blockof, ng, tree=False):
                    acyc_k1.append(grouping)
                # (5) the group-component criterion, for MLL+MIX-correct pi
                if mixc:
                    crit = True
                    V = npairs + len(seq.nodes)
                    for keep in switchings(seq):
                        comp = acyclic_components(V, switching_graph(seq, blockof_pi, npairs, keep))
                        # components of the pairs
                        cid = {}
                        for b in range(npairs):
                            cid.setdefault(comp[b], len(cid))
                        ncomp_all = len(set(comp))
                        # every component contains a pair? (each node is linked to some leaf)
                        H = [(g, npairs * 0 + len(grouping) + cid[comp[b]])
                             for g, grp in enumerate(grouping) for b in grp]
                        Hv = len(grouping) + len(cid)
                        hc = acyclic_components(Hv, H)
                        if hc is None or len(set(hc)) != 1 or ncomp_all != len(cid):
                            crit = False
                            break
                    if crit != (grouping in fibre):
                        fails.append(('criterion', fs, pi, grouping, crit))
            if fibre:
                stats['image'] += 1
                stats['members'] += len(fibre)
                if not mixc:
                    fails.append(('image', fs, pi))
            elif mixc:
                fails.append(('completeness', fs, pi))
            if sorted(map(sorted, fibre)) != sorted(map(sorted, acyc_k1)):
                fails.append(('forest+count', fs, pi))
            stats['fibre_sizes'][len(fibre)] = stats['fibre_sizes'].get(len(fibre), 0) + 1
    return stats, fails

if __name__ == '__main__':
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    natoms = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    maxf = int(sys.argv[3]) if len(sys.argv) > 3 else maxn
    MAXF[0] = maxf
    stats, fails = run(maxn, list(range(natoms)))
    print('max leaves', maxn, 'atoms', natoms, 'max formula leaves', maxf)
    print(stats)
    print('failures', len(fails))
    for f in fails[:10]:
        print(f)
