"""I_cl at the partition level (agent S, #58 D2, task 3). Evidence only.

For generic guardians, Lemma G reduces guardian orthogonality to partition orthogonality:
P perp Q iff the bipartite incidence graph G(P, Q) (one edge per leaf) is a tree.
So the star partitions realised by generic guardians of I_cl satisfy, by induction:
  GP(atom) = {{leaf}};
  GP(C (x) D) = (fuse_any(GP(C), GP(D)))^perp-perp   [the petiole may sit in any block];
  GP(C par D) = GP(C^perp (x) D^perp)^perp.
We compare GP(C) with Sw(C) (switching partitions) and Sw(C)^perp-perp, and test soundness
at the partition level: every Danos-Regnier-correct linking of |- C (pairs of dual atoms) must
be perp to every element of GP(C); and for sequents, to every union of GP(C_j).
"""
import itertools, sys

def leaves(f, path=()):
    if f[0] == 'at':
        return [(path, f[1], f[2])]
    return leaves(f[1], path + ('l',)) + leaves(f[2], path + ('r',))

def dual(f):
    if f[0] == 'at':
        return ('at', f[1], not f[2])
    return ('p' if f[0] == 't' else 't', dual(f[1]), dual(f[2]))

def set_partitions(xs):
    if not xs:
        yield []
        return
    first, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        for k in range(len(p)):
            yield p[:k] + [[first] + p[k]] + p[k + 1:]
        yield [[first]] + p

def norm(P):
    return frozenset(frozenset(b) for b in P)

def is_tree(P, Q, L):
    # vertices: blocks of P and Q; edges: leaves
    idxP = {}
    for i, b in enumerate(P):
        for x in b: idxP[x] = ('P', i)
    idxQ = {}
    for i, b in enumerate(Q):
        for x in b: idxQ[x] = ('Q', i)
    verts = [('P', i) for i in range(len(P))] + [('Q', i) for i in range(len(Q))]
    parent = {v: v for v in verts}
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]; v = parent[v]
        return v
    for x in L:
        a, b = find(idxP[x]), find(idxQ[x])
        if a == b:
            return False
        parent[a] = b
    return len({find(v) for v in verts}) == 1

def perp(S, L, universe):
    out = set()
    for Q in universe:
        Ql = [list(b) for b in Q]
        if all(is_tree([list(b) for b in P], Ql, L) for P in S):
            out.add(Q)
    return out

def sw(f, path=()):
    """Switching partitions (roots forgotten), as sets of frozensets of leaf paths."""
    if f[0] == 'at':
        return {norm([[path]])}, {norm([[path]]): [frozenset([path])]}
    raise NotImplementedError

def switchings(f, path=()):
    """List of (partition as list of blocks, root block index)."""
    if f[0] == 'at':
        return [([[path]], 0)]
    A = switchings(f[1], path + ('l',)); B = switchings(f[2], path + ('r',))
    out = []
    for (PA, ra), (PB, rb) in itertools.product(A, B):
        if f[0] == 't':
            blocks = [b for k, b in enumerate(PA) if k != ra] + [b for k, b in enumerate(PB) if k != rb]
            blocks.append(PA[ra] + PB[rb]); out.append((blocks, len(blocks) - 1))
        else:
            blocks = PA + PB
            out.append((blocks, ra)); out.append((blocks, len(PA) + rb))
    return out

def GP(f, path=(), memo=None):
    """Generic guardian partitions of I_cl for formula f at address path."""
    L = [p for p, i, pos in leaves(f, path)]
    universe = [norm(P) for P in set_partitions(L)]
    if f[0] == 'at':
        return {norm([[path]])}
    if f[0] == 't':
        A = GP(f[1], path + ('l',)); B = GP(f[2], path + ('r',))
        fused = set()
        for QA, QB in itertools.product(A, B):
            for a in QA:
                for b in QB:
                    blocks = [x for x in QA if x != a] + [x for x in QB if x != b] + [a | b]
                    fused.add(frozenset(blocks))
        return perp(perp(fused, L, universe), L, universe)
    # par: GP(C par D) = GP(C^perp (x) D^perp)^perp
    T = GP(('t', dual(f[1]), dual(f[2])), path)
    return perp(T, L, universe)

def linkings(f, path=()):
    lf = leaves(f, path)
    pos = [(p, i) for p, i, s in lf if s]
    neg = [(p, i) for p, i, s in lf if not s]
    if len(pos) != len(neg):
        return []
    out = []
    for perm in itertools.permutations(neg):
        if all(a[1] == b[1] for a, b in zip(pos, perm)):
            out.append([[a[0], b[0]] for a, b in zip(pos, perm)])
    return out

def check(f, name):
    L = [p for p, i, s in leaves(f)]
    universe = [norm(P) for P in set_partitions(L)]
    S = {norm(P) for P, r in switchings(f)}
    Sperp = perp(S, L, universe)
    Spp = perp(Sperp, L, universe)
    G = GP(f)
    correct = [P for P in linkings(f) if all(is_tree(P, [list(b) for b in Q], L) for Q in S)]
    bad = [(P, Q) for P in correct for Q in G if not is_tree(P, [list(b) for b in Q], L)]
    print(f"{name}: |Sw|={len(S)} |Sw^pp|={len(Spp)} |GP|={len(G)} GP==Sw^pp:{G == Spp} "
          f"GP<=Sw^pp:{G <= Spp} correct linkings={len(correct)} soundness failures={len(bad)}")
    if bad:
        print('   e.g.', bad[0])

X = lambda i: ('at', i, True)
Xn = lambda i: ('at', i, False)
T = lambda a, b: ('t', a, b)
P = lambda a, b: ('p', a, b)
forms = {
    '(X0 par X0^) ': P(X(0), Xn(0)),
    '(X0 (x) X1) par (X0^ par X1^)': P(T(X(0), X(1)), P(Xn(0), Xn(1))),
    '(X0 par X1) par (X0^ (x) X1^)': P(P(X(0), X(1)), T(Xn(0), Xn(1))),
    '((X0 par X0^) (x) X1) par X1^': P(T(P(X(0), Xn(0)), X(1)), Xn(1)),
    '(X0 (x) X0^) par (X1 par X1^) [MIX-like]': P(T(X(0), Xn(0)), P(X(1), Xn(1))),
    '((X0 (x) X1) par X1^) par X0^': P(P(T(X(0), X(1)), Xn(1)), Xn(0)),
    '(X0 par (X1 (x) X2)) par ((X0^ par X1^) (x) X2^)... 6 leaves': P(P(X(0), T(X(1), X(2))), T(P(Xn(0), Xn(1)), Xn(2))),
    '((X0 (x) X1) par (X2 (x) X0^)) par (X1^ par X2^)': P(P(T(X(0), X(1)), T(X(2), Xn(0))), P(Xn(1), Xn(2))),
}
if __name__ == '__main__':
    which = sys.argv[1:] or list(forms)
    for name in forms:
        if any(w in name for w in which):
            check(forms[name], name)
