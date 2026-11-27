"""Formulas, Girard's generated anchored tests (interpretation I), instantiation, relocation,
splitting, Danos-Regnier, for verifier V.

Formula: ('at', i, pos) with pos True for X_i, False for X_i^perp; ('t', A, B) tensor;
('p', A, B) par. A sequent is a list of formulas. A leaf is (k, path) with path a tuple of
'l'/'r'. Member sign: + at X_i, - at X_i^perp; test sign is the opposite.
"""
import itertools
from vmodel import V, C, F, dot, ANC

def leaves(f, path=()):
    if f[0] == 'at':
        return [(path, f[1], f[2])]
    return leaves(f[1], path + ('l',)) + leaves(f[2], path + ('r',))

def seq_leaves(G):
    out = []
    for k, f in enumerate(G):
        for path, i, pos in leaves(f):
            out.append(((k, path), i, pos))
    return out

def ktensor(f):
    if f[0] == 'at':
        return 0
    return (1 if f[0] == 't' else 0) + ktensor(f[1]) + ktensor(f[2])

def dual(f):
    if f[0] == 'at':
        return ('at', f[1], not f[2])
    return ('p' if f[0] == 't' else 't', dual(f[1]), dual(f[2]))

def inst(f, v):
    """Gamma[v]: X_i -> X_i o_i X_i, X_i^perp -> X_i^perp o_i^perp X_i^perp."""
    if f[0] == 'at':
        o = v[f[1]]
        if f[2]:
            return (o, f, f)
        return ('p' if o == 't' else 't', f, f)
    return (f[0], inst(f[1], v), inst(f[2], v))

# ---- test structures: (blocks, root) where blocks is a list of lists of leaf paths

def structs(f, path=()):
    """Switching partitions with a root block (anchored tests), Girard's dog superegos."""
    if f[0] == 'at':
        return [([[path]], 0)]
    out = []
    A = structs(f[1], path + ('l',))
    B = structs(f[2], path + ('r',))
    for (PA, ra), (PB, rb) in itertools.product(A, B):
        if f[0] == 't':
            blocks = [b for k, b in enumerate(PA) if k != ra] + [b for k, b in enumerate(PB) if k != rb]
            blocks.append(PA[ra] + PB[rb])
            out.append((blocks, len(blocks) - 1))
        else:
            blocks = PA + PB
            out.append((blocks, ra))              # G + J^-
            out.append((blocks, len(PA) + rb))    # G^- + J
    return out

def seq_structs(G):
    per = [structs(f) for f in G]
    out = []
    for choice in itertools.product(*per):
        for k in range(len(G)):
            blocks = []
            root = None
            for j, (P, r) in enumerate(choice):
                base = len(blocks)
                blocks.extend([[(j, p) for p in b] for b in P])
                if j == k:
                    root = base + r
            out.append((blocks, root))
    return out

def build_test(G, blocks, root, payload):
    """payload: dict leaf -> term. Site rays carry the test sign."""
    info = {lf: (i, pos) for lf, i, pos in seq_leaves(G)}
    stars = []
    for k, b in enumerate(blocks):
        st = []
        for lf in b:
            i, pos = info[lf]
            sign = -1 if pos else +1
            st.append(('s', sign, lf, payload[lf]))
        if k == root:
            st.append(ANC)
        stars.append(st)
    return stars

def idx(i): return C('i%d' % i)

def payload_generic(G):
    return {lf: V('Z%d_%s' % (lf[0], ''.join(lf[1]))) for lf, i, pos in seq_leaves(G)}

def payload_typed(G, tag='c'):
    """Distinct ground constants at positive leaves (in Wu), i.Z at negative ones (in Wg)."""
    out = {}
    for n, (lf, i, pos) in enumerate(seq_leaves(G)):
        if pos:
            out[lf] = dot(idx(i), C('%s%d' % (tag, n)))
        else:
            out[lf] = dot(idx(i), V('Z%d' % n))
    return out

def payload_typed_same(G):
    """One ground constant c at every positive leaf (S's literal wording of Lemma T)."""
    out = {}
    for n, (lf, i, pos) in enumerate(seq_leaves(G)):
        out[lf] = dot(idx(i), C('c')) if pos else dot(idx(i), V('Z%d' % n))
    return out

def payload_odd(G, seed):
    """Other members of Wu / Wg: positive leaves u ~ i.Y, negative leaves u generalising i.Y."""
    import random
    rnd = random.Random(seed)
    out = {}
    for n, (lf, i, pos) in enumerate(seq_leaves(G)):
        if pos:
            out[lf] = rnd.choice([V('A%d' % n), dot(V('A%d' % n), V('B%d' % n)),
                                  dot(idx(i), dot(C('l'), V('A%d' % n))),
                                  dot(V('A%d' % n), C('r')), dot(idx(i), C('k%d' % n))])
        else:
            out[lf] = rnd.choice([V('A%d' % n), dot(V('A%d' % n), V('B%d' % n)),
                                  dot(idx(i), V('A%d' % n))])
    return out

ML = dot(C('r'), C('l'))
MR = dot(C('r'), C('r'))

def relocate(stars):
    """pi_v: a site ray at (k, path + (d,)) goes to (k, path) with payload dot(m_d, u)."""
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's':
                (k, path) = r[2]
                d = path[-1]
                ns.append(('s', r[1], (k, path[:-1]), dot(ML if d == 'l' else MR, r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def split(phi):
    out = []
    for st in phi:
        for d in ('l', 'r'):
            ns = []
            for r in st:
                if r[0] == 's':
                    (k, path) = r[2]
                    ns.append(('s', r[1], (k, path + (d,)), r[3]))
                else:
                    ns.append(r)
            out.append(ns)
    return out

def atoms_of(G):
    return sorted({i for lf, i, pos in seq_leaves(G)})

def all_v(G):
    at = atoms_of(G)
    for combo in itertools.product('tp', repeat=len(at)):
        yield dict(zip(at, combo))

# ---- Danos-Regnier on a linking (list of pairs of leaves)

def dr_correct(G, pairs):
    """Every switching graph acyclic and connected (no MIX)."""
    # build nodes: each subformula occurrence (k, path)
    nodes = []
    edges_fixed = []
    pars = []
    def walkf(f, k, path):
        nodes.append((k, path))
        if f[0] == 'at':
            return
        walkf(f[1], k, path + ('l',)); walkf(f[2], k, path + ('r',))
        if f[0] == 't':
            edges_fixed.append(((k, path), (k, path + ('l',))))
            edges_fixed.append(((k, path), (k, path + ('r',))))
        else:
            pars.append((k, path))
    for k, f in enumerate(G):
        walkf(f, k, ())
    for a, b in pairs:
        edges_fixed.append((a, b))
    for sw in itertools.product('lr', repeat=len(pars)):
        edges = list(edges_fixed)
        for (k, path), d in zip(pars, sw):
            edges.append(((k, path), (k, path + (d,))))
        # union-find
        parent = {n: n for n in nodes}
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]; x = parent[x]
            return x
        for a, b in edges:
            ra, rb = find(a), find(b)
            if ra == rb:
                return False
            parent[ra] = rb
        if len({find(n) for n in nodes}) != 1:
            return False
    return True
