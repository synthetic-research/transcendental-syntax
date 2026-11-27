# Independent check of agent L's item 5 claims (not derived from fibres.py).
# Correctness: Danos-Regnier switchings (MLL+MIX: all switching graphs acyclic).
# Fibres: groupings of the pairs into k+1 groups that are trees with every W in W(Gamma) = unions of Wit(C^dual).
import itertools, sys
from collections import Counter

def formulas(maxleaves, atoms):
    F = {1: [('a', i, s) for i in atoms for s in (1, -1)]}
    for n in range(2, maxleaves + 1):
        F[n] = [(c, A, B) for k in range(1, n) for A in F[k] for B in F[n - k] for c in ('t', 'p')]
    return F

def build(seq):
    leaves, nodes, leafnode, cnt = [], [], {}, [0]
    def new():
        cnt[0] += 1
        return cnt[0] - 1
    def walk(A):
        if A[0] == 'a':
            lid = len(leaves); leaves.append((A[1], A[2])); nid = new(); leafnode[lid] = nid
            return nid, {frozenset([frozenset([lid])])}
        l, Wl = walk(A[1]); r, Wr = walk(A[2]); nid = new(); nodes.append((A[0], nid, l, r))
        if A[0] == 't':   # A = B (x) C: its dual is a par, so Wit fuses one block of each side
            Ws = {frozenset((W1 - {b1}) | (W2 - {b2}) | {b1 | b2}) for W1 in Wl for W2 in Wr for b1 in W1 for b2 in W2}
        else:             # A = B par C: its dual is a tensor, so Wit takes the union
            Ws = {W1 | W2 for W1 in Wl for W2 in Wr}
        return nid, Ws
    wits = [walk(A)[1] for A in seq]
    WG = {frozenset().union(*c) for c in itertools.product(*wits)}
    return leaves, nodes, leafnode, cnt[0], list(WG)

def linkings(leaves):
    pos, neg = {}, {}
    for i, (a, s) in enumerate(leaves):
        (pos if s == 1 else neg).setdefault(a, []).append(i)
    if set(pos) != set(neg) or any(len(pos[a]) != len(neg[a]) for a in pos):
        return []
    per = [[list(zip(pos[a], p)) for p in itertools.permutations(neg[a])] for a in sorted(pos)]
    return [sum(c, []) for c in itertools.product(*per)]

class UF:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x:
            s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b):
        ra, rb = s.f(a), s.f(b)
        if ra == rb: return False
        s.p[ra] = rb; return True

def correct(nodes, leafnode, nn, links):
    pars = [n[1] for n in nodes if n[0] == 'p']; comps = None
    for ch in itertools.product((0, 1), repeat=len(pars)):
        c = dict(zip(pars, ch)); uf = UF(nn)
        for kind, nid, l, r in nodes:
            ok = (uf.u(nid, l) and uf.u(nid, r)) if kind == 't' else uf.u(nid, l if c[nid] == 0 else r)
            if not ok: return False, None
        for a, b in links:
            if not uf.u(leafnode[a], leafnode[b]): return False, None
        comps = len({uf.f(x) for x in range(nn)})
    return True, comps

def is_tree(W, P, n):
    V = len(W) + len(P)
    if n != V - 1: return False
    iw = {x: i for i, b in enumerate(W) for x in b}; ip = {x: len(W) + i for i, b in enumerate(P) for x in b}
    uf = UF(V)
    return all(uf.u(iw[x], ip[x]) for x in range(n))

def set_partitions(items):
    if not items:
        yield []; return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

def fibre(links, k, WG, n):
    out = []
    for g in set_partitions(list(range(len(links)))):
        if len(g) != k + 1: continue
        P = [frozenset(x for j in grp for x in links[j]) for grp in g]
        if all(is_tree(list(W), P, n) for W in WG):
            out.append(g)
    return out

def run(name, atoms, fmax, smax, extra=()):
    F = formulas(fmax, atoms); flist = [A for m in F for A in F[m]]
    size = lambda A: 1 if A[0] == 'a' else size(A[1]) + size(A[2])
    tens = lambda A: 0 if A[0] == 'a' else (A[0] == 't') + tens(A[1]) + tens(A[2])
    seqs = []
    for r in range(1, smax + 1):
        for s in itertools.combinations_with_replacement(range(len(flist)), r):
            tot = sum(size(flist[i]) for i in s)
            if tot <= smax and tot % 2 == 0:
                seqs.append([flist[i] for i in s])
    seqs += [list(e) for e in extra]
    stats = Counter(); sizes = Counter(); bad = []
    for seq in seqs:
        leaves, nodes, leafnode, nn, WG = build(seq); n = len(leaves); k = sum(tens(A) for A in seq)
        for links in linkings(leaves):
            stats['pairings'] += 1
            corr, comps = correct(nodes, leafnode, nn, links)
            fib = fibre(links, k, WG, n)
            stats['correct'] += corr; stats['in image'] += bool(fib)
            if bool(fib) != corr: bad.append(('image', seq, links, corr, len(fib)))
            if corr:
                sizes[len(fib)] += 1
                if comps != len(links) - k: bad.append(('components', seq, links, comps, len(links) - k))
                if comps == 1 and fib != [[[j] for j in range(len(links))]] and sorted(map(sorted, fib[0])) != [[j] for j in range(len(links))]:
                    bad.append(('MLL fibre', seq, links, fib))
                if k == 0 and (len(fib) != 1 or len(fib[0]) != 1): bad.append(('no tensor', seq, links, fib))
    print(f"{name}: sequents {len(seqs)}, pairings {stats['pairings']}, MLL+MIX-correct {stats['correct']}, "
          f"nonempty fibre {stats['in image']}, fibre sizes over correct pairings {dict(sorted(sizes.items()))}, failures {len(bad)}")
    for b in bad[:5]: print('  FAIL', b)

X, Y, Z = 0, 1, 2
example = [('t', ('a', X, -1), ('a', Y, -1)), ('a', X, 1), ('a', Y, 1), ('a', Z, 1), ('a', Z, -1)]
leaves, nodes, leafnode, nn, WG = build(example)
for links in linkings(leaves):
    f = fibre(links, 1, WG, len(leaves))
    print('example linking', links, 'correct', correct(nodes, leafnode, nn, links), 'fibre', f)
run('F1 (2 atoms, formulas <=2 leaves, <=6 leaves)', (0, 1), 2, 6)
run('F2 (1 atom, formulas <=3 leaves, <=6 leaves)', (0,), 3, 6)
run('F3 (1 atom, formulas <=2 leaves, <=8 leaves)', (0,), 2, 8)
