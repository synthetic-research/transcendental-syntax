"""Core combinatorics for M1 (abstract regimes), agent C, #58 next phase.

Formula shapes: 'L' (a leaf), ('T', a, b) (tensor), ('P', a, b) (par).
A sequent is a tuple of shapes; leaves are numbered 0..n-1 in left-to-right order.
Tests:
  - switching partitions Sw (SwitchPart of main's SwitchingPartitionWitnesses):
      literal: ({l}, root l); tensor: fuse root blocks, root = left root;
      par: union, root = left root or right root.
  - dual witness partitions W(C^perp) (Wit C.dual of main's PartitionOrthogonality):
      literal: {l}; a tensor of C (a par of C^perp): fuse ANY block of each side;
      a par of C (a tensor of C^perp): union.
G(P, Q): one vertex per block of P and of Q, one edge per leaf. c = components,
b1 = cycle rank = |E| - |V| + c.
"""
import itertools
from functools import lru_cache


# ---------- shapes ----------

def canon(s):
    """Canonical form up to commutativity of T and P (children sorted)."""
    if s == 'L':
        return 'L'
    op, a, b = s
    a, b = canon(a), canon(b)
    if repr(b) < repr(a):
        a, b = b, a
    return (op, a, b)


@lru_cache(maxsize=None)
def shapes_ordered(n):
    if n == 1:
        return ('L',)
    out = []
    for k in range(1, n):
        for a in shapes_ordered(k):
            for b in shapes_ordered(n - k):
                out.append(('T', a, b))
                out.append(('P', a, b))
    return tuple(out)


@lru_cache(maxsize=None)
def shapes_canon(n):
    seen = set()
    out = []
    for s in shapes_ordered(n):
        c = canon(s)
        if c not in seen:
            seen.add(c)
            out.append(c)
    out.sort(key=repr)
    return tuple(out)


def nleaves(s):
    return 1 if s == 'L' else nleaves(s[1]) + nleaves(s[2])


def ntensor(s):
    return 0 if s == 'L' else (1 if s[0] == 'T' else 0) + ntensor(s[1]) + ntensor(s[2])


def npar(s):
    return 0 if s == 'L' else (1 if s[0] == 'P' else 0) + npar(s[1]) + npar(s[2])


def dual_shape(s):
    if s == 'L':
        return 'L'
    op, a, b = s
    return ('P' if op == 'T' else 'T', dual_shape(a), dual_shape(b))


def partitions_of_int(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions_of_int(n - k, k):
            yield (k,) + rest


@lru_cache(maxsize=None)
def sequents(n):
    """All sequents (multisets of canonical shapes) with n leaves, as sorted tuples."""
    out = set()
    for parts in partitions_of_int(n):
        pools = [shapes_canon(k) for k in parts]
        for combo in itertools.product(*pools):
            out.add(tuple(sorted(combo, key=repr)))
    return tuple(sorted(out, key=repr))


def seq_n(seq):
    return sum(nleaves(s) for s in seq)


def seq_kt(seq):
    return sum(ntensor(s) for s in seq)


def seq_delta(seq):
    return seq_n(seq) - 2 * (seq_kt(seq) + 1)


def show_shape(s, names=None, counter=None):
    if counter is None:
        counter = [0]
    if s == 'L':
        i = counter[0]
        counter[0] += 1
        return names[i] if names else str(i)
    op, a, b = s
    sa = show_shape(a, names, counter)
    sb = show_shape(b, names, counter)
    return '(' + sa + (' * ' if op == 'T' else ' | ') + sb + ')'


def show_seq(seq, names=None):
    counter = [0]
    return ', '.join(show_shape(s, names, counter) for s in seq)


# ---------- tests ----------

def _sw(s, off):
    """Switching partitions of shape s with leaves numbered from off.
    Returns list of (frozenset of frozensets, root block)."""
    if s == 'L':
        b = frozenset([off])
        return [(frozenset([b]), b)]
    op, a, b = s
    na = nleaves(a)
    out = []
    for (P1, r1) in _sw(a, off):
        for (P2, r2) in _sw(b, off + na):
            if op == 'T':
                f = r1 | r2
                P = (P1 - {r1}) | (P2 - {r2}) | {f}
                out.append((frozenset(P), f))
            else:
                P = P1 | P2
                out.append((frozenset(P), r1))
                out.append((frozenset(P), r2))
    return out


def _wd(s, off):
    """Dual witness partitions W(C^perp) of shape s (= C) with leaves from off."""
    if s == 'L':
        return [frozenset([frozenset([off])])]
    op, a, b = s
    na = nleaves(a)
    out = set()
    for P1 in _wd(a, off):
        for P2 in _wd(b, off + na):
            if op == 'P':  # par of C = tensor of C^perp: union
                out.add(P1 | P2)
            else:  # tensor of C = par of C^perp: fuse any block of each side
                for x in P1:
                    for y in P2:
                        out.add(frozenset((P1 - {x}) | (P2 - {y}) | {x | y}))
    return list(out)


def seq_tests(seq, family):
    """All distinct test partitions of the sequent (family 'sw' or 'wit')."""
    per = []
    off = 0
    for s in seq:
        if family == 'sw':
            per.append(list({P for (P, r) in _sw(s, off)}))
        else:
            per.append(_wd(s, off))
        off += nleaves(s)
    out = set()
    for combo in itertools.product(*per):
        u = frozenset()
        for P in combo:
            u = u | P
        out.add(u)
    return sorted(out, key=lambda P: sorted(sorted(b) for b in P))


# ---------- partitions ----------

@lru_cache(maxsize=None)
def set_partitions(n):
    """All set partitions of range(n) as tuples of frozensets (restricted growth strings)."""
    out = []

    def rec(i, rgs, m):
        if i == n:
            blocks = [[] for _ in range(m)]
            for j, b in enumerate(rgs):
                blocks[b].append(j)
            out.append(tuple(frozenset(b) for b in blocks))
            return
        for b in range(m + 1):
            rec(i + 1, rgs + [b], max(m, b + 1))

    rec(0, [], 0)
    return tuple(out)


def block_of(P):
    d = {}
    for i, b in enumerate(P):
        for x in b:
            d[x] = i
    return d


def graph_stats(P, Q, n):
    """(c, b1) of G(P, Q); P, Q partitions of range(n) (iterables of frozensets)."""
    P = list(P)
    Q = list(Q)
    bp = block_of(P)
    bq = block_of(Q)
    np_, nq = len(P), len(Q)
    parent = list(range(np_ + nq))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x in range(n):
        u, v = find(bp[x]), find(np_ + bq[x])
        if u != v:
            parent[u] = v
    c = len({find(i) for i in range(np_ + nq)})
    b1 = n - (np_ + nq) + c
    return c, b1


def excess(P):
    return sum(len(b) - 2 for b in P)


# ---------- poles ----------

POLES = {
    'tree': lambda c, b: c == 1 and b == 0,
    'forest': lambda c, b: b == 0,
    'unicyc': lambda c, b: c == 1 and b == 1,
    'rank1': lambda c, b: b == 1,
    'rank<=1': lambda c, b: b <= 1,
}

LOCAL = {
    'none': lambda P: True,
    'S1': lambda P: all(len(b) >= 2 for b in P),
    'even': lambda P: all(len(b) >= 2 and len(b) % 2 == 0 for b in P),
}


def profile(P, tests, n):
    return frozenset(graph_stats(P, Q, n) for Q in tests)


def accepted(prof, pole):
    f = POLES[pole]
    return all(f(c, b) for (c, b) in prof)
