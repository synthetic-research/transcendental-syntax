"""Agent M: validation of the evaluator (stellar.py) and of the G-net enumeration (gnets.py).

V1 orthogonal_placedTest_iff [Lean main]: an admissible arrow passes blank + colourStars(c) iff
   every star is in conflict (one variable at two leaves of different colours); payloads are
   variables here, so they unify with the colours. Checked for every G-net, every colouring.
V2 orthogonal_colourTreeTest_iff_split [Lean research]: a sign-tested member passes
   blank + T_{W,c} iff some class is split by c. Checked for every G-net, every W, every c.
V3 colourTest_universe [Lean main], colourTreeTest_universe [Lean research]: the tests are in U.
V4 Lemma D by brute force (diagrams.py): on unions of tests and G-nets on small sequents, and on
   hand-made constellations with cycles, the classes counted from the definitions agree with the
   evaluator (tree components: one diagram; consistent cycles: covers of every degree).
V5 the G-net enumeration: (e) by the tree condition against the witness family, compared with
   Danos-Regnier correctness of the proof structure with one generalised axiom per star
   (every switching graph a tree), which treeCondition_iff_correct [Lean main] makes equivalent.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from stellar import (orthogonal, in_universe, evaluate, union, BLANK, LEFT, RIGHT, colour)
from gnets import (Sequent, formulas, size, gnets, net_constellation, colour_tree, colour_stars,
                   set_partitions, UF, star_partitions)
from diagrams import classes_upto


def sequents(atoms, fmax, smax, even_only=False):
    """Multisets of formulas with at most fmax leaves each and at most smax leaves in all, in the
    order of the coordinator's check.py (sorted by formula index)."""
    F = formulas(fmax, atoms)
    flist = [A for m in F for A in F[m]]
    sz = [size(A) for A in flist]
    out = []

    def rec(start, budget, acc):
        if acc:
            tot = smax - budget
            if not even_only or tot % 2 == 0:
                out.append([flist[i] for i in acc])
        for i in range(start, len(flist)):
            if sz[i] <= budget:
                rec(i, budget - sz[i], acc + [i])
    rec(0, smax, [])
    return out


def conflict_every_star(net, c):
    P, C = net
    for B in P:
        if not any(c2 <= B and len({c[j] for j in c2}) > 1 for c2 in C):
            return False
    return True


def split_some(net, c):
    return any(len({c[j] for j in cl}) > 1 for cl in net[1])


def v1_v2_v3(seqs, maxn):
    st = Counter()
    for fs in seqs:
        seq = Sequent(fs)
        if seq.n > maxn:
            continue
        nets = gnets(seq)
        if not nets:
            continue
        L = set(range(seq.n))
        for c in itertools.product((0, 1), repeat=seq.n):
            T1 = [BLANK] + colour_stars(seq, c)
            if not in_universe(T1, L):
                st['V3 fail placedTest'] += 1
            for net in nets:
                N = net_constellation(seq, net)
                o, _ = orthogonal(L, T1, N)
                st['V1 checks'] += 1
                if o != conflict_every_star(net, c):
                    st['V1 FAIL'] += 1
                    if st['V1 FAIL'] <= 3:
                        print('V1 FAIL', fs, net, c)
            for W in seq.WG:
                T2 = [BLANK] + colour_tree(seq, W, c)
                if not in_universe(T2, L):
                    st['V3 fail colourTree'] += 1
                for net in nets:
                    N = net_constellation(seq, net)
                    o, V = orthogonal(L, T2, N)
                    st['V2 checks'] += 1
                    if o != split_some(net, c):
                        st['V2 FAIL'] += 1
                        if st['V2 FAIL'] <= 3:
                            print('V2 FAIL', fs, net, c, W, V.comp_info)
    return st


def lemma_d_check(X, L, vmax):
    """Compare the evaluator with the brute-force classes up to vmax vertices."""
    V = evaluate(X, L)
    cls, alld = classes_upto(X, vmax)
    sizes = Counter(len(d[0]) for d in cls)
    return V, cls, sizes


def v4(seqs, maxn, vmax, limit):
    st = Counter()
    done = 0
    for fs in seqs:
        seq = Sequent(fs)
        if seq.n > maxn:
            continue
        nets = gnets(seq)
        L = set(range(seq.n))
        for net in nets[:4]:
            N = net_constellation(seq, net)
            for c in itertools.islice(itertools.product((0, 1), repeat=seq.n), 0, None, 3):
                tests = [colour_stars(seq, c), [BLANK] + colour_stars(seq, c)]
                tests += [colour_tree(seq, W, c) for W in seq.WG[:2]]
                # a two-ray star at the first two leaves, one-ray stars elsewhere
                if seq.n >= 2:
                    two = [[('s', -seq.sign[0], 0, colour(c[0])), ('s', -seq.sign[1], 1, colour(c[1]))]]
                    tests.append(two + colour_stars(seq, c, range(2, seq.n)))
                for T in tests:
                    X = union(T, N)
                    V, cls, sizes = lemma_d_check(X, L, vmax)
                    st['V4 checks'] += 1
                    if not V.amop:
                        st['V4 amop fails'] += 1
                        continue
                    if V.finite:
                        if len(cls) != V.classes:
                            st['V4 FAIL count'] += 1
                            print('V4 FAIL', fs, net, c, T, V.comp_info, len(cls), sizes)
                    else:
                        st['V4 infinite'] += 1
                        # a consistent cycle of m stars: correct covers of every degree d
                        ms = [m for kind, m, ok in V.comp_info if kind == 'cycle' and ok]
                        expect = {d * m for m in ms for d in range(1, vmax // m + 1)}
                        if not expect <= set(sizes):
                            st['V4 FAIL infinite'] += 1
                            print('V4 FAIL infinite', fs, net, c, T, V.comp_info, sizes)
                        if any(d * ms[0] <= vmax for d in (2,)):
                            st['V4 infinite with a degree-2 cover seen'] += 1
                done += 1
                if done >= limit:
                    return st
    return st


def v4_handmade(vmax):
    """Constellations with cycles and non-ground payloads, to exercise Lemma D."""
    st = Counter()
    x, y = ('v', 'x'), ('v', 'y')
    f = lambda t: ('f', 'f', (t,))
    a = ('f', 'a', ())
    cases = {
        # a double link between two stars, consistent: infinitely many classes (2n-cycles)
        'double-consistent': [[('s', 1, 0, x), ('s', 1, 1, x)], [('s', -1, 0, a), ('s', -1, 1, a)]],
        # a double link, inconsistent (two constants on one class)
        'double-split': [[('s', 1, 0, x), ('s', 1, 1, x)], [('s', -1, 0, LEFT), ('s', -1, 1, RIGHT)]],
        # memory note example: [+c,+d] + [-c] with [-c,-d]: closed 2n-cycles
        'note': [[('s', 1, 0, x), ('s', 1, 1, x)], [('s', -1, 0, x)], [('s', -1, 0, y), ('s', -1, 1, y)]],
        # a cycle whose base is unsolvable by the occurs check, covers too
        'occurs': [[('s', 1, 0, x), ('s', 1, 1, f(x))], [('s', -1, 0, y), ('s', -1, 1, y)]],
        # a tree with a variable test side
        'tree-var': [[('s', 1, 0, x), ('s', 1, 1, x)], [('s', -1, 0, y)], [('s', -1, 1, f(y))]],
        # the blank and a one-ray pair
        'blank-pair': [BLANK, [('s', 1, 0, x)], [('s', -1, 0, a)]],
    }
    for name, X in cases.items():
        L = {0, 1}
        V = evaluate(X, L)
        cls, alld = classes_upto(X, vmax)
        sizes = Counter(len(d[0]) for d in cls)
        print(f'  {name}: evaluator amop={V.amop} finite={V.finite} classes={V.classes} '
              f'info={V.comp_info}; brute force correct classes by size {dict(sizes)}, '
              f'all saturated diagrams {len(alld)}')
    return st


def dr_correct(seq, P):
    """Danos-Regnier: the proof structure with one generalised axiom per block of P, every
    switching graph connected and acyclic (MLL, not MLL+MIX)."""
    nodes = []  # (kind, id, left child id, right child id); leaves are ids 0..n-1
    nid = [seq.n]
    leaf = [0]

    def walk(A):
        if A[0] == 'a':
            j = leaf[0]
            leaf[0] += 1
            return j
        l, r = walk(A[1]), walk(A[2])
        me = nid[0]
        nid[0] += 1
        nodes.append((A[0], me, l, r))
        return me
    for A in seq.fs:
        walk(A)
    nv = nid[0] + len(P)
    pars = [nd for nd in nodes if nd[0] == 'p']
    for ch in itertools.product((0, 1), repeat=len(pars)):
        choice = {nd[1]: ch[k] for k, nd in enumerate(pars)}
        uf = UF(nv)
        edges = 0
        for kind, me, l, r in nodes:
            if kind == 't':
                if not uf.u(me, l) or not uf.u(me, r):
                    return False
                edges += 2
            else:
                if not uf.u(me, l if choice[me] == 0 else r):
                    return False
                edges += 1
        for b, B in enumerate(P):
            for j in B:
                if not uf.u(nid[0] + b, j):
                    return False
                edges += 1
        if len({uf.f(v) for v in range(nv)}) != 1:
            return False
    return True


def v5(seqs, maxn):
    st = Counter()
    for fs in seqs:
        seq = Sequent(fs)
        if seq.n > maxn:
            continue
        mine = {tuple(sorted(tuple(sorted(b)) for b in P)) for P in star_partitions(seq)}
        dr = set()
        for P in set_partitions(range(seq.n)):
            if dr_correct(seq, P):
                dr.add(tuple(sorted(tuple(sorted(b)) for b in P)))
        st['sequents'] += 1
        st['partitions'] += len(mine)
        if mine != dr:
            st['V5 FAIL'] += 1
            if st['V5 FAIL'] <= 3:
                print('V5 FAIL', fs, sorted(mine ^ dr))
    return st


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('v5', 'all'):
        print('V5 (one atom, formulas <= 2 leaves, sequents <= 6 leaves):',
              dict(v5(sequents((0,), 2, 6), 6)), flush=True)
        print('V5 (two atoms, formulas <= 2 leaves, sequents <= 5 leaves):',
              dict(v5(sequents((0, 1), 2, 5), 5)), flush=True)
        print('V5 (one atom, formulas <= 3 leaves, sequents <= 6 leaves):',
              dict(v5(sequents((0,), 3, 6), 6)), flush=True)
    if what in ('v4', 'all'):
        print('V4 hand-made constellations (vmax 6):')
        v4_handmade(6)
        print('V4 (tests and G-nets, <= 4 leaves, vmax 8):', dict(v4(sequents((0, 1), 2, 4), 4, 8, 400)), flush=True)
    if what in ('v123', 'all'):
        print('V1-V3 (two atoms, formulas <= 2 leaves, sequents <= 4 leaves):',
              dict(v1_v2_v3(sequents((0, 1), 2, 4), 4)))
        print('V1-V3 (one atom, formulas <= 3 leaves, sequents <= 5 leaves):',
              dict(v1_v2_v3(sequents((0,), 3, 5), 5)))
