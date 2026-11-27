"""Agent M, phase 2: the forgetful map F (pairing) and composition, by computation (evidence only).

Linear G-nets are (P, C) with C a linking (pairs {+, -} on one atom) refining the grouping P, and
(e). Composition along a cut A / A^perp is static fusion (IsFusion, StaticFusion.lean): the blocks
and classes of the two operands joined through the cut wires (leaf i of A to leaf i of A^perp),
entries at wire ends removed. On the MLL+MIX side, the cut of two cut-free linkings is eliminated
by the proof-net steps (tensor/par cut -> two cuts; atomic cut against two axiom links -> one link),
implemented literally here, independently of path composition.

usage: python3 -I phase2.py comp <fmaxA> <fmaxCtx> <ctxleaves> | char <atoms> <fmax> <smax>
"""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from gnets import (Sequent, gnets, formulas, size, tensors, is_tree, set_partitions, UF,
                   star_partitions)
from run_m29 import sequents


def dual(A):
    if A[0] == 'a':
        return ('a', A[1], -A[2])
    return ('p' if A[0] == 't' else 't', dual(A[1]), dual(A[2]))


def leaves_of(A):
    return 1 if A[0] == 'a' else leaves_of(A[1]) + leaves_of(A[2])


def mllmix_correct(seq, pairs):
    """Danos-Regnier for MLL+MIX: every switching graph of the proof structure with axiom links
    `pairs` is acyclic (Fleury-Retore)."""
    nodes, nid, leaf = [], [seq.n], [0]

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
    nv = nid[0]
    pars = [nd for nd in nodes if nd[0] == 'p']
    for ch in itertools.product((0, 1), repeat=len(pars)):
        choice = {nd[1]: ch[k] for k, nd in enumerate(pars)}
        uf = UF(nv)
        for kind, me, l, r in nodes:
            if kind == 't':
                if not uf.u(me, l) or not uf.u(me, r):
                    return False
            elif not uf.u(me, l if choice[me] == 0 else r):
                return False
        for a, b in pairs:
            if not uf.u(a, b):
                return False
    return True


def linkings(seq):
    pos, neg = {}, {}
    for j in range(seq.n):
        (pos if seq.sign[j] == 1 else neg).setdefault(seq.atom[j], []).append(j)
    if set(pos) != set(neg) or any(len(pos[a]) != len(neg[a]) for a in pos):
        return []
    per = [[list(zip(pos[a], p)) for p in itertools.permutations(neg[a])] for a in sorted(pos)]
    return [frozenset(frozenset(x) for x in sum(c, [])) for c in itertools.product(*per)]


def fibre(seq, pi):
    """Groupings of the pairs of pi satisfying (e): the linear G-nets over pi."""
    pairs = sorted(pi, key=sorted)
    out = []
    for g in set_partitions(list(range(len(pairs)))):
        if len(g) != seq.k + 1:
            continue
        P = [frozenset(x for j in grp for x in pairs[j]) for grp in g]
        if all(is_tree(W, P, seq.n) for W in seq.WG):
            out.append(frozenset(P))
    return out


# ---------------- composition ----------------

def fuse(nA, s1, net1, s2, net2):
    """Static fusion of net1 on (A, Gamma) and net2 on (A^perp, Delta) along the cut wires.
    Returns (P, C, vanished block components, closed class components)."""
    n1, n2 = s1.n, s2.n
    P1, C1 = net1
    P2, C2 = net2
    b1 = {j: k for k, B in enumerate(P1) for j in B}
    b2 = {j: len(P1) + k for k, B in enumerate(P2) for j in B}
    c1 = {j: k for k, D in enumerate(C1) for j in D}
    c2 = {j: len(C1) + k for k, D in enumerate(C2) for j in D}
    ub = UF(len(P1) + len(P2))
    uc = UF(len(C1) + len(C2))
    cyc_blocks = 0
    for i in range(nA):
        if not ub.u(b1[i], b2[i]):
            cyc_blocks += 1
        uc.u(c1[i], c2[i])
    newidx = {}
    for j in range(nA, n1):
        newidx[(1, j)] = j - nA
    for j in range(nA, n2):
        newidx[(2, j)] = (n1 - nA) + (j - nA)
    Pg, Cg = {}, {}
    for (side, j), nj in newidx.items():
        bb = b1[j] if side == 1 else b2[j]
        cc = c1[j] if side == 1 else c2[j]
        Pg.setdefault(ub.f(bb), set()).add(nj)
        Cg.setdefault(uc.f(cc), set()).add(nj)
    broots = {ub.f(x) for x in range(len(P1) + len(P2))}
    croots = {uc.f(x) for x in range(len(C1) + len(C2))}
    vanished_b = len(broots) - len(Pg)
    closed_c = len(croots) - len(Cg)
    P = frozenset(frozenset(v) for v in Pg.values())
    C = frozenset(frozenset(v) for v in Cg.values())
    return P, C, vanished_b, closed_c, cyc_blocks


def cut_eliminate(A, nA, n1, n2, pi1, pi2):
    """Literal proof-net cut elimination of the cut between A (in the first net, leaves 0..nA-1)
    and A^perp (in the second, leaves 0..nA-1): tensor/par cuts split into the subformulas' cuts,
    then each atomic cut is removed against its two axiom links. Leaves: ('1', j), ('2', j).
    Returns the composite linking on the context leaves, renumbered, and the number of closed
    loops met (an axiom-cut cycle)."""
    # 1. split the cut down to atomic cuts, by the formula tree (positions agree in A and A^perp)
    cuts = []

    def split(F, offset):
        if F[0] == 'a':
            cuts.append((('1', offset), ('2', offset)))
            return offset + 1
        o = split(F[1], offset)
        return split(F[2], o)
    split(A, 0)
    # 2. axiom steps: repeatedly take an atomic cut (x, y), with axiom links (x, x') and (y, y'):
    #    replace them by the link (x', y'); if x' = y (a loop), drop it.
    link = {}
    for side, pi in (('1', pi1), ('2', pi2)):
        for pr in pi:
            a, b = sorted(pr)
            link[(side, a)] = (side, b)
            link[(side, b)] = (side, a)
    loops = 0
    for x, y in cuts:
        xp, yp = link.pop(x), link.pop(y)
        if xp == y:  # the two axiom links were one: x - y is a closed loop with this cut
            loops += 1
            continue
        del link[xp]
        del link[yp]
        link[xp] = yp
        link[yp] = xp
    out = set()
    ren = lambda v: v[1] - nA if v[0] == '1' else (n1 - nA) + (v[1] - nA)
    for u, v in link.items():
        out.add(frozenset((ren(u), ren(v))))
    return frozenset(out), loops


def path_compose(nA, n1, n2, pi1, pi2):
    """Path composition through the wires (independent of cut_eliminate)."""
    adj = {}
    for side, pi in (('1', pi1), ('2', pi2)):
        for pr in pi:
            a, b = sorted(pr)
            adj.setdefault((side, a), []).append(('p', (side, b)))
            adj.setdefault((side, b), []).append(('p', (side, a)))
    for i in range(nA):
        adj[('1', i)].append(('w', ('2', i)))
        adj[('2', i)].append(('w', ('1', i)))
    ext = [('1', j) for j in range(nA, n1)] + [('2', j) for j in range(nA, n2)]
    ren = lambda v: v[1] - nA if v[0] == '1' else (n1 - nA) + (v[1] - nA)
    out = set()
    for s in ext:
        prev, cur, kind = None, s, 'p'
        while True:
            nxt = [v for (k, v) in adj[cur] if k == kind]
            assert len(nxt) == 1
            cur2 = nxt[0]
            if kind == 'p' and cur2 in ext:
                out.add(frozenset((ren(s), ren(cur2))))
                break
            cur, kind = cur2, ('w' if kind == 'p' else 'p')
    return frozenset(out)


def comp_run(fmaxA, fmaxC, ctxmax):
    t0 = time.time()
    st = Counter()
    examples = {}
    FA = formulas(fmaxA, (0, 1))
    Alist = [A for m in FA for A in FA[m]]
    ctxs = [c for c in sequents((0, 1), fmaxC, ctxmax)] + [[]]
    fib_cache = {}

    def nets_of(fs):
        key = repr(fs)
        if key not in fib_cache:
            s = Sequent(fs)
            fib_cache[key] = (s, gnets(s, linear_only=True))
        return fib_cache[key]

    for A in Alist:
        nA = leaves_of(A)
        Ad = dual(A)
        for G in ctxs:
            s1, N1s = nets_of([A] + G)
            if not N1s:
                continue
            for D in ctxs:
                if not G and not D:
                    continue
                s2, N2s = nets_of([Ad] + D)
                if not N2s:
                    continue
                sc, Ncs = nets_of(G + D)
                Ncset = set((frozenset(P), frozenset(C)) for P, C in Ncs)
                # group by pairings
                by1, by2 = {}, {}
                for nt in N1s:
                    by1.setdefault(frozenset(nt[1]), []).append(nt)
                for nt in N2s:
                    by2.setdefault(frozenset(nt[1]), []).append(nt)
                fibc = {}
                for pi in {frozenset(C) for P, C in Ncs}:
                    fibc[pi] = {frozenset(P) for P, C in Ncs if frozenset(C) == pi}
                for pi1, f1 in by1.items():
                    for pi2, f2 in by2.items():
                        st['pairs of pairings'] += 1
                        pc = path_compose(nA, s1.n, s2.n, pi1, pi2)
                        ce, loops = cut_eliminate(A, nA, s1.n, s2.n, pi1, pi2)
                        if loops:
                            st['FAIL loops in cut elimination of correct linkings'] += 1
                        if pc != ce:
                            st['FAIL path composition != cut elimination'] += 1
                        if not mllmix_correct(sc, [tuple(x) for x in ce]):
                            st['FAIL composite linking not MLL+MIX-correct'] += 1
                        image = Counter()
                        for n1 in f1:
                            for n2 in f2:
                                st['composites'] += 1
                                P, C, vb, cc, cyc = fuse(nA, s1, n1, s2, n2)
                                if vb or cyc:
                                    st['FAIL block-wire cycle or vanished block'] += 1
                                if cc:
                                    st['FAIL closed class (cycle)'] += 1
                                if C != pc:
                                    st['FAIL F(composite) != path composition'] += 1
                                if (P, C) not in Ncset:
                                    st['FAIL composite not a linear G-net'] += 1
                                image[P] += 1
                        target = fibc.get(pc, set())
                        if set(image) != target:
                            st['fibre map not onto'] += 1
                            if 'not onto' not in examples:
                                examples['not onto'] = (A, G, D, pi1, pi2, f1, f2, dict(image), target)
                        else:
                            st['fibre map onto'] += 1
                        if any(v > 1 for v in image.values()):
                            st['fibre map not injective'] += 1
                            if 'not injective' not in examples or len(f1) * len(f2) < examples['not injective'][-1]:
                                examples['not injective'] = (A, G, D, pi1, pi2, f1, f2, dict(image),
                                                             len(f1) * len(f2))
                        else:
                            st['fibre map injective'] += 1
                        st['fibre product sizes ' + str((len(f1), len(f2), len(target)))] += 1
    print(f'composition (A <= {fmaxA} leaves, contexts: formulas <= {fmaxC} leaves, <= {ctxmax} leaves):',
          dict(sorted(st.items())), f'({time.time() - t0:.0f} s)', flush=True)
    for k, v in examples.items():
        print('  example', k, v, flush=True)


# ---------------- characterisations of the fibre ----------------

def kappa_partitions(seq, pi):
    """For each W: the partition of the pairs of pi by the components of G(W, pi)."""
    pairs = sorted(pi, key=sorted)
    pid = {j: k for k, pr in enumerate(pairs) for j in pr}
    out = []
    for W in seq.WG:
        uf = UF(len(W) + len(pairs))
        wid = {j: k for k, B in enumerate(W) for j in B}
        for j in range(seq.n):
            uf.u(wid[j], len(W) + pid[j])
        comp = {}
        for k in range(len(pairs)):
            comp.setdefault(uf.f(len(W) + k), set()).add(k)
        out.append([frozenset(v) for v in comp.values()])
    return pairs, out


def fibre_by_kappa(seq, pi):
    """Groupings G of the pairs orthogonal (Danos-Regnier tree on the pair set) to every kappa_W."""
    pairs, kappas = kappa_partitions(seq, pi)
    m = len(pairs)
    out = []
    for g in set_partitions(list(range(m))):
        G = [frozenset(x) for x in g]
        if all(is_tree(K, G, m) for K in kappas):
            out.append(frozenset(frozenset(x for j in grp for x in pairs[j]) for grp in G))
    return out


def mix_groupings(seq, pi):
    """Groupings produced by MLL+MIX derivations of the sequent with axiom linking pi, each MIX
    fusing one star of each premise (G_lin's axiom fusion), each axiom a star."""
    # formula occurrences as (formula, tuple of leaf ids)
    occs = []
    leaf = [0]

    def tag(A):
        if A[0] == 'a':
            j = leaf[0]
            leaf[0] += 1
            return ('a', j)
        return (A[0], tag(A[1]), tag(A[2]))
    for A in seq.fs:
        occs.append(tag(A))
    pairs = {j: pr for pr in pi for j in pr}

    def lv(F):
        return frozenset([F[1]]) if F[0] == 'a' else lv(F[1]) | lv(F[2])

    memo = {}

    def derive(ctx):
        """ctx: frozenset of tagged formulas. Returns the set of groupings (frozensets of blocks)."""
        if ctx in memo:
            return memo[ctx]
        res = set()
        # par: invertible; apply to the first par found
        for F in ctx:
            if F[0] == 'p':
                memo[ctx] = derive((ctx - {F}) | {F[1], F[2]})
                return memo[ctx]
        lits = [F for F in ctx if F[0] == 'a']
        allleaves = frozenset().union(*[lv(F) for F in ctx])
        # the context must be closed under pi
        if any(not (pairs[j] <= allleaves) for j in allleaves):
            memo[ctx] = res
            return res
        # axiom
        if len(ctx) == 2 and len(lits) == 2 and frozenset(F[1] for F in lits) in pi:
            res.add(frozenset([frozenset(F[1] for F in lits)]))
        items = sorted(ctx, key=repr)
        # tensor rule on each tensor formula, all splits of the rest
        for F in items:
            if F[0] != 't':
                continue
            rest = [G for G in items if G != F]
            for mask in range(1 << len(rest)):
                left = frozenset(rest[i] for i in range(len(rest)) if mask >> i & 1) | {F[1]}
                right = frozenset(rest[i] for i in range(len(rest)) if not mask >> i & 1) | {F[2]}
                for g1 in derive(left):
                    for g2 in derive(right):
                        res.add(g1 | g2)
        # MIX: all splits into two nonempty parts (each split once), fuse one star of each
        if len(items) >= 2:
            first, rest = items[0], items[1:]
            for mask in range(1 << len(rest)):
                left = frozenset([first] + [rest[i] for i in range(len(rest)) if mask >> i & 1])
                right = frozenset(rest[i] for i in range(len(rest)) if not mask >> i & 1)
                if not right:
                    continue
                d1, d2 = derive(left), derive(right)
                for g1 in d1:
                    for g2 in d2:
                        for s1 in g1:
                            for s2 in g2:
                                res.add((g1 - {s1}) | (g2 - {s2}) | {s1 | s2})
        memo[ctx] = res
        return res

    return derive(frozenset(occs))


def char_run(atoms, fmax, smax):
    t0 = time.time()
    st = Counter()
    for fs in sequents(atoms, fmax, smax, even_only=True):
        seq = Sequent(fs)
        for pi in linkings(seq):
            st['linkings'] += 1
            corr = mllmix_correct(seq, [tuple(x) for x in pi])
            f = set(fibre(seq, pi))
            if bool(f) != corr:
                st['FAIL nonempty fibre != MLL+MIX-correct'] += 1
            if not corr:
                continue
            st['correct linkings'] += 1
            st['fibre size %d' % len(f)] += 1
            fk = set(fibre_by_kappa(seq, pi))
            if fk != f:
                st['FAIL fibre != K(pi)^perp'] += 1
            fm = mix_groupings(seq, pi)
            if fm != f:
                st['FAIL fibre != MIX-fusion groupings'] += 1
                if st['FAIL fibre != MIX-fusion groupings'] <= 3:
                    print('mismatch', fs, sorted(map(sorted, pi)), [sorted(map(sorted, g)) for g in f],
                          [sorted(map(sorted, g)) for g in fm], flush=True)
            # components of G(W, pi) are n/2 - k for every W
            pairs, kappas = kappa_partitions(seq, pi)
            if any(len(K) != seq.n // 2 - seq.k for K in kappas):
                st['FAIL component count'] += 1
    print(f'characterisations ({len(atoms)} atoms, formulas <= {fmax} leaves, <= {smax} leaves):',
          dict(sorted(st.items())), f'({time.time() - t0:.0f} s)', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'comp':
        comp_run(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    else:
        char_run(tuple(range(int(sys.argv[2]))), int(sys.argv[3]), int(sys.argv[4]))
