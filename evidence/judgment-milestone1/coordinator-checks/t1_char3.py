"""Faster bounded check of A2's T1 (i)-(ii): sequents up to commutativity of the connectives,
order of formulas and renaming of atoms (atoms {0,1}); otherwise as t1_char.py."""
import os
import itertools, sys
M = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'foundational', 'agentM')
sys.path.insert(0, M)
from stellar import orthogonal, BLANK
from gnets import Sequent, gnets, net_constellation, colour_tree, colour_stars

NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2]); LIN = len(sys.argv) > 3 and sys.argv[3] == "lin"
ATOMS = (0, 1)

def forms(n, memo={}):
    if n in memo: return memo[n]
    if n == 1:
        out = [('a', i, s) for i in ATOMS for s in (1, -1)]
    else:
        out = set()
        for k in range(1, n // 2 + 1):
            for A in forms(k):
                for B in forms(n - k):
                    for c in ('t', 'p'):
                        x, y = sorted([A, B], key=repr)
                        out.add((c, x, y))
        out = sorted(out, key=repr)
    memo[n] = out
    return out

def rename(A, m):
    if A[0] == 'a': return ('a', m[A[1]], A[2])
    x, y = sorted([rename(A[1], m), rename(A[2], m)], key=repr)
    return (A[0], x, y)

def canon_seq(fs):
    best = None
    for perm in itertools.permutations(ATOMS):
        m = dict(zip(ATOMS, perm))
        key = tuple(sorted((rename(A, m) for A in fs), key=repr))
        if best is None or repr(key) < repr(best): best = key
    return best

def sequents(n):
    seen = set()
    def parts(n, maxp):
        if n == 0: yield []; return
        for p in range(min(n, maxp), 0, -1):
            for rest in parts(n - p, p): yield [p] + rest
    for sizes in parts(n, n):
        for fs in itertools.product(*[forms(s) for s in sizes]):
            key = canon_seq(fs)
            if key in seen: continue
            seen.add(key)
            yield list(key)

def contents(N):
    P, C = N
    return frozenset(frozenset(D for D in C if D <= B and len(D) >= 2) for B in P)

for n in range(NMIN, NMAX + 1):
    st = dict(seqs=0, nets=0, pairs=0, pairs_same_classes=0, pairs_same_cl_contents=0, failW=0, failD=0)
    for fs in sequents(n):
        seq = Sequent(fs)
        nets = gnets(seq, linear_only=LIN)
        if len(nets) < 2: 
            if nets: st['seqs'] += 1; st['nets'] += 1
            continue
        st['seqs'] += 1; st['nets'] += len(nets)
        L = set(range(seq.n))
        sc = tuple(0 if s == 1 else 1 for s in seq.sign)
        cols = list(itertools.product((0, 1), repeat=seq.n))
        vW, vD = {}, {}
        for N in nets:
            X = net_constellation(seq, N)
            w = [orthogonal(L, [BLANK] + colour_stars(seq, sc), X)[0]]
            for c in cols:
                for W in seq.WG:
                    T = colour_tree(seq, W, c)
                    w.append(orthogonal(L, T, X)[0]); w.append(orthogonal(L, [BLANK] + T, X)[0])
            vW[N] = tuple(w)
            vD[N] = vW[N] + tuple(orthogonal(L, [BLANK] + colour_stars(seq, c), X)[0] for c in cols)
        for A, B in itertools.combinations(nets, 2):
            st['pairs'] += 1
            cl = set(A[1]) == set(B[1]); ct = cl and contents(A) == contents(B)
            st['pairs_same_classes'] += cl; st['pairs_same_cl_contents'] += ct
            if (vW[A] == vW[B]) != cl:
                st['failW'] += 1
                if st['failW'] <= 3: print('(i) FAILS', fs, A, B, flush=True)
            if (vD[A] == vD[B]) != ct:
                st['failD'] += 1
                if st['failD'] <= 3: print('(ii) FAILS', fs, A, B, flush=True)
    print('n =', n, st, flush=True)
