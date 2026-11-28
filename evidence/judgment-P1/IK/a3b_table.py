"""a3b: a bounded analogue, at N, of DT's exhaustive table (D5).  DT enumerated EVERY R_c-shaped
candidate over six tiny finite type pairs.  At N no such enumeration exists (guards and outputs of
unbounded depth), so this enumerates every candidate within a depth bound and compares the stellar
copy and discard verdicts (E1 and E2) with the relational prediction (Rel).  Evidence only.

Candidates at {i: A, o: B}:
  (N, 2): guard sets = every non-empty subset of split_k, k <= 2; outputs from {a, b, w : 2 fresh,
          inl(u), u : 1 fresh};
  (2, N): guard sets = subsets of {a, b}, or {x}; outputs from {0, 1, w, s(w)} (w : N fresh);
  (N, N): guard sets as for (N, 2); outputs from {0, 1, w} on ground guards and {0, x, s(x), w}
          on the variable guard.
Rel: copy holds up to ~c iff every fibre has <= 1 element; discard iff exhaustive.
Stellar copy: delta o f against (f par f) o delta, executed on E1; a difference predicted by Rel
must be witnessed by a shared/independent test on both executors; an equality predicted by Rel is
checked against 15 random tests at {i, o0, o1} (no separation allowed).
Stellar discard: eps o f against eps at {i}: a predicted difference is witnessed by the point at an
uncovered closed value; a predicted equality is checked against points of A (window 4), the generic
point, and point + blank star.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib import *  # noqa: F401,F403
import iklib as L

T0 = time.time()
rng = random.Random(555)
N = NAT
x = var('x', N)


def subsets_of_splits(kmax=2):
    out = [[x]]
    for k in range(1, kmax + 1):
        sp = [num(i) for i in range(k)] + [S(x, k)]
        for r in range(1, len(sp) + 1):
            for c in itertools.combinations(sp, r):
                out.append(list(c))
    return out


def cands():
    res = []
    for G in subsets_of_splits():
        opts = [[A_, B_, var('w', TWO), INL(var('u', ONE))]] * len(G)
        for outs in itertools.product(*opts):
            res.append((N, TWO, list(zip(G, outs))))
    for G in [[var('y', TWO)], [A_], [B_], [A_, B_]]:
        for outs in itertools.product([Z, num(1), var('w', N), S(var('w', N))], repeat=len(G)):
            res.append((TWO, N, list(zip(G, outs))))
    for G in subsets_of_splits():
        opts = []
        for g in G:
            opts.append([Z, x, S(x), var('w', N)] if tvars(g) else [Z, num(1), var('w', N)])
        for outs in itertools.product(*opts):
            res.append((N, N, list(zip(G, outs))))
    return res


def fibre(f, c, d=2):
    out = set()
    for _, t in evalf(f, c):
        fv = list(tvars(t).items())
        for vals in itertools.product(*[values(s, d) for _, s in fv]):
            out.add(repr(subst(t, {n: vv for (n, _), vv in zip(fv, vals)})))
    return out


def cut1(X, Y, pairs, TY, VB=14):
    comp, nc, _, frozen = vh.wired_cut(X, Y, pairs, VB=VB, TY=TY)
    return comp


def composites(f, A, B):
    F = arrow(f)
    dl = [[ray(+1, 'm', var('dx', B)), ray(-1, 'o0', var('dx', B)), ray(-1, 'o1', var('dx', B))]]
    d1 = cut1(F, dl, [('o', 'm', -1)], {'o': B, 'm': B})
    dA = [[ray(+1, 'i', var('dx', A)), ray(-1, 'o0', var('dx', A)), ray(-1, 'o1', var('dx', A))]]
    f0 = vh.relabel(F, {'i': 'm0', 'o': 'p0'})
    f1 = vh.relabel(F, {'i': 'm1', 'o': 'p1'})
    d2 = cut1(dA, f0 + f1, [('o0', 'm0', -1), ('o1', 'm1', -1)], {'o0': A, 'm0': A, 'o1': A, 'm1': A})
    d2 = vh.relabel(d2, {'p0': 'o0', 'p1': 'o1'})
    return d1, d2


rows = {}
und = 0
for A, B, f in cands():
    key = (sname(A), sname(B))
    row = rows.setdefault(key, dict(cand=0, total=0, copy_rel=0, discard_rel=0, admissible_like=0,
                                    copy_dis=0, discard_dis=0))
    row['cand'] += 1
    W = 6
    fibs = [fibre(f, c) for c in values(A, W)]
    exh = all(evalf(f, c) for c in values(A, W))
    copy_rel = all(len(fb) <= 1 for fb in fibs)
    row['total'] += exh and copy_rel
    row['copy_rel'] += copy_rel
    row['discard_rel'] += exh
    TY3 = {'i': A, 'o0': B, 'o1': B}
    d1, d2 = composites(f, A, B)
    if not copy_rel:
        c = next(cv for cv, fb in zip(values(A, W), fibs) if len(fb) > 1)
        fb = sorted(fibre(f, c))
        dd = [vv for vv in values(B, 2) if repr(vv) in fb]
        T = point(c) + [[ray(+1, 'o0', dd[0])], [ray(+1, 'o1', dd[1])]]
        r1, r2 = both(d1, T, TY3)[2], both(d2, T, TY3)[2]
        if r1 is None or r2 is None:
            und += 1
        elif r1 == r2:
            row['copy_dis'] += 1
            print('  COPY: Rel predicts a difference, not witnessed', arrow_str(f))
    else:
        fr = Fresh('bt')
        for _ in range(15):
            vb = {s_: [fr(s_) for _ in range(2)] for s_ in [N, ONE, A, B]}
            T = [[ray(-1, 'i', random_term(A, vb, rng, 2))]]
            for o_ in ('o0', 'o1'):
                if rng.random() < 0.6:
                    T.append([ray(+1, o_, random_term(B, vb, rng, 2))])
            if rng.random() < 0.3:
                T.append([])
            r1, r2 = both(d1, T, TY3)[2], both(d2, T, TY3)[2]
            if r1 is None or r2 is None or 'DISAGREE' in (r1, r2):
                und += 1
            elif r1 != r2:
                row['copy_dis'] += 1
                print('  COPY: Rel predicts equality, separated', arrow_str(f), vh.cstr(T))
                break
    # discard
    ef = cut1(arrow(f), [[ray(+1, 'm', var('we', B))]], [('o', 'm', -1)], {'o': B, 'm': B})
    eA = [[ray(+1, 'i', var('we', A))]]
    TYi = {'i': A}
    if not exh:
        c = next(cv for cv in values(A, W) if not evalf(f, cv))
        r1, r2 = both(ef, point(c), TYi)[2], both(eA, point(c), TYi)[2]
        if r1 == r2:
            row['discard_dis'] += 1
            print('  DISCARD: Rel predicts a difference, not witnessed', arrow_str(f))
    else:
        for T in [point(cv) for cv in values(A, 4)] + [point(var('v', A))] + \
                 [point(cv) + [[]] for cv in values(A, 2)]:
            r1, r2 = both(ef, T, TYi)[2], both(eA, T, TYi)[2]
            if r1 != r2:
                row['discard_dis'] += 1
                print('  DISCARD: Rel predicts equality, separated', arrow_str(f), vh.cstr(T))
                break
print('%-8s %-6s %6s %8s %9s %8s %10s %13s' % ('A -> B', '', 'cands', 'total fn', 'copy(Rel)',
                                              'discard', 'copy dis.', 'discard dis.'))
for (a, b), r in rows.items():
    print('%-8s %-6s %6d %8d %9d %8d %10d %13d' % (a + ' -> ' + b, '', r['cand'], r['total'],
                                                 r['copy_rel'], r['discard_rel'], r['copy_dis'],
                                                 r['discard_dis']))
print('undecided verdict pairs (counted apart): %d' % und)
print('bounds: fibres and exhaustiveness on numerals <= 6; executors E1 VB 8, E2 K 3')
print('time %.1fs' % (time.time() - T0))
