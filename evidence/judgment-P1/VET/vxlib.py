"""VET: batteries, candidate pools and cut-union helpers over vx.py."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_, LC  # noqa: E402,F401


def R(sign, site, t):
    return ('s', sign, site, t)


def pad(t=LC):
    return ('d', t)


def blanks(k):
    return [() for _ in range(k)]


def rename_star(st, suffix):
    return tuple(('d', vx.rename_vars(r[1], suffix)) if r[0] == 'd' else
                 ('s', r[1], r[2], vx.rename_vars(r[3], suffix)) for r in st)


def tests_q(B, site='q', depth=2, maxg=3, ks=(0, 1, 2), producers=True, pads=True):
    """typed interface tests at {site: B} with no internal link: consumer families (closed values,
    patterns, eps), producer families, pads, each with 0-2 blank stars."""
    norm = [[]]
    vals = vx.vals(B)
    if vx.inhab(B):
        for n in range(1, min(maxg, len(vals)) + 1):
            for G in itertools.combinations(vals, n):
                norm.append([(R(1, site, g),) for g in G])
        for t in vx.terms(B, depth=depth):
            if t not in vals:
                norm.append([(R(1, site, vx.rename_vars(t, 'T')),)])
        # a pattern split inl(x) + inr(y) (exhaustive, non-ground) when B is a sum
        if B not in (ONE, ZERO) and B[0] == '+':
            l = [vx.inl(V('xT', B[1]))] if vx.inhab(B[1]) else []
            r = [vx.inr(V('yT', B[2]))] if vx.inhab(B[2]) else []
            if l and r:
                norm.append([(R(1, site, t),) for t in l + r])
    out = []
    if producers and vx.inhab(B):
        for d in vals[:3]:
            norm.append([(R(-1, site, d),)])
        if len(vals) >= 2:
            norm.append([(R(-1, site, vals[0]),), (R(-1, site, vals[1]),)])
        norm.append([(R(-1, site, V('wT', B)),)])
    if pads:
        norm.append([(pad(),)])
    for F in norm:
        for k in ks:
            out.append(F + blanks(k))
    return out


def points_p(A, site='p', depth=2):
    pts = []
    for t in vx.terms(A, depth=depth):
        pts.append((R(-1, site, vx.rename_vars(t, 'P')),))
    return pts


def tests_pq(A, B, depth=2, ks=(0, 1, 2), closed_only=False, rich=True):
    """typed interface tests at {p: A, q: B}: (point at p or none) + test at q."""
    Tq = tests_q(B, depth=depth, ks=ks)
    out = []
    pts = [pt for pt in points_p(A, depth=depth)
           if not closed_only or not vx.tvars(pt[0][3])]
    for pt in pts:
        for C in Tq:
            out.append([pt] + C)
    if rich or not vx.inhab(A):
        out.extend(Tq)
    return out


def ra_arrows(A, B, maxstars=3, depth=2, exhaustive_only=True, determinate=True):
    """RA arrows (typed, [+p(pi), -q(t)] stars, non-unifiable guards; determinate if asked) with at
    most maxstars stars, from guards in T_A and outputs in T_B (variables of t among those of pi,
    or fresh if determinate=False).  The empty arrow included."""
    if not vx.inhab(A) or not vx.inhab(B):
        return [[]]
    guards = [vx.rename_vars(t, 'G') for t in vx.terms(A, depth=depth)]
    res = [[]]
    seen = set()

    def outs_for(g):
        gv = vx.tvars(g)
        out = list(vx.vals(B))
        for (n, s) in gv:
            if s == B:
                out.append(('v', n, s))
        if B not in (ONE, ZERO):
            # constructor wrappings of guard variables
            for (n, s) in gv:
                if B[0] == '+':
                    if s == B[1]:
                        out.append(vx.inl(('v', n, s)))
                    if s == B[2]:
                        out.append(vx.inr(('v', n, s)))
                if B[0] == 'x':
                    for (m, s2) in gv:
                        if s == B[1] and s2 == B[2]:
                            out.append(vx.pair(('v', n, s), ('v', m, s2)))
        if not determinate:
            out.append(V('fresh', B))
        return out
    cands = []
    for g in guards:
        for t in outs_for(g):
            cands.append((g, t))
    for n in range(1, maxstars + 1):
        for combo in itertools.combinations(range(len(cands)), n):
            gs = [cands[i][0] for i in combo]
            if any(vx.unifiable(a, b) for a, b in itertools.combinations(gs, 2)):
                continue
            f = [vx.st(vx.rename_vars(cands[i][0], str(j)), vx.rename_vars(cands[i][1], str(j)))
                 for j, i in enumerate(combo)]
            if exhaustive_only and not vx.exhaustive(f, A):
                continue
            key = vx.ps_form([(s, None) for s in f])
            if key in seen:
                continue
            seen.add(key)
            res.append(f)
    return res


def cut_union(f, g, B, wire0='empty'):
    """f at {p: A, q: B} and g at {p: B, q: C}: returns (f', K + g') with sites c, d."""
    fr = vx.rename_site([tuple(s) for s in f], 'q', 'c')
    gr = vx.rename_site([tuple(s) for s in g], 'p', 'd')
    K = []
    if vx.inhab(B) or wire0 == 'exempt':
        z = V('zK', B)
        K = [(R(1, 'c', z), R(-1, 'd', z))]
    return fr, K + gr


def b2_left(f, g, T, A, B, C, VB=10, pads='r00', conceal=False, labels_f=None, labels_g=None,
            labels_T=None, wire0='empty', z2=True):
    """f |_ (K + g + T), at {p: A, c: B, d: B, q: C}."""
    fr, Kg = cut_union(f, g, B, wire0)
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    labs = None
    if labels_f or labels_g or labels_T:
        nK = len(Kg) - len(g)
        labs = (list(labels_f or [None] * len(f)) + [None] * nK + list(labels_g or [None] * len(g)) +
                list(labels_T or [None] * len(T)))
    typing = True
    if wire0 == 'exempt' and not vx.inhab(B):
        typing = False
    return vx.verdict(fr, Kg + [tuple(s) for s in T], TY, VB=VB, pads=pads, labels=labs,
                      conceal_at=({'c', 'd'} if conceal else None), typing=typing, z2=z2)


def rc_candidates(A, B, maxstars=2, depth=2):
    """R_c-shaped candidates [+p(pi), -q(t)] (non-unifiable guards; outputs closed, patterned with
    fresh variables, or a guard variable), the empty one included."""
    if not vx.inhab(A) or not vx.inhab(B):
        return [[]]
    gs = [vx.rename_vars(t, 'G') for t in vx.terms(A, depth=depth)]
    outs = [vx.rename_vars(t, 'O') for t in vx.terms(B, depth=depth)]
    cands = []
    for g in gs:
        for t in outs:
            cands.append((g, t))
        for (n, s) in vx.tvars(g):
            if s == B:
                cands.append((g, ('v', n, s)))
    res = [[]]
    for n in range(1, maxstars + 1):
        for combo in itertools.combinations(cands, n):
            if any(vx.unifiable(a[0], b[0]) for a, b in itertools.combinations(combo, 2)):
                continue
            res.append([vx.st(vx.rename_vars(g, str(j)), vx.rename_vars(t, str(j)))
                        for j, (g, t) in enumerate(combo)])
    return res
