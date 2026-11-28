"""RJ: helpers for P4 (judging recursive arrows). Evidence only. Standard library only.

Executors (unchanged copies in ex/, patched for the sort N by IK's iklib.py, copied unchanged):
  E1 = VH's vh.py (+ TFa's tfsorts.py);  E2 = VTb's vtb.py ('brute' enumerator).
What is mine here:
  * anchored diagram search: the same breadth/depth-first loops as vh.diagrams and
    vtb.brute_diagrams, but seeded only at chosen root stars (used where a hand lemma shows that
    every saturated diagram contains a root, e.g. is-even against a point: section 1 of the report);
  * class counting up to shadows with the executors' own canonical forms;
  * partner conditions: 'h3c' (baseline), 'none' (all partner conditions off, as IK and VIK), and
    'noeven' (H3_c with only the even-split profile clause removed), to locate which H3_c clauses
    a recursive constellation breaks;
  * the per-closed-instance pole 'inst' (H's definition: ground the TEST's producer variables at
    case-typed sites, every instance must pass P_sh).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import iklib  # noqa: E402  (patches vh and vtb for N)
from iklib import vh, vtb, ray, num, S, var, A_, B_, Z, TWO, NAT, const2, TY2  # noqa: E402,F401

# ------------------------------------------------------------------ E1 (vh) anchored search --


def vh_diagrams(X, P, roots=None, VB=10):
    """correct saturated diagrams (vh's loop), seeded at `roots` (all stars if None)."""
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
    exact = (lambda i: i, lambda i, p: p)
    frontier = {}
    for i in (range(len(X)) if roots is None else roots):
        d = ((i,), {})
        frontier[vh.canon(d[0], d[1], *exact)[0]] = d
    found, overflow, seen = {}, False, set(frontier)
    while frontier:
        nxt = {}
        for key, (verts, links) in frontier.items():
            if vh.mgu(vh.equations(X, verts, links)) is None:
                continue
            opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                     if (v, p) not in links and P[(verts[v], p)]]
            if not opens:
                found[key] = (verts, links)
                continue
            _, order = vh.canon(verts, links, *exact)
            pos = {v: k for k, v in enumerate(order)}
            v, p = min(opens, key=lambda vp: (pos[vp[0]], vp[1]))
            i = verts[v]
            for (j, q) in P[(i, p)]:
                for w in range(len(verts)):
                    if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                        nl = dict(links)
                        nl[(v, p)] = (w, q)
                        nl[(w, q)] = (v, p)
                        k2 = vh.canon(verts, nl, *exact)[0]
                        if k2 not in seen:
                            seen.add(k2)
                            nxt[k2] = (verts, nl)
                if len(verts) >= VB:
                    if vh.mgu(vh.equations(X, verts, links)) is not None:
                        overflow = True
                    continue
                nv = verts + (j,)
                w = len(verts)
                nl = dict(links)
                nl[(v, p)] = (w, q)
                nl[(w, q)] = (v, p)
                k2 = vh.canon(nv, nl, *exact)[0]
                if k2 not in seen:
                    seen.add(k2)
                    nxt[k2] = (nv, nl)
        frontier = nxt
    out = [d for d in found.values() if vh.mgu(vh.equations(X, *d)) is not None]
    return out, overflow


def _noeven_ok(X, side, TY, P, splitter, skel):
    """H3_c without the even-split profile clause (shape: one guard, disjoint guards, one split per
    star kept), then AtMostOnePartner on the skeleton and 'a ray meets a star once'."""
    alt = {}
    hold = {}
    for i, st in enumerate(X):
        for d in sorted({r[2] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] in TY}):
            hold.setdefault((side[i], d), []).append(i)
    for key, idx in hold.items():
        if len(idx) < 2:
            continue
        gs = []
        for i in idx:
            if i in alt:
                return False, 'alternative of two splits'
            alt[i] = key
            g = [r[3] for r in X[i] if r[0] == 'ray' and r[1] == +1 and r[2] == key[1]]
            if len(g) != 1:
                return False, 'not one guard'
            gs.append(g[0])
        for g1, g2 in itertools.combinations(gs, 2):
            if splitter(g1, g2):
                return False, 'unifiable guards'
    nb = {}
    for (i, p), ps in P.items():
        js = [j for j, _ in ps]
        if len(js) != len(set(js)):
            return False, 'ray meets a star twice'
        k = skel(alt, X, i, p)
        for (j, q) in ps:
            nb.setdefault(k, set()).add(skel(alt, X, j, q))
    bad = [(k, sorted(map(str, v))) for k, v in nb.items() if len(v) > 1]
    if bad:
        return False, 'two skeleton partners at ' + ', '.join(str(k[2:]) if k[0] in ('B', 'S') else
                                                               str(k) for k, _ in bad)
    return True, ''


def vh_count(M, T, TY, VB=10, partner='h3c', roots=None):
    """E1: dict(ok, why, n_diag, n_cls, ovf, exact, shadow). roots index into M+T."""
    X = list(M) + list(T)
    side = [0] * len(M) + [1] * len(T)
    if not vh.typed(X, TY, 'full', True):
        return dict(ok=False, why='untyped')
    P = vh.partners(X, TY, 'Dc')
    if partner == 'h3c' and not vh.h3c_ok(X, side, TY, P):
        return dict(ok=False, why='H3c')
    if partner == 'noeven':
        ok, why = _noeven_ok(X, side, TY, P, vh.unifiable,
                             lambda alt, X_, i, p: ('B', alt[i], X_[i][p][2], X_[i][p][1])
                             if i in alt else ('R', i, p))
        if not ok:
            return dict(ok=False, why=why)
    ds, ov = vh_diagrams(X, P, roots, VB)
    alt, _ = vh.splits(X, side, TY)
    pt = vh.ports_shadow(X)
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
    sh = {vh.canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i),
                   lambda i, p: pt[i][p])[0] for (v, l) in ds}
    ex = {vh.canon(v, l, lambda i: i, lambda i, p: p)[0] for (v, l) in ds}
    return dict(ok=True, why='', n_diag=len(ds), n_cls=len(sh), ovf=ov, exact=ex, shadow=sh)

# ------------------------------------------------------------------ E2 (vtb) anchored search -


def vtb_diagrams(X, P, roots=None, VB=10):
    stack = [((i,), frozenset()) for i in (range(len(X)) if roots is None else roots)]
    seen, found, overflow = set(), {}, False
    while stack:
        d = stack.pop()
        key = vtb.canon(X, d)
        if key in seen:
            continue
        seen.add(key)
        verts, links = d
        if vtb.unify(vtb.diagram_eqs(X, d)) is None:
            continue
        linked = set()
        for a, b in links:
            linked.add(a)
            linked.add(b)
        opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                 if (v, p) not in linked and P[(verts[v], p)]]
        if not opens:
            found[key] = d
            continue
        v, p = opens[0]
        i = verts[v]
        for (j, q) in P[(i, p)]:
            for w in range(len(verts)):
                if verts[w] == j and (w, q) not in linked and (w, q) != (v, p):
                    stack.append((verts, links | {((v, p), (w, q))}))
            if len(verts) >= VB:
                overflow = True
                continue
            w = len(verts)
            stack.append((verts + (j,), links | {((v, p), (w, q))}))
    out = [d for d in found.values() if vtb.unify(vtb.diagram_eqs(X, d)) is not None]
    return out, overflow


def vtb_count(M, T, TY, VB=10, partner='h3c', roots=None):
    """E2 (vtb, brute enumerator): same dict as vh_count. M, T, TY in E1 form (converted here)."""
    X = [list(s) for s in const2(M)] + [list(s) for s in const2(T)]
    side = [0] * len(M) + [1] * len(T)
    TY2_ = TY2(TY)
    if not vtb.typed(X, TY2_, 'full', True, False):
        return dict(ok=False, why='untyped')
    P = vtb.partner_map(X, TY2_, 'Dc')
    if partner == 'noeven':
        ok, why = _noeven_ok(X, side, TY2_, P, vtb.unifiable, vtb.sk_port)
        if not ok:
            return dict(ok=False, why=why)
    else:
        ok, _, why = vtb.h3c(X, side, TY2_, P, partner)
        if not ok:
            return dict(ok=False, why=why)
    # every split (vtb.find_splits stops at the first uneven split, so its map can be partial)
    alt = {}
    for i, st in enumerate(X):
        for d in sorted({r[2] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] in TY2_}):
            holders = [j for j, s2 in enumerate(X) if side[j] == side[i] and
                       any(r[0] == 'ray' and r[1] == +1 and r[2] == d for r in s2)]
            if len(holders) >= 2:
                alt[i] = (side[i], d)
    ds, ov = vtb_diagrams(X, P, roots, VB)
    sh = {vtb.canon(X, d, alt) for d in ds}
    ex = {vtb.canon(X, d) for d in ds}
    return dict(ok=True, why='', n_diag=len(ds), n_cls=len(sh), ovf=ov, exact=ex, shadow=sh)

# ------------------------------------------------------------------ verdicts ----------------


def sh_verdict(r):
    """P_sh from a count: 'pass' | 'fail' | 'ovf' (undecided: overflow with < 2 classes)."""
    if not r['ok']:
        return 'fail'
    if r['ovf']:
        return 'fail' if r['n_cls'] >= 2 else 'ovf'
    return 'pass' if r['n_cls'] == 1 else 'fail'


def producer_vars(T, TY):
    vs = set()
    for st in T:
        for r in st:
            if r[0] == 'ray' and r[1] == -1 and r[2] in TY:
                vs |= set(iklib.tvars(r[3]).keys()) if isinstance(iklib.tvars(r[3]), dict) else \
                    {v for v in iklib.tvars(r[3])}
    return sorted(vs, key=repr)


def subst_test(T, m):
    return [[('ray', r[1], r[2], iklib.subst(r[3], m)) if r[0] == 'ray' else r for r in st]
            for st in T]


# iseven: H's constellation (B4 agentH h4_finite.py), transcribed into R_c+ with 2 = 1+1
y_ = var('y', NAT)
ISEVEN = [[ray(+1, 'p', Z), ray(-1, 'o', A_)], [ray(+1, 'p', num(1)), ray(-1, 'o', B_)],
          [ray(+1, 'p', S(y_, 2)), ray(-1, 'k', y_)],
          [ray(+1, 'k', Z), ray(-1, 'o', A_)], [ray(+1, 'k', num(1)), ray(-1, 'o', B_)],
          [ray(+1, 'k', S(y_, 2)), ray(-1, 'k', y_)]]
TY_EVEN = {'p': NAT, 'k': NAT, 'o': TWO}
