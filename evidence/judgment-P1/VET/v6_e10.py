"""VET, claim 5: E10 (ET's R9-R12).  My own implementation of TS's pullback rule PB(sigma, q) with
the nullary sum; composites by vx.compose (Ex0); equality of arrows by closed-point graphs (=c on
R_c-shaped candidates, DT D1-b / GC R4, and my v4 part C).  A FinSet oracle in plain Python."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R  # noqa: E402

rng = random.Random(1128)


def full_split(A, fn):
    """the full ground split of a function fn: dict tstr(c) -> value term"""
    return [vx.st(c, fn[vx.tstr(c)]) for c in vx.vals(A)]


def functions(A, B):
    pts = vx.vals(A)
    for vals in itertools.product(vx.vals(B), repeat=len(pts)):
        yield {vx.tstr(c): d for c, d in zip(pts, vals)}


def gfun(f):
    return {c: d for c, d in vx.graph(f)} if f else {}


def ret_vars(t):
    return vx.tvars(t)


def nest_sort(sorts):
    if not sorts:
        return ONE
    if len(sorts) == 1:
        return sorts[0]
    return P(sorts[0], nest_sort(sorts[1:]))


def nest_term(vs):
    if not vs:
        return UNIT
    if len(vs) == 1:
        return vs[0]
    return vx.pair(vs[0], nest_term(vs[1:]))


def sum_sort(rs):
    if not rs:
        return ZERO
    if len(rs) == 1:
        return rs[0]
    return S(rs[0], sum_sort(rs[1:]))


def inj(i, n, t):
    if n == 1:
        return t
    if i == 0:
        return vx.inl(t)
    return vx.inr(inj(i - 1, n - 1, t))


def alts(f):
    out = []
    for s in f:
        g = [r[3] for r in s if r[0] == 's' and r[1] == 1 and r[2] == 'p'][0]
        t = [r[3] for r in s if r[0] == 's' and r[1] == -1 and r[2] == 'q'][0]
        out.append((g, t))
    return out


def PB(sigma, q):
    """TS's rule, with zero pieces giving the nullary sum 0 and empty legs and recogniser."""
    pieces = []
    for k, (pk, tk) in enumerate(alts(sigma)):
        for l, (cl, sl) in enumerate(alts(q)):
            pk2, tk2 = vx.rename_vars(pk, 'S%d' % k), vx.rename_vars(tk, 'S%d' % k)
            cl2, sl2 = vx.rename_vars(cl, 'Q%d' % l), vx.rename_vars(sl, 'Q%d' % l)
            sub = vx.mgu([(vx.tag(tk2, 0), vx.tag(sl2, 0))])
            if sub is None:
                continue
            J = vx.apply(vx.tag(vx.pair(pk2, cl2), 0), sub)
            pi = vx.apply(vx.tag(pk2, 0), sub)
            ch = vx.apply(vx.tag(cl2, 0), sub)
            vs = [('v', n, s) for n, s in vx.tvars(J)]
            pieces.append((J, pi, ch, vs))
    n = len(pieces)
    Pt = sum_sort([nest_sort([v[2] for v in vs]) for (_, _, _, vs) in pieces])
    pi1 = [vx.st(inj(i, n, nest_term(vs)), pi) for i, (J, pi, ch, vs) in enumerate(pieces)]
    pi2 = [vx.st(inj(i, n, nest_term(vs)), ch) for i, (J, pi, ch, vs) in enumerate(pieces)]
    rec = [vx.st(J, inj(i, n, nest_term(vs))) for i, (J, pi, ch, vs) in enumerate(pieces)]
    return Pt, pi1, pi2, rec, [J for (J, _, _, _) in pieces]


def exec_pieces(sigma, q, D_, X, G):
    """the guards of the executed D o0 (sigma x q)"""
    joint = []
    for k, (pk, tk) in enumerate(alts(sigma)):
        for l, (cl, sl) in enumerate(alts(q)):
            sfx = '%d_%d' % (k, l)
            joint.append(vx.st(vx.pair(vx.rename_vars(pk, 'a' + sfx), vx.rename_vars(cl, 'b' + sfx)),
                               vx.pair(vx.rename_vars(tk, 'a' + sfx), vx.rename_vars(sl, 'b' + sfx))))
    Dg = [vx.st(vx.pair(V('z', G), V('z', G)), UNIT)]
    r, _ = vx.compose(Dg, joint, P(D_, X), P(G, G), ONE, mode='conceal')
    return [a[0] for a in alts(vx.stars(r))]


def inst_key(ts):
    return sorted(sorted(vx.tstr(c) for c in instances(t)) for t in ts)


def instances(t):
    vs = vx.tvars(t)
    out = set()
    for combo in itertools.product(*[vx.vals(s) for _, s in vs]):
        sub = {(0, n): c for (n, _), c in zip(vs, combo)}
        out.add(vx.apply(vx.tag(t, 0), sub))
    return out


def oracle_P(sigma, q, D_, X):
    sg, qg = gfun(sigma), gfun(q)
    return [(d, x) for d in map(vx.tstr, vx.vals(D_)) for x in map(vx.tstr, vx.vals(X)) if sg[d] == qg[x]]


def compose(g, f, A, B, C):
    return vx.stars(vx.compose(g, f, A, B, C, mode='conceal')[0])


def arrows(A, B):
    """M0(A, B) as full ground splits (the empty arrow at an uninhabited A)"""
    if not vx.inhab(A):
        return [[]]
    return [full_split(A, fn) for fn in functions(A, B)]


def check_pullback(sigma, q, D_, X, G, stages):
    st = {'size_mismatch': 0, 'exec_mismatch': 0, 'legs_not_member': 0, 'square_fail': 0,
          'cones': 0, 'arrows_into_P': 0, 'bij_fail': 0}
    Pt, pi1, pi2, rec, Js = PB(sigma, q)
    if len(vx.vals(Pt)) != len(oracle_P(sigma, q, D_, X)):
        st['size_mismatch'] += 1
    ex = exec_pieces(sigma, q, D_, X, G)
    if inst_key(ex) != inst_key(Js):
        st['exec_mismatch'] += 1
    for leg, tgt in ((pi1, D_), (pi2, X)):
        if not vx.is_RA(leg, Pt, tgt) or not vx.exhaustive(leg, Pt):
            st['legs_not_member'] += 1
    a = compose(sigma, pi1, Pt, D_, G)
    b = compose(q, pi2, Pt, X, G)
    if vx.ps_form([(s, None) for s in a]) != vx.ps_form([(s, None) for s in b]):
        st['square_fail'] += 1
    for Th in stages:
        cones = set()
        for tau in arrows(Th, D_):
            for u in arrows(Th, X):
                if gfun(compose(sigma, tau, Th, D_, G)) == gfun(compose(q, u, Th, X, G)):
                    cones.add((frozenset(gfun(tau).items()), frozenset(gfun(u).items())))
        st['cones'] += len(cones)
        images = []
        for m in arrows(Th, Pt):
            st['arrows_into_P'] += 1
            images.append((frozenset(gfun(compose(pi1, m, Th, Pt, D_)).items()),
                           frozenset(gfun(compose(pi2, m, Th, Pt, X)).items())))
        if sorted(images, key=repr) != sorted(cones, key=repr) or len(set(images)) != len(images):
            st['bij_fail'] += 1
    return Pt, st


def main():
    E = S(TWO, ZERO)
    pfam = [vx.st(vx.inl(V('w', TWO)), A_)]
    TY = {'p': E, 'q': TWO}
    print('== the family p = [+p(inl w), -q(a)] : (1+1)+0 -> 1+1 ==')
    print('  RA %s, exhaustive %s' % (vx.is_RA(pfam, E, TWO), vx.exhaustive(pfam, E)))
    # sections over sigma : Theta -> B, counted through executed cuts p o0 u
    st = {'sigmas': 0, 'count_mismatch': 0}
    for Th in [ZERO, ONE, TWO, THREE, S(ONE, ZERO), P(ZERO, TWO)]:
        for sg in arrows(Th, TWO):
            st['sigmas'] += 1
            want = gfun(sg)
            n = sum(1 for u in arrows(Th, E) if gfun(compose(pfam, u, Th, E, TWO)) == want)
            na = sum(1 for v in want.values() if v == 'a')
            nb = sum(1 for v in want.values() if v == 'b')
            formula = 2 ** na * (0 ** nb)
            if n != formula:
                st['count_mismatch'] += 1
            if Th in (ONE, ZERO):
                print('  Theta=%s sigma=%s: |Tm| = %d (formula %d)' % (vx.sname(Th), vx.cstr(sg), n, formula))
    print('  sections:', st)
    tot = {}
    stages = [ZERO, ONE, TWO, S(ONE, ZERO)]
    for Th in [ZERO, ONE, TWO, THREE, S(ONE, ZERO), P(ZERO, TWO)]:
        for sg in arrows(Th, TWO):
            Pt, s2 = check_pullback(sg, pfam, Th, E, TWO, stages if len(vx.vals(Th)) <= 2 else [ZERO, ONE])
            for k, v in s2.items():
                tot[k] = tot.get(k, 0) + v
            if Th in (ZERO, ONE):
                print('  PB along %s at Theta=%s: P = %s (|P| = %d)' % (vx.cstr(sg), vx.sname(Th), vx.sname(Pt), len(vx.vals(Pt))))
    print('  pullbacks of p:', tot)
    # one-rule presentations of sigma
    for nm, sg, Th in [('const_a', vx.const(TWO, A_), TWO), ('const_b', vx.const(TWO, B_), TWO),
                       ('id_B', vx.ident(TWO), TWO), ('const_b on 1+0', vx.const(S(ONE, ZERO), B_), S(ONE, ZERO))]:
        Pt, s2 = check_pullback(sg, pfam, Th, E, TWO, [ZERO, ONE, S(ONE, ZERO)])
        print('  one-rule %-15s P = %-12s %s' % (nm, vx.sname(Pt), s2))
    # general cospans, 0 included
    T6 = [ZERO, ONE, TWO, THREE, S(ONE, ZERO), S(TWO, ZERO)]
    tot = {'cospans': 0, 'empty': 0}
    for _ in range(120):
        D_, X, G = rng.choice(T6), rng.choice(T6), rng.choice([ONE, TWO, THREE, S(TWO, ZERO)])
        sg = rng.choice(arrows(D_, G)) if vx.inhab(D_) else []
        qq = rng.choice(arrows(X, G)) if vx.inhab(X) else []
        Pt, s2 = check_pullback(sg, qq, D_, X, G, [ZERO, ONE] if len(vx.vals(D_)) * len(vx.vals(X)) <= 6 else [ZERO])
        tot['cospans'] += 1
        tot['empty'] += not vx.inhab(Pt)
        for k, v in s2.items():
            tot[k] = tot.get(k, 0) + v
    print('  general cospans:', tot)
    # stability: P_{sigma o tau} against the pullback of pi1^sigma along tau (sizes)
    st = {'cases': 0, 'size_mismatch': 0}
    for _ in range(40):
        G, D_, Th = TWO, rng.choice([ONE, TWO, THREE]), rng.choice([ZERO, ONE, TWO, S(ONE, ZERO)])
        sg = rng.choice(arrows(D_, G))
        tau = rng.choice(arrows(Th, D_))
        Ps, pi1, pi2, _, _ = PB(sg, pfam)
        lhs = PB(vx.stars(vx.compose(sg, tau, Th, D_, G)[0]) if tau else [], pfam)[0]
        rhs = PB(tau, pi1)[0] if tau else ZERO
        st['cases'] += 1
        st['size_mismatch'] += len(vx.vals(lhs)) != len(vx.vals(rhs))
    print('  stability:', st)
    # [f, !] : X + 0 -> C and A + 0 = A
    st = {'f': 0, 'beta_inl_fail': 0, 'beta_inr_fail': 0, 'iso_fail': 0}
    for X in [ONE, TWO, THREE]:
        for C in [ONE, TWO]:
            for f in arrows(X, C):
                st['f'] += 1
                cop = [vx.st(vx.inl(g), t) for g, t in alts(f)]
                inlX = [vx.st(V('x', X), vx.inl(V('x', X)))]
                if gfun(compose(cop, inlX, X, S(X, ZERO), C)) != gfun(f):
                    st['beta_inl_fail'] += 1
                if compose(cop, [], ZERO, S(X, ZERO), C) != []:
                    st['beta_inr_fail'] += 1
        out_ = [vx.st(vx.inl(V('x', X)), V('x', X))]
        inlX = [vx.st(V('x', X), vx.inl(V('x', X)))]
        a = compose(out_, inlX, X, S(X, ZERO), X)
        b = compose(inlX, out_, S(X, ZERO), X, S(X, ZERO))
        if gfun(a) != gfun(vx.ident(X)) or gfun(b) != gfun(vx.ident(S(X, ZERO))):
            st['iso_fail'] += 1
    print('  copairing and A + 0 = A:', st)


main()

print('vx verdict counters (overflow counted apart):', vx.STATS)
