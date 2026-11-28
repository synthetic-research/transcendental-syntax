"""e6 (gate E10): the empty sum as a generated type, pullbacks with empty pieces, and the family with
an empty fibre, B = 1+1, A(a) = 1+1, A(b) = 0, E = A(a) + A(b) = (1+1)+0, p = [const_a, !].

TS's rule PB(sigma, q) (TS final report 1.3), extended: with no pieces, P := 0 (the nullary sum), the
legs and the recogniser are the empty arrow.  Pieces are computed twice: by the unification rule, and
as the guards of the executed D o0 (sigma x q), D = [pair(z, z) |-> *].  For cospans without 0 the
rule is also compared with TS's own tsgen.pullback (over VH's vh.py), which returns None when there
are no pieces.

Checks, with every composite executed (et.compose, Ex0) and arrows compared by closed-point graphs
(=c on RA members, TFb's separation / TS's Lemma D):
  (A) the family: p is RA, exhaustive and a member; fibre counts at stage 1; pullbacks along every
      sigma at stages 0, 1, 2, 3, 1+0, 0x2 (full ground splits, and one-rule presentations);
  (B) universal property of every P at stages Theta in {0, 1, 2, 1+0}: m |-> (pi1 o m, pi2 o m) is a
      bijection from arrows Theta -> P onto cones; the mediator r o0 <tau, u> is exhaustive exactly
      on cones and has the graph of the preimage;
  (C) sections |Tm_Theta(sigma)| against an integer-only FinSet oracle, representability and stability;
  (D) general cospans over small types (0 included), against the oracle and, without 0, against tsgen;
  (E) the copairing [f, !] : X + 0 -> C (beta on the nose, eta by graphs) and A + 0 = A.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
from et import (ONE, ZERO, TWO, THREE, Sum, Prod, ray, values, terms, Vr, A_, B_, UNIT,  # noqa: E402
                inl, inr, pair, tvars, subst, rename, solve, resolve, unifiable)

# ------------------------------------------------------------------ FinSet oracle (integers) ---


def fs_pullback(sig, qq, nx):
    """sig: tuple of ints (a function [nd] -> [ng]), qq: tuple (a function [nx] -> [ng])."""
    return [(d, x) for d in range(len(sig)) for x in range(nx) if sig[d] == qq[x]]


def fs_sections(sig_on_theta, pbar_fibre_sizes):
    n = 1
    for g in sig_on_theta:
        n *= pbar_fibre_sizes[g]
    return n

# ------------------------------------------------------------------ the rule ------------------


def alts(f):
    return [(g[0], t[0]) for g, t, _ in et.guards_outs(f)]


def nested_prod(ss):
    if not ss:
        return ONE
    if len(ss) == 1:
        return ss[0]
    return Prod(ss[0], nested_prod(ss[1:]))


def nested_pair(vs):
    if not vs:
        return UNIT
    if len(vs) == 1:
        return vs[0]
    return pair(vs[0], nested_pair(vs[1:]))


def nested_sum(ts):
    if not ts:
        return ZERO
    if len(ts) == 1:
        return ts[0]
    return Sum(ts[0], nested_sum(ts[1:]))


def inj(i, n, e):
    t = e if i == n - 1 else inl(e)
    for _ in range(min(i, n - 1)):
        t = inr(t)
    return t


def canon_term(t):
    return et._ct(t, {})


def pullback0(sig, q):
    pieces = []
    for k, (pk, tk) in enumerate(alts(sig)):
        for l_, (cl, sl) in enumerate(alts(q)):
            pk2, tk2 = rename(pk, ('S', k)), rename(tk, ('S', k))
            cl2, sl2 = rename(cl, ('Q', l_)), rename(sl, ('Q', l_))
            b = solve([(tk2, sl2)])
            if b is None:
                continue
            J = resolve(pair(pk2, cl2), b)
            vs = [Vr(key, s) for key, s in tvars(J).items()]
            ren = {v[1]: Vr('j%d' % i, v[2]) for i, v in enumerate(vs)}
            J = subst(J, ren)
            vs = [ren[v[1]] for v in vs]
            pieces.append(dict(J=J, R=nested_prod([v[2] for v in vs]), rho=nested_pair(vs),
                               left=J[2][0], right=J[2][1]))
    n = len(pieces)
    P = nested_sum([pc['R'] for pc in pieces])
    for i, pc in enumerate(pieces):
        pc['guard'] = inj(i, n, pc['rho'])
    pi1 = et.arrow([(pc['guard'], pc['left']) for pc in pieces])
    pi2 = et.arrow([(pc['guard'], pc['right']) for pc in pieces])
    rec = et.arrow([(pc['J'], pc['guard']) for pc in pieces])
    return dict(P=P, pieces=pieces, pi1=pi1, pi2=pi2, rec=rec)


def joint_split(sig, q):
    out = []
    for k, (pk, tk) in enumerate(alts(sig)):
        for l_, (cl, sl) in enumerate(alts(q)):
            out.append((pair(rename(pk, ('S', k)), rename(cl, ('Q', l_))),
                        pair(rename(tk, ('S', k)), rename(sl, ('Q', l_)))))
    return et.arrow(out)


def pieces_by_execution(sig, q, D_, X, G):
    sx = joint_split(sig, q)
    z = Vr('z', G)
    Dr = et.arrow([(pair(z, z), UNIT)]) if et.inhabited(G) else []
    R, info = et.compose(Dr, sx, Prod(D_, X), Prod(G, G), ONE, mode='conceal')
    return sorted(canon_term(g[0]) for g, t, _ in et.guards_outs(et.unlabel(R)))


def pairing(tau, u):
    """<tau, u> for full ground splits (one alternative per closed value of Theta)."""
    mt = {repr(g[0]): t[0] for g, t, _ in et.guards_outs(tau)}
    out = []
    for g, t, _ in et.guards_outs(u):
        out.append((g[0], pair(mt[repr(g[0])], t[0])))
    return et.arrow(out)

# ------------------------------------------------------------------ helpers -------------------


def comp(g, f, A, B, C):
    R, info = et.compose(g, f, A, B, C, mode='conceal')
    assert R is not None, info
    return et.unlabel(R)


def arrows(Th, Y):
    return [et.full_split(Th, f) for f in et.all_functions(Th, Y)]


def fun_of(f, Th):
    """the function of an RA member on closed values, as a tuple of reprs (None where undefined)."""
    G = et.graph(f)
    out = []
    for c in values(Th):
        ds = [d for (c2, d) in G if c2 == repr(c)]
        out.append(ds[0] if len(ds) == 1 else None)
    return tuple(out)


def idx(Y):
    return {repr(v): i for i, v in enumerate(values(Y))}


def check_universal(sig, q, D_, X, G, PB, stages):
    """returns dict of counters for the universal property at the given stages."""
    c = dict(stages=0, cones=0, arrows_into_P=0, bij_fail=0, mediator_fail=0, noncone_total=0,
             square_fail=0)
    P = PB['P']
    s1 = comp(sig, PB['pi1'], P, D_, G)
    s2 = comp(q, PB['pi2'], P, X, G)
    if et.graph(s1) != et.graph(s2):
        c['square_fail'] += 1
    for Th in stages:
        c['stages'] += 1
        taus = arrows(Th, D_)
        us = arrows(Th, X)
        cones = set()
        cone_list = []
        for tau in taus:
            st = fun_of(comp(sig, tau, Th, D_, G), Th)
            for u in us:
                su = fun_of(comp(q, u, Th, X, G), Th)
                if st == su:
                    key = (fun_of(tau, Th), fun_of(u, Th))
                    cones.add(key)
                    cone_list.append((tau, u))
                # mediator by the construction
                m = comp(PB['rec'], pairing(tau, u) if et.inhabited(Th) else [], Th, Prod(D_, X), P)
                tot = et.exhaustive(m, Th)
                if st == su:
                    if not tot:
                        c['mediator_fail'] += 1
                    else:
                        back = (fun_of(comp(PB['pi1'], m, Th, P, D_), Th), fun_of(comp(PB['pi2'], m, Th, P, X), Th))
                        if back != (fun_of(tau, Th), fun_of(u, Th)):
                            c['mediator_fail'] += 1
                elif tot:
                    c['noncone_total'] += 1
        c['cones'] += len(cones)
        ms = arrows(Th, P)
        c['arrows_into_P'] += len(ms)
        img = set()
        for m in ms:
            img.add((fun_of(comp(PB['pi1'], m, Th, P, D_), Th), fun_of(comp(PB['pi2'], m, Th, P, X), Th)))
        if len(img) != len(ms) or img != cones:
            c['bij_fail'] += 1
    return c


def add(acc, c):
    for k, v in c.items():
        acc[k] = acc.get(k, 0) + v


def main():
    B = TWO
    AA = TWO
    E = Sum(AA, ZERO)
    w = Vr('w', AA)
    p = et.arrow([(inl(w), A_)])                        # [const_a, !] : (1+1)+0 -> 1+1
    TYp = {'p': E, 'q': B}
    from e1_ra import sequent_tests
    print('== (A) the family p = [const_a, !] : (1+1)+0 -> 1+1 ==')
    print('  p = %s; RA %s, exhaustive %s, member %s (%d sequent tests, vta)'
          % (et.vta.cstr(p), et.is_RA(p, E, B), et.exhaustive(p, E),
             all(et.p_vta(p, T, TYp) for T in sequent_tests(E, B)), len(sequent_tests(E, B))))
    fib = {}
    for name, b_ in (('a', A_), ('b', B_)):
        sig = et.const(ONE, B, b_)
        n = sum(1 for u in arrows(ONE, E) if fun_of(comp(p, u, ONE, E, B), ONE) == fun_of(sig, ONE))
        fib[name] = n
    print('  fibres at stage 1 (sections counted through executed cuts p o u): Tm_1(a) = %d, Tm_1(b) = %d'
          % (fib['a'], fib['b']))
    pb_sizes = {repr(A_): 2, repr(B_): 0}
    stages = [ZERO, ONE, TWO, THREE, Sum(ONE, ZERO), Prod(ZERO, TWO)]
    totA = dict(sigmas=0, P_empty=0, size_mismatch=0, exec_pieces_mismatch=0, sections_mismatch=0,
                repr_mismatch=0)
    univ = {}
    print('  pullbacks along sigma : Theta -> B (full ground splits):')
    for Th in stages:
        for sf in et.all_functions(Th, B):
            sig = et.full_split(Th, sf)
            PB = pullback0(sig, p)
            totA['sigmas'] += 1
            totA['P_empty'] += (PB['P'] == ZERO)
            sig_i = tuple(idx(B)[repr(sf[repr(c)])] for c in values(Th))
            orc = fs_pullback(sig_i, (0, 0), 2)
            if len(values(PB['P'])) != len(orc):
                totA['size_mismatch'] += 1
            pe = pieces_by_execution(sig, p, Th, E, B)
            if pe != sorted(canon_term(pc['J']) for pc in PB['pieces']):
                totA['exec_pieces_mismatch'] += 1
            # sections of p along sigma, through executed cuts
            nsec = sum(1 for u in arrows(Th, E) if fun_of(comp(p, u, Th, E, B), Th) == fun_of(sig, Th))
            want = fs_sections([repr(sf[repr(c)]) for c in values(Th)], pb_sizes)
            if nsec != want:
                totA['sections_mismatch'] += 1
            # representability at Theta' = Theta: |Hom(Theta, P)| = sum over f : Theta -> Theta of Tm(sigma o f)
            lhs = len(arrows(Th, PB['P']))
            rhs = 0
            for f in arrows(Th, Th):
                sf2 = comp(sig, f, Th, Th, B)
                rhs += sum(1 for u in arrows(Th, E) if fun_of(comp(p, u, Th, E, B), Th) == fun_of(sf2, Th))
            if lhs != rhs:
                totA['repr_mismatch'] += 1
            if len(values(Th)) <= 2:
                add(univ, check_universal(sig, p, Th, E, B, PB, [ZERO, ONE, TWO, Sum(ONE, ZERO)]))
            if Th in (ONE, ZERO) or (Th == TWO and sf[repr(A_)] != sf[repr(B_)]):
                print('    Theta=%-6s sigma=%-16s P = %-12s |P| = %d; pieces %s'
                      % (et.sname(Th), et.vta.cstr(sig) if sig else '(empty)', et.sname(PB['P']),
                         len(values(PB['P'])), [et.vta.tstr(pc['J']) for pc in PB['pieces']]))
    print('  %s' % totA)
    print('  universal property (stages 0, 1, 2, 1+0) of every P at Theta of at most 2 values: %s' % univ)
    print('  one-rule presentations:')
    for name, sig, Th in [('const_a', et.const(TWO, B, A_), TWO), ('const_b', et.const(TWO, B, B_), TWO),
                          ('id_B', et.ident(B), B), ('const_b on 1+0', et.const(Sum(ONE, ZERO), B, B_), Sum(ONE, ZERO))]:
        PB = pullback0(sig, p)
        c = check_universal(sig, p, Th, E, B, PB, [ZERO, ONE, TWO])
        print('    %-15s: P = %-14s pieces %s; universal: %s'
              % (name, et.sname(PB['P']), [et.vta.tstr(pc['J']) for pc in PB['pieces']], c))

    print('== (C) stability: P_{sigma o tau} against the pullback of pi1^sigma along tau ==')
    totC = dict(cases=0, size_mismatch=0, oracle_mismatch=0)
    for Dl in [ONE, TWO, Sum(ONE, ZERO), ZERO]:
        for sf in et.all_functions(Dl, B):
            sig = et.full_split(Dl, sf)
            PBs = pullback0(sig, p)
            for Th in [ZERO, ONE, TWO]:
                for tf in et.all_functions(Th, Dl):
                    tau = et.full_split(Th, tf)
                    st = comp(sig, tau, Th, Dl, B)
                    P1 = pullback0(st, p)['P']
                    P2 = pullback0(tau, PBs['pi1'])['P']
                    totC['cases'] += 1
                    if len(values(P1)) != len(values(P2)):
                        totC['size_mismatch'] += 1
                    st_i = [idx(B)[d] for d in fun_of(st, Th)]
                    if len(values(P1)) != len(fs_pullback(tuple(st_i), (0, 0), 2)):
                        totC['oracle_mismatch'] += 1
    print('  %s' % totC)

    print('== (D) general cospans (random full ground splits), 0 included ==')
    totD = dict(cospans=0, empty=0, size_mismatch=0, exec_mismatch=0, tsgen_compared=0, tsgen_mismatch=0,
                tsgen_none_where_empty=0)
    univD = {}
    rng = et.rng(11)
    import importlib
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ex'))
    tsgen = importlib.import_module('tsgen')
    TYS = [ZERO, ONE, TWO, THREE, Sum(ONE, ZERO), Sum(TWO, ZERO)]

    def to_ts(f, A_t, B_t):
        def tt(t):
            if t[0] == 'V':
                return ('v', repr(t[1]), t[2])
            if t[1] == 'unit':
                return ('f', '*', ())
            return ('f', t[1], tuple(tt(a) for a in t[2]))
        return (A_t, B_t, [[('ray', +1, 'p0', tt(g[0])), ('ray', -1, 'q0', tt(t[0]))] for g, t, _ in et.guards_outs(f)])

    def has0(s):
        return s == ZERO or (s[0] in '+x' and (has0(s[1]) or has0(s[2])))
    for _ in range(160):
        D_, X, G = rng.choice(TYS), rng.choice(TYS), rng.choice([ONE, TWO, THREE, Sum(ONE, ZERO)])
        fs = list(et.all_functions(D_, G))
        qs = list(et.all_functions(X, G))
        if not fs or not qs:
            continue
        sig = et.full_split(D_, rng.choice(fs))
        q = et.full_split(X, rng.choice(qs))
        PB = pullback0(sig, q)
        totD['cospans'] += 1
        totD['empty'] += (PB['P'] == ZERO)
        si = tuple(idx(G)[d] for d in fun_of(sig, D_))
        qi = tuple(idx(G)[d] for d in fun_of(q, X))
        if len(values(PB['P'])) != len(fs_pullback(si, qi, len(values(X)))):
            totD['size_mismatch'] += 1
        if pieces_by_execution(sig, q, D_, X, G) != sorted(canon_term(pc['J']) for pc in PB['pieces']):
            totD['exec_mismatch'] += 1
        if not (has0(D_) or has0(X) or has0(G)):
            tpb = tsgen.pullback(to_ts(sig, D_, G), to_ts(q, X, G))
            totD['tsgen_compared'] += 1
            if tpb is None:
                if PB['P'] == ZERO:
                    totD['tsgen_none_where_empty'] += 1
                else:
                    totD['tsgen_mismatch'] += 1
            else:
                # TS orders the pieces canonically and prints * for the unit: compare the number of
                # pieces, the multiset of region sizes and |V_P|
                mine = sorted(len(values(pc['R'])) for pc in PB['pieces'])
                theirs = sorted(len(values(pc['R'])) for pc in tpb['pieces'])
                if mine != theirs or len(values(tpb['P'])) != len(values(PB['P'])):
                    totD['tsgen_mismatch'] += 1
        if len(values(D_)) * len(values(X)) <= 6:
            add(univD, check_universal(sig, q, D_, X, G, PB, [ZERO, ONE]))
    print('  %s' % totD)
    print('  universal property at stages 0 and 1 (cospans with |V_D||V_X| <= 6): %s' % univD)

    print('== (E) the copairing [f, !] and A + 0 = A ==')
    totE = dict(f=0, beta_inl_fail=0, beta_inr_fail=0, eta_fail=0, out_inl_fail=0, inl_out_fail=0)
    for Xt in [ONE, TWO, THREE]:
        for C in [ONE, TWO, THREE]:
            XS = Sum(Xt, ZERO)
            x = Vr('x', Xt)
            inl_ = et.arrow([(x, inl(x))])          # X -> X+0
            inr_ = []                                # 0 -> X+0
            out = et.arrow([(inl(x), x)])            # X+0 -> X
            for ff in et.all_functions(Xt, C):
                f = et.full_split(Xt, ff)
                cp = et.arrow([(inl(g[0]), t[0]) for g, t, _ in et.guards_outs(f)])   # [f, !]
                totE['f'] += 1
                if et.canon_ps([(s_, None) for s_ in comp(cp, inl_, Xt, XS, C)]) != et.canon_ps([(s_, None) for s_ in f]):
                    totE['beta_inl_fail'] += 1
                if comp(cp, inr_, ZERO, XS, C) != []:
                    totE['beta_inr_fail'] += 1
            for hf in et.all_functions(XS, C):
                h = et.full_split(XS, hf)
                hi = comp(h, inl_, Xt, XS, C)
                cp = et.arrow([(inl(g[0]), t[0]) for g, t, _ in et.guards_outs(hi)])
                if et.graph(cp) != et.graph(h):
                    totE['eta_fail'] += 1
            oi = comp(out, inl_, Xt, XS, Xt)
            if et.graph(oi) != et.graph(et.ident(Xt)):
                totE['out_inl_fail'] += 1
            io = comp(inl_, out, XS, Xt, XS)
            if et.graph(io) != et.graph(et.ident(XS)):
                totE['inl_out_fail'] += 1
    print('  %s' % totE)


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
