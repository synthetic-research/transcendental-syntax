"""e5 (gate E8): GC's arrow-form closure principle (B2) at the arrow out of 0.

(B2): f |_ (K + g + T)  <=>  (g o f) |_ T, for members f: A -> B, g: B -> C and typed tests T at the
composite's interface {p: A, q: C}.  Sites: f at {p, c}, K = [+c(z), -d(z)], g at {d, q}.

(A) Obstruction with P_sh unchanged: f = empty (A = 0), g = id_B, T = the empty test.  The union
    K + id_B has one class, so (B2) forces (id_B o empty) |_ empty, which the empty arrow fails.
(B) Resolution A (equality): GC's Ex_sl with freezing, pads exempt.  (B2) at f = empty, checked for
    members g (determinate and not) and every battery test; the identity law then holds up to =in
    only.
(C) Resolution B (execution and pole): Ex0, and the pole on cut unions after iterated concealing
    (et.conceal_star at the internal sites c, d).  (B2) for RA members f (the empty one included) and g.
(D) Resolution C (GC's R13): the ported dead constellation D_B = [-q(w), +k(a)] + [-k(b)], k : 2
    internal.  (B2) with P_sh unchanged; D_B against the empty arrow; the portless dead constellation.
Engines: vta.py, gcx0.py, and vtbnd.py (VTb's cover counter with GC's labels) where labels occur.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
from et import ONE, ZERO, TWO, THREE, Sum, Prod, ray, values, terms, Vr, A_, B_  # noqa: E402
from e1_ra import candidates  # noqa: E402


def wire(B):
    z = Vr('zK', B)
    return [[ray(+1, 'c', z), ray(-1, 'd', z)]]


def at_cut(f, g):
    return et.relabel(f, {'q': 'c'}), et.relabel(g, {'p': 'd'})


def eta_split(B):
    return et.arrow([(c, c) for c in values(B)])


def main():
    print('== (A) obstruction: (B2) at f = empty, g = id_B, T = empty ==')
    for B in [ONE, TWO, THREE, Sum(ONE, ZERO), Prod(TWO, ONE)]:
        for name, g in [('id', et.ident(B)), ('eta-split', eta_split(B))]:
            fr, gr = at_cut([], g)
            TY = {'p': ZERO, 'c': B, 'd': B, 'q': B}
            U = wire(B) + gr
            l_ = [et.p_vta([], U, TY), et.p_gcx([], U, TY), et.p_vtb([], U, TY)]
            comp, _ = et.compose(g, [], ZERO, B, B, mode='conceal')
            TY2 = {'p': ZERO, 'q': B}
            r_ = [et.p_vta(et.unlabel(comp), [], TY2), et.p_gcx(et.unlabel(comp), [], TY2)]
            print('  B=%-6s g=%-9s: empty |_ (K + g + empty) [vta, gcx0, vtbnd] = %s;  (g o0 empty) = %s, '
                  '|_ empty [vta, gcx0] = %s' % (et.sname(B), name, l_, et.vta.cstr(et.unlabel(comp)), r_))

    print('== (B) resolution A: Ex_sl with freezing (pads exempt): (B2) at f = empty ==')
    tot = dict(g=0, tests=0, mismatch_vta_gcx=0, mismatch_gcx_lab=0, mismatch_vtb_lab=0, eng_disagree=0)
    for B, C in [(ONE, TWO), (TWO, TWO), (TWO, ONE), (TWO, THREE), (THREE, TWO), (Sum(ONE, ZERO), TWO)]:
        gs = [g for g in candidates(B, C, 2) if g and et.exhaustive(g, B)]
        TY = {'p': ZERO, 'c': B, 'd': B, 'q': C}
        TY2 = {'p': ZERO, 'q': C}
        obs = [T for T, _ in et.observers(ZERO, C)]
        for g in gs[:25]:
            tot['g'] += 1
            comp, info = et.compose(g, [], ZERO, B, C, mode='freeze', labels=True)
            fr, gr = at_cut([], g)
            for T in obs:
                tot['tests'] += 1
                U = wire(B) + gr + T
                lv, lg = et.p_vta([], U, TY, pads_r00=False), et.p_gcx([], U, TY)
                lb = et.p_vtb([], U, TY)
                rg = et.p_gcx(comp, T, TY2)
                rb = et.p_vtb(comp, T, TY2)
                if lb is None or rb is None:
                    tot['vtbnd_na'] = tot.get('vtbnd_na', 0) + 1
                    lb, rb = lg, rg
                if len({lv, lg, lb}) > 1 or rg != rb:
                    tot['eng_disagree'] += 1
                if lv != lg:
                    tot['mismatch_vta_gcx'] += 1
                if lg != rg:
                    tot['mismatch_gcx_lab'] += 1
                if lb != rb:
                    tot['mismatch_vtb_lab'] += 1
    print('  %s' % tot)
    for B in [TWO, THREE]:
        comp, _ = et.compose(et.ident(B), [], ZERO, B, B, mode='freeze', labels=True)
        TY2 = {'p': ZERO, 'q': B}
        sep = [T for T, _ in et.observers(ZERO, B) if et.p_gcx(comp, T, TY2) != et.p_gcx([], T, TY2)]
        print('  identity law: id_%s o empty (Ex_sl, frozen) vs empty: %d separating tests at {p: 0, q}, '
              'e.g. %s; anchored observers at {p: 0}: none, so the two are =in'
              % (et.sname(B), len(sep), et.vta.cstr(sep[0]) if sep else '-'))

    print('== (C) resolution B: Ex0 and the pole after iterated concealing: (B2) for RA members ==')
    totc = dict(pairs=0, tests=0, fail_vta=0, fail_gcx=0, fail_plain_pole_vta=0, empty_f_pairs=0)
    for A, B, C in [(ZERO, TWO, TWO), (ZERO, ONE, TWO), (ZERO, TWO, ONE), (TWO, TWO, TWO), (ONE, TWO, TWO),
                    (TWO, ONE, TWO), (Sum(ONE, ZERO), TWO, ONE)]:
        fs = [f for f in candidates(A, B, 2) if et.is_RA(f, A, B) and et.exhaustive(f, A)]
        gs = [g for g in candidates(B, C, 2) if et.is_RA(g, B, C) and et.exhaustive(g, B)]
        TY = {'p': A, 'c': B, 'd': B, 'q': C}
        TY2 = {'p': A, 'q': C}
        obs = [T for T, _ in et.observers(A, C)]
        for f in fs[:4]:
            for g in gs[:4]:
                totc['pairs'] += 1
                totc['empty_f_pairs'] += (f == [])
                comp, _ = et.compose(g, f, A, B, C, mode='conceal')
                comp = et.unlabel(comp)
                fr, gr = at_cut(f, g)
                for T in obs:
                    totc['tests'] += 1
                    X = fr + wire(B) + gr + T
                    keep = et.conceal_star(X, {'c', 'd'}, TY)
                    Mred = [X[i] for i in keep if i < len(fr)]
                    Tred = [X[i] for i in keep if i >= len(fr)]
                    rhs_v = et.p_vta(comp, T, TY2)
                    if et.p_vta(Mred, Tred, TY) != rhs_v:
                        totc['fail_vta'] += 1
                    if et.p_gcx(Mred, Tred, TY) != et.p_gcx(comp, T, TY2):
                        totc['fail_gcx'] += 1
                    if et.p_vta(fr, wire(B) + gr + T, TY) != rhs_v:
                        totc['fail_plain_pole_vta'] += 1
                        if f:
                            totc['fail_plain_pole_nonempty_f'] = totc.get('fail_plain_pole_nonempty_f', 0) + 1
    print('  %s' % totc)
    print('  (fail_plain_pole: the same check with the pole unchanged; fail_plain_pole_nonempty_f counts those '
          'failures whose f is not empty, absent when 0)')

    print('== (D) resolution C: the ported dead constellation (GC R13) ==')
    totd = dict(g=0, tests=0, fail_vta=0, fail_gcx=0)
    for B, C in [(TWO, TWO), (ONE, TWO), (TWO, ONE), (TWO, THREE)]:
        TY = {'p': ZERO, 'c': B, 'd': B, 'q': C, 'k': TWO}
        TY2 = {'p': ZERO, 'q': C, 'k': TWO}
        DB = [[ray(-1, 'c', Vr('w', B)), ray(+1, 'k', A_)], [ray(-1, 'k', B_)]]
        DC = [[ray(-1, 'q', Vr('w', C)), ray(+1, 'k', A_)], [ray(-1, 'k', B_)]]
        gs = [g for g in candidates(B, C, 2) if et.is_RA(g, B, C) and et.exhaustive(g, B)]
        obs = [T for T, _ in et.observers(ZERO, C)]
        for g in gs[:6]:
            totd['g'] += 1
            fr, gr = at_cut([], g)
            for T in obs:
                totd['tests'] += 1
                if et.p_vta(DB, wire(B) + gr + T, TY) != et.p_vta(DC, T, TY2):
                    totd['fail_vta'] += 1
                if et.p_gcx(DB, wire(B) + gr + T, TY) != et.p_gcx(DC, T, TY2):
                    totd['fail_gcx'] += 1
    print('  (B2) at D_B with P_sh unchanged: %s' % totd)
    for C in [TWO, THREE]:
        TY2 = {'p': ZERO, 'q': C, 'k': TWO}
        DC = [[ray(-1, 'q', Vr('w', C)), ray(+1, 'k', A_)], [ray(-1, 'k', B_)]]
        D0 = [[ray(+1, 'k', A_)], [ray(-1, 'k', B_)]]
        obs = [T for T, _ in et.observers(ZERO, C)]
        s1 = [T for T in obs if et.p_vta(DC, T, TY2) != et.p_vta([], T, TY2)]
        s2 = [T for T in obs if et.p_vta(D0, T, TY2) != et.p_vta([], T, TY2)]
        print('  C=%s: D_C vs empty: %d separating tests (e.g. %s); portless dead vs empty: %d separating tests'
              % (et.sname(C), len(s1), et.vta.cstr(s1[0]) if s1 else '-', len(s2)))
    B = TWO
    TY = {'p': ZERO, 'c': B, 'd': B, 'q': B, 'k': TWO}
    D0 = [[ray(+1, 'k', A_)], [ray(-1, 'k', B_)]]
    fr, gr = at_cut([], et.ident(B))
    print('  portless dead D0 with g = id_2, T = empty: D0 |_ (K + g + empty) = %s, while (g o D0) = D0 =c empty fails '
          'the empty test: (B2) fails as for the empty arrow' % et.p_vta(D0, wire(B) + gr, TY))


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
