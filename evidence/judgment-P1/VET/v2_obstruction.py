"""VET, claim 1: ET's R7 obstruction, its three resolutions, and ET's open problem 1.
Engine: vx.py (mine).  Cross-runs of part (A) on copies of vta.py and gcx.py (gcx0 layer).
Bounds: VB = 10 for verdicts, 12 for executions; batteries from vxlib.tests_q / tests_pq (depth 2,
0-2 blank stars); members with at most 2 stars (3 at B = 2 -> C = 2)."""
import os
import sys
import itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R, pad, blanks, tests_q, tests_pq, ra_arrows, b2_left, cut_union  # noqa: E402
import vxbridge as br  # noqa: E402

CNT = {'verdicts': 0, 'overflow': 0}


def vd(M, T, TY, **kw):
    v = vx.verdict(M, T, TY, **kw)
    CNT['verdicts'] += 1
    if v == 'overflow':
        CNT['overflow'] += 1
    return v


def members(B, C, maxstars=2, nondet=False):
    out = [f for f in ra_arrows(B, C, maxstars=maxstars) if f]
    if nondet and vx.inhab(B) and vx.inhab(C):
        out += [f for f in ra_arrows(B, C, maxstars=maxstars, determinate=False)
                if f and not vx.is_RA(f, B, C)]
    return out


def part_A():
    print('== (A) the obstruction: f = empty : 0 -> B, g = id_B, T = empty ==')
    for B in [ONE, TWO, THREE, S(ONE, ZERO), P(TWO, ONE)]:
        for gname, g in [('id', vx.ident(B)), ('eta', vx.eta(B))]:
            left = b2_left([], g, [], ZERO, B, B)
            fr, Kg = cut_union([], g, B)
            TYc = {'p': ZERO, 'c': B, 'd': B, 'q': B}
            lv = br.vta_verdict(fr, Kg, TYc)
            try:
                lg = br.gcx_verdict(fr, Kg, TYc)
            except Exception as e:  # noqa: BLE001
                lg = 'err:' + type(e).__name__
            c0, _ = vx.compose(g, [], ZERO, B, B, mode='conceal')
            r0 = vd(vx.stars(c0), [], {'p': ZERO, 'q': B})
            cf, _ = vx.compose(g, [], ZERO, B, B, mode='freeze', label='multi')
            rf_ex = vd(vx.stars(cf), [], {'p': ZERO, 'q': B}, pads='exempt', labels=vx.labs_of(cf))
            rf_r0 = vd(vx.stars(cf), [], {'p': ZERO, 'q': B}, pads='r00', labels=vx.labs_of(cf))
            print('  B=%-6s g=%-4s K+g passes [vx, vta, gcx] = [%s, %s, %s]; g o0 empty = %s -> |_ empty: %s;'
                  ' frozen g o empty = %s -> |_ empty: pads exempt %s, pads sorted %s'
                  % (vx.sname(B), gname, left, lv, lg, vx.cstr(vx.stars(c0)), r0,
                     vx.cstr(vx.stars(cf)), rf_ex, rf_r0))


def part_B():
    print('== (B) Resolution A: Ex_sl with freezing, pads exempt: (B2) at f = empty, pole unchanged ==')
    st = {'g': 0, 'tests': 0, 'mismatch': 0, 'ovf_or_inf': 0}
    for B in [ONE, TWO, THREE]:
        for C in [ONE, TWO, THREE]:
            Tq = tests_q(C)
            for g in members(B, C, maxstars=2, nondet=True):
                st['g'] += 1
                comp, _ = vx.compose(g, [], ZERO, B, C, mode='freeze', label='multi')
                for T in Tq:
                    st['tests'] += 1
                    l = b2_left([], g, T, ZERO, B, C, pads='exempt')
                    r = vd(vx.stars(comp), T, {'p': ZERO, 'q': C}, pads='exempt',
                           labels=vx.labs_of(comp) + [None] * len(T))
                    if 'overflow' in (l, r):
                        st['ovf_or_inf'] += 1
                    if (l == 'pass') != (r == 'pass'):
                        st['mismatch'] += 1
    print('  ', st)
    for C in [TWO, THREE]:
        comp, _ = vx.compose(vx.ident(C), [], ZERO, C, C, mode='freeze', label='multi')
        sep = [T for T in tests_q(C)
               if (vd(vx.stars(comp), T, {'p': ZERO, 'q': C}, pads='exempt',
                      labels=vx.labs_of(comp) + [None] * len(T)) == 'pass') !=
               (vd([], T, {'p': ZERO, 'q': C}, pads='exempt') == 'pass')]
        print('  identity law at %s: id o empty = %s; separating tests from empty: %d, e.g. %s'
              % (vx.sname(C), vx.cstr(vx.stars(comp)), len(sep), '; '.join(vx.cstr(T) for T in sep[:6])))
        # under VH's pad sorting the frozen composite is untyped
        print('    under pad sorting, id o empty |_ [] :',
              vd(vx.stars(comp), [()], {'p': ZERO, 'q': C}, pads='r00'))


def part_C():
    print('== (C) Resolution B: Ex0 and the pole after iterated concealing at {c, d} ==')
    st = {'pairs': 0, 'empty_f': 0, 'tests': 0, 'fail_B': 0, 'fail_plain': 0, 'fail_plain_nonempty_f': 0,
          'ovf': 0}
    for (A, B, C) in [(ZERO, ONE, TWO), (ZERO, TWO, TWO), (ZERO, TWO, THREE), (ONE, TWO, TWO),
                      (TWO, TWO, ONE), (TWO, ONE, TWO), (S(ONE, ZERO), TWO, TWO), (P(ZERO, TWO), TWO, ONE)]:
        fs = members(A, B, maxstars=2) if vx.inhab(A) else [[]]
        gs = members(B, C, maxstars=2)
        TT = tests_pq(A, C, depth=1, ks=(0, 1))
        for f in fs[:6]:
            for g in gs[:6]:
                st['pairs'] += 1
                if not f:
                    st['empty_f'] += 1
                comp, _ = vx.compose(g, f, A, B, C, mode='conceal')
                for T in TT:
                    st['tests'] += 1
                    r = vd(vx.stars(comp), T, {'p': A, 'q': C})
                    lB = b2_left(f, g, T, A, B, C, conceal=True)
                    lP = b2_left(f, g, T, A, B, C, conceal=False)
                    if 'overflow' in (r, lB, lP):
                        st['ovf'] += 1
                    if (lB == 'pass') != (r == 'pass'):
                        st['fail_B'] += 1
                    if (lP == 'pass') != (r == 'pass'):
                        st['fail_plain'] += 1
                        if f:
                            st['fail_plain_nonempty_f'] += 1
    print('  ', st)


def dead(site_q='q'):
    k = 'k'
    return [(R(-1, site_q, V('wD', None)), R(1, k, A_)), (R(-1, k, B_),)]


def part_D():
    print('== (D) Resolution C: the ported dead constellation D_B = [-q(w), +k(a)] + [-k(b)], k : 2 ==')
    st = {'g': 0, 'tests': 0, 'fail': 0, 'ovf': 0}
    for B in [ONE, TWO]:
        for C in [ONE, TWO, THREE]:
            Tq = tests_q(C, ks=(0, 1))
            for g in members(B, C, maxstars=2)[:8]:
                st['g'] += 1
                DB = [(R(-1, 'c', V('wD', B)), R(1, 'k', A_)), (R(-1, 'k', B_),)]
                fr, Kg = DB, cut_union([], g, B)[1]
                DC = [(R(-1, 'q', V('wD', C)), R(1, 'k', A_)), (R(-1, 'k', B_),)]
                for T in Tq:
                    st['tests'] += 1
                    l = vd(fr, Kg + T, {'p': ZERO, 'c': B, 'd': B, 'q': C, 'k': TWO})
                    r = vd(DC, T, {'p': ZERO, 'q': C, 'k': TWO})
                    if 'overflow' in (l, r):
                        st['ovf'] += 1
                    if (l == 'pass') != (r == 'pass'):
                        st['fail'] += 1
    print('  (B2) at D_B, P_sh unchanged:', st)
    for C in [TWO, THREE]:
        DC = [(R(-1, 'q', V('wD', C)), R(1, 'k', A_)), (R(-1, 'k', B_),)]
        D0 = [(R(1, 'k', A_),), (R(-1, 'k', B_),)]
        TY = {'p': ZERO, 'q': C, 'k': TWO}
        sepD = [T for T in tests_q(C) if (vd(DC, T, TY) == 'pass') != (vd([], T, TY) == 'pass')]
        sep0 = [T for T in tests_q(C) if (vd(D0, T, TY) == 'pass') != (vd([], T, TY) == 'pass')]
        print('  C=%s: D_C vs empty: %d separating (e.g. %s); portless dead vs empty: %d separating'
              % (vx.sname(C), len(sepD), vx.cstr(sepD[0]) if sepD else '-', len(sep0)))
    # portless dead with g = id_2, T = empty: (B2) fails as for the empty arrow
    D0c = [(R(1, 'k', A_),), (R(-1, 'k', B_),)]
    l = vd(D0c, cut_union([], vx.ident(TWO), TWO)[1], {'p': ZERO, 'c': TWO, 'd': TWO, 'q': TWO, 'k': TWO})
    r = vd(D0c, [], {'p': ZERO, 'q': TWO, 'k': TWO})
    print('  portless dead, g = id_2, T = empty: left %s, right (g o D0 = D0) %s' % (l, r))


def part_E():
    print('== (E) open problem 1: the degenerate canonical arrow e = [] + [] (and [] + [pad]) ==')
    for ename, e in [('[]+[]', blanks(2)), ('[]+[pad]', [(), (pad(),)])]:
        st = {'pairs': 0, 'tests': 0, 'left_pass': 0, 'right_pass': 0, 'mismatch': 0,
              'nose_fail': 0, 'freeze_sep': 0, 'freeze_untyped_r00': 0}
        for B in [ONE, TWO, THREE, S(ONE, ZERO)]:
            for C in [ONE, TWO, THREE]:
                Tq = tests_q(C, ks=(0, 1))
                for g in members(B, C, maxstars=2, nondet=True)[:10]:
                    st['pairs'] += 1
                    c0, _ = vx.compose(g, e, ZERO, B, C, mode='conceal')
                    if vx.ps_form(c0) != vx.ps_form([(s, None) for s in e]):
                        st['nose_fail'] += 1
                    cf, _ = vx.compose(g, e, ZERO, B, C, mode='freeze')
                    if vd(vx.stars(cf), [()], {'p': ZERO, 'q': C}) == 'untyped':
                        st['freeze_untyped_r00'] += 1
                    for T in Tq:
                        st['tests'] += 1
                        l = b2_left(e, g, T, ZERO, B, C)
                        r = vd(vx.stars(c0), T, {'p': ZERO, 'q': C})
                        st['left_pass'] += l == 'pass'
                        st['right_pass'] += r == 'pass'
                        st['mismatch'] += (l == 'pass') != (r == 'pass')
                        rf = vd(vx.stars(cf), T, {'p': ZERO, 'q': C}, pads='exempt')
                        st['freeze_sep'] += (rf == 'pass') != (r == 'pass')
        # id_0 = e: e o e through 0 (empty wiring) has 4 blank stars, =c e at {0, C}
        ee, _ = vx.compose(e, e, ZERO, ZERO, TWO, mode='conceal')
        sep_ee = sum((vd(vx.stars(ee), T, {'p': ZERO, 'q': TWO}) == 'pass') !=
                     (vd(e, T, {'p': ZERO, 'q': TWO}) == 'pass') for T in tests_q(TWO))
        print('  e = %s: %s; e o e (through 0) = %s, separating tests from e: %d'
              % (ename, st, vx.cstr(vx.stars(ee)), sep_ee))
    # is e a member: in the universe at {p: 0, q: B}
    for B in [ONE, TWO]:
        print('  [] + [] alone at {p:0, q:%s}: %s (2 classes, finite: in the universe; no sequent test)'
              % (vx.sname(B), vd(blanks(2), [], {'p': ZERO, 'q': B})))


def pool_constellations(B, max2=True):
    ts = vx.terms(B, depth=2)
    rays = [R(s, 'q', vx.rename_vars(t, 'E')) for t in ts for s in (1, -1)]
    stars1 = [(r,) for r in rays]
    stars2 = [(a, b) for a, b in itertools.combinations(rays, 2)]
    pool_small = stars1 + [(), (pad(),)]
    pool = pool_small + stars2
    out = [[]]
    for s in pool:
        out.append([s])
    for a, b in itertools.combinations_with_replacement(range(len(pool)), 2):
        out.append([pool[a], pool[b]])
    for c in itertools.combinations_with_replacement(range(len(pool_small)), 3):
        out.append([pool_small[i] for i in c])
    return out


def part_F():
    print('== (F) the repaired statement: every located typed e out of 0 meeting the three requirements'
          ' (B2 with id_B and the two constants into 2, E8 up to =c) fails every test ==')
    for B in [ONE, TWO]:
        TY = {'p': ZERO, 'q': B}
        TqB = tests_q(B)
        Tq2 = tests_q(TWO)
        ca = vx.const(B, A_)
        cb = vx.const(B, B_)
        idB = vx.ident(B)
        st = {'constellations': 0, 'in_universe': 0, 'satisfy': 0, 'satisfy_nondegenerate': 0,
              'degenerate': 0, 'degenerate_satisfy': 0}
        examples = []
        for e in pool_constellations(B):
            st['constellations'] += 1
            v = vd(e, [], TY)
            if v in ('inf', 'h3c', 'untyped', 'overflow'):
                continue
            st['in_universe'] += 1
            ok = True
            for T in TqB:
                if (b2_left(e, idB, T, ZERO, B, B) == 'pass') != (vd(e, T, TY) == 'pass'):
                    ok = False
                    break
            if ok:
                for T in Tq2:
                    if (b2_left(e, ca, T, ZERO, B, TWO) == 'pass') != (b2_left(e, cb, T, ZERO, B, TWO) == 'pass'):
                        ok = False
                        break
            degenerate = not any(vd(e, T, TY) == 'pass' for T in TqB)
            st['degenerate'] += degenerate
            if ok:
                st['satisfy'] += 1
                st['degenerate_satisfy'] += degenerate
                if not degenerate:
                    st['satisfy_nondegenerate'] += 1
                    examples.append(vx.cstr(e))
                elif len(examples) < 3:
                    examples.append('(degenerate) ' + vx.cstr(e))
        print('  B=%s: %s; examples: %s' % (vx.sname(B), st, examples[:6]))


part_A()
part_B()
part_C()
part_D()
part_E()
part_F()
print('verdict counter:', CNT)

print('vx verdict counters (overflow counted apart):', vx.STATS)
