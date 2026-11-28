"""VET, claim 3: E6 and E7 (ET's R1-R5).  Engine: vx.py.  Bounds: VB = 10; candidates <= 3 stars
(<= 2 at larger pairs); points T_A at depth <= 2; co-points as listed in seq_tests."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R, pad, blanks, tests_q, tests_pq, ra_arrows, points_p  # noqa: E402

TYPES = [ZERO, ONE, TWO, S(ONE, ZERO), S(ZERO, ONE), P(ZERO, TWO), S(TWO, ZERO)]


def copoints(B):
    """representatives of the co-points of B at {q} (VTa: empty, total single consumers, exhaustive
    disjoint splits; for uninhabited B every typed constellation at {q}: blank and pad stars)."""
    if not vx.inhab(B):
        return [[], [()], [(pad(),)], [(), ()]]
    out = [[], [(R(1, 'q', V('wC', B)),)], [(R(1, 'q', c),) for c in vx.vals(B)]]
    if B not in (ONE,) and B[0] == '+' and vx.inhab(B[1]) and vx.inhab(B[2]):
        out.append([(R(1, 'q', vx.inl(V('l', B[1]))),), (R(1, 'q', vx.inr(V('r', B[2]))),)])
    return out


def seq_tests(A, B):
    """R00's sequent tests: the pre-tensor of the points of A (at p) and the co-points of B (at q)."""
    if not vx.inhab(A):
        return []
    return [[pt] + C for pt in points_p(A) for C in copoints(B)]


def in_universe(f, TY):
    return vx.verdict(f, [], TY) not in ('inf', 'h3c', 'untyped', 'overflow')


def member(f, A, B):
    TY = {'p': A, 'q': B}
    if not in_universe(f, TY):
        return False
    return all(vx.verdict(f, T, TY) == 'pass' for T in seq_tests(A, B))


def part_A():
    print('== (A) RA arrows, membership and exhaustiveness (R1(c), (d)) ==')
    tot = {'pairs': 0, 'ra': 0, 'members': 0, 'member_not_exh': 0, 'exh_not_member': 0,
           'empty_member_inhabited_A': 0, 'empty_member_uninhabited_A': 0}
    for A in TYPES:
        for B in TYPES:
            ms = 3 if (len(vx.vals(A)) <= 2 and len(vx.vals(B)) <= 2) else 2
            ras = ra_arrows(A, B, maxstars=ms, exhaustive_only=False)
            classes = set()
            nm = 0
            for f in ras:
                tot['ra'] += 1
                m = member(f, A, B)
                e = vx.exhaustive(f, A)
                nm += m
                tot['members'] += m
                if m and not e:
                    tot['member_not_exh'] += 1
                if e and not m:
                    tot['exh_not_member'] += 1
                if not f and m:
                    tot['empty_member_inhabited_A' if vx.inhab(A) else 'empty_member_uninhabited_A'] += 1
                if m:
                    classes.add(vx.graph(f) if f else frozenset())
            tot['pairs'] += 1
            n_exp = len(vx.vals(B)) ** len(vx.vals(A))
            flag = '' if len(classes) == n_exp else '  <-- |V_B|^|V_A| = %d' % n_exp
            print('  %-6s -> %-6s RA %3d, members %3d, graph classes %2d%s'
                  % (vx.sname(A), vx.sname(B), len(ras), nm, len(classes), flag))
    print('  totals:', tot)
    # the empty arrow's failing tests at inhabited domains
    for A, B in [(ONE, TWO), (TWO, ZERO), (S(ONE, ZERO), ONE)]:
        TY = {'p': A, 'q': B}
        c = vx.vals(A)[0]
        T1 = [(R(-1, 'p', c),), (R(1, 'q', V('w', B)),)] if vx.inhab(B) else [(R(-1, 'p', c),), ()]
        print('  empty at %s -> %s against %s: %s (detail %s)'
              % (vx.sname(A), vx.sname(B), vx.cstr(T1), vx.verdict([], T1, TY),
                 vx.verdict([], T1, TY, detail=True)[1]))


def part_B():
    print('== (B) id_0 = empty, under Ex0 and freezing, with either wiring on 0 ==')
    for B in [ZERO, ONE, TWO]:
        for mode in ('conceal', 'freeze'):
            for w in ('empty', 'exempt'):
                r, _ = vx.compose([], [], ZERO, ZERO, B, mode=mode, wire0=w)
                TY = {'p': ZERO, 'q': B}
                sep = vx.verdict(vx.stars(r), [], TY, typing=False) != vx.verdict([], [], TY)
                print('  B=%-3s %-7s wiring %-6s: (0->B) o id_0 = %-22s separated from empty by the empty test: %s'
                      % (vx.sname(B), mode, w, vx.cstr(vx.stars(r)), sep))
    for B in [ONE, TWO]:
        r, _ = vx.compose(vx.ident(B), [], ZERO, B, B, mode='freeze')
        print('  freeze: id_%s o empty = %s' % (vx.sname(B), vx.cstr(vx.stars(r))))


def eq_in(f, g, A, B, Tq):
    TY = {'p': A, 'q': B}
    for c in vx.vals(A):
        for T in Tq:
            TT = [(R(-1, 'p', c),)] + T
            if (vx.verdict(f, TT, TY) == 'pass') != (vx.verdict(g, TT, TY) == 'pass'):
                return False
    return True


def part_C():
    print('== (C) =in against graphs and the battery on R_c-shaped candidates (R5(a)) ==')
    from vxlib import rc_candidates
    for A, B in [(ONE, TWO), (TWO, ONE), (TWO, TWO), (S(ONE, ZERO), TWO), (TWO, S(ONE, ZERO)), (S(TWO, ZERO), ONE)]:
        cands = rc_candidates(A, B, maxstars=2)
        Tq = tests_q(B, ks=(0, 1))
        bat = tests_pq(A, B, depth=2, ks=(0, 1))
        TY = {'p': A, 'q': B}

        def key_in(f):
            return tuple(vx.verdict(f, [(R(-1, 'p', c),)] + T, TY) == 'pass' for c in vx.vals(A) for T in Tq)

        def key_bat(f):
            return tuple(vx.verdict(f, T, TY) == 'pass' for T in bat)
        part_g, part_i, part_b = {}, {}, {}
        for k, f in enumerate(cands):
            part_g.setdefault(vx.graph(f) if f else frozenset(), []).append(k)
            part_i.setdefault(key_in(f), []).append(k)
            part_b.setdefault(key_bat(f), []).append(k)
        norm = lambda d: sorted(sorted(v) for v in d.values())  # noqa: E731
        print('  %s -> %s: %d candidates, %d anchored observers, %d battery tests; classes graph %d, =in %d,'
              ' battery %d; graph==in %s, in==battery %s'
              % (vx.sname(A), vx.sname(B), len(cands), len(vx.vals(A)) * len(Tq), len(bat), len(part_g),
                 len(part_i), len(part_b), norm(part_g) == norm(part_i), norm(part_i) == norm(part_b)))
    print('== (C2) =in strictly coarser off the candidates: [] vs [] + [] ==')
    for A, B in [(TWO, TWO), (ONE, ONE), (S(ONE, ZERO), TWO)]:
        Tq = tests_q(B)
        e1 = eq_in([()], [(), ()], A, B, Tq)
        TY = {'p': A, 'q': B}
        print('  %s -> %s: =in-equal %s; the empty test: %s vs %s'
              % (vx.sname(A), vx.sname(B), e1, vx.verdict([()], [], TY), vx.verdict([(), ()], [], TY)))
    print('== (C3) not a congruence under plain Ex0 with non-determinate members (GC K1) ==')
    f = [(R(1, 'p', V('u', ONE)), R(-1, 'q', V('v', TWO)))]
    i2, e2 = vx.ident(TWO), vx.eta(TWO)
    print('  id_2 =in eta_2:', eq_in(i2, e2, TWO, TWO, tests_q(TWO)))
    a = vx.stars(vx.compose(i2, f, ONE, TWO, TWO)[0])
    b = vx.stars(vx.compose(e2, f, ONE, TWO, TWO)[0])
    print('  id_2 o f = %s ; eta_2 o f = %s ; =in-equal: %s' % (vx.cstr(a), vx.cstr(b), eq_in(a, b, ONE, TWO, tests_q(TWO))))
    bl = vx.compose(e2, f, ONE, TWO, TWO, label='multi')[0]
    TYc = {'p': ONE, 'q': TWO}
    sep = sum((vx.verdict(vx.stars(bl), [(R(-1, 'p', UNIT),)] + T, TYc, labels=vx.labs_of(bl) + [None] * (len(T) + 1)) == 'pass')
              != (vx.verdict(a, [(R(-1, 'p', UNIT),)] + T, TYc) == 'pass') for T in tests_q(TWO))
    print('  under Ex0_sl, eta_2 o f (one labelled bundle) vs id_2 o f: anchored observers separating: %d' % sep)


def part_D():
    print('== (D) incarnation: members at inhabited domains are material; out of 0 the empty arrow is a member ==')
    st = {'members': 0, 'proper_subs': 0, 'member_subs': 0}
    for A in [ONE, TWO, S(ONE, ZERO), THREE]:
        for B in [ONE, TWO, S(ONE, ZERO)]:
            for f in ra_arrows(A, B, maxstars=3, exhaustive_only=True, determinate=False):
                if not f or not member(f, A, B):
                    continue
                st['members'] += 1
                for k in range(len(f)):
                    for sub in itertools.combinations(f, k):
                        st['proper_subs'] += 1
                        st['member_subs'] += member(list(sub), A, B)
    print('  ', st)
    for B in [ONE, TWO]:
        print('  empty is a member of |- 0^bot, %s: %s; [-q(a)] is too: %s'
              % (vx.sname(B), member([], ZERO, B), member([(R(-1, 'q', vx.vals(B)[0]),)], ZERO, B)))


def part_E():
    print('== (E) R3 and R4 ==')
    # R3: members out of 0 separated by =c
    TY = {'p': ZERO, 'q': TWO}
    print('  [+q(b)] against empty: %s, against [-q(a)]: %s'
          % (vx.verdict([], [(R(1, 'q', B_),)], TY), vx.verdict([(R(-1, 'q', A_),)], [(R(1, 'q', B_),)], TY)))
    # R4: the 4 functions 2 -> 2 under the sequent tests and under the battery
    fns = [vx.arrow([(A_, x), (B_, y)]) for x in (A_, B_) for y in (A_, B_)]
    S_ = seq_tests(TWO, TWO)
    bat = tests_pq(TWO, TWO, ks=(0, 1))
    TY2 = {'p': TWO, 'q': TWO}
    k_seq = {tuple(vx.verdict(f, T, TY2) == 'pass' for T in S_) for f in fns}
    k_bat = {tuple(vx.verdict(f, T, TY2) == 'pass' for T in bat) for f in fns}
    print('  4 functions 2 -> 2: classes under the %d sequent tests %d; under %d battery tests %d'
          % (len(S_), len(k_seq), len(bat), len(k_bat)))


part_A()
part_B()
part_C()
part_D()
part_E()

print('vx verdict counters (overflow counted apart):', vx.STATS)
