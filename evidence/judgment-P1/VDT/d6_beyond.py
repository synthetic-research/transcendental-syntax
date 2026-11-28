"""VDT, claims 4-5 beyond R_c shape, on my executor.
(P) P = [+i(x), -o(*), -o(*)] at 1 -> 1: both laws, on the nose and up to ~=_c; membership.
(M) minimality: every typed constellation located at {i:1, o:1} with at most 3 rays in all (any number
    of stars, blank stars included), from the pool +-i(*), +-i(x), +-o(*), +-o(x), +-o(y), pad(l).
    For each non-member: the copy law (par form) and the discard law, decided as follows: an infinite or
    unfinished execution counts as failing the law; equal on the nose (~ps) counts as holding; otherwise a
    fixed family of tests at the location plus a random battery decides, and a law with 0 separations is
    reported as 'holds (bounded)'.
(U) the untyped universe (typing off, typed duality kept).
(O) the one-value precision: fresh variables of one-value sorts."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, F, ray, pad, ONE, TWO, THREE, Prod, Sum, UNIT, inl, inr, pair, A_, B_, LJ  # noqa: E402

VB = 10
rng = random.Random(1313)


def family(sites, TY, n):
    """fixed tests: every point/consumer combination of closed or generic terms, with 0 or 1 blank star,
    plus n random tests."""
    out = []
    ins = [s for s in sites if sites[s][0] > 0]
    outs = [s for s in sites if sites[s][0] < 0]
    opts = {}
    for s in sites:
        ms, so = sites[s]
        cands = [None] + [[ray(-ms, s, t)] for t in TM.terms(so, 'k' + s)]
        opts[s] = cands
    for combo in itertools.product(*[opts[s] for s in sorted(sites)]):
        base = [c for c in combo if c is not None]
        for extra in ([], [[]]):
            out.append(base + extra)
    for _ in range(n):
        out.append(nf.rtest(sites, rng))
    return out


def law(X, Y, sites, TY, n=60):
    """'holds (nose)' | 'holds (bounded, k tests)' | 'fails: <test>' | 'undefined'."""
    if X is None or Y is None:
        return 'undefined'
    if vx.canon_ps(X) == vx.canon_ps(Y):
        return 'holds (nose)'
    k = 0
    for T in family(sites, TY, n):
        a, b = vx.verdict(X, T, TY, VB=VB), vx.verdict(Y, T, TY, VB=VB)
        if 'overflow' in (a, b):
            continue
        k += 1
        if a != b:
            return 'fails: ' + vx.cstr(T)
    return 'holds (bounded, %d tests)' % k


def stars_or_none(res):
    if res['infinite'] or res['overflow']:
        return None
    return res['stars']


def copy_sides(P, A, B):
    L = vx.wired_cut(P, vx.delta(B), [('o', 'i', B)], VB=12)
    R = vx.wired_cut(vx.delta(A, 'i', 'c0', 'c1'), vx.par2(P), [('c0', 'i0', A), ('c1', 'i1', A)], VB=12)
    return stars_or_none(L), stars_or_none(R)


def is_member(P, A, B):
    TY = {'i': A, 'o': B}
    for T in TM.sequent_tests(A, B, 3):
        if vx.verdict(P, T, TY, VB=VB) != 'pass':
            return False
    return True


def partP():
    print('== (P)')
    x1 = V('x', ONE)
    P = [[ray(+1, 'i', x1), ray(-1, 'o', UNIT), ray(-1, 'o', UNIT)]]
    L, R = copy_sides(P, ONE, ONE)
    E = vx.discard(P, ONE)
    print('  delta o P        =', vx.cstr(L))
    print('  (P par P) o delta =', vx.cstr(R))
    print('  eps o P          =', vx.cstr(E['stars']), ' frozen', E['frozen'])
    sc = {'i': (+1, ONE), 'o0': (-1, ONE), 'o1': (-1, ONE)}
    print('  copy law:', law(L, R, sc, {'i': ONE, 'o0': ONE, 'o1': ONE}))
    print('  discard law:', law(E['stars'], vx.eps(ONE), {'i': (+1, ONE)}, {'i': ONE}))
    print('  member:', is_member(P, ONE, ONE), '; against [-i(*)] + eps:',
          vx.verdict(P, [[ray(-1, 'i', UNIT)], [ray(+1, 'o', V('w', ONE))]], {'i': ONE, 'o': ONE}, detail=True))
    for name, A, B, Q in [('2->2: a |-> (a,b), b |-> (b,b)', TWO, TWO,
                           [[ray(+1, 'i', A_), ray(-1, 'o', A_), ray(-1, 'o', B_)], [ray(+1, 'i', B_), ray(-1, 'o', B_), ray(-1, 'o', B_)]]),
                          ('1->2: [+i(x), -o(a), -o(b)]', ONE, TWO, [[ray(+1, 'i', x1), ray(-1, 'o', A_), ray(-1, 'o', B_)]])]:
        L, R = copy_sides(Q, A, B)
        E = vx.discard(Q, B)
        sc = {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}
        print('  %s: copy %s ; discard %s ; member %s' % (name, law(L, R, sc, {'i': A, 'o0': B, 'o1': B}),
                                                      law(E['stars'], vx.eps(A), {'i': (+1, A)}, {'i': A}), is_member(Q, A, B)))


def partM():
    print('== (M) minimality sweep at 1 -> 1 (<= 3 rays in all)')
    x, y = V('x', ONE), V('y', ONE)
    rays = [ray(s, site, t) for s in (+1, -1) for site in ('i', 'o') for t in (UNIT, x)] + \
        [ray(+1, 'o', y), ray(-1, 'o', y), pad(LJ)]
    stars = [[]] + [[r] for r in rays] + [list(c) for c in itertools.combinations_with_replacement(rays, 2)] + \
        [list(c) for c in itertools.combinations_with_replacement(rays, 3)]
    consts = []
    seen = set()
    for n in range(0, 4):
        for combo in itertools.combinations_with_replacement(range(len(stars)), n):
            C = [stars[k] for k in combo]
            if sum(len(s) for s in C) > 3:
                continue
            key = vx.canon_ps(C)
            if key in seen:
                continue
            seen.add(key)
            consts.append(C)
    TY = {'i': ONE, 'o': ONE}
    st = dict(constellations=len(consts), typed=0, members=0, nonmembers=0, both_laws=0)
    sc = {'i': (+1, ONE), 'o0': (-1, ONE), 'o1': (-1, ONE)}
    winners = []
    for C in consts:
        if not vx.typed(C, TY):
            continue
        st['typed'] += 1
        if is_member(C, ONE, ONE):
            st['members'] += 1
            continue
        st['nonmembers'] += 1
        E = vx.discard(C, ONE)
        dl = law(stars_or_none(E), vx.eps(ONE), {'i': (+1, ONE)}, {'i': ONE}, n=20)
        if not dl.startswith('holds'):
            continue
        L, R = copy_sides(C, ONE, ONE)
        cl = law(L, R, sc, {'i': ONE, 'o0': ONE, 'o1': ONE}, n=20)
        if cl.startswith('holds'):
            st['both_laws'] += 1
            winners.append((sum(len(s) for s in C), vx.cstr(C), cl, dl))
    print('  ', st)
    for w in sorted(winners):
        print('   non-member satisfying both laws: %d rays: %s | copy %s | discard %s' % w)


def partU():
    print('== (U) the untyped universe (typing off; typed duality kept)')
    TYl = {'l': TWO}
    print('  [+l(l)] + [] : generic point', vx.verdict([[ray(-1, 'l', V('v', TWO))]], [[ray(+1, 'l', LJ)], []], TYl, typing=False),
          '; closed a', vx.verdict([[ray(-1, 'l', A_)]], [[ray(+1, 'l', LJ)], []], TYl, typing=False),
          '; closed b', vx.verdict([[ray(-1, 'l', B_)]], [[ray(+1, 'l', LJ)], []], TYl, typing=False))
    x2, v2, v1 = V('x', TWO), V('v', TWO), V('v', ONE)
    for name, A, B, f in [('id_2', TWO, TWO, vx.rc([(x2, x2)])), ('swap', TWO, TWO, vx.rc([(A_, B_), (B_, A_)])),
                          ('fresh x |-> v:2', TWO, TWO, vx.rc([(x2, v2)])),
                          ('fresh x |-> inl(v:1)', TWO, TWO, vx.rc([(x2, inl(v1))])),
                          ('one-value fresh x |-> v:1 (2 -> 1)', TWO, ONE, vx.rc([(x2, v1)])),
                          ('const * (2 -> 1)', TWO, ONE, vx.rc([(x2, UNIT)]))]:
        TY = {'i': A, 'o': B}
        funs = [vx.rc(list(zip(vx.values(A), img))) for img in itertools.product(vx.values(B), repeat=len(vx.values(A)))]
        res = []
        for c in vx.values(A):
            # junk the fresh variables of the matching alternative's output (only if it has some)
            st = [s for s in f if vx.match(vx.guard_of(s), c) is not None][0]
            m = vx.match(vx.guard_of(st), c)
            t = vx.subst(vx.outs_of(st, 'o')[0], m)
            if not vx.tvars(t):
                res.append('closed output')
                continue
            tj = vx.subst(t, {n: LJ for n in vx.tvars(t)})
            C = [[ray(+1, 'o', tj)], []]
            copoint = all(vx.verdict([[ray(-1, 'o', e)]], C, {'o': B}, typing=False) == 'pass' for e in vx.values(B))
            T = [[ray(-1, 'i', c)]] + C
            vf = vx.verdict(f, T, TY, typing=False)
            vg = sorted(set(vx.verdict(g, T, TY, typing=False) for g in funs))
            res.append('co-point part passes all closed points: %s; f: %s; ground functions: %s' % (copoint, vf, vg))
        print('  %-36s %s' % (name, res))
    # the generic and partial points of A leave A: [+l(t[v:=l])] + [] for a partial point
    print('  partial point inl(u:1) of 2 against [+l(inl(l))] + []:',
          vx.verdict([[ray(-1, 'l', inl(V('u', ONE)))]], [[ray(+1, 'l', inl(LJ))], []], TYl, typing=False))


def partO():
    print('== (O) the one-value precision')
    x1, x2 = V('x', ONE), V('x', TWO)
    v1, v11 = V('v', ONE), V('v', Prod(ONE, ONE))
    for name, A, B, f, f0 in [('2 -> 1: x |-> v:1', TWO, ONE, vx.rc([(x2, v1)]), vx.rc([(x2, UNIT)])),
                              ('1 -> 1x1: x |-> v:1x1', ONE, Prod(ONE, ONE), vx.rc([(x1, v11)]), vx.rc([(x1, pair(UNIT, UNIT))])),
                              ('2 -> 2x1: x |-> pair(x, v:1)', TWO, Prod(TWO, ONE), vx.rc([(x2, pair(x2, v1))]), vx.rc([(x2, pair(x2, UNIT))]))]:
        TY = {'i': A, 'o': B}
        eq = law(f, f0, {'i': (+1, A), 'o': (-1, B)}, TY, n=80)
        L, R = copy_sides(f, A, B)
        cp = law(L, R, {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}, {'i': A, 'o0': B, 'o1': B}, n=80)
        print('  %-32s f ~=_c f[value]: %s | copy law: %s | on the nose: %s' % (name, eq, cp, vx.canon_ps(L) == vx.canon_ps(R)))


def main():
    t0 = time.time()
    partP()
    partO()
    partU()
    partM()
    print('(%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
