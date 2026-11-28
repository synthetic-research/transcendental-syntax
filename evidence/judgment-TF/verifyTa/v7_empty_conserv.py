"""VTa v7: the empty type (claim 7) and conservativity (claim 8), my executor.

(E)  no constellation passes both the empty test and a blank star, at {l} and at {i, o}.
(Z1) variables of sort 0 allowed (z2=False): G1 fails at 1+0; eta-ref fails; arrows 0 -> B
     pairwise separated.
(Z2) no variable of an uninhabited sort: T_0 empty; G1 at sorts built with 0; A + 0 ~ A
     (inl o out versus id_{A+0} on random typed tests); no ray typed at a 0-leaf; h o (empty).
(C3) the translation phi: B -> 1+1, E -> (1+1)+1 on random typed pairs at {i:B, o:E, y:R00}.
(C6) id_1 versus const * on random typed tests at {i:1, o:1}.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, ZERO, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair, A_, B_, inl, inr,
                 in_T)
from v2_points import wf_family, candidate_family  # noqa: E402


def rand_test(rng, TY, sites, n_stars=(1, 4), pr=0.6):
    X = []
    for _ in range(rng.randint(*n_stars)):
        st = []
        for _r in range(rng.randint(0, 3)):
            si = rng.choice(sites)
            if si in TY:
                t = rng.choice(terms(TY[si]))
                t = subst(t, {k: Vr('r%d%s' % (rng.randint(0, 1), k), so) for k, so in tvars(t).items()})
            else:
                t = rng.choice([LCON, RCON, Vr('rz'), Fn('h', Vr('rz')), Fn('h', LCON)])
            st.append(ray(+1 if rng.random() < pr else -1, si, t))
        if rng.random() < 0.15:
            st.append(pad(LCON))
        X.append(st)
    return X


def main():
    rng = random.Random(19)
    t00 = time.time()
    print('== (E) the empty basis ==')
    TY = {'l': TWO}
    C = candidate_family(TWO)
    n = sum(1 for X in C if verdict(X, [], TY) == 'pass' and verdict(X, [[]], TY) == 'pass')
    TY2 = {'i': TWO, 'o': TWO}
    C2 = [rand_test(rng, TY2, ['i', 'o']) for _ in range(800)]
    n2 = sum(1 for X in C2 if verdict(X, [], TY2) == 'pass' and verdict(X, [[]], TY2) == 'pass')
    print('  {l}: %d candidates, passing both empty and []: %d | {i, o}: %d random constellations, passing both: %d'
          % (len(C), n, len(C2), n2))

    print('== (Z1) variables of sort 0 allowed ==')
    s10 = Sum(ONE, ZERO)
    TY = {'l': s10}
    z = Vr('z', ZERO)
    T = [[ray(+1, 'l', inr(z))], []]
    print('  T_{1+0} (Z1) =', [tstr(t) for t in terms(s10, z2=False)])
    print('  [+l(inr z)] + []: closed point inl(*): %s; generic w: %s'
          % (verdict([[ray(-1, 'l', inl(UNIT))]], T, TY, z2=False), verdict([[ray(-1, 'l', Vr('w', s10))]], T, TY, z2=False)))
    TYa = {'i': s10, 'o': s10}
    idA = [[ray(+1, 'i', Vr('w', s10)), ray(-1, 'o', Vr('w', s10))]]
    ref = [[ray(+1, 'i', inl(Vr('x', ONE))), ray(-1, 'o', inl(Vr('x', ONE)))]]
    sep = [[ray(-1, 'i', inr(z))], [ray(+1, 'o', Vr('w2', s10))]]
    print('  id_{1+0} vs [+i(inl x), -o(inl x)] against [-i(inr z)] + [+o(w2)]: %s vs %s'
          % (verdict(idA, sep, TYa, z2=False), verdict(ref, sep, TYa, z2=False)))
    for B in (ONE, TWO):
        TYb = {'i': ZERO, 'o': B}
        arrows = [('empty', [])] + [('const %s' % tstr(c), [[ray(+1, 'i', Vr('z', ZERO)), ray(-1, 'o', c)]]) for c in values(B)]
        obs = [[]] + [[[]]] + [[[ray(-1, 'i', Vr('z2', ZERO))], [ray(+1, 'o', d)]] for d in values(B)] + \
              [[[ray(-1, 'i', Vr('z2', ZERO))]]]
        vec = {nm: tuple(verdict(f, X, TYb, z2=False) == 'pass' for X in obs) for nm, f in arrows}
        sep = sum(1 for a, b in itertools.combinations(vec, 2) if vec[a] != vec[b])
        print('  arrows 0 -> %s (Z1): %d candidates, pairwise separated %d of %d; %s'
              % (sname(B), len(arrows), sep, len(arrows) * (len(arrows) - 1) // 2, vec))

    print('== (Z2) no variable of an uninhabited sort ==')
    print('  T_0 =', terms(ZERO), '; is [-l(z:0)] typed:', typed([[ray(-1, 'l', z)]], {'l': ZERO}),
          '; any closed value of 0:', values(ZERO))
    for s in [Sum(ONE, ZERO), Sum(ZERO, TWO), Prod(Sum(ONE, ZERO), TWO), Sum(Prod(ONE, ZERO), ONE)]:
        TY = {'l': s}
        F = [X for _, X in wf_family(s)]
        perp = [X for X in F if all(verdict([[ray(-1, 'l', c)]], X, TY) == 'pass' for c in values(s))]
        mem = [t for t in terms(s) if all(verdict([[ray(-1, 'l', t)]], X, TY) == 'pass' for X in perp)]
        print('  %-12s T = %s; Bas^perpperp (within %d tests of Bas^perp) = T: %s'
              % (sname(s), [tstr(t) for t in terms(s)], len(perp), [repr(t) for t in mem] == [repr(t) for t in terms(s)]))
    for A in (TWO, Prod(ONE, TWO)):
        A0 = Sum(A, ZERO)
        TY = {'i': A0, 'o': A0}
        x = Vr('x', A)
        inl_out = [[ray(+1, 'i', inl(x)), ray(-1, 'o', inl(x))]]
        idA0 = [[ray(+1, 'i', Vr('w', A0)), ray(-1, 'o', Vr('w', A0))]]
        diff = 0
        nt = 0
        for _ in range(1500):
            X = rand_test(rng, TY, ['i', 'o'], pr=0.4)
            if not typed(X, TY):
                continue
            nt += 1
            diff += (verdict(inl_out, X, TY) == 'pass') != (verdict(idA0, X, TY) == 'pass')
        print('  A = %s: inl o out = %s versus id_{A+0}: differences on %d random typed tests at {i, o}: %d'
              % (sname(A), cstr(inl_out), nt, diff))
    # h o (empty): the wiring star's free +c(z) ray is frozen into a pad
    for B, C, h in [(TWO, TWO, [([Vr('y', TWO)], Vr('y', TWO))]),
                    (TWO, ONE, [([inl(Vr('x', ONE))], UNIT), ([inr(Vr('x', ONE))], UNIT)])]:
        comp = [[pad(g[0]), ray(-1, 'o', t)] for g, t in h]
        TY = {'i': ZERO, 'o': C}
        obs = [[], [[]], [[ray(+1, 'o', Vr('w', C))]]] + [[[ray(+1, 'o', d)]] for d in values(C)]
        r00 = [verdict(comp, X, TY) for X in obs]
        exempt = [verdict(comp, X, TY, pads_r00=False) for X in obs]
        empty = [verdict([], X, TY) for X in obs]
        print('  h : %s -> %s, h o (empty) = %s: verdicts on %d observers at {o}: pads R00-sorted %s; pads exempt %s; '
              'the empty constellation %s' % (sname(B), sname(C), cstr(comp), len(obs), r00, exempt, empty))

    print('== (C3) the translation phi ==')
    phi_c = {'a^': inl(UNIT), 'b^': inr(UNIT), 'x^': inl(inl(UNIT)), 'y^': inl(inr(UNIT)), 'z^': inr(UNIT)}
    phi_s = {'B': TWO, 'E': THREE}

    def phi_t(t):
        if t[0] == 'V':
            return Vr(t[1], phi_s.get(t[2], t[2]))
        if t[2] == () and t[1] in phi_c:
            return phi_c[t[1]]
        return ('F', t[1], tuple(phi_t(a) for a in t[2]))

    def phi(X):
        return [[ray(r[1], r[2], phi_t(r[3])) if r[0] == 'S' else pad(phi_t(r[1])) for r in st] for st in X]
    TY = {'i': 'B', 'o': 'E'}
    TYp = {'i': TWO, 'o': THREE}
    pools = {'i': [Fn('a^'), Fn('b^'), Vr('u', 'B')], 'o': [Fn('x^'), Fn('y^'), Fn('z^'), Vr('e', 'E')],
             'y': [LCON, RCON, Vr('rz'), Fn('h', Vr('rz'))]}
    nd = 0
    npairs = 0
    npass = 0
    novf = 0
    for _ in range(3000):
        def rc():
            X = []
            for _k in range(rng.randint(1, 3)):
                st = []
                for _r in range(rng.randint(1, 3)):
                    si = rng.choice(['i', 'o', 'y'])
                    st.append(ray(rng.choice([+1, -1]), si, rng.choice(pools[si])))
                X.append(st)
            return X
        M, T = rc(), rc()
        if not typed(M + T, TY):
            continue
        npairs += 1
        v1, v2 = verdict(M, T, TY), verdict(phi(M), phi(T), TYp)
        novf += (v1 == 'overflow') + (v2 == 'overflow')
        npass += v1 == 'pass'
        nd += v1 != v2
    print('  %d random typed pairs at {i:B, o:E, y:R00}: %d pass; verdict differences under phi %d; overflow %d'
          % (npairs, npass, nd, novf))

    print('== (C6) id_1 versus const * ==')
    TY = {'i': ONE, 'o': ONE}
    id1 = [[ray(+1, 'i', Vr('x', ONE)), ray(-1, 'o', Vr('x', ONE))]]
    cst = [[ray(+1, 'i', Vr('x', ONE)), ray(-1, 'o', UNIT)]]
    d = 0
    nt = 0
    for _ in range(1500):
        X = rand_test(rng, TY, ['i', 'o'], pr=0.4)
        if typed(X, TY):
            nt += 1
            d += (verdict(id1, X, TY) == 'pass') != (verdict(cst, X, TY) == 'pass')
    print('  %d random typed tests at {i:1, o:1}: differences %d' % (nt, d))
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
