"""TFa tf6: conservativity of the generated types and nested sorts. Evidence only; bounds printed.

(C1) R00 fragment: random typed pairs at R00 sites only. Verdicts with the nested-sort extension
     active equal the verdicts of VH's original functions. A test carrying a generated constructor
     at an R00 site is untyped under the sorted reading (so no new test arises).
(C2) B4's case types: random typed pairs at B, E, N and R00 sites. Verdicts with the extension equal
     the original ones.
(C3) The translation phi: a^ -> inl(*), b^ -> inr(*) (B = 1+1); x^ -> inl(inl *), y^ -> inl(inr *),
     z^ -> inr(*) (E = (1+1)+1); case variables keep their names with the new sorts. On random typed
     pairs at {i : B, o : E, y : R00}, verdict(Phi, T) = verdict(phi Phi, phi T).
(C4) H's section 1.7 as corrected by VH (typed universe, own location): the members of Bas_B^perpperp
     are a^, b^, v; for 1+1 they are 5 terms in 3 ~c-classes, matching under phi.
(C5) Points at {l}: ~c is equality of instance sets; it is coarser than ~E, and equals ~E after the
     value-side expansion (product variables -> pair(x, y), unit variables -> *).
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
import tfsorts  # noqa: E402
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, point, test,  # noqa: E402
                     run, cs, ray, pad, STAR, inl, inr, pair, tvars, substitute, canon_term, parse, Cst)
from vh import Var, Fn, hat, num, canon_E  # noqa: E402

VB = 10
L_, R_ = Cst('l'), Cst('r')


def original(fn):
    """Run fn with VH's original in_T and typed restored (the nested-sort extension switched off).
    The skel crash fix for pads inside alternatives is kept: it is not part of the extension."""
    saved = (vh.in_T, vh.typed)
    vh.in_T, vh.typed = tfsorts._orig_in_T, tfsorts._orig_typed
    try:
        return fn()
    finally:
        vh.in_T, vh.typed = saved


def dual_probe(rng, M):
    """a test made of one opposite-sign star per ray of M, with the payload renamed: tree unions."""
    T = []
    for k, st in enumerate(M):
        for r in st:
            if r[0] == 'ray':
                T.append([ray(-r[1], r[2], tfsorts.rename_apart(r[3], ('p', k)))])
    if rng.random() < 0.3 and T:
        a = T.pop(rng.randrange(len(T)))
        if T:
            T[rng.randrange(len(T))].extend(a)
    return T


def r00_term(rng, depth=0):
    c = rng.random()
    if c < 0.35:
        return rng.choice([L_, R_])
    if c < 0.75 or depth > 1:
        return Var(rng.choice(['X', 'Y', 'Z']))
    return Fn('.', r00_term(rng, depth + 1), r00_term(rng, depth + 1))


def case_term(rng, s):
    if s == 'B':
        return rng.choice([hat('a'), hat('b'), Var(rng.choice(['u', 'u2']), 'B')])
    if s == 'E':
        return rng.choice([hat('x'), hat('y'), hat('z'), Var(rng.choice(['e', 'e2']), 'E')])
    if s == 'N':
        return rng.choice([num(0), num(1), num(rng.randint(0, 2), Var('n', 'N')), Var('n', 'N')])
    raise ValueError(s)


def rand_const(rng, TY, sites, nstars, nrays):
    X = []
    for _ in range(rng.randint(1, nstars)):
        st = []
        for _ in range(rng.randint(0, nrays)):
            site = rng.choice(sites)
            sg = rng.choice([+1, -1])
            if site in TY:
                st.append(ray(sg, site, case_term(rng, TY[site])))
            else:
                st.append(ray(sg, site, r00_term(rng)))
        if rng.random() < 0.1:
            st.append(pad(r00_term(rng)))
        X.append(st)
    return X


def part_C12():
    print('== (C1) R00 fragment and (C2) B4 case types: verdicts with and without the extension ==')
    rng = random.Random(21)
    for nm, TY, sites in [('R00 sites y, z', {}, ['y', 'z']),
                          ('B, E, R00', {'i': 'B', 'o': 'E'}, ['i', 'o', 'y']),
                          ('B, N, R00', {'i': 'B', 'p': 'N'}, ['i', 'p', 'y'])]:
        n = dif = npass = over = 0
        for it in range(3000):
            M = rand_const(rng, TY, sites, 3, 3)
            T = rand_const(rng, TY, sites, 3, 3) if it % 2 else dual_probe(rng, M)
            r1, i1 = vh.verdict(M, T, TY, VB=8, detail=True)
            r0, i0 = original(lambda: vh.verdict(M, T, TY, VB=8, detail=True))
            n += 1
            dif += (r1 != r0)
            npass += r1
            over += bool(i1.get('overflow'))
        print('  %-16s %d random pairs: %d pass; verdict differences %d; overflow %d' % (nm, n, npass, dif, over))
    X = [[ray(+1, 'y', pair(L_, R_))]]
    print('  a test with pair(l, r) at an R00 site: typed under the sorted reading: %s; under VH\'s original '
          'check: %s' % (vh.typed(X, {}), original(lambda: vh.typed(X, {}))))


PHI = {'a^': inl(STAR), 'b^': inr(STAR), 'x^': inl(inl(STAR)), 'y^': inl(inr(STAR)), 'z^': inr(STAR)}
SPHI = {'B': TWO, 'E': THREE}


def phi_t(t):
    if t[0] == 'v':
        return ('v', t[1], SPHI.get(t[2], t[2]))
    if not t[2] and t[1] in PHI:
        return PHI[t[1]]
    return ('f', t[1], tuple(phi_t(a) for a in t[2]))


def phi_c(X, TY):
    return [[(r[0], r[1], r[2], phi_t(r[3])) if r[0] == 'ray' and r[2] in TY else r for r in st] for st in X]


def part_C3():
    print('== (C3) the translation phi: B -> 1+1, E -> (1+1)+1 ==')
    rng = random.Random(22)
    TY = {'i': 'B', 'o': 'E'}
    TYp = {'i': TWO, 'o': THREE}
    n = dif = npass = over = 0
    for it in range(6000):
        M = rand_const(rng, TY, ['i', 'o', 'y'], 3, 3)
        T = rand_const(rng, TY, ['i', 'o', 'y'], 3, 3) if it % 2 else dual_probe(rng, M)
        r0, i0 = vh.verdict(M, T, TY, VB=8, detail=True)
        r1, i1 = vh.verdict(phi_c(M, TY), phi_c(T, TY), TYp, VB=8, detail=True)
        n += 1
        dif += (r0 != r1)
        npass += r0
        over += bool(i0.get('overflow')) + bool(i1.get('overflow'))
    print('  %d random typed pairs at {i:B, o:E, y:R00}: %d pass; verdict differences %d; overflow %d' %
          (n, npass, dif, over))


def part_C4():
    print('== (C4) H section 1.7 as corrected by VH, against G1 for 1+1 ==')
    TYB = {'l': 'B'}
    ptsB = [hat('a'), hat('b'), Var('v', 'B')]
    testsB = [[]] + [test(G, k) for G in [[hat('a')], [hat('b')], [Var('w', 'B')], [hat('a'), hat('b')]]
                     for k in range(3)] + [[[]]]
    perpB = [X for X in testsB if all(run(point(c), X, TYB, VB)[0] for c in ptsB[:2])]
    memB = [ts(t) for t in ptsB if all(run(point(t), X, TYB, VB)[0] for X in perpB)]
    print('  B: tests in Bas^perp %s; members %s' % ([cs(X) for X in perpB], memB))
    from tf1_points import families
    T, V, wf, mal, padv = families(TWO)
    allT = [test(G, k) for G, k in wf]
    TY2 = {'l': TWO}
    perp2 = [X for X in allT if all(run(point(c), X, TY2, VB)[0] for c in V)]
    mem2 = [t for t in T if all(run(point(t), X, TY2, VB)[0] for X in perp2)]
    classes = {}
    for t in mem2:
        classes.setdefault(inst(t), []).append(ts(t))
    print('  1+1: members %s; ~c-classes (by instance set) %s' % ([ts(t) for t in mem2], list(classes.values())))


def expand(t):
    """value-side expansion: product variables -> pair(fresh, fresh), unit variables -> *."""
    cnt = itertools.count()
    changed = True
    while changed:
        changed = False
        for n, s in sorted(tvars(t).items(), key=repr):
            p = parse(s)
            if p == '1':
                t = substitute(t, {n: STAR})
                changed = True
                break
            if isinstance(p, tuple) and p[0] == '*':
                k = next(cnt)
                t = substitute(t, {n: pair(Var('e%da' % k, p[1]), Var('e%db' % k, p[2]))})
                changed = True
                break
    return canon_term(t)


def part_C5():
    print('== (C5) points at {l}: ~c = equal instance sets, versus ~E ==')
    for s in [Prod(ONE, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, ONE), Prod(TWO, TWO), Prod(TWO, Prod(ONE, TWO))]:
        T = terms(s)
        same_i = same_E = same_x = 0
        bad = 0
        ex = None
        for t, u in itertools.combinations(T, 2):
            i_ = inst(t) == inst(u)
            e_ = canon_E(point(t)) == canon_E(point(u))
            x_ = repr(expand(t)) == repr(expand(u))
            same_i += i_
            same_E += e_
            same_x += x_
            bad += (i_ != x_)
            if i_ and not e_ and ex is None:
                ex = (ts(t), ts(u))
        print('  %-10s |T|=%d: pairs with equal instance sets %d; ~E pairs %d; equal expansions %d; '
              'instance sets vs expansions mismatches %d; e.g. ~c but not ~E: %s' %
              (sname(s), len(T), same_i, same_E, same_x, bad, ex))


if __name__ == '__main__':
    t0 = time.time()
    part_C12()
    part_C3()
    part_C4()
    part_C5()
    print('time %.1f s' % (time.time() - t0))
