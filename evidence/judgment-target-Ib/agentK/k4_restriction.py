"""Agent K, task K4 (aside): the delta-preserving arrows between par-powers of Y = X_0^perp as a
restriction category (Cockett-Lack axioms R1-R4), the restriction-product law of par, and [] as a
restriction terminal object (evidence only).

Arrows (phi, s, t): input patterns s_j in Gen(r.Y) = {x, a.b, r.b}, outputs typed terms over the
pattern's variables (delta-preserving by Prop K3(i)); kept only if they pass the finite test family
of k3_morphisms (necessary condition for membership).
r(f) := (eps o f) o_(2) delta, computed by composition; expected [+p_j(s_j), -o_j(s_j)] per star.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K
from k2_fox import Arr, sites, compose, relabel, delta, eps, pairing, proj
from k3_morphisms import family, is_member

V = lambda n: ('v', n)
r_ = ('f', 'r', ())
l_ = ('f', 'l', ())
dot = lambda a, b: ('f', '.', (a, b))
GEN = [V('x'), dot(V('a'), V('b')), dot(r_, V('b'))]
OUT = {  # typed outputs over the pattern's variables
    0: [V('x'), dot(r_, V('x')), dot(r_, dot(V('x'), V('x'))), dot(r_, l_)],
    1: [dot(V('a'), V('b')), dot(r_, V('b')), dot(V('a'), dot(V('a'), V('b'))), dot(r_, dot(V('b'), V('a'))), dot(r_, l_)],
    2: [dot(r_, V('b')), dot(r_, dot(V('b'), V('b'))), dot(r_, l_)],
}


def rand_rd(n, m, rng):
    s_idx = [rng.randrange(3) for _ in range(n)]
    phi = [rng.randrange(n) for _ in range(m)]
    t = [rng.choice(OUT[s_idx[phi[k]]]) for k in range(m)]
    return Arr(n, m, phi, [GEN[i] for i in s_idx], t)


def as_fun(stars, ins, outs):
    return lambda i_, o_: relabel(stars, dict(zip(ins + outs, i_ + o_)))


def comp(f, n, m, g, k):
    """g o f for f : n -> m and g : m -> k, both functions (ins, outs) -> stars."""
    fs = f(sites('i', n), sites('m', m))
    gs = g(sites('M', m), sites('o', k))
    return as_fun(compose(fs, sites('m', m), gs, sites('M', m)), sites('i', n), sites('o', k))


def restr(f, n, m):
    """r(f) = (eps_{N'} o f) o_(2) delta_N : n -> n."""
    e = compose(f(sites('i', n), sites('m', m)), sites('m', m), eps(m, sites('E', m)), sites('E', m))
    e = relabel(e, {'i%d' % j: 'D%d' % j for j in range(n)})
    d = delta(n, sites('i', n), sites('o', n), sites('d', n))
    return as_fun(compose(d, sites('d', n), e, sites('D', n)), sites('i', n), sites('o', n))


def eq(f, g, n, m):
    return K.canon_ps(f(sites('i', n), sites('o', m))) == K.canon_ps(g(sites('i', n), sites('o', m)))


def member(f, n, m):
    return is_member(f(sites('p', n), sites('q', m)), family(sites('p', n), sites('q', m), [0] * n, [0] * m))


def main():
    rng = random.Random(7)
    cnt = dict(arrows=0, rejected=0, R1=0, R2=0, R3=0, R4=0, RP=0, RT=0, shape=0, trials=0)
    pool = {}
    while sum(len(v) for v in pool.values()) < 60:
        n, m = rng.randint(1, 2), rng.randint(1, 2)
        a = rand_rd(n, m, rng)
        if member(a.stars, n, m):
            pool.setdefault((n, m), []).append(a)
            cnt['arrows'] += 1
        else:
            cnt['rejected'] += 1
    for trial in range(120):
        n, m, k = rng.randint(1, 2), rng.randint(1, 2), rng.randint(1, 2)
        if not pool.get((n, m)) or not pool.get((m, k)) or not pool.get((n, k)):
            continue
        cnt['trials'] += 1
        f = rng.choice(pool[(n, m)]).stars
        g = rng.choice(pool[(m, k)]).stars
        f2 = rng.choice(pool[(n, k)]).stars
        rf = restr(f, n, m)
        # shape of r(f): [+p_j(s_j), -o_j(s_j)]
        exp = [[st[0], ('s', -1, 'o%d' % j, st[0][3])] for j, st in enumerate(f(sites('i', n), sites('m', m)))]
        cnt['shape'] += K.canon_ps(rf(sites('i', n), sites('o', n))) == K.canon_ps(exp)
        cnt['R1'] += eq(comp(rf, n, n, f, m), f, n, m)
        rf2 = restr(f2, n, k)
        cnt['R2'] += eq(comp(rf, n, n, rf2, n), comp(rf2, n, n, rf, n), n, n)
        cnt['R3'] += eq(restr(comp(rf, n, n, f2, k), n, k), comp(rf, n, n, rf2, n), n, n)
        gf = comp(f, n, m, g, k)
        cnt['R4'] += eq(comp(f, n, m, restr(g, m, k), m), comp(restr(gf, n, k), n, n, f, m), n, m)
        # RP: pi_1 <f, f2> = f o r(f2)   (pi_1 : Y^{m+k} -> Y^m)
        pr = pairing(f, f2, n, m, k, sites('i', n), sites('Q', m + k))
        p1 = proj(m, k, 1).stars(sites('R', m + k), sites('o', m))
        lhs = compose(pr, sites('Q', m + k), p1, sites('R', m + k))
        rhs = comp(rf2, n, n, f, m)(sites('i', n), sites('o', m))
        cnt['RP'] += K.canon_ps(lhs) == K.canon_ps(rhs)
        # RT: h = eps o f : N -> [] ; eps_N o r(h) = h, where r(h) = h o_(2) delta_N
        h = compose(f(sites('i', n), sites('m', m)), sites('m', m), eps(m, sites('E', m)), sites('E', m))
        hD = relabel(h, {'i%d' % j: 'D%d' % j for j in range(n)})
        rh = compose(delta(n, sites('i', n), sites('o', n), sites('d', n)), sites('d', n), hD, sites('D', n))
        back = compose(rh, sites('o', n), eps(n, sites('F', n)), sites('F', n))
        cnt['RT'] += K.canon_ps(back) == K.canon_ps(h)
    print(cnt)


if __name__ == '__main__':
    main()
