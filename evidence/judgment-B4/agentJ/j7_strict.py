"""Agent J (B4), J7: coherence of substitution.

Evidence only; bounds printed.
 (1) branchwise substitution is associative and unital up to ~ps (rclib, random triples), and the
     executed wired cut agrees on a sample;
 (2) reindexing of types (sigma |-> sigma o tau) and of terms (u |-> u o tau) is strict on
     eta-normal forms (msem), and p o (u o tau) = (p o u) o tau;
 (3) naturality of the comprehension bijection C(Theta, D.sigma) = {(tau, u) : p u = sigma tau}:
     for the chosen pullback of p along sigma, mediators commute with precomposition by rho.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import msem as M  # noqa: E402
import rcgen as G  # noqa: E402
from j1_composition import stellar_compose  # noqa: E402
from j5_adequacy import pullback_of_p, PA  # noqa: E402


def part1(rng, trials):
    bad_assoc = bad_unit = bad_st = 0
    for t in range(trials):
        A, B, Cc, D = (G.rand_obj(rng) for _ in range(4))
        f, g, h = G.rand_arrow(rng, A, B), G.rand_arrow(rng, B, Cc), G.rand_arrow(rng, Cc, D)
        l = L.compose(L.compose(f, g), h)
        r = L.compose(f, L.compose(g, h))
        if L.canon_ps(l) != L.canon_ps(r):
            bad_assoc += 1
            print('  ASSOC', f, '|', g, '|', h)
        for x in (f, g, h):
            if (L.canon_ps(L.compose(ident_rc(x.dom), x)) != L.canon_ps(x)
                    or L.canon_ps(L.compose(x, ident_rc(x.cod))) != L.canon_ps(x)):
                bad_unit += 1
        if t < 40:
            s1, _ = stellar_compose(f, g)
            s2, _ = stellar_compose(s1, h)
            if L.canon_ps(s2) != L.canon_ps(l):
                bad_st += 1
    print('(1) %d random triples: associativity failures up to ~ps %d; unit failures %d; '
          'stellar (h o g) o f vs branchwise, first 40: failures %d' % (trials, bad_assoc, bad_unit, bad_st))


def ident_rc(dom):
    return L.Arrow(dom, dom, list(range(len(dom))), [[(L.V('x'), {j: L.V('x')})] for j in range(len(dom))])


def rand_sem(rng, dom, cod):
    phi = [rng.randrange(len(dom)) for _ in cod]
    return M.Arr(dom, cod, phi, [rng.choice(M.homs(dom[phi[k]], cod[k], kmax=2, vmax=3)) for k in range(len(cod))])


def part2(rng, trials):
    bad = 0
    for _ in range(trials):
        Th2, Th, D = G.rand_obj(rng), G.rand_obj(rng), G.rand_obj(rng)
        sigma = rand_sem(rng, D, ['B'])
        tau, rho = rand_sem(rng, Th, D), rand_sem(rng, Th2, Th)
        if M.comp(rho, M.comp(tau, sigma)) != M.comp(M.comp(rho, tau), sigma):
            bad += 1
        u = rand_sem(rng, D, ['E'])
        if M.comp(M.comp(tau, u), PA) != M.comp(tau, M.comp(u, PA)):
            bad += 1
    print('(2) strict reindexing of types and terms on %d random triples: failures %d' % (trials, bad))


def part3():
    bad = checked = 0
    stages = [['U'], ['B'], ['U', 'B']]
    for D in (['B'], ['E'], ['B', 'U']):
        for sigma in M.all_arrows(D, ['B']):
            Pobj, a, b = pullback_of_p(sigma)
            for Th in stages:
                meds = M.all_arrows(Th, Pobj)
                medof = {(M.comp(m, a), M.comp(m, b)): m for m in meds}
                for Th2 in stages:
                    rhos = M.all_arrows(Th2, Th)
                    for (tau, u), m in list(medof.items())[:12]:
                        for rho in rhos[:6]:
                            checked += 1
                            if medof2(Th2, Pobj, a, b, M.comp(rho, tau), M.comp(rho, u)) != M.comp(rho, m):
                                bad += 1
    print('(3) naturality of the comprehension bijection: %d checks, failures %d' % (checked, bad))


_cache = {}


def medof2(Th, Pobj, a, b, tau, u):
    key = (tuple(Th), tuple(Pobj), a.key(), b.key())
    if key not in _cache:
        _cache[key] = {(M.comp(m, a), M.comp(m, b)): m for m in M.all_arrows(Th, Pobj)}
    return _cache[key].get((tau, u))


def main():
    rng = random.Random(7)
    part1(rng, 300)
    part2(rng, 500)
    part3()


if __name__ == '__main__':
    main()
