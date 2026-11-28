"""k4: gate K4, TS's Theorem 3 (generated pullbacks) with N components.  Evidence only.

Family: TS's p : E = (1+1)+1 -> B = 1+1, p = [inl(w) -> a, inr(w') -> b].
Cospans: sigma : N -> B (const a; eventually a with a head; "is zero?"; const b), and pred's family
pred : N -> N along const 0 : N -> N.
(1) Pieces: the guards of the executed cut D o (sigma x q), D = [pair(z, z) -> *], on E1 and E2,
    against TS's unification construction J_kl = pair(pi_k, chi_l) theta_kl.
(2) P (sum of region types), legs, the square sigma o pi_1 ~ps q o pi_2 (executed, both executors);
    the legs are admissible and exhaustive.
(3) Cones (tau, u) from the stages 1, 2 and N (pools of finitely patterned arrows): the mediator
    m = r o <tau, u>, executed on E1, is exhaustive on a window exactly on cones; on cones
    pi_1 o m and pi_2 o m compute tau and u.
B4's J3.3 said: along sigma : N -> B the pullback exists iff sigma is eventually b.  With N x 2 a
type, the construction gives it for every sigma.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib_vik import *  # noqa: F401,F403
import iklib_vik as L

T0 = time.time()
rng = random.Random(11)
N = NAT
E, B = THREE, TWO
x = var('x', N)
p_arrow = [(INL(var('pw', TWO)), A_), (INR(var('pw1', ONE)), B_)]


def joint(f, g):
    out = []
    for k, (p, t) in enumerate(f):
        for l, (q, uu) in enumerate(g):
            p_, t_ = rename(p, ('a', k)), rename(t, ('a', k))
            q_, u_ = rename(q, ('b', l)), rename(uu, ('b', l))
            r = mgu2(p_, q_)
            if r is not None:
                out.append((r(p_), PAIR(r(t_), r(u_))))
    return out


def cross(f, g):
    """sigma x q : Delta x X -> Gamma x Gamma, the joint split on pairs (supplied syntax)."""
    out = []
    for k, (p, t) in enumerate(f):
        for l, (q, uu) in enumerate(g):
            out.append((PAIR(rename(p, ('a', k)), rename(q, ('b', l))),
                        PAIR(rename(t, ('a', k)), rename(uu, ('b', l)))))
    return out


def pieces_by_execution(sig, q, Dl, X, G, cutter):
    D = [(PAIR(var('dz', G), var('dz', G)), STAR)]
    comp, frozen = cutter(arrow(cross(sig, q)), arrow(D), PROD(G, G))
    assert frozen == 0
    return [g for g, _ in present(comp)]


def pieces_by_unification(sig, q):
    out = []
    for k, (p, t) in enumerate(sig):
        for l, (c, s) in enumerate(q):
            p_, t_ = rename(p, ('a', k)), rename(t, ('a', k))
            c_, s_ = rename(c, ('b', l)), rename(s, ('b', l))
            r = mgu2(t_, s_)
            if r is not None:
                out.append(PAIR(r(p_), r(c_)))
    return out


def norm_pat(t):
    ren = {}
    for n, s in occs(t):
        if n not in ren:
            ren[n] = var('n%d' % len(ren), s)
    return subst(t, ren)


def region(J):
    vs = []
    for n, s in occs(J):
        if (n, s) not in vs:
            vs.append((n, s))
    if not vs:
        return ONE, STAR
    R, rho = vs[-1][1], var(*vs[-1])
    for n, s in reversed(vs[:-1]):
        R, rho = PROD(s, R), PAIR(var(n, s), rho)
    return R, rho


def inj(k, n, t):
    """k-th injection (0-based) into R_0 + (R_1 + (... + R_{n-1}))."""
    if n == 1:
        return t
    if k == 0:
        return INL(t)
    return INR(inj(k - 1, n - 1, t))


def build(Js):
    regs = [region(J) for J in Js]
    n = len(Js)
    P = regs[-1][0]
    for R, _ in reversed(regs[:-1]):
        P = SUM(R, P)
    pi1 = [(inj(k, n, rho), J[2][0]) for k, (J, (R, rho)) in enumerate(zip(Js, regs))]
    pi2 = [(inj(k, n, rho), J[2][1]) for k, (J, (R, rho)) in enumerate(zip(Js, regs))]
    rcirc = [(J, inj(k, n, rho)) for k, (J, (R, rho)) in enumerate(zip(Js, regs))]
    return P, pi1, pi2, rcirc


SIGMAS = [('const a', [(x, A_)]),
          ('0->b, 1->a, s2(x)->a', [(Z, B_), (num(1), A_), (S(x, 2), A_)]),
          ('is zero? (eventually b)', [(Z, A_), (S(x), B_)]),
          ('const b', [(x, B_)])]
CASES = [(nm, s, p_arrow, N, E, B) for nm, s in SIGMAS]
pred = [(Z, Z), (S(var('py', N)), var('py', N))]
CASES.append(('pred along const 0', [(x, Z)], pred, N, N, N))


def pool_arrows(Th, Tgt, rng, n):
    out = []
    for _ in range(n):
        out.append(random_arrow(Th, Tgt, rng, steps=rng.randint(1, 3), nat_depth=2, out_depth=2))
    return out


for nm, sig, q, Dl, X, G in CASES:
    Js1 = pieces_by_execution(sig, q, Dl, X, G, compose1)
    Js2 = pieces_by_execution(sig, q, Dl, X, G, compose2)
    Ju = pieces_by_unification(sig, q)
    same = sorted(repr(norm_pat(j)) for j in Js1) == sorted(repr(norm_pat(j)) for j in Js2) == \
        sorted(repr(norm_pat(j)) for j in Ju)
    Js = [norm_pat(j) for j in Ju]
    P, pi1, pi2, rc = build(Js)
    sq1 = compose1(arrow(pi1), arrow(sig), Dl)[0]
    sq2 = compose1(arrow(pi2), arrow(q), X)[0]
    sq1b = compose2(arrow(pi1), arrow(sig), Dl)[0]
    sq2b = compose2(arrow(pi2), arrow(q), X)[0]
    legs_ok = all(determinate(l) and disjoint(l) and exhaustive_window(l, P, 4) for l in (pi1, pi2))
    print('== %s: pieces %s (execution E1 = E2 = unification: %s)' % (nm, [ts(j) for j in Js], same))
    print('   P = %s; legs admissible and exhaustive: %s; square on the nose: E1 %s, E2 %s' % (
        sname(P), legs_ok, canon(sq1) == canon(sq2), canon(sq1b) == canon(sq2b)))
    # cones
    st = dict(pairs=0, cones=0, med_total_iff_cone_fail=0, beta_fail=0)
    for Th in [ONE, TWO, N]:
        taus = pool_arrows(Th, Dl, rng, 14)
        us = pool_arrows(Th, X, rng, 14)
        if Th != N:
            taus += [[(var('c', Th), num(j))] if Dl == N else [(var('c', Th), A_)] for j in range(2)]
        for tau, u in itertools.product(taus, us):
            st['pairs'] += 1
            W = 14
            cone = all(fun(sig, fun(tau, c)) == fun(q, fun(u, c)) for c in values(Th, W))
            st['cones'] += cone
            m, fr = compose1(arrow(joint(tau, u)), arrow(rc), PROD(Dl, X))
            mp = present(m)
            total = exhaustive_window(mp, Th, W)
            if total != cone:
                st['med_total_iff_cone_fail'] += 1
                print('   TOTALITY MISMATCH', arrow_str(tau), arrow_str(u), cone, total)
            if cone and total:
                for c in values(Th, W):
                    mc = fun(mp, c)
                    if fun(pi1, mc) != fun(tau, c) or fun(pi2, mc) != fun(u, c):
                        st['beta_fail'] += 1
                        break
    print('   cones from stages 1, 2, N (random pools, window numerals <= 14): %s' % st)
print('time %.1fs' % (time.time() - T0))
