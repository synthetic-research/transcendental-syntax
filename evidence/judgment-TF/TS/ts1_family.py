"""TS1 (gate 1): the family. E = A(a) + A(b) = (1+1)+1 built by +, p : E -> B in R_c+.
Admissibility and determinacy; p as the copairing [const_a, const_b]; beta by execution;
membership against the sequent tests S at the location {p0 : E, q0 : B} and a random typed
battery (evidence, with controls); comonoid laws in the par-form (delta : X -> X par X) and in
the one-leaf form (delta : X -> X x X), and epsilon-naturality up to ~=_c. Evidence only.
"""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tsgen import (ONE, SUM, PROD, B, E, AA, AB, STAR, INL, INR, PAIR, A_PT, B_PT, fv, ground,  # noqa: E402
                   tystr, astr, arr, alts, admissible, exhaustive, fun, compose, branchwise,
                   eq_ps, ident, const, family_p, full_split, verdict, tpoint, tcons, battery,
                   sequent_tests, random_test, partial_points, correlated_points, copair,
                   inl_arrow, inr_arrow, pairing, proj1, proj2, key)

t0 = time.time()
print('TS1: the family p : E -> B, E = A(a) + A(b), A(a) = 1+1, A(b) = 1')
p = family_p()
print('  E =', tystr(E), ' B =', tystr(B))
print('  p =', astr(p))
print('  admissible:', admissible(p), ' exhaustive:', exhaustive(p), ' function on closed points:',
      dict(zip([vh.tstr(c) for c in ground(E)], fun(p))))
print('  determinate: every variable of each star occurs in its guard:',
      all(set(vh.tvars(t)) <= set(vh.tvars(g)) for g, t in alts(p)))
ca = const(AA, B, A_PT)
cb = const(AB, B, B_PT)
cp = copair(ca, cb)
print('  [const_a, const_b] =', astr(cp), ' ~ps p:', eq_ps(cp, p))
b1, n1, _ = compose(p, inl_arrow(AA, AB))
b2, n2, _ = compose(p, inr_arrow(AA, AB))
print('  beta by execution: p o inl ~ps const_a: %s (%d correct diagrams); p o inr ~ps const_b: %s (%d)'
      % (eq_ps(b1, ca), n1, eq_ps(b2, cb), n2))

print('membership at the location {p0 : E, q0 : B}')
S = sequent_tests(E, B)
fails = [vh.cstr(T) for T in S if not verdict(p, T)[0]]
print('  sequent tests S (point: %d linear and correlated partial points of E; consumer: none or one '
      'of the exhaustive splits of B, eps included): %d tests, p passes %d'
      % (len(partial_points(E) + correlated_points(E)), len(S), len(S) - len(fails)))
w = fv(AA, 'w')
p_partial = arr(E, B, [(INL(w), A_PT)])
pf = [T for T in S if not verdict(p_partial, T)[0]]
print('  control, p without its inr alternative (not exhaustive): fails %d of %d; e.g. %s'
      % (len(pf), len(S), vh.cstr(pf[0]) if pf else '-'))
w1, w2 = fv(AA, 'w'), fv(ONE, 'w')
p_bad = (E, B, [[vh.ray(+1, 'p0', INL(w1)), vh.ray(-1, 'q0', A_PT)],
               [vh.ray(+1, 'p0', fv(E, 'x')), vh.ray(-1, 'q0', B_PT)]])
pb = [T for T in S if not verdict(p_bad, T)[0]]
print('  control, overlapping guards inl(w) / x (not admissible): fails %d of %d' % (len(pb), len(S)))
rng = random.Random(1001)
pin = partial_points(E) + correlated_points(E) + ground(E)
pout = partial_points(B) + ground(B)
R = [random_test(rng, E, B, pin, pout) for _ in range(800)]
res = battery(p, full_split(p), R)
print('  random typed battery (800 tests at the location, VB 8): p passes %d, its full split passes %d, '
      'separating %d, overflow %d' % (res['pass1'], res['pass2'], res['sep'], res['overflow']))

print('comonoid morphism')


def wired(f_stars, g_stars, pairs, TY):
    comp, ncorr, _, frozen = vh.wired_cut(f_stars, g_stars, pairs, VB=12, TY=TY)
    return comp, ncorr, frozen


def par_delta(X):
    x = fv(X, 'x')
    return [[vh.ray(+1, 'p0', x), vh.ray(-1, 'q0', x), vh.ray(-1, 'q1', x)]]


def par_pp():
    st = []
    for leaf in (0, 1):
        for g, t in alts(family_p()):
            st.append([vh.ray(+1, 'p%d' % leaf, g), vh.ray(-1, 'q%d' % leaf, t)])
    return st


# (p par p) o delta_E : cut q0 -> p0', q1 -> p1'
f = vh.relabel(par_delta(E), {'q0': 'c0', 'q1': 'c1'})
g = vh.relabel(par_pp(), {'p0': 'd0', 'p1': 'd1'})
lhs, n_l, fr_l = wired(f, g, [('c0', 'd0', -1), ('c1', 'd1', -1)], {'c0': E, 'c1': E})
f2 = vh.relabel(p[2], {'q0': 'c0'})
g2 = vh.relabel(par_delta(B), {'p0': 'd0'})
rhs, n_r, fr_r = wired(f2, g2, [('c0', 'd0', -1)], {'c0': B})
print('  par-form: (p par p) o delta_E =', vh.cstr(lhs))
print('            delta_B o p          =', vh.cstr(rhs))
all_l = vh.wired_cut(f, g, [('c0', 'd0', -1), ('c1', 'd1', -1)], VB=12, count_all=True,
                     TY={'c0': E, 'c1': E})
print('            ~ps: %s; (p par p) o delta: %d saturated diagrams, %d correct; frozen %d'
      % (vh.canon_ps(lhs) == vh.canon_ps(rhs), all_l[2], all_l[1], fr_l))
# one-leaf form: delta^x_X = [x |-> pair(x, x)] : X -> X x X ; p x p = <p o pi1, p o pi2>
dX = lambda X: (lambda x: arr(X, PROD(X, X), [(x, PAIR(x, x))]))(fv(X, 'x'))  # noqa: E731
pxp = pairing(compose(p, proj1(E, E))[0], compose(p, proj2(E, E))[0])
print('  one-leaf form: p x p =', astr(pxp), ' admissible', admissible(pxp)[0], ' exhaustive', exhaustive(pxp))
l2, nl2, _ = compose(pxp, dX(E))
r2, nr2, _ = compose(dX(B), p)
print('    (p x p) o delta^x_E =', astr(l2))
print('    delta^x_B o p       =', astr(r2), ' ~ps:', eq_ps(l2, r2))
# epsilon-naturality: par-form eps_X = [+p0(x)] ; one-leaf form !_X = [x |-> *]
eps_p = branchwise(const(B, ONE, STAR), p)
print('  one-leaf counit: !_B o p =', astr(eps_p), ' ~ps !_E:', eq_ps(eps_p, const(E, ONE, STAR)))
rng = random.Random(1002)
R = [random_test(rng, E, ONE, pin, partial_points(ONE) + [STAR]) for _ in range(500)]
res = battery(eps_p, const(E, ONE, STAR), sequent_tests(E, ONE) + R)
print('    ~=_c (eta-ref, one step at x : E): battery %d tests (S plus 500 random), separating %d, passes %d / %d, '
      'overflow %d' % (res['n'], res['sep'], res['pass1'], res['pass2'], res['overflow']))
epsE = [[vh.ray(+1, 'p0', fv(E, 'x'))]]
eps_after_p = [[vh.ray(+1, 'p0', g)] for g, _ in alts(p)]
TYe = {'p0': E}
tests = [[tpoint(t)] for t in pin] + [[tpoint(t), []] for t in pin] + [[]] + [[[]]]
sep = sum(vh.verdict(epsE, T, TYe, VB=8) != vh.verdict(eps_after_p, T, TYe, VB=8) for T in tests)
ps = sum(vh.verdict(epsE, T, TYe, VB=8) for T in tests)
print('  par-form counit: eps_B o p = %s vs eps_E = %s: %d point tests (with/without blank), separating %d, '
      'eps_E passes %d' % (vh.cstr(eps_after_p), vh.cstr(epsE), len(tests), sep, ps))
print('every admissible arrow of M_c^gen is delta-natural on the nose (both forms): random arrows')
from tsgen import rand_arrow, BB  # noqa: E402
rng = random.Random(1003)
TYPES = [ONE, B, E, BB, SUM(ONE, SUM(ONE, ONE))]
n_par = n_x = bad_par = bad_x = 0
for _ in range(150):
    X, Y = rng.choice(TYPES), rng.choice(TYPES)
    f = rand_arrow(rng, X, Y)
    # par-form
    st = []
    for leaf in (0, 1):
        for g_, t_ in alts(f):
            st.append([vh.ray(+1, 'p%d' % leaf, g_), vh.ray(-1, 'q%d' % leaf, t_)])
    F = vh.relabel(par_delta(X), {'q0': 'c0', 'q1': 'c1'})
    G = vh.relabel(st, {'p0': 'd0', 'p1': 'd1'})
    lhs, _, _ = wired(F, G, [('c0', 'd0', -1), ('c1', 'd1', -1)], {'c0': X, 'c1': X})
    rhs, _, _ = wired(vh.relabel(f[2], {'q0': 'c0'}), vh.relabel(par_delta(Y), {'p0': 'd0'}),
                      [('c0', 'd0', -1)], {'c0': Y})
    n_par += 1
    bad_par += vh.canon_ps(lhs) != vh.canon_ps(rhs)
    # one-leaf form
    fxf = pairing(compose(f, proj1(X, X))[0], compose(f, proj2(X, X))[0])
    n_x += 1
    bad_x += not eq_ps(compose(fxf, dX(X))[0], compose(dX(Y), f)[0])
print('   %d random admissible arrows: par-form failures %d; one-leaf form failures %d' % (n_par, bad_par, bad_x))
print('TS1 done in %.1fs' % (time.time() - t0))
