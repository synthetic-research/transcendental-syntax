"""E4: the initial-algebra property for N = 1 + N in M^rec (total, deterministic, SCT members of
B_rec up to ~=_in, which on them is equality of computed functions: report E3.3).
(1) For PM algebras (C, [c0, step]) with finite carriers and with N components: the fold h, its
    class (B_rec, determinate, disjoint, exhaustive, SCT), and the fold equation
    h o [z, s] = [c0, step] o (1 + h), both sides built as recursive constellations (cut-unions)
    and compared as functions on 1 + N with n <= 25.
(2) Lambek: [z, s] and u = [0 -> inl * | s x -> inr x] are mutually inverse (by execution).
(3) Folds of algebras whose step is itself recursive (frame extension): (N, 1, doubling) -> 2^n.
(4) Uniqueness, illustrated: three presentations of the parity fold are ~=_in-equal.
(5) M^rec is not PM up to iso: N + N ~= N and N x N ~= N by recursive constellations."""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zoo import *

t0 = time.time()
ONEN = Sum(ONE, NAT)
ZS = [(INL(STAR), ZERO), (INR(x), S(x))]                 # [z, s] : 1 + N -> N
U = [(ZERO, INL(STAR)), (S(x), INR(x))]                  # u : N -> 1 + N


def props(Phi, TY):
    ex = exhaustive_sites(Phi, TY)
    bad = shape_check(Phi, TY)
    return (not bad) and determinate(Phi) and disjoint(Phi) and all(v is True for v in ex.values()) and sct(Phi)[0]


def rename_block(Phi, TY, prefix, keep=('o',)):
    mp = {k: prefix + k for k in set(TY) if k not in keep}
    return relabel_sites(Phi, mp), {mp.get(k, k): s for k, s in TY.items()}


def copair(f, TYf, g, TYg, A, B):
    """[f, g] : A + B -> C for f : A -> C, g : B -> C in B_rec (entry stars into renamed copies)."""
    F, TYF = rename_block(f, TYf, 'L.')
    G, TYG = rename_block(g, TYg, 'R.')
    xa, xb = V('ca', A), V('cb', B)
    Phi = [((+1, 'i', INL(xa)), (-1, 'L.i', xa)), ((+1, 'i', INR(xb)), (-1, 'R.i', xb))] + F + G
    TY = dict(TYF)
    TY.update(TYG)
    TY['i'] = Sum(A, B)
    TY['o'] = TYf['o']
    return Phi, TY


def compose(f, TYf, g, TYg):
    """g o f, cut kept (cut-union)."""
    return cut_union(f, g, dict(TYf), dict(TYg), TYf['o'])


def check_algebra(name, C, c0, step, ref, nmax=25):
    h, TYh = fold(C, c0, step)
    ok = props(h, TYh)
    # left side: h o [z, s]
    L, TYL = compose(pm_arrow(ZS), {'i': ONEN, 'o': NAT}, h, TYh)
    # right side: [c0, step] o (1 + h), with 1 + h = [inl o !, inr o h]
    inl_bang = pm_arrow([(STAR, INL(STAR))])
    inr_h, TYi = partial_exec(h, pm_arrow([(V('xc', C), INR(V('xc', C)))]), TYh, {'i': C, 'o': Sum(ONE, C)})
    TYi = dict(TYi, i=NAT, o=Sum(ONE, C))
    one_h, TY1h = copair(inl_bang, {'i': ONE, 'o': Sum(ONE, C)}, inr_h, TYi, ONE, NAT)
    alpha = pm_arrow([(INL(STAR), c0)] + [(INR(p), t) for p, t in step])
    R, TYR = compose(one_h, TY1h, alpha, {'i': Sum(ONE, C), 'o': C})
    okL, okR = props(L, TYL), props(R, TYR)
    ins = [INL(STAR)] + [INR(num(n)) for n in range(nmax + 1)]
    eq = all(fbar(L, c) == fbar(R, c) for c in ins)
    good = all(fbar(h, num(n)) == ref(n) for n in range(nmax + 1)) if ref else None
    print('  %-34s fold in class: %s | h = reference: %s | both sides in class: %s %s | equation on 1+N (n<=%d): %s'
          % (name, ok, good, okL, okR, nmax, eq))
    return h, TYh


print('(1) PM algebras and their folds')
c0_, c1_, c2_ = INL(A_), INL(B_), INR(STAR)
check_algebra('(2, a, not): parity', TWO, A_, NOT, parity)
check_algebra('(2, a, const b)', TWO, A_, [(V('w', TWO), B_)], lambda n: A_ if n == 0 else B_)
check_algebra('(1, *, id)', ONE, STAR, [(V('w', ONE), V('w', ONE))], lambda n: STAR)
check_algebra('(3, c0, 3-cycle)', THREE, c0_, [(c0_, c1_), (c1_, c2_), (c2_, c0_)], lambda n: [c0_, c1_, c2_][n % 3])
check_algebra('(3, c0, 0->1->2->1)', THREE, c0_, [(c0_, c1_), (c1_, c2_), (c2_, c1_)],
              lambda n: c0_ if n == 0 else (c1_ if n % 2 == 1 else c2_))
check_algebra('(N, 0, ss): doubling', NAT, ZERO, [(x, S(x, 2))], lambda n: num(2 * n))
check_algebra('(N, 5, s): n + 5', NAT, num(5), SUCC, lambda n: num(n + 5))
check_algebra('(N, 7, pred): max(7 - n, 0)', NAT, num(7), PRED, lambda n: num(max(7 - n, 0)))
check_algebra('(N, 0, const 3)', NAT, ZERO, [(x, num(3))], lambda n: num(0 if n == 0 else 3))
check_algebra('(N x 2, (0,a), half)', NAT2, PAIR(ZERO, A_), HALF_STEP,
              lambda n: PAIR(num(n // 2), A_ if n % 2 == 0 else B_))
check_algebra('(N x N, (0,0), tri)', NN, PAIR(ZERO, ZERO), TRI_STEP,
              lambda n: PAIR(num(troot(n)), num(troot(n) * (troot(n) + 3) // 2 - n)))
check_algebra('(N x N, (0,0), diagonal)', NN, PAIR(ZERO, ZERO), CANTOR_STEP, None)
print('  (%.0fs)' % (time.time() - t0))

print()
print('(2) Lambek: [z, s] o u and u o [z, s] by execution (cut-union), on n <= 30')
ZSc, TYzs = compose(pm_arrow(U), {'i': NAT, 'o': ONEN}, pm_arrow(ZS), {'i': ONEN, 'o': NAT})
UZc, TYuz = compose(pm_arrow(ZS), {'i': ONEN, 'o': NAT}, pm_arrow(U), {'i': NAT, 'o': ONEN})
print('  [z,s] o u = id_N: %s;  u o [z,s] = id_{1+N}: %s'
      % (all(fbar(ZSc, num(n)) == num(n) for n in range(31)),
         all(fbar(UZc, c) == c for c in [INL(STAR)] + [INR(num(n)) for n in range(31)])))
pe1, _ = partial_exec(pm_arrow(U), pm_arrow(ZS), {'i': NAT, 'o': ONEN}, {'i': ONEN, 'o': NAT})
print('  partial execution of [z,s] o u:', cstr(pe1), '(eta-expanded identity)')

print()
print('(3) A fold whose step is recursive (frame extension): (N, 1, doubling)')
dbl, TYd = doubling()
h2, TYh2 = fold_rec(NAT, num(1), dbl, TYd)
print('  class:', props(h2, TYh2), '| stars', len(h2), '| h(n) = 2^n for n <= 10:',
      all(fbar(h2, num(n)) == num(2 ** n) for n in range(11)))
print('  ', cstr(h2))

print()
print('(4) Uniqueness: presentations of the parity fold, compared as functions on n <= 60')
pres = [('is-even (H)', ISEVEN), ('is-even x4', ISEVEN4), ('fold(2, a, not)', fold_parity()[0])]
for (n1, P1), (n2, P2) in [(pres[0], pres[1]), (pres[0], pres[2])]:
    print('  %s vs %s: equal functions: %s' % (n1, n2, all(fbar(P1, num(n)) == fbar(P2, num(n)) for n in range(61))))

print()
print('(5) Isomorphisms in M^rec that PM does not have')
yv, av, qv = V('y', NAT), V('a', NAT), V('q', NAT)
PLUS2 = [((+1, 'i', INL(yv)), (-1, 'k', PAIR(yv, ZERO))), ((+1, 'i', INR(yv)), (-1, 'k', PAIR(yv, num(1)))),
         ((+1, 'k', PAIR(ZERO, av)), (-1, 'o', av)), ((+1, 'k', PAIR(S(yv), av)), (-1, 'k', PAIR(yv, S(av, 2))))]
TYP2 = {'i': Sum(NAT, NAT), 'k': NN, 'o': NAT}
SPLIT2 = [((+1, 'i', yv), (-1, 'k', PAIR(yv, ZERO))), ((+1, 'k', PAIR(ZERO, qv)), (-1, 'o', INL(qv))),
          ((+1, 'k', PAIR(num(1), qv)), (-1, 'o', INR(qv))), ((+1, 'k', PAIR(S(yv, 2), qv)), (-1, 'k', PAIR(yv, S(qv))))]
TYS2 = {'i': NAT, 'k': NN, 'o': Sum(NAT, NAT)}
print('  N + N -> N (inl n -> 2n, inr n -> 2n+1): class %s;  N -> N + N: class %s'
      % (props(PLUS2, TYP2), props(SPLIT2, TYS2)))
print('    mutually inverse on n <= 60 and on inl/inr n <= 30: %s, %s'
      % (all(fbar(PLUS2, fbar(SPLIT2, num(n))) == num(n) for n in range(61)),
         all(fbar(SPLIT2, fbar(PLUS2, c)) == c for c in [INL(num(n)) for n in range(31)] + [INR(num(n)) for n in range(31)])))
m, n_, d, n0, c, c1, acc = (V(s, NAT) for s in ('m', 'n', 'd', 'n0', 'c', 'c1', 'acc'))
ENC = [((+1, 'i', PAIR(m, n_)), (-1, 'a', PAIR(PAIR(m, n_), n_))),
       ((+1, 'a', PAIR(PAIR(S(m), d), n0)), (-1, 'a', PAIR(PAIR(m, S(d)), n0))),
       ((+1, 'a', PAIR(PAIR(ZERO, d), n0)), (-1, 'b', PAIR(PAIR(d, d), PAIR(ZERO, n0)))),
       ((+1, 'b', PAIR(PAIR(c, S(c1)), PAIR(acc, n0))), (-1, 'b', PAIR(PAIR(c, c1), PAIR(S(acc), n0)))),
       ((+1, 'b', PAIR(PAIR(S(c), ZERO), PAIR(acc, n0))), (-1, 'b', PAIR(PAIR(c, c), PAIR(acc, n0)))),
       ((+1, 'b', PAIR(PAIR(ZERO, ZERO), PAIR(acc, n0))), (-1, 'e', PAIR(acc, n0))),
       ((+1, 'e', PAIR(acc, S(n0))), (-1, 'e', PAIR(S(acc), n0))),
       ((+1, 'e', PAIR(acc, ZERO)), (-1, 'o', acc))]
TYE = {'i': NN, 'a': Prod(NN, NAT), 'b': Prod(NN, NN), 'e': NN, 'o': NAT}
DEC, TYD = cantor_dec()
print('  N x N -> N (Cantor enc, T(m+n) + n): class %s;  N -> N x N (diagonal fold): class %s'
      % (props(ENC, TYE), props(DEC, TYD)))
print('    enc(m, n) = T(m+n) + n on m, n < 10: %s' %
      all(nat_of(fbar(ENC, PAIR(num(a_), num(b_)))) == (a_ + b_) * (a_ + b_ + 1) // 2 + b_
          for a_ in range(10) for b_ in range(10)))
print('    mutually inverse: enc(dec(k)) = k on k <= 80: %s;  dec(enc(m, n)) = (m, n) on m, n < 9: %s'
      % (all(fbar(ENC, fbar(DEC, num(k))) == num(k) for k in range(81)),
         all(fbar(DEC, fbar(ENC, PAIR(num(a_), num(b_)))) == PAIR(num(a_), num(b_)) for a_ in range(9) for b_ in range(9))))
print('  (%.0fs)' % (time.time() - t0))
