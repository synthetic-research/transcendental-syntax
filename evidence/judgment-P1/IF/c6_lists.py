"""IF c6: lists over 2, L2 = mu X. 1 + 2 x X (constructors nil, cons), at L = {l}, on executors A and B.
phi_L(X) = ({nil} u cons(T_2, X))^perpperp, with T_2 = {a, b, x : 2}. Bounded (printed). Expected
values come from Theorem 2's formula, evaluated semantically (ifsem), since L2 has no shared
variable of an infinite sort (hand: exactness criterion):
 (a) phi_L^n(empty), n <= 3: the closed-spine terms of length < n, correlated ones included
     (x:x:[] enters at n = 3), and no open-ended spine;
 (b) the closed lists of length <= 4 (deeper than every guard): their biorthogonal contains every
     candidate, the open-ended spines w, a:w, x:x:w included: the closure adds the partial lists;
 (c) the chain from {w}: phi_L^n({w}), n <= 2, contains w and grows to every candidate."""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx      # noqa: E402
import ifsem   # noqa: E402
from nx import var, point, test, nil, cons, A_, B_  # noqa: E402

T0 = time.time()
L2, TWO = 'L2', ('+', '1', '1')
TY = {'l': L2}
W = 10
cnt = itertools.count()


def X2():
    return var('x%d' % next(cnt), TWO)


def lists(n):
    out = [nil()]
    cur = [nil()]
    for _ in range(n):
        cur = [cons(c, l) for c in (A_, B_) for l in cur]
        out += cur
    return out


x, w = var('x', TWO), var('w', L2)
CAND = [nil(), cons(A_, nil()), cons(B_, nil()), cons(x, nil()), cons(A_, cons(A_, nil())),
        cons(A_, cons(B_, nil())), cons(x, cons(x, nil())), cons(x, cons(B_, nil())), w,
        cons(A_, w), cons(B_, w), cons(x, w), cons(A_, cons(B_, w)), cons(x, cons(x, w))]
closed2 = lists(2)
F = [((), 0)]
for m in range(1, 4):
    for G in itertools.combinations(closed2, m):
        F += [(G, 0), (G, 1)]
for c in lists(3)[len(closed2):]:
    F += [((c,), 1)]
u = var('u', L2)
for g in [u, cons(A_, u), cons(B_, u), cons(var('c', TWO), cons(var('c', TWO), u))]:
    F += [((g,), 0), ((g,), 1)]
print('== bounds: VB = 10; F: %d tests (<= 3 closed guards of length <= 2, single closed guards of '
      'length 3 with a blank star, 4 pattern guards); %d candidates; window: lists of length < %d'
      % (len(F), len(CAND), W // 2))


def biorth(X, fn):
    perp = [(G, k) for (G, k) in F if all(fn(point(t), test(G, k), TY)[0] == 'pass' for t in X)]
    return [c for c in CAND if all(fn(point(c), test(G, k), TY)[0] == 'pass' for (G, k) in perp)]


def formula(X):
    ins = [ifsem.inst(t, L2, W) for t in X]
    U = frozenset().union(*ins)
    return [t for t in CAND if ifsem.inst(t, L2, W) <= U and
            any(i <= ifsem.inst(t, L2, W) for i in ins)]


def gen(X):
    return [nil()] + [cons(c, t) for t in X for c in (A_, B_, X2())]


def sh(ts):
    return sorted(nx.show(t) for t in ts)


for e, fn in [('A', nx.verdictA), ('B', nx.verdictB)]:
    print('---- executor %s' % e)
    X = []
    for n in range(4):
        got = biorth(X, fn) if X else []
        exp = formula(X) if X else []
        print('(a) phi_L^%d(empty) = %s %s' % (n, sh(got), 'OK' if sh(got) == sh(exp) else
                                                'MISMATCH (formula %s)' % sh(exp)))
        X = gen(got)
    got = biorth(lists(4), fn)
    print('(b) (closed lists of length <= 4)^perpperp: %d of %d candidates; all: %s' % (
        len(got), len(CAND), sh(got) == sh(CAND)))
    X = [w]
    for n in range(3):
        got = biorth(X, fn)
        exp = formula(X)
        print('(c) phi_L^%d({w}) = %s %s' % (n, sh(got), 'OK' if sh(got) == sh(exp) else
                                              'MISMATCH (formula %s)' % sh(exp)))
        X = gen(got)
print('elapsed %.0f s' % (time.time() - T0))

# (d) Version 2 addition. In version 1 (output kept as out/c6_lists_v1.out) the n = 2 step of (c)
# gave four extra closed lists, a bound artefact: excluding them needs transversals with more than
# 3 guards and guards of length 3. Here, for each extra t, the test Y_t = (every closed list of
# length <= 3 outside [[t]], k = 0) must be passed by every member of the generator of
# phi_L^2({w}) and failed by t, on both executors. That is the separation Theorem 2 predicts.
print('(d) targeted separations for the n = 2 step of (c):')
for e, fn in [('A', nx.verdictA), ('B', nx.verdictB)]:
    phi1 = biorth(gen(biorth([w], fn)), fn)       # phi_L^1({w})
    gen2 = gen(phi1)                               # the generator of phi_L^2({w})
    exp = formula(gen2)
    got = biorth(gen2, fn)
    extra = [t for t in got if nx.show(t) not in {nx.show(s) for s in exp}]
    for t in extra:
        it = ifsem.inst(t, L2, W)
        Y = [c for c in lists(3) if not ifsem.is_inst(c, t)]
        members_pass = all(fn(point(m), test(Y, 0), TY)[0] == 'pass' for m in gen2)
        t_fails = fn(point(t), test(Y, 0), TY)[0] != 'pass'
        print('   executor %s: t = %-8s |Y_t| = %2d; every generator member passes: %s; t fails: %s'
              % (e, nx.show(t), len(Y), members_pass, t_fails))
print('elapsed %.0f s' % (time.time() - T0))
