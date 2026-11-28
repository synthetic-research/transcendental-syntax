"""v11: Lemma B with non-linear refinements; TS's correlated mediator example (const a, cone
(id_B, inl_E)); the beta laws by batteries for random (non-full-split) cones."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403
from v3_lib import rand_arrow  # noqa: E402

t0 = time.time()
rng = random.Random(1111)
p = p_family()


def rt(dom, cod, n, seed):
    r = random.Random(seed)
    pin = all_points(dom) + closed(dom)
    pout = all_points(cod) + closed(cod)
    return [fresh_copy(random_test(r, dom, cod, pin, pout, exhaustive_splits(cod, 25))) for _ in range(n)]


def show(name, A1, A2, n, seed):
    tests = sequent_tests(A1[0], A1[1], all_points(A1[0])[:25], cons_cap=8) + rt(A1[0], A1[1], n, seed)
    r = battery(A1, A2, tests)
    print('   %-60s %4d tests, separating %d, passes %d / %d, overflow %d %s' %
          (name, r['n'], r['sep'], r['pass1'], r['pass2'], r['overflow'], r['ex'][:1]))


print('Lemma B with non-linear refinement families (BxB)')
x, yv = var(B, 'x'), var(B, 'y')
n = var(B, 'n')
idBB = ident(BB)
nl = arrow(BB, BB, [(pair(n, n), pair(n, n)), (pair(a, b), pair(a, b)), (pair(b, a), pair(b, a))])
show('id_BxB vs non-linear split', idBB, nl, 300, 1)
pi1 = arrow(BB, B, [(pair(x, yv), x)])
m2 = var(B, 'm')
pi1nl = arrow(BB, B, [(pair(m2, m2), m2), (pair(a, b), a), (pair(b, a), b)])
show('pi1 vs non-linear presentation', pi1, pi1nl, 300, 2)

print('TS\'s example: sigma = const a (one rule), stage B, cone (id_B, inl_E)')
PB = pullback(const(B, B, a), p)
xx = var(B, 'x')
inlE = arrow(B, E, [(xx, inl(xx))])
m = mediator(ident(B), inlE, PB)
print('   executed mediator m =', astr(m))
show('pi1 o m vs id_B', compose(PB['pi1'], m)[0], ident(B), 300, 3)
show('pi2 o m vs inl_E', compose(PB['pi2'], m)[0], inlE, 300, 4)

print('beta for random (non-full-split) cones, by batteries (Lemma B / D)')
LIST = [const(B, B, a), ident(B), p_family(), arrow(BB, B, [(pair(n, n), a), (pair(a, b), b), (pair(b, a), b)])]
done = 0
while done < 12:
    s = rng.choice(LIST)
    PBs = pullback(s, p)
    Th = rng.choice([B, E, BB])
    tau = rand_arrow(rng, Th, s[0])
    u = rand_arrow(rng, Th, E)
    if fn(compose(s, tau)[0]) != fn(compose(p, u)[0]):
        continue
    done += 1
    m = mediator(tau, u, PBs)
    b1, b2 = compose(PBs['pi1'], m)[0], compose(PBs['pi2'], m)[0]
    print('   cone %d: tau %s ; u %s ; beta ~ps: %s, %s' % (done, astr(tau), astr(u), eq_ps(b1, tau), eq_ps(b2, u)))
    show('     pi1 o m vs tau', b1, tau, 60, 10 + done)
    show('     pi2 o m vs u', b2, u, 60, 30 + done)
print('v11 done in %.1fs' % (time.time() - t0))
