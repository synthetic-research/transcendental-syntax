# vj_extra.py -- follow-ups: (1) J3.1 over a two-leaf stage; (2) the attachment artefact for
# !: E -> U (J6.1, the dependency gate); (3) pred's mediators in C_fto; (4) J7.1 naturality.
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vjlib import *
from vj_pullbacks_lib import universal, pb_finite_gen, pb_N_pred, mediator_N_pred

random.seed(7)
def nm(G):
    names = {1: 'U', 2: 'B', 3: 'E'}
    return ' par '.join(names.get(A[1], 'P%d' % A[1]) if isF(A) else 'N' for A in G)

print('== (1) J3.1 over the two-leaf stage Delta = B par U, sigma = const a on leaf 0 (n_sigma = 4)')
Delta = (B, U)
s = ((0,), (('fun', (0, 0)),))
# single-leaf candidates F_n, n <= 6, with all commuting legs
best = 0; ncand = 0
for n in range(1, 7):
    P = (Fn(n),)
    for a in homs(P, Delta):
        sa = comp(s, a)
        for b in homs(P, (E,)):
            if sa != comp(p_arr, b):
                continue
            ncand += 1
            st = universal(P, a, b, s, p_arr, Delta, (E,), [(U,), (U, U)], {})
            if st['none'] == 0 and st['many'] == 0:
                best += 1
print('  single-leaf candidates F_1..F_6: %d commuting squares, universal at stages U and U par U: %d' % (ncand, best))
P, a, b = pb_finite_gen(Delta, s, P_MAP, 3)
st = universal(P, a, b, s, p_arr, Delta, (E,), [(U,), (B,), (U, U), (U, B), (B, B), (N,)], dict(K=2, V=2, D=2))
print('  the two-leaf object %s with legs (pr1 beta, id_U) and pr2 beta: %s' % (nm(P), st))
# a cone from U par U whose Delta-leg has its two components on different leaves
tau = ((0, 1), (('fun', (0,)), ('fun', (0,))))
u = ((0,), (('fun', (0,)),))
print('  e.g. the cone tau = (const a on leaf 0, id_U on leaf 1), u = const x on leaf 0 commutes: %s' % (comp(s, tau) == comp(p_arr, u)))

print('== (2) the family of !: E -> U (a single rule, constant output u-hat)')
bang = ('fun', (0, 0, 0)); bang_arr = ((0,), (bang,))
nsig = 0; nuniv = 0
for Dl in [(U,), (B,), (E,), (U, B), (B, B), (B, U)]:
    for sg in homs(Dl, (U,)):
        P, a, b = pb_finite_gen(Dl, sg, bang, 3)
        stt = universal(P, a, b, sg, bang_arr, Dl, (E,), [(U,), (B,), (U, U), (U, B), (N,)], dict(K=2, V=2, D=2))
        nsig += 1
        nuniv += (stt['none'] == 0 and stt['many'] == 0 and comp(sg, a) == comp(bang_arr, b))
print('  comprehension: pullbacks along all %d sigma out of U, B, E, UparB, BparB, BparU: universal %d' % (nsig, nuniv))
stage = (U, B)
sigs = homs(stage, (U,))
objs = []
for Th in [(U,), (B,), (U, B), (U, U)]:
    for t in homs(Th, stage):
        objs.append((Th, t))
for sg in sigs:
    sizes = []
    for Th, t in objs:
        st2 = comp(sg, t)
        sizes.append(sum(1 for uu in homs(Th, (E,)) if comp(bang_arr, uu) == st2))
    term = [i for i, (Th, t) in enumerate(objs) if Th == stage and t == idarrow(stage)][0]
    print('  F_sigma for sigma attached at leaf %d of U par B, on C_c/(U par B): at the terminal object %d; sizes %s' % (sg[0][0], sizes[term], sizes[:12]))
print('  so two substitutions at the one stage U par B have inhabited, inequivalent fibre presheaves (3 vs 9),')
print('  although ! is a single rule with no case analysis.  At single-leaf stages there is only one')
print('  substitution into U, and the fibre is |E|^|Delta| = 3, 9, 27 at U, B, E:',
      [sum(1 for uu in homs((X,), (E,)) if comp(bang_arr, uu) == homs((X,), (U,))[0]) for X in [U, B, E]])
# the projection U par E -> U, the "constant family E over U" as R00 would display it
pr = proj((U, E), 0)
for sg in sigs:
    cnt = sum(1 for uu in homs(stage, (U, E)) if comp(pr, uu) == sg)
    print('  for comparison, the product projection pi_1: U par E -> U over sigma at leaf %d: %d sections = |Hom(U par B, E)| = %d' % (sg[0][0], cnt, len(homs(stage, (E,)))))

print('== (3) pred along fto sigma: mediators of fto cones are fto')
bad = 0; ncone = 0
sigsP = [ident(N), SUCC, PRED, mk_pat(2, (1, 0), ('s', -1)), mk_pat(3, (0, 3, 0), ('s', -2))]
for sg in sigsP:
    A1, B1, binv, z, M0 = pb_N_pred(sg)
    med = mediator_N_pred(binv, z, M0)
    sa = ((0,), (sg,))
    for Th in [(U,), (B,), (N,), (U, N), (N, N)]:
        for t in homs(Th, (N,), K=2, V=4, D=3):
            if not finite_to_one(t):
                continue
            for uu in homs(Th, (N,), K=2, V=5, D=3):
                if comp(sa, t) == comp(pred_arr, uu):
                    ncone += 1
                    m = med(Th, t, uu)
                    if not (finite_to_one(uu) and finite_to_one(m)):
                        bad += 1
print('  %d fto cones (stages U, B, N, UparN, NparN; depth<=2), sections or mediators not fto: %d' % (ncone, bad))

print('== (4) J7.1: strict reindexing and naturality of the comprehension bijection')
objs4 = [(U,), (B,), (E,), (U, B), (B, B), (B, E)]
H4 = {(G, D): homs(G, D) for G in objs4 for D in objs4}
fails = 0
for _ in range(3000):
    G, D, T, W = (random.choice(objs4) for _ in range(4))
    f = random.choice(H4[(G, D)]); g = random.choice(H4[(D, T)]); h = random.choice(H4[(T, W)])
    if comp(h, comp(g, f)) != comp(comp(h, g), f):
        fails += 1
    if comp(f, idarrow(G)) != f or comp(idarrow(D), f) != f:
        fails += 1
print('  associativity and units on 3000 random triples over %s: failures %d' % ([nm(o) for o in objs4], fails))
nat = 0; natfail = 0
for Dl in [(B,), (E,), (B, B), (U, B)]:
    for sg in homs(Dl, (B,)):
        P, a, b = pb_finite_gen(Dl, sg, P_MAP, 3)
        for _ in range(40):
            Th = random.choice(objs4); Th2 = random.choice(objs4)
            m = random.choice(homs(Th, P)); rho = random.choice(homs(Th2, Th))
            # the bijection m |-> (a o m, b o m) commutes with reindexing along rho
            lhs = (comp(a, comp(m, rho)), comp(b, comp(m, rho)))
            rhs = (comp(comp(a, m), rho), comp(comp(b, m), rho))
            nat += 1
            natfail += (lhs != rhs) or (comp(sg, lhs[0]) != comp(p_arr, lhs[1]))
print('  naturality of Hom(Theta, Delta.sigma) -> {(tau, u): p o u = sigma o tau} in Theta: %d checks, failures %d' % (nat, natfail))
