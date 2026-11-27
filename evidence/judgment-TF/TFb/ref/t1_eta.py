"""VH t1: Theorem eta-ref (H section 1.8). Part A: counterexamples to the statement as written
("refining ANY star at a case-typed guard"). Part B: campaigns on admissible-shaped stars, over
random typed tests (with splits, cyclic skeletons, member-sign rays, mixed R00 sites, deep N
refinements, several consumers). Evidence only; bounds printed."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, hat, ZERO, suc, num, ray, cstr, verdict, refine, L, Rr, dot, Fn  # noqa: E402

a_, b_ = hat('a'), hat('b')
print('== A. counterexamples to eta-ref for general stars ==')
# A1: a star with + rays at two case-typed sites
TY = {'d1': 'B', 'd2': 'B'}
u = Var('u', 'B')
sig = [ray(+1, 'd1', u), ray(+1, 'd2', u)]
Phi = [sig]
Phi2 = refine(sig, 'u', [a_, b_])
T = [[ray(-1, 'd1', a_)], [ray(-1, 'd2', a_)]]
print('A1 Phi =', cstr(Phi), ' Phi\' =', cstr(Phi2), ' T =', cstr(T))
print('   Phi  :', verdict(Phi, T, TY, detail=True))
print('   Phi\' :', verdict(Phi2, T, TY, detail=True))
v = Var('v', 'B')
sig = [ray(+1, 'd1', u), ray(+1, 'd2', v)]
Phi2 = refine(sig, 'u', [a_, b_])
T = [[ray(-1, 'd1', a_)], [ray(-1, 'd2', b_)]]
print('A1b Phi =', cstr([sig]), ' Phi\' =', cstr(Phi2), ' T =', cstr(T))
print('   Phi  :', verdict([sig], T, TY, detail=True))
print('   Phi\' :', verdict(Phi2, T, TY, detail=True))
# A2: two rays of sigma at one R00 site with one sign, non-unifiable payloads
TY = {'i': 'B'}
sig = [ray(+1, 'i', u), ray(-1, 'y', L), ray(-1, 'y', Rr)]
Phi2 = refine(sig, 'u', [a_, b_])
T = [[ray(-1, 'i', a_)], [ray(+1, 'y', L)], [ray(+1, 'y', Rr)]]
print('A2 Phi =', cstr([sig]), ' Phi\' =', cstr(Phi2), ' T =', cstr(T))
print('   Phi  :', verdict([sig], T, TY, detail=True))
print('   Phi\' :', verdict(Phi2, T, TY, detail=True))
# A3: an untyped (ill-sorted) sigma becomes typed after refinement (direction Phi' -> Phi)
sig = [ray(+1, 'i', u), ray(-1, 'y', Var('u', 'B'))]
Phi2 = refine(sig, 'u', [a_, b_])
T = [[ray(-1, 'i', a_)], [ray(+1, 'y', Var('q', None))]]
print('A3 Phi =', cstr([sig]), ' Phi\' =', cstr(Phi2), ' T =', cstr(T))
print('   Phi  :', verdict([sig], T, TY, detail=True))
print('   Phi\' :', verdict(Phi2, T, TY, detail=True))

print()
print('== B. campaigns on admissible-shaped stars (expect 0 separations) ==')


def pool(ty, sfx):
    if ty == 'B':
        return [a_, b_, Var('u' + sfx, 'B'), Var('v' + sfx, 'B')]
    if ty == 'E':
        return [hat('x'), hat('y'), hat('z'), Var('u' + sfx, 'E'), Var('v' + sfx, 'E')]
    if ty == 'N':
        n, m = Var('n' + sfx, 'N'), Var('m' + sfx, 'N')
        return [ZERO, num(1), num(2), n, suc(n), suc(suc(n)), m, suc(m)]
    x, y = Var('x' + sfx), Var('y' + sfx)
    return [L, Rr, x, y, dot(L, x), dot(Rr, y)]


def rand_test(sites, rng, max_stars=4, max_rays=3, p_member_sign=0.12):
    """sites: dict site -> (member sign, type or None)."""
    T = []
    for k in range(rng.randint(0, max_stars)):
        st = []
        for _ in range(rng.randint(1, max_rays)):
            s = rng.choice(sorted(sites))
            ms, ty = sites[s]
            sign = ms if rng.random() < p_member_sign else -ms
            st.append(ray(sign, s, rng.choice(pool(ty, str(k)))))
        T.append(st)
    if rng.random() < 0.05:
        T.append([])
    return T


def campaign(name, Phi, Phi2, sites, n, seed, VB=8):
    rng = random.Random(seed)
    TY = {s: t for s, (_, t) in sites.items() if t}
    sep = []
    npass = 0
    nov = 0
    t0 = time.time()
    for _ in range(n):
        T = rand_test(sites, rng)
        r1, i1 = verdict(Phi, T, TY, VB, detail=True)
        r2, i2 = verdict(Phi2, T, TY, VB, detail=True)
        npass += r1
        nov += bool(i1.get('overflow')) or bool(i2.get('overflow'))
        if r1 != r2:
            sep.append((T, r1, i1, r2, i2))
    print('%-44s %5d tests, %4d passed by Phi, %3d with overflow, %d separate  (%.0fs)'
          % (name, n, npass, nov, len(sep), time.time() - t0))
    for T, r1, i1, r2, i2 in sep[:3]:
        print('    SEPARATING', cstr(T), r1, i1, r2, i2)
    return sep


x = Var('x', 'B')
idB = [[ray(+1, 'i', x), ray(-1, 'o', x)]]
etaB = refine(idB[0], 'x', [a_, b_])
SB = {'i': (+1, 'B'), 'o': (-1, 'B')}
campaign('id_B vs eta_B', idB, etaB, SB, 3000, 1)
epsB = [[ray(+1, 'i', x)]]
campaign('eps_B vs its split', epsB, refine(epsB[0], 'x', [a_, b_]), {'i': (+1, 'B')}, 800, 2)
# several consumers: delta_B
dB = [[ray(+1, 'i', x), ray(-1, 'a', x), ray(-1, 'b', x)]]
campaign('delta_B vs its split', dB, refine(dB[0], 'x', [a_, b_]),
         {'i': (+1, 'B'), 'a': (-1, 'B'), 'b': (-1, 'B')}, 2000, 3)
# E with p
e = Var('e', 'E')
idE = [[ray(+1, 'i', e), ray(-1, 'o', e)]]
campaign('id_E vs split_E', idE, refine(idE[0], 'e', [hat('x'), hat('y'), hat('z')]),
         {'i': (+1, 'E'), 'o': (-1, 'E')}, 1500, 4)
# N: deep refinements
n = Var('n', 'N')
m = Var('m', 'N')
idN = [[ray(+1, 'p', n), ray(-1, 'o', n)]]
SN = {'p': (+1, 'N'), 'o': (-1, 'N')}
campaign('id_N vs eta_N (depth 1)', idN, refine(idN[0], 'n', [ZERO, suc(m)]), SN, 1500, 5)
campaign('id_N vs depth-3 refinement', idN, refine(idN[0], 'n', [ZERO, num(1), num(2), num(3, m)]), SN, 1500, 6)
pred = [[ray(+1, 'p', ZERO), ray(-1, 'o', ZERO)], [ray(+1, 'p', suc(n)), ray(-1, 'o', n)]]
predr = [pred[0]] + refine(pred[1], 'n', [ZERO, num(1), num(2, m)])
campaign('pred vs pred refined at s(x), depth 2', pred, predr, SN, 1500, 7)
succ = [[ray(+1, 'p', n), ray(-1, 'o', suc(n))]]
campaign('succ vs succ refined', succ, refine(succ[0], 'n', [ZERO, suc(m)]), SN, 1000, 8)
# mixed placements: B with an R00 literal Y beside it
xr = Var('xr')
idBY = [[ray(+1, 'i', x), ray(-1, 'o', x)], [ray(+1, 'qi', xr), ray(-1, 'qo', xr)]]
etaBY = etaB + [idBY[1]]
SM = {'i': (+1, 'B'), 'o': (-1, 'B'), 'qi': (+1, None), 'qo': (-1, None)}
campaign('id_B par id_Y vs eta_B par id_Y', idBY, etaBY, SM, 2000, 9)
# an R00 output attached to the case-typed input, with a constant, and with a fresh R00 variable
mix1 = [[ray(+1, 'i', x), ray(-1, 'o', x), ray(-1, 'qo', L)], [ray(+1, 'qi', xr)]]
campaign('[+i(x),-o(x),-qo(l)]+[+qi] refined', mix1, refine(mix1[0], 'x', [a_, b_]) + [mix1[1]], SM, 2000, 10)
mix2 = [[ray(+1, 'i', x), ray(-1, 'o', x), ray(-1, 'qo', Var('f'))], [ray(+1, 'qi', xr)]]
campaign('[+i(x),-o(x),-qo(fresh)]+[+qi] refined', mix2, refine(mix2[0], 'x', [a_, b_]) + [mix2[1]], SM, 2000, 11)
# a two-block member B par B -> B par B where one block is already a split
two = [[ray(+1, 'i1', a_), ray(-1, 'o1', b_)], [ray(+1, 'i1', b_), ray(-1, 'o1', a_)],
       [ray(+1, 'i2', x), ray(-1, 'o2', x)]]
S2 = {'i1': (+1, 'B'), 'o1': (-1, 'B'), 'i2': (+1, 'B'), 'o2': (-1, 'B')}
campaign('not par id_B vs not par eta_B', two, two[:2] + refine(two[2], 'x', [a_, b_]), S2, 2000, 12)
