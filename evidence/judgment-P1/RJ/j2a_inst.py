"""J2 (a): H's per-closed-instance pole inst. Evidence only.
(1) H's eta-id campaign at B (agentH/h6_eta.py, its test set rebuilt verbatim): how many of the
    9,877 tests do id_B and eta_B pass under inst (non-vacuity), and the separations; on H's own
    rc.py (copy ex/rc_H.py) and, for every test, on E1 = vh with B translated to 1+1 (TFa's
    verdict-preserving translation), grounding the test's producer variables myself.
(2) Conservativity at N: T_fix = [-i(x), +o(x)] + [] at {i : N, o : N} against the PM arrow
    g = [0 -> 1 | 1 -> 0 | s(s(x)) -> s(s(s(x)))] (a 2-cycle, no fixed point): P_sh against T_fix,
    and inst = P_sh against every closed instance [-i(c), +o(c)] + [], on E1 and E2 (iklib.both).
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ex'))
import rjlib  # noqa: E402
from rjlib import ray, num, S, var, A_, B_, Z, NAT, TWO  # noqa: E402
import rc_H as rc  # noqa: E402

T0 = time.time()
a_, b_ = rc.hat('a'), rc.hat('b')


def R(sign, site, t):
    return ('s', sign, site, t)


TB = {'i': 'B', 'o': 'B'}
idB = rc.Mem([[R(+1, 'i', rc.V('B_x')), R(-1, 'o', rc.V('B_x'))]])
etaB = rc.Mem([[R(+1, 'i', a_), R(-1, 'o', a_)], [R(+1, 'i', b_), R(-1, 'o', b_)]])
pays = [a_, b_, rc.V('B_u'), rc.V('B_w')]
pool = [R(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in pays]
stars1 = [[r] for r in pool]
stars2 = [list(c) for c in itertools.combinations(pool, 2)]
allstars = stars1 + stars2
random.seed(29)
tests = [[]] + [[s] for s in allstars] + [list(c) for c in itertools.combinations(allstars, 2)]
tests += [list(c) for c in itertools.combinations(stars1, 3)]


def ground_instances(T, TY, depth=3):        # H's definition, verbatim
    vs = sorted({v for st in T for r in st if r[0] == 's' and r[2] in TY and r[1] == -1
                 for v in rc.term_vars(r[3])}, key=repr)
    doms = [rc.ground_values(rc.sort_of(v), depth) for v in vs]
    for vals in itertools.product(*doms):
        m = dict(zip(vs, vals))
        yield [rc.subst_star(st, m) for st in T]


def pole_inst(member, T, TY):
    return all(rc.pole_sh(member + Ti, TY) for Ti in ground_instances(T, TY))


def to_vh_term(t):
    if t[0] == 'v':
        return var(t[1] if isinstance(t[1], str) else repr(t[1]), TWO)
    return {'^a': A_, '^b': B_}[t[1]]


def to_vh(X):
    return [[('ray', r[1], r[2], to_vh_term(r[3])) for r in st] for st in X]


TBv = {'i': TWO, 'o': TWO}
idBv, etaBv = to_vh(idB), to_vh(etaB)


def vh_inst(M, T):
    vs = sorted({v for st in T for r in st if r[1] == -1 for v in rjlib.iklib.tvars(r[3])})
    for vals in itertools.product((A_, B_), repeat=len(vs)):
        Ti = rjlib.subst_test(T, dict(zip(vs, vals)))
        if not rjlib.vh.verdict(M, Ti, TBv, 8):
            return False
    return True


cnt = {'rc_id': 0, 'rc_eta': 0, 'rc_sep': 0, 'vh_id': 0, 'vh_eta': 0, 'vh_sep': 0, 'disagree': 0,
       'sh_id': 0}
for T in tests:
    i1, e1 = pole_inst(idB, T, TB), pole_inst(etaB, T, TB)
    cnt['rc_id'] += i1
    cnt['rc_eta'] += e1
    cnt['rc_sep'] += (i1 != e1)
    cnt['sh_id'] += rc.pole_sh(idB + T, TB)
    Tv = to_vh(T)
    i2, e2 = vh_inst(idBv, Tv), vh_inst(etaBv, Tv)
    cnt['vh_id'] += i2
    cnt['vh_eta'] += e2
    cnt['vh_sep'] += (i2 != e2)
    cnt['disagree'] += (i1 != i2) + (e1 != e2)
print('(1) H\'s eta-id campaign at B, %d tests (H: "0 of 9877 tests separate")' % len(tests))
print('    rc (H\'s executor): id_B passes %d under inst (and %d under P_sh), eta_B passes %d; '
      'separating tests: %d' % (cnt['rc_id'], cnt['sh_id'], cnt['rc_eta'], cnt['rc_sep']))
print('    E1 (vh, B as 1+1, my grounding): id_B passes %d, eta_B passes %d; separating: %d' % (
    cnt['vh_id'], cnt['vh_eta'], cnt['vh_sep']))
print('    inst verdicts differing between rc and E1: %d' % cnt['disagree'])

print('(2) T_fix at {i : N, o : N} against g = [0->1 | 1->0 | ss x -> sss x] (no fixed point)')
xg = var('xg', NAT)
g = [[ray(+1, 'i', Z), ray(-1, 'o', num(1))], [ray(+1, 'i', num(1)), ray(-1, 'o', Z)],
     [ray(+1, 'i', S(xg, 2)), ray(-1, 'o', S(xg, 3))]]
succ = [[ray(+1, 'i', xg), ray(-1, 'o', S(xg))]]
idN = [[ray(+1, 'i', xg), ray(-1, 'o', xg)]]
TYN = {'i': NAT, 'o': NAT}
xt = var('xt', NAT)
TFIX = [[ray(-1, 'i', xt), ray(+1, 'o', xt)], []]
for nm, M in (('g (2-cycle)', g), ('succ', succ), ('id', idN)):
    psh = rjlib.iklib.both(M, TFIX, TYN, VB=10, K=3)
    inst = [rjlib.iklib.both(M, [[ray(-1, 'i', num(c)), ray(+1, 'o', num(c))], []], TYN, VB=10,
                             K=3) for c in range(8)]
    print('    %-12s P_sh vs T_fix: E1 %s, E2 %s | inst instances c=0..7: E1 %s; E2 %s' % (
        nm, psh[0], psh[1], ''.join('P' if r[0] == 'pass' else ('F' if r[0] == 'fail' else '?')
                                    for r in inst),
        ''.join('P' if r[1] in ('pass', 'inexact-pass') else 'F' for r in inst)))
print('    (E2 "inexact-pass" = no solvable cover with <= 3 sheets; counted as P in the E2 column)')
print('time %.1fs' % (time.time() - T0))
