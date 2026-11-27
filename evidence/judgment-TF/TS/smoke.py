"""Smoke test of tsgen.py (development only)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tsgen import *  # noqa: E402,F401,F403

p = family_p()
print(astr(p), admissible(p), exhaustive(p), fun(p))
print('in_T', in_T(INL(STAR), B), in_T(INL(INL(STAR)), E), in_T(INL(STAR), E), in_T(fv(AA), AA))
idE = ident(E)
c, n, fr = compose(p, idE)
print('p o id_E', astr(c), n, fr, eq_ps(c, p))
c2, n2, fr2 = compose(ident(B), p)
print('id_B o p', astr(c2), n2, eq_ps(c2, p))
bw = branchwise(p, idE)
print('branchwise p o id', astr(bw), eq_ps(bw, c))
# verdicts
T1 = [tpoint(INL(INL(STAR))), tcons(A_PT)]
T2 = [tpoint(INL(INL(STAR))), tcons(B_PT)]
print('probe pass', verdict(p, T1), 'probe fail', verdict(p, T2))
x = fv(E, 'g')
print('generic eps', verdict(p, [tpoint(x), tcons(fv(B, 'w'))]))
print('generic split', verdict(p, [tpoint(x), tcons(A_PT), tcons(B_PT)]))
print('blank', verdict(p, [tpoint(INL(INL(STAR))), tcons(B_PT), []]))
# id_1 vs const *
i1 = ident(ONE)
k1 = arr(ONE, ONE, [(fv(ONE, 'x'), STAR)])
print('id_1', astr(i1), verdict(i1, [tpoint(fv(ONE, 'g')), tcons(fv(ONE, 'w'))]))
print('const *', astr(k1), verdict(k1, [tpoint(fv(ONE, 'g')), tcons(fv(ONE, 'w'))]))
PB = pullback(ident(B), p)
print('P_id =', tystr(PB['P']), astr(PB['pi1']), '|', astr(PB['pi2']))
PB = pullback(const(B, B, A_PT), p)
print('P_consta =', tystr(PB['P']), astr(PB['pi1']), '|', astr(PB['pi2']))
print(len(exhaustive_pattern_splits(B)), [[tstr(t) for t in f] for f in exhaustive_pattern_splits(B)])
