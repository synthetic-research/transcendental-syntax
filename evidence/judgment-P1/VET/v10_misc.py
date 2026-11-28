"""VET: side checks.
(1) Ex0_sl (labelled, GC's) on members out of 0 whose cut union leaves U_c^nd: undefined, while plain
    Ex0 is defined;
(2) the role of the constants in my repaired statement: points out of 0 satisfy (B2) with id_B and the
    identity law, and fail only the constants' condition;
(3) the family p's membership against R00's sequent tests (my representatives)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R, tests_q, b2_left, points_p  # noqa: E402

# (1)
e = [(R(-1, 'q', A_),), (R(-1, 'q', B_),)]
print('(1) e = %s, a member of |- 0^bot, 2: alone %s' % (vx.cstr(e), vx.verdict(e, [], {'p': ZERO, 'q': TWO})))
try:
    r, _ = vx.compose(vx.ident(TWO), e, ZERO, TWO, TWO, mode='conceal', label='multi')
    print('    Ex0_sl: %s' % vx.cstr(vx.stars(r)))
except vx.Undefined as ex:
    print('    Ex0_sl: undefined (%s)' % ex)
r, _ = vx.compose(vx.ident(TWO), e, ZERO, TWO, TWO, mode='conceal')
print('    plain Ex0: %s' % vx.cstr(vx.stars(r)))

# (2)
for name, e in [('[-q(a)]', [(R(-1, 'q', A_),)]), ('[-q(x)] + []', [(R(-1, 'q', V('x', TWO)),), ()]),
                ('[-q(x)]', [(R(-1, 'q', V('x', TWO)),)])]:
    TY = {'p': ZERO, 'q': TWO}
    mism_id = sum((b2_left(e, vx.ident(TWO), T, ZERO, TWO, TWO) == 'pass') != (vx.verdict(e, T, TY) == 'pass')
                  for T in tests_q(TWO))
    nose = vx.ps_form(vx.compose(vx.ident(TWO), e, ZERO, TWO, TWO)[0]) == vx.ps_form([(s, None) for s in e])
    ca, cb = vx.const(TWO, A_), vx.const(TWO, B_)
    mism_c = sum((b2_left(e, ca, T, ZERO, TWO, TWO) == 'pass') != (b2_left(e, cb, T, ZERO, TWO, TWO) == 'pass')
                 for T in tests_q(TWO))
    passes = sum(vx.verdict(e, T, TY) == 'pass' for T in tests_q(TWO))
    print('(2) e = %-14s passes %2d tests; (B2)+identity with id_2: %d mismatches; id_2 o0 e ~ps e: %s;'
          ' const_a vs const_b through (B2): %d separating tests' % (name, passes, mism_id, nose, mism_c))

# (3) the family p = [+p(inl w), -q(a)] : (1+1)+0 -> 1+1 against the sequent tests
E = S(TWO, ZERO)
p = [vx.st(vx.inl(V('w', TWO)), A_)]
cop = [[], [(R(1, 'q', V('wC', TWO)),)], [(R(1, 'q', c),) for c in vx.vals(TWO)],
       [(R(1, 'q', vx.inl(V('l', ONE))),), (R(1, 'q', vx.inr(V('r', ONE))),)]]
tests = [[pt] + C for pt in points_p(E, depth=3) for C in cop]
TYp = {'p': E, 'q': TWO}
print('(3) p against %d sequent tests: %d pass' % (len(tests), sum(vx.verdict(p, T, TYp) == 'pass' for T in tests)))

print('vx verdict counters (overflow counted apart):', vx.STATS)
