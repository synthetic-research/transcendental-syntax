"""H5: the finite types B, E and the type N, from bases, by orthogonality under the pole sh.

At one case-typed leaf l (values are - rays, consumers + rays):
  basis(B) = {[-l(a)], [-l(b)]}, basis(E) = {[-l(x)], [-l(y)], [-l(z)]}, basis(N) = {[-l(s^n 0)]}.
  tests(tau) = the consumers (stars of + rays at l, any split) orthogonal to every basis point;
  members(tau) = the producers [-l(t)] orthogonal to every test found.
The universe here is NOT typed (untyped payloads such as l, r, h(l) are allowed), to see what the
orthogonality generates; the typed duality at l is kept. Then the membership of the calibration
arrows in their sequents, against test families built from the types. Evidence only; the pools
are printed."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, hat, num, show, pole_sh  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


l_, r_ = ('f', 'l', ()), ('f', 'r', ())
h = lambda t: ('f', 'h', (t,))


def generate(ty, basis_vals, cons_pays, prod_pays, max_alts=3):
    TY = {'l': ty}
    basis = [rc.Mem([[R(-1, 'l', v)]]) for v in basis_vals]
    cands = []
    for n in range(1, max_alts + 1):
        for c in itertools.combinations(cons_pays, n):
            cands.append([[R(+1, 'l', t)] for t in c])
    cands.append([])                     # the empty test
    tests = [T for T in cands if all(pole_sh(b + T, TY, check_typed=False) for b in basis)]
    members = [t for t in prod_pays if all(pole_sh(rc.Mem([[R(-1, 'l', t)]]) + T, TY, check_typed=False) for T in tests)]
    return tests, members


print('== B ==')
consB = [hat('a'), hat('b'), V('B_u'), l_, h(l_), r_]
prodB = [hat('a'), hat('b'), V('B_v'), l_, h(l_), r_, h(V('w'))]
tests, mem = generate('B', [hat('a'), hat('b')], consB, prodB)
print('consumer pool', [rc.show_t(t) for t in consB], '(up to 3 alternatives)')
print('tests of B found:', len(tests), ':', '; '.join(show(T) if T else 'empty' for T in tests))
print('members among', [rc.show_t(t) for t in prodB], '->', [rc.show_t(t) for t in mem])

print('== E ==')
consE = [hat('x'), hat('y'), hat('z'), V('E_u'), l_]
prodE = [hat('x'), hat('y'), hat('z'), V('E_v'), l_, hat('a')]
tests, mem = generate('E', [hat('x'), hat('y'), hat('z')], consE, prodE)
print('tests of E found:', len(tests), '; members ->', [rc.show_t(t) for t in mem])

print('== N (basis s^n 0, n <= 4) ==')
y = V('N_y')
consN = [ZERO, S(ZERO), S(y), S(S(y)), y, l_, S(l_), S(S(ZERO)), S(S(S(y)))]
prodN = [ZERO, S(ZERO), num(3), V('N_v'), S(V('N_v')), S(S(V('N_v'))), l_, S(l_), S(S(l_)), h(ZERO)]
tests, mem = generate('N', [num(n) for n in range(5)], consN, prodN, max_alts=3)
print('consumer pool', [rc.show_t(t) for t in consN], '(up to 3 alternatives)')
print('tests of N found:', len(tests))
for T in tests:
    print('   ', show(T) if T else 'empty')
print('members among', [rc.show_t(t) for t in prodN], '->', [rc.show_t(t) for t in mem])

print('== N again, splits of up to 4 alternatives (depth 3) ==')
consN4 = [ZERO, S(ZERO), S(S(ZERO)), S(y), S(S(y)), S(S(S(y))), y, l_]
tests4, mem4 = generate('N', [num(n) for n in range(5)], consN4, prodN, max_alts=4)
print('consumer pool', [rc.show_t(t) for t in consN4], ': tests found', len(tests4))
print('members ->', [rc.show_t(t) for t in mem4], '(s(s(l)) is now rejected by [0]+[s0]+[ss0]+[sss y])')

print()
print('== exhaustiveness relative to the type: points against every exhaustive split found ==')
TY = {'l': 'N'}
gen_id = [[R(+1, 'i', V('N_x')), R(-1, 'l', V('N_x'))]]
for T in tests:
    if len(T) < 2:
        continue
    pats = [st[0][3] for st in T]
    for n in range(5):
        k = sum(1 for p in pats if rc.unify([(num(n), rc.scope(p, 1))]) is not None)
        assert k == 1, (show(T), n, k)
print('every ground point s^n 0 (n <= 4) matches exactly one alternative of every split found: ok')
# the generic point is the identity: split o id = the split (all alternatives fire)
for T in tests:
    if len(T) < 2:
        continue
    split = rc.relabel(T, {'l': 'c2'})
    res, nd = rc.wcut(rc.relabel(gen_id, {'l': 'c1'}), split, [('c1', 'c2', -1)], TYPES={'c1': 'N', 'c2': 'N'})
    assert nd == len(T), (show(T), nd)
print('every split found, composed with the generic point id_N, keeps all its alternatives: ok')

print()
print('== membership of the calibration arrows, against products of type tests ==')


def seq_tests(tin, tout, points, consumers):
    """Tests of |- tin^perp, tout: a value presented at the input p, a consumer at the output o."""
    out = []
    for pt in points:
        for c in consumers:
            out.append([[R(-1, 'p', pt)]] + rc.relabel(c, {'l': 'o'}))
    return out


ptsN = [ZERO, S(ZERO), num(2), num(3), V('N_v'), S(V('N_v'))]
consNfam = [T for T in tests]
famN = seq_tests('N', 'N', ptsN, consNfam)
pred = [[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(V('N_x'))), R(-1, 'o', V('N_x'))]]
predpred = [[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(ZERO)), R(-1, 'o', ZERO)],
            [R(+1, 'p', S(S(V('N_x')))), R(-1, 'o', V('N_x'))]]
succ = [[R(+1, 'p', V('N_x')), R(-1, 'o', S(V('N_x')))]]
partial = [[R(+1, 'p', S(V('N_x'))), R(-1, 'o', V('N_x'))]]
conflict = [[R(+1, 'p', V('N_x')), R(-1, 'o', ZERO)], [R(+1, 'p', V('N_x')), R(-1, 'o', V('N_y'))]]
badout = [[R(+1, 'p', V('N_x')), R(-1, 'o', l_)]]
TY2 = {'p': 'N', 'o': 'N'}
for nm, f in [('pred', pred), ('pred o pred', predpred), ('succ', succ), ('partial [+p(s x), -o(x)]', partial),
              ('conflict pred o fz', conflict), ('untyped output', badout)]:
    ok = sum(1 for T in famN if pole_sh(rc.Mem(f) + T, TY2, check_typed=False))
    print('  %-26s passes %d of %d tests' % (nm, ok, len(famN)))
ptsE = [hat('x'), hat('y'), hat('z'), V('E_v')]
consB2 = [[[R(+1, 'l', V('B_u'))]], [[R(+1, 'l', hat('a'))], [R(+1, 'l', hat('b'))]], []]
famEB = seq_tests('E', 'B', ptsE, consB2)
p_ = [[R(+1, 'p', hat('x')), R(-1, 'o', hat('a'))], [R(+1, 'p', hat('y')), R(-1, 'o', hat('a'))],
      [R(+1, 'p', hat('z')), R(-1, 'o', hat('b'))]]
p_partial = p_[:2]
TY3 = {'p': 'E', 'o': 'B'}
for nm, f in [('p', p_), ('p without its z-alternative', p_partial)]:
    ok = sum(1 for T in famEB if pole_sh(rc.Mem(f) + T, TY3))
    print('  %-26s passes %d of %d tests' % (nm, ok, len(famEB)))
