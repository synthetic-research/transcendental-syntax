"""VH t5: types as biorthogonals of their constructor bases (H section 1.7), in the UNTYPED
universe (typed duality and H3_c kept, the restriction to T_tau dropped, Robinson unification).
H's candidate tests had no blank or pad-only stars; I add them. Evidence only; bounds printed."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, Fn, hat, ZERO, suc, num, ray, pad, cstr, verdict, L, Rr, tstr  # noqa: E402

h = lambda t: Fn('h', t)  # noqa: E731


def run(name, ty, basis_vals, cons_pool, prod_pool, max_alts, extra_tests=()):
    TY = {'l': ty}
    basis = [[[ray(-1, 'l', v)]] for v in basis_vals]
    cands = [[]]
    for k in range(1, max_alts + 1):
        for c in itertools.combinations(cons_pool, k):
            cands.append([[ray(+1, 'l', t)] for t in c])
    cands += [T + [[]] for T in list(cands)]          # the same with a blank star
    cands += [T + [[pad(L)]] for T in list(cands[:len(cands) // 2])]   # or a pad-only star
    cands += list(extra_tests)
    tests = [T for T in cands if all(verdict(b, T, TY, typing='none') for b in basis)]
    members = [t for t in prod_pool if all(verdict([[ray(-1, 'l', t)]], T, TY, typing='none') for T in tests)]
    print('== %s: %d candidate tests, %d in basis-perp ==' % (name, len(cands), len(tests)))
    blanks = [T for T in tests if [] in T or [pad(L)] in T]
    print('  tests with a blank or pad-only star: %d, e.g. %s' % (len(blanks), '; '.join(cstr(T) for T in blanks[:3])))
    print('  members among %s -> %s' % ([tstr(t) for t in prod_pool], [tstr(t) for t in members]))
    for t in prod_pool:
        if t not in members:
            killer = [T for T in tests if not verdict([[ray(-1, 'l', t)]], T, TY, typing='none')]
            print('    %-10s rejected by %s' % (tstr(t), cstr(killer[0])))
    return tests, members


a_, b_ = hat('a'), hat('b')
uB, vB = Var('u', 'B'), Var('v', 'B')
run('B', 'B', [a_, b_], [a_, b_, uB, L, h(L), Rr], [a_, b_, vB, L, h(L), Rr, h(Var('w'))], 3)
run('E', 'E', [hat('x'), hat('y'), hat('z')], [hat('x'), hat('y'), hat('z'), Var('u', 'E'), L],
    [hat('x'), hat('y'), hat('z'), Var('v', 'E'), L], 3)
y = Var('y', 'N')
nv = Var('v', 'N')
run('N (basis s^n 0, n <= 4)', 'N', [num(n) for n in range(5)],
    [ZERO, num(1), num(2), suc(y), num(2, y), num(3, y), y, L, suc(L)],
    [ZERO, num(1), num(3), nv, suc(nv), num(2, nv), L, suc(L), num(2, L), h(ZERO)], 4)
# the generic point in the TYPED universe (R_c proper): junk consumers are not typed tests
TY = {'l': 'B'}
T = [[ray(+1, 'l', L)], []]
print('== typed universe: is [+l(l)] + [] a typed test? %s; generic point against it (typed): %s =='
      % (verdict([[ray(-1, 'l', a_)]], T, TY), verdict([[ray(-1, 'l', vB)]], T, TY)))
