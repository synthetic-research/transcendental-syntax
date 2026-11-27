"""Agent F, task F3/F4: comprehension checks (evidence only; the proofs are by hand).

1. E1 (predicate P_r.W on Y_0): no candidate m in C(Y_0, Y_0) with a non-variable term (argument
   depth <= 2) reaches both r.l and r.(x.x) by precomposition with typed tau (depth <= 2).
2. The carrable-map theorem, Step 1, on samples: for p = (term t) : Y_0 -> Y_0 with t != x and the
   constant sigma = r.l (or r.(l.l) when t = r.l), no typed u (depth <= 3) has t[u] = sigma.
3. C^0: the pullback of r.x along sigma = (term s) : Y_0 -> Y_0, by bounded search over typed
   (tau, u), against the hand case analysis (Delta itself, or empty).
4. Realisers of Y_0 par Y_0: the shared and the independent pair are members (finite family),
   are not ~E, and have the same projections.
5. A tensor stage: [+a(x), +b(y), -o(r.(x.y))] is a member of |- X_0, X_0, Y_0 (finite family);
   [+a(x), +b(x), -o(x)] is not.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K  # noqa: E402
import k3_morphisms as K3  # noqa: E402
from flib import V, r_, l_, dot, rx, relabel, comp, same_E, same_ps, orth, tstr, typed_terms, subst_x, in_M0  # noqa


def terms_upto(depth, var='x'):
    base = [V(var), l_, r_]
    allb = list(base)
    for _ in range(depth):
        new = [dot(a, b) for a in allb for b in allb]
        allb = list({repr(t): t for t in allb + new}.values())
    return allb


def main():
    T2 = typed_terms(2)        # M(0,0), argument depth <= 2
    print('typed terms (depth <= 2): %d' % len(T2))

    print('== 1. E1: candidates m reaching both r.l and r.(x.x) ==')
    target1, target2 = rx(l_), rx(dot(V('x'), V('x')))
    good = []
    for m in T2:
        if m == V('x'):
            continue           # m must itself be accepted (non-variable term)
        reach = {repr(subst_x(m, tau)) for tau in T2}
        if repr(target1) in reach and repr(target2) in reach:
            good.append(tstr(m))
    print('  m with both points in {m[tau]}: %s' % good)

    print('== 2. Step 1 of the theorem: no typed u with t[u] = constant ==')
    T3 = typed_terms(3)
    print('  typed u (depth <= 3): %d' % len(T3))
    bad = []
    for t in T2:
        if t == V('x'):
            continue
        c = rx(dot(l_, l_)) if t == rx(l_) else rx(l_)
        if any(subst_x(t, u) == c for u in T3):
            bad.append(tstr(t))
    print('  non-identity t admitting a solution: %s' % bad)

    print('== 3. C^0: pullback of r.x along sigma = s, by bounded search ==')
    T1 = typed_terms(1)

    def hand(s):
        # 'Delta' if the pullback is Delta (u determined by tau), 'empty' otherwise (sort 0 only)
        if s == V('x'):
            return 'Delta (tau = r.u)'
        b = s[2][1]           # s = r.b
        if b == V('x') or (b[0] == 'f' and b[1] == '.' and b[2][0] == r_):
            return 'Delta (u = b[tau])'
        return 'empty'
    for s in T1:
        cones = [(tstr(tau), tstr(u)) for tau in T2 for u in T2
                 if rx(u) == subst_x(s, tau)]
        allk = all(in_M0(subst_x(s, tau)) for tau in T2)
        print('  sigma = %-14s cones (depth<=2): %4d   hand: %s' % (tstr(s), len(cones), hand(s)))

    print('== 4. realisers of Y_0 par Y_0 ==')
    gens = [V('S'), dot(V('S'), V('T')), rx(V('S'))]
    fam = []
    for s1, s2 in itertools.product(gens, repeat=2):
        fam.append([[('s', 1, 'a', s1)], [('s', 1, 'b', s2)]])
        fam.append([[('s', 1, 'a', s1), ('p', V('S'))], [('s', 1, 'b', s2)]])
    shared = [[('s', -1, 'a', rx(V('V'))), ('s', -1, 'b', rx(V('V')))]]
    indep = [[('s', -1, 'a', rx(V('V'))), ('s', -1, 'b', rx(V('W')))]]
    print('  test family: %d tests; shared member: %s; independent member: %s' %
          (len(fam), all(orth(T, shared) for T in fam), all(orth(T, indep) for T in fam)))
    print('  shared ~E independent: %s' % same_E(shared, indep))
    pi1 = [[('s', 1, 'P1', V('x')), ('s', -1, 'o', V('x'))], [('s', 1, 'P2', V('w'))]]
    pi2 = [[('s', 1, 'P1', V('w'))], [('s', 1, 'P2', V('x')), ('s', -1, 'o', V('x'))]]
    for nm, pi in (('pi1', pi1), ('pi2', pi2)):
        a = comp(shared, ['a', 'b'], pi, ['P1', 'P2'])
        b = comp(indep, ['a', 'b'], pi, ['P1', 'P2'])
        print('  %s.shared = %s ; %s.indep = %s ; equal: %s' %
              (nm, K.show(a), nm, K.show(b), same_ps(a, b)))

    print('== 5. a tensor stage Y_0 (x) Y_0 -> Y_0: separate tests at a and b ==')
    ta = K3.tests_input(['a'], [0])
    tb = K3.tests_input(['b'], [0])
    to = K3.tests_output('o', 0)
    fam5 = [x + y + z for x, y, z in itertools.product(ta, tb, to)]
    binop = [[('s', 1, 'a', V('x')), ('s', 1, 'b', V('y')), ('s', -1, 'o', rx(dot(V('x'), V('y'))))]]
    contr = [[('s', 1, 'a', V('x')), ('s', 1, 'b', V('x')), ('s', -1, 'o', V('x'))]]
    print('  %d tests; [+a(x), +b(y), -o(r.(x.y))] member: %s; [+a(x), +b(x), -o(x)] member: %s' %
          (len(fam5), all(orth(T, binop) for T in fam5), all(orth(T, contr) for T in fam5)))


if __name__ == '__main__':
    main()
