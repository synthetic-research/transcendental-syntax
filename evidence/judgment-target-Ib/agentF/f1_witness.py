"""Agent F, task F1: the witness profunctor W(Gamma, A) and the place of realisers (evidence only).

1. Membership (necessary condition, K's finite test family of k3_morphisms) of the arrows used.
2. Profunctor laws on mixed arrows of A (not only comonoid morphisms): (c o b) o a = c o (b o a)
   up to ~ps, and the unit laws, on arrows Y_0 -> Y_0 including f_z, g, constants.
3. The no-go for a terminal stage: eps_Y o pi_1 = eps_{YparY} = eps_Y o pi_2, yet h o pi_1 and
   h o pi_2 have different star partitions for every sampled h in W(Y, A).
4. The collage stage []: realisers gamma of Y_0 acted on by arrows, (b o a).gamma = b.(a.gamma).
5. Scalars: a predicate P in A(Y_0;) cut with any sampled realiser gives the empty star up to ~E.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K  # noqa: E402
import k3_morphisms as K3  # noqa: E402
from flib import V, r_, l_, dot, rx, relabel, comp, termmap, eps, same_E, same_ps, partition  # noqa

# ---- arrows Y_0 -> Y_0 as one star over input 'p' and output 'o' ----
def arr(s, t, pads=()):
    return [[('s', 1, 'p', s), ('s', -1, 'o', t)] + list(pads)]


ARROWS = {
    'id': arr(V('x'), V('x')),
    'r.x': arr(V('x'), rx(V('x'))),
    'r.(x.x)': arr(V('x'), rx(dot(V('x'), V('x')))),
    'r.l': arr(V('x'), rx(l_)),
    'r.(l.x)': arr(V('x'), rx(dot(l_, V('x')))),
    'r.(r.x)': arr(V('x'), rx(rx(V('x')))),
    'f_z': arr(V('x'), V('z')),
    'g=r.w|r.w': arr(rx(V('w')), rx(V('w'))),
    'g2=(v.w)|(v.w)': arr(dot(V('v'), V('w')), dot(V('v'), V('w'))),
    'pad': arr(V('x'), V('x'), [('p', V('x'))]),
}


def main():
    fam = K3.family(['p'], ['o'], [0], [0])
    print('test family for |- X_0, Y_0: %d tests' % len(fam))
    for name, a in ARROWS.items():
        print('  member %-16s %s' % (name, K3.is_member(a, fam)))

    # ---- 2. profunctor laws, Y_0 -> Y_0 -> Y_0 -> Y_0 ----
    def c2(a, b):   # b o a for one-star arrows over p/o (middle sites renamed apart)
        return comp(relabel(a, {'o': 'm'}), ['m'], relabel(b, {'p': 'M'}), ['M'])

    def norm(x):    # read the composite back over p/o
        return x
    bad = 0
    tot = 0
    names = list(ARROWS)
    for na, nb, nc in itertools.product(names, repeat=3):
        a, b, c = ARROWS[na], ARROWS[nb], ARROWS[nc]
        left = c2(c2(a, b), c)
        right = c2(a, c2(b, c))
        tot += 1
        if not same_ps(left, right):
            bad += 1
            print('  ASSOC FAIL', na, nb, nc, K.show(left), '|', K.show(right))
    print('associativity on %d triples (up to ~ps): %d failures' % (tot, bad))
    idd = ARROWS['id']
    ub = sum(1 for n in names if not (same_ps(c2(ARROWS[n], idd), ARROWS[n]) and
                                       same_ps(c2(idd, ARROWS[n]), ARROWS[n])))
    print('unit laws on %d arrows: %d failures' % (len(names), ub))

    # ---- 3. the no-go for a terminal stage ----
    pi1 = [[('s', 1, 'p1', V('x')), ('s', -1, 'o', V('x'))], [('s', 1, 'p2', V('w'))]]
    pi2 = [[('s', 1, 'p1', V('w'))], [('s', 1, 'p2', V('x')), ('s', -1, 'o', V('x'))]]
    epsY = [[('s', 1, 'e', V('u'))]]
    e1 = comp(pi1, ['o'], epsY, ['e'])
    e2 = comp(pi2, ['o'], epsY, ['e'])
    epsYY = eps(['p1', 'p2'])
    print('eps_Y o pi_1 = eps_YparY: %s;  eps_Y o pi_2 = eps_YparY: %s' %
          (same_ps(e1, epsYY), same_ps(e2, epsYY)))
    # h in W(Y, A) for A = Y_0 and A = Y_0 par Y_0 (two output leaves a, b)
    H = dict(ARROWS)
    H['delta'] = [[('s', 1, 'p', V('x')), ('s', -1, 'a', V('x')), ('s', -1, 'b', V('x'))]]
    H['<x,r.l>'] = [[('s', 1, 'p', V('x')), ('s', -1, 'a', V('x')), ('s', -1, 'b', rx(l_))]]
    H['two fresh'] = [[('s', 1, 'p', V('x')), ('s', -1, 'a', V('z1')), ('s', -1, 'b', V('z2'))]]
    nd = 0
    for name, h in H.items():
        hp = relabel(h, {'p': 'P'})
        c1 = comp(relabel(pi1, {'o': 'm'}), ['m'], hp, ['P'])
        c2_ = comp(relabel(pi2, {'o': 'm'}), ['m'], hp, ['P'])
        differ = partition(c1) != partition(c2_) and not same_E(c1, c2_)
        nd += differ
        print('  h=%-14s h.pi1 = %s ; h.pi2 = %s ; partitions differ: %s' %
              (name, K.show(c1), K.show(c2_), differ))
    print('h o pi_1 differs from h o pi_2 (partition and ~E) for %d of %d sampled h' % (nd, len(H)))

    # ---- 4. the collage stage: realisers of Y_0 at leaf 'q' ----
    reals = {'[-q(r.l)]': [[('s', -1, 'q', rx(l_))]],
             '[-q(V)]': [[('s', -1, 'q', V('V'))]],
             '[-q(r.V)]': [[('s', -1, 'q', rx(V('V')))]],
             '[-q(V.W)]': [[('s', -1, 'q', dot(V('V'), V('W')))]]}

    def act(a, gam):  # a . gamma : cut gamma's q against a's input p, output at o
        return comp(gam, ['q'], a, ['p'])
    badc = 0
    totc = 0
    for (ng, gam), na, nb in itertools.product(reals.items(), names, names):
        a, b = ARROWS[na], ARROWS[nb]
        lhs = act(c2(a, b), gam)
        rhs = act(relabel(b, {}), [[(r[0], r[1], 'q' if r[0] == 's' and r[2] == 'o' else r[2], r[3])
                                    if r[0] == 's' else r for r in st] for st in act(a, gam)])
        totc += 1
        if not same_ps(lhs, rhs):
            badc += 1
            print('  COLLAGE FAIL', ng, na, nb, K.show(lhs), '|', K.show(rhs))
    print('collage associativity (b o a).gamma = b.(a.gamma) on %d cases: %d failures' % (totc, badc))
    # the unit law on realisers: id.gamma = gamma for admissible gamma
    for ng, gam in reals.items():
        out = act(ARROWS['id'], gam)
        back = [[(r[0], r[1], 'q' if r[0] == 's' and r[2] == 'o' else r[2], r[3])
                 if r[0] == 's' else r for r in st] for st in out]
        print('  id.%s = %s : %s' % (ng, K.show(out), same_ps(back, gam)))
    empty = []
    out = act(ARROWS['id'], empty)
    print('  id.(empty constellation) = %s  (P: not unital on the non-admissible realiser)' %
          K.show(out))

    # ---- 5. scalars: predicates on realisers ----
    preds = {'V': V('S'), 'V.W': dot(V('S'), V('T')), 'r.W': rx(V('S'))}
    allempty = True
    for (npd, s), (ng, gam) in itertools.product(preds.items(), reals.items()):
        P = [[('s', 1, 'e', s)]]
        sc = comp(gam, ['q'], P, ['e'])
        ok = same_E(sc, [[]])
        allempty &= ok
        print('  [+e(%s)] . %s = %s ; empty star up to ~E: %s' % (npd, ng, K.show(sc), ok))
    print('every predicate is the empty star on every sampled realiser: %s' % allempty)


if __name__ == '__main__':
    main()
