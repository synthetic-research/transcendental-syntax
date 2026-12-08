"""Question A: the irredundancy examples, computed by bounded enumeration.

For each bracketing (Psi executed first, Psi' the rest) we compute
  U = Ex(Psi' + Psi)          (the union)
  S = Ex(Psi' + Ex(Psi))      (staged)
and compare them counting classes (entry multiplicities) and as sets of entries.
Bounds: diagrams with at most NMAX vertices; each example's executions are finite
and their classes are far below the bound (checked: `probably_finite`), and the
hand arguments in note.md give the exact executions.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa

NMAX = 6
X, Y, Z = V('X'), V('Y'), V('Z')


def conditions(psi, psi2, ex_psi):
    """(Sep), (L1), (L2) and (H2') for the bracketing, by their template definitions."""
    def labels(c):
        return [(i, k, r[1]) for i, s in enumerate(c) for k, r in enumerate(s)]
    P = labels(psi)
    Q = labels(psi2)
    sep = all(not (any(dual(r, s) for (_, _, s) in P) and any(dual(r, s) for (_, _, s) in Q))
              for (_, _, r) in P)
    # (L1): every free port of a Psi-class whose template is Dual to Psi' keeps a Psi' partner
    l1 = True
    for c in ex_psi.classes:
        for (_, val, label) in c['free']:
            if any(dual(label, s) for (_, _, s) in Q):
                if not any(dual(val, s) for (_, _, s) in Q):
                    l1 = False
    # (L2): every ray of Psi' with no Psi' partner and a Psi partner has an exposed partner
    exposed = [val for c in ex_psi.classes for (_, val, _) in c['free']]
    l2 = True
    for (_, _, s) in Q:
        if any(dual(s, t) for (_, _, t) in Q):
            continue
        if any(dual(s, r) for (_, _, r) in P) and not any(dual(s, e) for e in exposed):
            l2 = False
    # (H2'): every star of Psi with a ray Dual to Psi' lies in a correct saturated class
    inclass = set()
    for c in ex_psi.classes:
        inclass.update(c['labels'])
    h2 = all(i in inclass for i, s in enumerate(psi)
             if any(dual(r[1], t) for r in s for (_, _, t) in Q))
    return {'Sep': sep, 'L1': l1, 'L2': l2, "H2'": h2}


def compare(name, psi, psi2, nmax=NMAX):
    ex_psi = Execution(psi, nmax)
    staged_c = ex_psi.as_constellation()
    U = Execution(list(psi2) + list(psi), nmax)
    S_ = Execution(list(psi2) + staged_c, nmax)
    cond = conditions(psi, psi2, ex_psi)
    fin = ex_psi.probably_finite() and U.probably_finite() and S_.probably_finite()
    print('==', name)
    print('   Psi  =', ' + '.join(show_star([r[0] for r in s]) for s in psi))
    print("   Psi' =", ' + '.join(show_star([r[0] for r in s]) for s in psi2))
    print('   conditions:', cond, ' finite (heuristic, bound %d): %s' % (nmax, fin))
    print('   Ex(Psi)            =', entries_str(ex_psi.entries()))
    print("   Ex(Psi' + Psi)     =", entries_str(U.entries()))
    print("   Ex(Psi' + Ex(Psi)) =", entries_str(S_.entries()))
    print('   equal counting classes: %s ; equal sets of entries: %s'
          % (same_counts(U.entries(), S_.entries()), same_sets(U.entries(), S_.entries())))
    return cond, U.entries(), S_.entries()


if __name__ == '__main__':
    pc, mc = (lambda: ray(+1, 'c')), (lambda: ray(-1, 'c'))
    # B14S A: Phi1 = [-c], Phi2 = [+c] + [-c], Phi3 = [+b, +b']; Psi = Phi2 + Phi3, Psi' = Phi1
    compare('B14S A (Sep and L2 fail: competition/consumption)',
            [(pc(),), (mc(),), (ray(+1, 'b'), ray(+1, "b'"))], [(mc(),)])
    # B14S A': Psi = [+c] + [-c], Psi' = [-c] + [+c]
    compare("B14S A' (only Sep fails; counts differ, entries agree)",
            [(pc(),), (mc(),)], [(mc(),), (pc(),)])
    # Sep only, sets differ: Psi = [+c, d] + [-c, e], Psi' = [-c, e] + [+c, d]... see note
    d, e = neutral(Fn('d')), neutral(Fn('e'))
    compare('Sep only fails, sets differ',
            [(pc(), d), (mc(),)], [(mc(), e), (pc(),)])
    # B14S B: Psi = [-c, +c, +c, +e] + [+b, +b'], Psi' = [-e]
    compare('B14S B (only L2 fails: drop-out; H2\' fails)',
            [(mc(), pc(), pc(), ray(+1, 'e')), (ray(+1, 'b'), ray(+1, "b'"))], [(ray(-1, 'e'),)])
    # H2' fails but L2 holds: the stuck star's +c is exposed by another star
    compare("H2' fails, L2 holds (identity holds)",
            [(ray(-1, 'd'), ray(+1, 'd'), ray(+1, 'd'), pc()), (pc(),)], [(mc(),)])
    # I.2 staged: Psi = [+a(X), +b(X)] + [-b(0)] + [-a(Y), +c(Y)], Psi' = [-c(1)]
    i2 = [(ray(+1, 'a', X), ray(+1, 'b', X)), (ray(-1, 'b', ZERO),),
          (ray(-1, 'a', Y), ray(+1, 'c', Y))]
    compare("I.2 staged (L1 and L2 fail by instantiation; Sep, H2' hold)", i2,
            [(ray(-1, 'c', ONE),)])
    # only L1 fails
    compare("only L1 fails (instantiation of an exposed ray; L2 holds by [+c(1)])",
            [(ray(+1, 'a', X), ray(+1, 'c', X)), (ray(-1, 'a', ZERO),), (ray(+1, 'c', ONE),)],
            [(ray(-1, 'c', ONE),)])
    # only L2 fails, via instantiation
    compare("only L2 fails (instantiation hides -c(1)'s partner; L1 holds by -c(0))",
            [(ray(+1, 'a', X), ray(+1, 'c', X)), (ray(-1, 'a', ZERO),)],
            [(ray(-1, 'c', ONE),), (ray(-1, 'c', ZERO),)])
    # (Inst) by renaming: separated variables, identity holds
    compare("separated variables (Inst holds): identity holds",
            [(ray(+1, 'a', X), ray(+1, 'c', Y)), (ray(-1, 'a', ZERO),)],
            [(ray(-1, 'c', ONE),), (ray(-1, 'c', ZERO),)])
