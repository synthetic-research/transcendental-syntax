"""VET, claim 4: strictness (ET's R8), under Z2 and Z1.  Engine: vx.py.  Every typed located
constellation of at most 2 stars, each of at most 2 rays, from the pool {+-p(t) : t in T_A} u
{+-q(t) : t in T_B} u {pad} (depth <= 2), blank stars included; A inhabited, B uninhabited."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R, pad  # noqa: E402


def pool(A, B, z2):
    rays = []
    for site, s in (('p', A), ('q', B)):
        for t in vx.terms(s, z2=z2, depth=2):
            for sg in (1, -1):
                rays.append(R(sg, site, vx.rename_vars(t, site)))
    rays.append(pad())
    stars = [()] + [(r,) for r in rays] + [tuple(c) for c in itertools.combinations(rays, 2)]
    return stars


def main():
    tot = {}
    for A in [ONE, TWO, S(ONE, ZERO), THREE]:
        for B in [ZERO, P(ONE, ZERO)]:
            for z2 in (True, False):
                TY = {'p': A, 'q': B}
                a = vx.vals(A)[0]
                T1 = [(R(-1, 'p', a),)]
                T2 = [(R(-1, 'p', a),), ()]
                st = pool(A, B, z2)
                n = typed = both = 0
                for k in (0, 1, 2):
                    for c in itertools.combinations_with_replacement(range(len(st)), k):
                        X = [st[i] for i in c]
                        n += 1
                        if not vx.typed(X, TY, z2=z2):
                            continue
                        typed += 1
                        if vx.verdict(X, T1, TY, z2=z2) == 'pass' and vx.verdict(X, T2, TY, z2=z2) == 'pass':
                            both += 1
                print('  A=%-6s B=%-6s %s: %6d constellations, %6d typed, passing both [-p(a)] and [-p(a)] + []: %d'
                      % (vx.sname(A), vx.sname(B), 'Z2' if z2 else 'Z1', n, typed, both))
    # Z1: [+p(inr z), -q(z)] : 1+0 -> 0 is RA, and not a member (it fails [-p(a)] + [] or [-p(a)])
    z = V('z', ZERO)
    f = [(R(1, 'p', vx.inr(z)), R(-1, 'q', z))]
    TY = {'p': S(ONE, ZERO), 'q': ZERO}
    print('  Z1: [+p(inr z), -q(z)] typed %s, against [-p(a)]: %s, against [-p(a)] + []: %s'
          % (vx.typed(f, TY, z2=False), vx.verdict(f, [(R(-1, 'p', A_),)], TY, z2=False),
             vx.verdict(f, [(R(-1, 'p', A_),), ()], TY, z2=False)))
    # Z1: arrows [+p(z), -q(c)] : 0 -> 2 pairwise separated, and from the empty arrow
    TY = {'p': ZERO, 'q': TWO}
    arrs = [('empty', [])] + [('[+p(z),-q(%s)]' % vx.tstr(c), [(R(1, 'p', z), R(-1, 'q', c))]) for c in vx.vals(TWO)]
    tests = [[(R(-1, 'p', V('y', ZERO)),), (R(1, 'q', c),)] for c in vx.vals(TWO)] + [[], [()]]
    keys = {nm: tuple(vx.verdict(f, T, TY, z2=False) for T in tests) for nm, f in arrs}
    print('  Z1: arrows 0 -> 2 and their verdicts on [-p(y:0)] + [+q(c)], empty, []:', keys)


main()

print('vx verdict counters (overflow counted apart):', vx.STATS)
