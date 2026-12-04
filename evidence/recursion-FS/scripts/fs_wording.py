"""FS: the plan's wording of the three relaxations (plan l. 136) against RE's universe U_c^rec.

The plan transcribes: "B10's even-split clause; B11(ii) for a + bundle with two partners at its
internal site; B11(ii) for the interface consumer facing two - bundles".  Read literally, a LONE +
ray (a star that is no alternative) at an internal site with two partner keys is not waived.  The
cut wire [+c(z), -d(z)] after H's is-even is such a ray: c's callers are is-even's -o tails, in two
bundles (its i-split's and its k-split's).  RE's universe (member as one vertex) accepts the pair.
"""
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403
import itertools


def h3c_three_literal(M, TY, T, internal):
    X = [star_vh(s) for s in M] + [star_vh(s) for s in T]
    TYv = ty_vh(TY)
    side = [0] * len(M) + [1] * len(T)
    hold = {}
    for i, st in enumerate(X):
        for d in sorted({r[2] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] in TYv}):
            hold.setdefault((side[i], d), []).append(i)
    alt = {}
    for key, stars in hold.items():
        if len(stars) < 2:
            continue
        guards = []
        for i in stars:
            if i in alt:
                return False, 'alternative of two splits'
            alt[i] = key
            gs = [r[3] for r in X[i] if r[0] == 'ray' and r[1] == +1 and r[2] == key[1]]
            if len(gs) != 1:
                return False, 'not one guard'
            guards.append(gs[0])
        for g1, g2 in itertools.combinations(guards, 2):
            if vh.unifiable(g1, g2):
                return False, 'unifiable guards'
        # relaxation (1): the even-split clause is waived, at every site
    P = vh.partners(X, TYv, 'Dc')
    sk = {}
    for (i, p), ps in P.items():
        if len({j for (j, q) in ps}) != len(ps):
            return False, 'a ray meets one star twice'
        key = vh.skel(alt, X, i, p)
        for (j, q) in ps:
            sk.setdefault(key, set()).add(vh.skel(alt, X, j, q))
    for key, v in sk.items():
        if len(v) <= 1:
            continue
        if key[0] == 'B' and key[2] in internal and key[3] == +1:
            continue                       # relaxation (2): a + bundle at an internal site
        if key[0] == 'R' and side[key[1]] == 1 and X[key[1]][key[2]][2] == 'o' and \
                all(k2[0] == 'B' and k2[3] == -1 for k2 in v):
            continue                       # relaxation (3): the interface consumer facing - bundles
        site = key[2] if key[0] == 'B' else X[key[1]][key[2]][2]
        return False, 'two skeleton partners at %s (%s)' % (site, 'bundle' if key[0] == 'B' else 'lone ray')
    return True, 'ok'


G, TYG = case_arrow('not')
for name, (M, TY) in (('not o is-even (H)', RE.cut_union(ISEVEN_H, G, TY_H, TYG, TWO)),
                      ('not o PAR', RE.cut_union(PAR, G, TY_PAR, TYG, TWO)),
                      ('is-even (H) alone', (ISEVEN_H, TY_H))):
    T = point(num(2)) + [((+1, 'o', V('w', TWO)),)]
    K = set(internal_sites(M))
    print('%s: %s' % (name, RE.cstr(M)))
    print('   RE U_c^rec: %s | plan wording read literally: %s | FS two-waiver: %s'
          % (RP.universe_rec(M, T, TY), h3c_three_literal(M, TY, T, K), h3c_two_waivers(M, TY, T, K)))
    r = e1(M, TY, T, VB=12)
    print('   E1 against [-i(2)] + eps: %d diagram(s), %d class(es), ovf %s' % (r['n'], r['classes'], r['ovf']))
