"""SA check 1 (evidence only): ludics-style counter-tests and partial points for one-leaf
payload types, under agent H's pole P_sh, in the untyped universe of H's section 1.7
(check_typed=False, typed duality kept at the listed case-typed sites).

Uses an unmodified copy of H's rc.py (sha256 prefix b82165e503f2), imported from this folder.

(C1) One-leaf sum S = B + E at leaf l, basis inl(a), inl(b), inr(x), inr(y), inr(z).
     - members against pattern splits at l (up to 5 alternatives);
     - the generic point against a PADDED forwarding counter-test (both alternatives hold the
       same sites) and against an UNEVEN one (Terui's counter-design shape: one branch forwards
       its argument to a component test, the other branch just accepts). The uneven test is
       outside H's universe (split shape check), so it is evaluated with the shape check
       switched off, everything else as in pole_sh.
(C2) One-leaf product P = B x B at leaf l, basis pair(c, d).
     - members against pattern splits (linear and non-linear patterns);
     - the correlated partial point pair(v, v) against the uncorrelated pair(v, w), under one
       explicit typed test built with D's cycle trick (a blank star).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, F, hat, show, pole_sh  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


def inl(t):
    return F('inl', t)


def inr(t):
    return F('inr', t)


def pair(t, u):
    return F('pair', t, u)


A, Bh = hat('a'), hat('b')
X_, Y_, Z_ = hat('x'), hat('y'), hat('z')


def point(t, site='l'):
    return rc.Mem([[R(-1, site, t)]])


def split(pats, site='l'):
    return [[R(+1, site, p)] for p in pats]


def disjoint(pats):
    return all(not rc.unifiable(p, q) for p, q in itertools.combinations(pats, 2))


def pole_noshape(X, TYPES, VB=8):
    """pole_sh with the split SHAPE condition switched off (guards still pairwise disjoint,
    each star in at most one split, H3_c on the skeleton otherwise unchanged)."""
    owners = getattr(X, 'owners', None)
    Xn = rc.norm(X)
    saved = rc.splits

    def splits_noshape(Y, TYPES, owners=None):
        holders = {}
        for i, st in enumerate(Y):
            for p, r in enumerate(st):
                if r[0] == 's' and r[2] in TYPES and r[1] == +1:
                    holders.setdefault((owners[i] if owners else 0, r[2]), []).append((i, p))
        alt, ok = {}, True
        for d, hs in holders.items():
            if len(hs) < 2:
                continue
            for (i, p) in hs:
                if i in alt:
                    ok = False
                alt[i] = d
            for (i, p), (j, q) in itertools.combinations(hs, 2):
                if i == j or rc.unifiable(Y[i][p][3], Y[j][q][3]):
                    ok = False
        return alt, ok
    rc.splits = splits_noshape
    try:
        if not rc.h3c(Xn, TYPES, owners=owners):
            return False, 'h3c'
        keys, ds, ov = rc.classes_up_to_alternatives(Xn, TYPES, VB, owners)
        return (not ov) and len(keys) == 1, '%d classes%s' % (len(keys), ', overflow' if ov else '')
    finally:
        rc.splits = saved


def nclasses(X, TYPES, VB=8):
    owners = getattr(X, 'owners', None)
    Xn = rc.norm(X)
    keys, ds, ov = rc.classes_up_to_alternatives(Xn, TYPES, VB, owners)
    return '%d classes%s (h3c %s)' % (len(keys), ', overflow' if ov else '',
                                      rc.h3c(Xn, TYPES, owners=owners))


def members_by_patterns(TY, basis, pool, cands, max_alts):
    tests = [[]]
    for n in range(1, max_alts + 1):
        for c in itertools.combinations(pool, n):
            if disjoint(c):
                tests.append(split(c))
    good = [T for T in tests if all(pole_sh(point(b) + T, TY, check_typed=False) for b in basis)]
    mem = [t for t in cands if all(pole_sh(point(t) + T, TY, check_typed=False) for T in good)]
    return tests, good, mem


# ---------------------------------------------------------------- C1: one-leaf sum B + E
print('== C1: one-leaf sum B + E at leaf l ==')
TY1 = {'l': 'S', 'k': 'B', 'k2': 'E'}
basis1 = [inl(A), inl(Bh), inr(X_), inr(Y_), inr(Z_)]
pool1 = [inl(A), inl(Bh), inl(V('u')), inr(X_), inr(Y_), inr(Z_), inr(V('w')), V('y'), inl(X_)]
cands1 = [inl(A), inl(Bh), inl(V('v1')), inr(X_), inr(V('v2')), V('v'), inl(X_), inr(A),
          inl(inl(A)), A, F('junk')]
tests1, good1, mem1 = members_by_patterns(TY1, basis1, pool1, cands1, 5)
print('pattern tests tried', len(tests1), '; passing the basis', len(good1))
print('members among', [rc.show_t(t) for t in cands1])
print('   ->', [rc.show_t(t) for t in mem1])

QB = split([A, Bh], 'k')            # B's exhaustive split, at site k
QE = split([X_, Y_, Z_], 'k2')      # E's exhaustive split, at site k2
padded = [[R(+1, 'l', inl(V('u'))), R(-1, 'k', V('u')), R(-1, 'k2', X_)],
          [R(+1, 'l', inr(V('w'))), R(-1, 'k', A), R(-1, 'k2', V('w'))]] + QB + QE
uneven = [[R(+1, 'l', inl(V('u'))), R(-1, 'k', V('u'))],
          [R(+1, 'l', inr(V('w')))]] + QB
print()
print('padded counter-test :', show(padded))
for t in [inl(A), inl(Bh), inr(X_), inr(Z_), V('v'), inl(V('v1')), inr(V('v2')), inl(X_)]:
    print('   %-10s pole_sh=%s ; %s' % (rc.show_t(t), pole_sh(point(t) + padded, TY1, check_typed=False),
                                          nclasses(point(t) + padded, TY1)))
print('uneven counter-test (Terui shape: test inl argument, accept inr):', show(uneven))
for t in [inl(A), inl(Bh), inr(X_), inr(Z_), V('v'), inl(V('v1')), inr(V('v2'))]:
    print('   %-10s pole_sh=%s ; shape check off: %s' % (
        rc.show_t(t), pole_sh(point(t) + uneven, TY1, check_typed=False), pole_noshape(point(t) + uneven, TY1)))

# ---------------------------------------------------------------- C2: one-leaf product B x B
print()
print('== C2: one-leaf product B x B at leaf l ==')
TY2 = {'l': 'P', 'k1': 'B', 'k2': 'B'}
basis2 = [pair(c, d) for c in (A, Bh) for d in (A, Bh)]
xv, yv = V('x'), V('y')
pool2 = [pair(A, A), pair(A, Bh), pair(Bh, A), pair(Bh, Bh), pair(A, yv), pair(Bh, yv), pair(xv, A),
         pair(xv, Bh), pair(xv, yv), pair(xv, xv), V('q')]
cands2 = [pair(A, Bh), pair(A, V('v')), pair(V('v'), V('w')), pair(V('v'), V('v')), V('p'),
          pair(A, X_), pair(V('v'), A), pair(A, pair(A, A))]
tests2, good2, mem2 = members_by_patterns(TY2, basis2, pool2, cands2, 4)
print('pattern tests tried', len(tests2), '; passing the basis', len(good2))
print('members among', [rc.show_t(t) for t in cands2])
print('   ->', [rc.show_t(t) for t in mem2])

blank = [[]]
Tsep = [[R(+1, 'l', pair(xv, yv)), R(-1, 'k1', xv), R(-1, 'k2', yv)],
        [R(+1, 'k1', A), R(+1, 'k2', Bh)]] + blank
print()
print('separating test (cycle trick):', show(Tsep))
for t in [pair(V('v'), V('v')), pair(V('v'), V('w')), pair(A, Bh), pair(A, A), V('p')]:
    print('   %-12s pole_sh=%s ; %s' % (rc.show_t(t), pole_sh(point(t) + Tsep, TY2, check_typed=False),
                                         nclasses(point(t) + Tsep, TY2)))
