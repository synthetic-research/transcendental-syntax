"""FS task 6: congruence under convention (b)'s equality, ET's input-anchored equality (S5):
f ~in g iff f and g get the same verdict against [-i(c)] + T for every closed c of the input type
and every typed interface test T at {o}, blank stars and pads included (ET report l. 161).

Here: c <= 6, and T over fslib.in_battery (co-points, closed probes, a blank star, eps with a blank
star, a lone point at o).  Verdicts under two poles: FS's reading (two-waiver universe, E1 exact
anchored count) and RE's (U_c^rec, E2).  Then the cuts: composites of ~in-equal members with one
case-defined arrow, and of one member with two ~c-equal case-defined arrows.  Then the generic
interface tests that separate presentations under ~c, which ~in ignores.
"""
import os
import sys
import time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403

t0 = time.time()
DBL2 = [((+1, 'i', y), (-1, 'm', y)),
        ((+1, 'm', ZERO), (-1, 'k', PAIR(ZERO, ZERO))),
        ((+1, 'm', num(1)), (-1, 'k', PAIR(ZERO, num(2)))),
        ((+1, 'm', S(y, 2)), (-1, 'k', PAIR(y, num(4)))),
        ((+1, 'k', PAIR(ZERO, x)), (-1, 'o', x)),
        ((+1, 'k', PAIR(S(y), x)), (-1, 'k', PAIR(y, S(x, 2))))]
TY_DBL2 = {'i': NAT, 'm': NAT, 'o': NAT, 'k': Prod(NAT, NAT)}
PRED2 = RE.pm_arrow([(ZERO, ZERO), (num(1), ZERO), (S(xN, 2), S(xN))])   # pred, eta-refined
TY_NN = {'i': NAT, 'o': NAT}


def vector(M, TY, Bsort, pole, cmax=6):
    out = []
    for c in range(cmax + 1):
        for tname, T0 in in_battery(Bsort, 2 * cmax + 6):
            T = point(num(c)) + T0
            if pole == 'FS':
                v, _ = fs_verdict(M, TY, T, VB=2 * c + 14)
            else:
                v, _ = e2_verdict(M, TY, T, VB=2 * c + 14)
            out.append(v.rstrip('?') if not v.startswith('fail(U') else 'fail(U)')
    return out


def compare(label, P1, P2, Bsort, poles=('FS', 'RE')):
    for pole in poles:
        v1 = vector(P1[0], P1[1], Bsort, pole)
        v2 = vector(P2[0], P2[1], Bsort, pole)
        diff = sum(a != b for a, b in zip(v1, v2))
        npass = sum(a == 'pass' for a in v1)
        nU1 = sum(a == 'fail(U)' for a in v1)
        nU2 = sum(a == 'fail(U)' for a in v2)
        print('   %-44s pole %s: %d tests, %d disagreement(s); passes %d/%d; universe failures %d/%d'
              % (label, pole, len(v1), diff, npass, sum(a == 'pass' for a in v2), nU1, nU2))


print('== 1. presentations of one function, under ~in (c <= 6, battery at {o})')
compare('DBL vs DBL2 (both in the slice universe)', (DBL, TY_DBL), (DBL2, TY_DBL2), NAT)
compare('DBL vs D3 (VR; D3 needs relaxations at i)', (DBL, TY_DBL), (D3, TY_D3), NAT)
compare('PAR vs is-even_E (RJ)', (PAR, TY_PAR), (ISEVEN_E, TY_E), TWO)
compare('PAR vs is-even x4 (RE)', (PAR, TY_PAR), (ISEVEN4, TY_4), TWO)
compare('PAR vs is-even (H)', (PAR, TY_PAR), (ISEVEN_H, TY_H), TWO)

print()
print('== 2. the cuts preserve ~in: composites with case-defined arrows (c <= 6)')
for gname in ('pred', 'iszero'):
    G, TYG = case_arrow(gname)
    C1 = RE.cut_union(DBL, G, TY_DBL, TYG, NAT)
    C2 = RE.cut_union(DBL2, G, TY_DBL2, TYG, NAT)
    compare('%s o DBL vs %s o DBL2' % (gname, gname), C1, C2, TYG['o'], poles=('FS',))
for hname in ('succ', 'swap01'):
    H, TYH = case_arrow(hname)
    C1 = RE.cut_union(H, DBL, TYH, TY_DBL, NAT)
    C2 = RE.cut_union(H, DBL2, TYH, TY_DBL2, NAT)
    compare('DBL o %s vs DBL2 o %s' % (hname, hname), C1, C2, NAT, poles=('FS',))
H1, TYH1 = case_arrow('pred')
C1 = RE.cut_union(H1, DBL, TYH1, TY_DBL, NAT)
C2 = RE.cut_union(PRED2, DBL, TY_NN, TY_DBL, NAT)
compare('DBL o pred vs DBL o pred2 (pred2 ~c pred)', C1, C2, NAT, poles=('FS',))
G1, TYG1 = case_arrow('not')
C1 = RE.cut_union(PAR, G1, TY_PAR, TYG1, TWO)
C2 = RE.cut_union(ISEVEN_E, G1, TY_E, TYG1, TWO)
compare('not o PAR vs not o is-even_E', C1, C2, TWO, poles=('FS',))

print()
print('== 3. generic interface tests: ~c separates presentations that ~in identifies (E1, trace shadows)')
v = V('v', NAT)
TSEP = point(v) + [((+1, 'o', ZERO),), ((+1, 'o', num(2)),)]
for name, M, TY in (('DBL', DBL, TY_DBL), ('DBL2', DBL2, TY_DBL2)):
    for VB in (8, 10, 12):
        ok, why = h3c_two_waivers(M, TY, TSEP, set(internal_sites(M)))
        r = e1(M, TY, TSEP, VB=VB)
        print('   %-5s vs [-i(v)] + ([+o(0)] + [+o(2)]), VB=%d: universe %s; %d diagram(s), %d class(es), ovf %s'
              % (name, VB, ok, r['n'], r['classes'], r['ovf']))
for name, M, TY in (('PAR', PAR, TY_PAR), ('is-even_E', ISEVEN_E, TY_E)):
    for VB in (8, 12):
        T = point(v) + [((+1, 'o', A),), ((+1, 'o', B),)]
        r = e1(M, TY, T, VB=VB)
        print('   %-9s vs [-i(v)] + ([+o(a)] + [+o(b)]), VB=%d: %d diagram(s), %d class(es), ovf %s'
              % (name, VB, r['n'], r['classes'], r['ovf']))
print('time %.1fs' % (time.time() - t0))
