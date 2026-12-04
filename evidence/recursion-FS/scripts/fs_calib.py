"""FS task 7: conservativity and calibration.

(1) The overlap with the base, K = {} (no internal site): on case-defined arrows (pad-free, so in
    B_rec), E-rec's pole on the slice's reading (two-waiver universe) and RE's pole agree with
    R_c+'s own pole (vh.verdict: typing, H3_c, trace shadows), over a family of interface tests:
    closed sequent tests, generic and partial points, point-free tests, probes, blank stars, two
    points.  All three counts here are unanchored, exact when no overflow (no recursion: a case
    arrow's diagrams are short).
(2) The members are not members of the base: against R_c+'s own sequent tests, which include the
    generic and partial points (T_A), they fail (classes grow with the bound; >= 2 classes is exact).
(3) The probe relations of PAR and DBL on n <= 12, against parity and 2n: the E-rec side of P3's
    obstruction.
"""
import os
import sys
import time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403

t0 = time.time()


def count_unanchored(M, TY, T, VB):
    X = [star_vh(s) for s in M] + [star_vh(s) for s in T]
    TYv = ty_vh(TY)
    P = vh.partners(X, TYv, 'Dc')
    ds, ovf = vh.diagrams(X, P, VB, prune=True)
    side = [0] * len(M) + [1] * len(T)
    alt, _ = vh.splits(X, side, TYv)
    pt = vh.ports_shadow(X)
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
    keys = {vh.canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i),
                     lambda i, p: pt[i][p])[0] for (v, l) in ds}
    return len(keys), ovf


def pole_base(M, TY, T, VB=10):
    X1 = [star_vh(s) for s in M]
    X2 = [star_vh(s) for s in T]
    res, info = vh.verdict(X1, X2, ty_vh(TY), VB=VB, detail=True)
    if info.get('why'):
        return 'fail(U)'
    if info['n_classes'] >= 2:
        return 'fail'
    if info['overflow']:
        return 'pass?' if info['n_classes'] == 1 else 'fail?'
    return 'pass' if res else 'fail'


def pole_slice(M, TY, T, VB=10):
    ok, why = h3c_two_waivers(M, TY, T, set(internal_sites(M)))
    if not ok:
        return 'fail(U)'
    k, ovf = count_unanchored(M, TY, T, VB)
    if k >= 2:
        return 'fail'
    if ovf:
        return 'pass?' if k == 1 else 'fail?'
    return 'pass' if k == 1 else 'fail'


def pole_re(M, TY, T, VB=10):
    v, _ = RP.verdict(M, T, TY, mode='i', VB=VB)
    if not RP.universe_rec(M, T, TY)[0]:
        return 'fail(U)'
    return v


def family(Adom, Bcod):
    v = V('v', Adom)
    w = V('w', Bcod)
    pts = probes(Adom, 3) if Adom in (NAT, TWO) else []
    outs = probes(Bcod, 3)
    fam = []
    for c in pts:
        for cn, C in copoints(Bcod):
            fam.append(('[-i(%s)]+%s' % (RE.tstr(c), cn), point(c) + C))
        for d in outs:
            fam.append(('[-i(%s)]+[+o(%s)]' % (RE.tstr(c), RE.tstr(d)), point(c) + [((+1, 'o', d),)]))
        fam.append(('[-i(%s)]+[]' % RE.tstr(c), point(c) + [tuple()]))
        fam.append(('[-i(%s)]+eps+[]' % RE.tstr(c), point(c) + [((+1, 'o', w),), tuple()]))
    for cn, C in copoints(Bcod):
        fam.append(('[-i(v)]+%s' % cn, point(v) + C))
        if Adom == NAT:
            fam.append(('[-i(s v)]+%s' % cn, point(S(v)) + C))
    for d in outs:
        fam.append(('[+o(%s)]' % RE.tstr(d), [((+1, 'o', d),)]))
    fam.append(('empty test', []))
    if len(pts) >= 2:
        fam.append(('two points', point(pts[0]) + point(pts[1]) + [((+1, 'o', w),)]))
    return fam


print('== (1) conservativity on K = {}: case-defined arrows, three poles')
tot = dis_slice = dis_re = und = 0
for name, (pres, dom, cod) in sorted(CASE.items()):
    M = RE.pm_arrow(pres)
    TY = {'i': dom, 'o': cod}
    d1 = d2 = 0
    for tname, T in family(dom, cod):
        b = pole_base(M, TY, T)
        s = pole_slice(M, TY, T)
        r = pole_re(M, TY, T)
        tot += 1
        und += ('?' in b) or ('?' in s) or ('?' in r)
        d1 += (b != s)
        d2 += (b.split('(')[0] != r.split('(')[0])
    dis_slice += d1
    dis_re += d2
    print('   %-9s %-3s -> %-3s  tests %2d; slice pole differs from R_c+ on %d; RE pole on %d'
          % (name, 'N' if dom == NAT else '2', 'N' if cod == NAT else '2', len(family(dom, cod)), d1, d2))
print('   total %d pairs; slice pole differs on %d, RE pole on %d (fail and fail(U) identified for RE); '
      'undecided (overflow) on %d' % (tot, dis_slice, dis_re, und))

print()
print('== (2) the members against R_c+\'s own sequent tests at generic and partial points (E1, anchored)')
for name, M, TY, Bsort in (('PAR', PAR, TY_PAR, TWO), ('DBL', DBL, TY_DBL, NAT)):
    for pt_name, pt in (('v', V('v', NAT)), ('s v', S(V('v', NAT)))):
        for cn, C in copoints(Bsort)[:2]:
            row = []
            for VB in (6, 9, 12):
                r = e1(M, TY, point(pt) + C, VB=VB)
                row.append('VB%d: %d cls%s' % (VB, r['classes'], ' ovf' if r['ovf'] else ''))
            print('   %s vs [-i(%s)] + %-4s %s' % (name, pt_name, cn, '; '.join(row)))
    print('   %s: R_c+ H3_c at the extended location: %s' % (name, h3c_base(M, TY, point(num(1)) + copoints(Bsort)[1][1])))

print()
print('== (3) probe relations (E-rec pole, slice reading), n <= 12')
for name, M, TY, Bsort, ref in (('PAR', PAR, TY_PAR, TWO, parity_ref), ('DBL', DBL, TY_DBL, NAT, lambda n: num(2 * n))):
    bad = 0
    rel = []
    for n in range(13):
        passing = []
        for d in probes(Bsort, 2 * n + 4):
            vv, _ = fs_verdict(M, TY, point(num(n)) + [((+1, 'o', d),)], VB=n + 8)
            if vv.startswith('pass'):
                passing.append(d)
        rel.append('%d->%s' % (n, ','.join(RE.tstr(d) for d in passing)))
        bad += passing != [ref(n)]
    print('   %s: %s' % (name, ' '.join(rel)))
    print('   %s: inputs whose passing probes are not exactly {reference}: %d' % (name, bad))
print('time %.1fs' % (time.time() - t0))
