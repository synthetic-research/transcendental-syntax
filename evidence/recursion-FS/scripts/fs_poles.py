"""FS: the poles compared pair by pair.  For the slice's members and composites, over the input-
anchored battery (c <= 6), and over generic, partial and point-free interface tests: the verdict on
the slice's reading (two-waiver universe, E1 exact anchored count), on RE's (U_c^rec, E2), and VR's
executor E3 (its universe is RE's member-as-one-vertex form; 'pass?' is read as pass, as VR's report
makes it exact by hand at closed points).  Verdicts on generic tests are failures with >= 2 classes,
exact whatever the overflow.
"""
import os
import sys
import time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403

t0 = time.time()
ITEMS = [('PAR', PAR, TY_PAR, TWO), ('DBL', DBL, TY_DBL, NAT)]
for g in ('not', 'toN'):
    G, TYG = case_arrow(g)
    P, T = RE.cut_union(PAR, G, TY_PAR, TYG, TWO)
    ITEMS.append(('%s o PAR' % g, P, T, TYG['o']))
for g in ('pred', 'iszero'):
    G, TYG = case_arrow(g)
    P, T = RE.cut_union(DBL, G, TY_DBL, TYG, NAT)
    ITEMS.append(('%s o DBL' % g, P, T, TYG['o']))
for h in ('swap01', 'pred'):
    H, TYH = case_arrow(h)
    P, T = RE.cut_union(H, PAR, TYH, TY_PAR, NAT)
    ITEMS.append(('PAR o %s' % h, P, T, TWO))
    P, T = RE.cut_union(H, DBL, TYH, TY_DBL, NAT)
    ITEMS.append(('DBL o %s' % h, P, T, NAT))


def norm(v):
    if v.startswith('fail(U'):
        return 'failU'
    return v.rstrip('?')


tot = d_re = d_vr = 0
for name, M, TY, Bsort in ITEMS:
    dd_re = dd_vr = n = 0
    tests = []
    for c in range(7):
        for tname, T0 in in_battery(Bsort, 2 * c + 6):
            tests.append(point(num(c)) + T0)
    v = V('v', NAT)
    for cn, C in copoints(Bsort)[:2]:
        tests.append(point(v) + C)
        tests.append(point(S(v)) + C)
    for d in probes(Bsort, 2)[:2]:
        tests.append([((+1, 'o', d),)])
    for T in tests:
        f, _ = fs_verdict(M, TY, T, VB=16)
        r, _ = e2_verdict(M, TY, T, VB=16)
        e, _, _ = e3_verdict(M, T, VB=20)
        nf, nr, ne = norm(f), norm(r), norm(e)
        # FS's two-waiver failures and RE's universe failures are both 'fail' as verdicts
        nf = 'fail' if nf == 'failU' else nf
        nr = 'fail' if nr == 'failU' else nr
        ne = 'fail' if ne.startswith('fail') else ne
        n += 1
        dd_re += nf != nr
        dd_vr += nf != ne
        if nf != ne:
            e2b, k2, o2 = e3_verdict(M, T, VB=24)
            print('     VR differs on %s: [%s]: slice %s, VR at VB 20 %s; VR at VB 24 %s (%d cls, ovf %s)'
                  % (name, ' + '.join(RE.cstr([st]) if st else '[]' for st in T), f, e, e2b, k2, o2))
    tot += n
    d_re += dd_re
    d_vr += dd_vr
    print('   %-16s tests %3d; slice pole vs RE pole: %d difference(s); vs VR executor: %d' % (name, n, dd_re, dd_vr))
print('   total %d; differences with RE: %d; with VR: %d' % (tot, d_re, d_vr))
print('time %.1fs' % (time.time() - t0))
