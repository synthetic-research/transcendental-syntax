"""J2 (b) and the equalities: three checks. Evidence only. E1 = vh loop, E2 = vtb loop (rjlib).
(1) Point-free output tests unfold a recursion backwards: rec-const-a, is-even and const-a against
    [+o(a)] and [+o(w)] alone (no input point), full search, partner conditions off.
(2) Input-anchored closed probes [-p(c)] + [+o(d)]: rec-const-a and const-a agree (anchored at
    the point: exact by the hand lemma for point-rooted constellations).
(3) Finite types, baseline regime (H3_c on): the pad-uneven split
    f = [+i(a), -o(a)] + [+i(b), -o(b), pad(l)] at {i : 2, o : 2} against the generic sequent test
    and the closed ones: a member under (b) (closed sequent tests) that is not a member under P_sh.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rjlib import vh_count, vtb_count, sh_verdict, ISEVEN, TY_EVEN, ray, num, S, var, A_, B_, \
    Z, NAT, TWO  # noqa: E402

T0 = time.time()
x, y = var('x', NAT), var('y', NAT)
REC_A = [[ray(+1, 'p', Z), ray(-1, 'o', A_)], [ray(+1, 'p', S(y)), ray(-1, 'k', y)],
         [ray(+1, 'k', Z), ray(-1, 'o', A_)], [ray(+1, 'k', S(y)), ray(-1, 'k', y)]]
CONST_A = [[ray(+1, 'p', x), ray(-1, 'o', A_)]]
print('(1) point-free tests (no input point): classes at VB 6 / 8 / 10, E1 | E2')
for nm, M in (('const-a', CONST_A), ('rec-const-a', REC_A), ('is-even (H)', ISEVEN)):
    for tn, T in (('[+o(a)]', [[ray(+1, 'o', A_)]]), ('[+o(w)]', [[ray(+1, 'o', var('w', TWO))]])):
        c1 = [vh_count(M, T, TY_EVEN, VB, 'none') for VB in (6, 8, 10)]
        c2 = [vtb_count(M, T, TY_EVEN, VB, 'none') for VB in (6, 8, 10)]
        print('    %-12s vs %-8s E1 %s | E2 %s' % (
            nm, tn, ' '.join('%d%s' % (r['n_cls'], '+' if r['ovf'] else '') for r in c1),
            ' '.join('%d%s' % (r['n_cls'], '+' if r['ovf'] else '') for r in c2)))
print('    ("+" = overflow; a growing count with overflow means unboundedly many classes)')

print('(2) closed probes [-p(c)] + [+o(d)], anchored at the point (E1 / E2 verdicts)')
diff = 0
for c in range(8):
    row = []
    for d, dn in ((A_, 'a'), (B_, 'b')):
        T = [[ray(-1, 'p', num(c))], [ray(+1, 'o', d)]]
        v = []
        for M in (CONST_A, REC_A):
            r1 = vh_count(M, T, TY_EVEN, c + 6, 'none', roots=[len(M)])
            r2 = vtb_count(M, T, TY_EVEN, c + 6, 'none', roots=[len(M)])
            v.append((sh_verdict(r1), sh_verdict(r2)))
        diff += (len({v[0][0], v[0][1], v[1][0], v[1][1]}) != 1)
        row.append('%s:%s/%s' % (dn, v[0][0][0], v[1][0][0]))
    print('    c=%d  (const-a/rec-const-a) %s' % (c, '  '.join(row)))
print('    probes where the two constellations or the two executors disagree: %d' % diff)

print('(3) the pad-uneven split at {i : 2, o : 2}, baseline H3_c (E1 / E2 classes)')
TYB = {'i': TWO, 'o': TWO}
PADF = [[ray(+1, 'i', A_), ray(-1, 'o', A_)], [ray(+1, 'i', B_), ray(-1, 'o', B_),
                                                 ('pad', ('f', 'l', ()))]]
ETA = [[ray(+1, 'i', A_), ray(-1, 'o', A_)], [ray(+1, 'i', B_), ray(-1, 'o', B_)]]
w = var('w', TWO)
for nm, M in (('pad-uneven', PADF), ('eta_2', ETA)):
    out = []
    for pn, pt in (('v', var('v', TWO)), ('a', A_), ('b', B_)):
        for cn, C in (('empty', []), ('eps', [[ray(+1, 'o', w)]]),
                      ('split', [[ray(+1, 'o', A_)], [ray(+1, 'o', B_)]])):
            T = [[ray(-1, 'i', pt)]] + C
            r1, r2 = vh_count(M, T, TYB, 8, 'h3c'), vtb_count(M, T, TYB, 8, 'h3c')
            out.append('%s/%s:%s%s' % (pn, cn, sh_verdict(r1)[0], sh_verdict(r2)[0]))
    print('    %-10s %s' % (nm, ' '.join(out)))
print('    (p = pass, f = fail; first letter E1, second E2)')
print('time %.1fs' % (time.time() - T0))

print('(4) an output-free alternative: f0 = [+i(a), -o(a)] + [+i(b)] at {i : 2, o : 2}')
F0 = [[ray(+1, 'i', A_), ray(-1, 'o', A_)], [ray(+1, 'i', B_)]]
for part in ('h3c', 'noeven'):
    out = []
    for pn, pt in (('v', var('v', TWO)), ('a', A_), ('b', B_)):
        for cn, C in (('empty', []), ('eps', [[ray(+1, 'o', w)]]),
                      ('split', [[ray(+1, 'o', A_)], [ray(+1, 'o', B_)]]),
                      ('probe-a', [[ray(+1, 'o', A_)]]), ('probe-b', [[ray(+1, 'o', B_)]])):
            T = [[ray(-1, 'i', pt)]] + C
            r1, r2 = vh_count(F0, T, TYB, 8, part), vtb_count(F0, T, TYB, 8, part)
            out.append('%s/%s:%s%s' % (pn, cn, sh_verdict(r1)[0], sh_verdict(r2)[0]))
    print('    partner=%-7s %s' % (part, ' '.join(out)))
print('time %.1fs' % (time.time() - T0))
