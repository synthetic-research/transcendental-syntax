"""E1: the shape B_rec, determinacy, disjointness, exhaustiveness and SCT of the zoo, and which
clause of R_c+'s universe (H3_c, read by VIK's unchanged analyse) rejects is-even.
Second executor: VIK's vikx.analyse (copied unchanged into exec-copies/vik)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, 'exec-copies', 'vik'))
from zoo import *
import vikx

print('== (1) is-even, literally H\'s (input p renamed i):')
print('   ', cstr(ISEVEN))
print('   R_c+ universe (VIK analyse, member side only, no test):', vikx.analyse(ISEVEN, [], TY_ISEVEN)[:2])
# drop the uneven alternative to see the next clause
even_only = [st for st in ISEVEN if st[1][1] == 'o' or st[0][1] == 'k']
print('   with the p-split made even (recursive call removed):', vikx.analyse(even_only, [], TY_ISEVEN)[:2])
# the skeleton partner clause at k: the k-split's + bundle faces the p-alternative's and its own - bundle
kpart = [st for st in ISEVEN if st[0][1] == 'k']
print('   the k-split alone (self-loop at k):', vikx.analyse(kpart, [], TY_ISEVEN)[:2])
# and the consumer at o faces two - bundles (p-split's and k-split's)
print('   is-even against the consumer [+o(w)] (VIK analyse):',
      vikx.analyse(ISEVEN, [((+1, 'o', V('w', TWO)),)], TY_ISEVEN)[:2])
# VIK's analyse stops at the first clause.  The skeleton-partner clause, computed directly:
# vertices = per-site splits (all stars with a + ray at a site, >= 2) with bundle ports (site, sign).
cons = [((+1, 'o', V('w', TWO)),)]
stars = [('M', st) for st in ISEVEN] + [('T', st) for st in cons]
splitof = {}
for sd in ('M', 'T'):
    for site in ('i', 'k', 'o'):
        hs = [g for g, (s_, st) in enumerate(stars) if s_ == sd and any(r[0] == +1 and r[1] == site for r in st)]
        if len(hs) >= 2:
            for g in hs:
                splitof[g] = '%s-split@%s' % (sd, site)
ports = set()
for g, (sd, st) in enumerate(stars):
    for j, r in enumerate(st):
        v = splitof.get(g, '%s-star%d' % (sd, g))
        ports.add((v, r[1], r[0]))
print('   skeleton ports and their partners (typed duality: same site, opposite sign):')
for p in sorted(ports):
    partners = sorted(q for q in ports if q[1] == p[1] and q[2] == -p[2])
    flag = '   <- more than one partner: H3_c fails' if len(partners) > 1 else ''
    print('     %-22s %s  partners: %s%s' % (p[0], ('+' if p[2] > 0 else '-') + p[1],
          ', '.join(q[0] + ('+' if q[2] > 0 else '-') + q[1] for q in partners), flag))
print()


def report(name, Phi, TY, checkfun=None, B=None, nmax=40):
    bad = shape_check(Phi, TY)
    ok, wit = sct(Phi)
    ex = exhaustive_sites(Phi, TY)
    line = '%-28s stars=%2d  B_rec=%s  determinate=%s  disjoint=%s  exhaustive=%s  SCT=%s' % (
        name, len(Phi), 'yes' if not bad else bad, determinate(Phi), disjoint(Phi),
        all(v is True for v in ex.values()), ok if ok is not None else wit)
    print(line)
    if checkfun is not None:
        mism = 0
        maxlen = 0
        for n in range(nmax + 1):
            st, out, tr = run(Phi, num(n))
            maxlen = max(maxlen, len(tr))
            if st != 'halt' or out != checkfun(n):
                mism += 1
        print('%-28s runs n=0..%d: %d mismatches with the reference function, longest run %d steps'
              % ('', nmax, mism, maxlen))


print('== (2) the zoo: shape, properties, SCT, and runs against the reference function')
report('is-even (H)', ISEVEN, TY_ISEVEN, parity)
report('is-even unrolled x4', ISEVEN4, TY_ISEVEN4, parity)
Phi, TY = fold_parity()
report('fold(2, a, not)', Phi, TY, parity)
# eventually periodic: preperiod 3, period 4 into 2
tbl = [A_, A_, B_, A_, B_, B_, A_]
Phi, TY = eventually_periodic(tbl, 3, 4, TWO)
report('ev. periodic mu=3 lam=4', Phi, TY, ep_function(tbl, 3, 4))
# finite-carrier folds: 3 with a 3-cycle, and 3 with preperiod 1 then a 2-cycle
c0, c1, c2 = INL(A_), INL(B_), INR(STAR)
CYC3 = [(c0, c1), (c1, c2), (c2, c0)]
PRE = [(c0, c1), (c1, c2), (c2, c1)]
Phi, TY = fold(THREE, c0, CYC3)
report('fold(3, c0, 3-cycle)', Phi, TY, lambda n: [c0, c1, c2][n % 3])
Phi, TY = fold(THREE, c0, PRE)
report('fold(3, c0, 0->1->2->1)', Phi, TY, lambda n: c0 if n == 0 else (c1 if n % 2 == 1 else c2))
Phi, TY = doubling()
report('doubling fold(N, 0, ss)', Phi, TY, lambda n: num(2 * n))
Phi, TY = halving_fold()
report('fold(N x 2, (0,a), half)', Phi, TY, lambda n: PAIR(num(n // 2), A_ if n % 2 == 0 else B_))
Phi, TY = troot_fold()
report('fold(N x N, (0,0), tri)', Phi, TY, None)
Phi, TY = cantor_dec()
report('cantor dec fold(N x N)', Phi, TY, None)
Phi, TY = fold(NAT, ZERO, SUCC)
report('fold(N, 0, s) = id_rec', Phi, TY, lambda n: num(n))
print()
print('== (3) negative controls for SCT (must fail):')
loop = [((+1, 'i', y), (-1, 'k', y)), ((+1, 'k', y), (-1, 'k', y))]
report('[+k(y),-k(y)] loop', loop, {'i': NAT, 'k': NAT, 'o': NAT})
grow = [((+1, 'i', y), (-1, 'k', y)), ((+1, 'k', ZERO), (-1, 'o', ZERO)), ((+1, 'k', S(y)), (-1, 'k', S(y, 2)))]
report('[+k(s y),-k(ss y)] grows', grow, {'i': NAT, 'k': NAT, 'o': NAT})
swap = [((+1, 'i', PAIR(m_, n_)), (-1, 'k', PAIR(m_, n_))), ((+1, 'k', PAIR(ZERO, n_)), (-1, 'o', n_)),
        ((+1, 'k', PAIR(S(m_), n_)), (-1, 'k', PAIR(n_, m_)))]
print('positive control (no single decreasing variable, but SCT holds; it terminates):')
report('swap loop pair(s m,n)->(n,m)', swap, {'i': NN, 'k': NN, 'o': NAT})
for mm in range(6):
    for nn in range(6):
        assert run(swap, PAIR(num(mm), num(nn)))[0] == 'halt'
print('   swap loop halts on all m, n < 6: checked')
# a genuinely terminating constellation that SCT rejects (the diagonal enc by stepping back)
enc_back = [((+1, 'i', PAIR(m_, n_)), (-1, 'k', PAIR(PAIR(m_, n_), ZERO))),
            ((+1, 'k', PAIR(PAIR(ZERO, ZERO), V('c', NAT))), (-1, 'o', V('c', NAT))),
            ((+1, 'k', PAIR(PAIR(m_, S(n_)), V('c', NAT))), (-1, 'k', PAIR(PAIR(S(m_), n_), S(V('c', NAT))))),
            ((+1, 'k', PAIR(PAIR(S(m_), ZERO), V('c', NAT))), (-1, 'k', PAIR(PAIR(ZERO, m_), S(V('c', NAT)))))]
report('cantor enc by stepping back', enc_back, {'i': NN, 'k': Prod(NN, NAT), 'o': NAT})
print('   (enc_back terminates on every input but has no SCT certificate: SCT is sufficient only)')
for mm in range(4):
    for nn in range(4):
        st, out, tr = run(enc_back, PAIR(num(mm), num(nn)))
        assert st == 'halt' and nat_of(out) == (mm + nn) * (mm + nn + 1) // 2 + nn
print('   enc_back computes (m+n)(m+n+1)/2 + n on m, n < 4: checked')
