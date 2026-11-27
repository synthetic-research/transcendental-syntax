# vj_fibres.py -- fibres of p and pred (J2.1, J2.2, J4.1), Phi (J5.1), the invariant (J6.1).
# Model: vjlib (Fam_x(M_c) on case types).  Bounds are printed with each item.
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vjlib import *

def nm(G):
    names = {1: 'U', 2: 'B', 3: 'E'}
    return ' par '.join(names.get(A[1], 'P%d' % A[1]) if isF(A) else 'N' for A in G)

print('== (1) J2.1: sections of p at finite stages, all sigma, by enumeration of Hom(Delta, E)')
fib = {0: 2, 1: 1}   # |p^-1(a)|, |p^-1(b)|
stages = [(U,), (B,), (E,), (U, U), (B, B), (U, B), (B, E)]
for G in stages:
    sig = homs(G, (B,))
    us = homs(G, (E,))
    rows = []
    allok = True
    for s in sig:
        cnt = sum(1 for u in us if comp(p_arr, u) == s)
        l = s[0][0]
        pred_cnt = 1
        for d in range(G[l][1]):
            pred_cnt *= fib[ev(s[1][0], d)]
        allok &= (cnt == pred_cnt)
        rows.append('%s@%d:%d' % (''.join('ab'[ev(s[1][0], d)] for d in range(G[l][1])), l, cnt))
    print('  stage %-8s: %s ; formula prod|p^-1(sigma(d))| on sigma\'s leaf holds: %s' % (nm(G), ' '.join(rows), allok))

print('== (2) J2.1: sections of p at stage N, counted by normal-form depth of u (u: N -> E, depth <= 6)')
def pat(head, c):  # N -> B or E with constant tail
    return mk_pat(len(head), head, ('c', c))
sigmas_N = {
    'const b': pat((), 1),
    'iz (0->a, s(x)->b)': pat((0,), 1),
    '0->a,1->b,2->a,s^3(x)->b': pat((0, 1, 0), 1),
    'const a': pat((), 0),
    '0->b, s(x)->a': pat((1,), 0),
}
uN = maps1(N, E, K=6)
for name, s in sigmas_N.items():
    sa = ((0,), (s,))
    counts = []
    for k in range(7):
        counts.append(sum(1 for u in uN if depth(u) <= k and comp(p_arr, ((0,), (u,))) == sa))
    print('  sigma = %-26s: depth<=0..6: %s' % (name, counts))

print('== (3) J2.2: the fibre presheaves F_sigma(Theta, tau) = Tm_Theta(sigma o tau) on C_c/B')
objs = []
for Th in [(U,), (B,), (E,), (U, U), (B, E)]:
    for t in homs(Th, (B,)):
        objs.append((Th, t))
print('  objects (Theta, tau): %d' % len(objs))
uss = {Th: homs(Th, (E,)) for Th in [(U,), (B,), (E,), (U, U), (B, E)]}
consts = {'const a': ((0,), (('fun', (0, 0)),)), 'const b': ((0,), (('fun', (1, 1)),)),
          'id': ((0,), (('fun', (0, 1)),)), 'swap': ((0,), (('fun', (1, 0)),))}
pres = {}
for name, s in consts.items():
    sizes = []
    for Th, t in objs:
        st = comp(s, t)
        sizes.append(sum(1 for u in uss[Th] if comp(p_arr, u) == st))
    pres[name] = sizes
    print('  F_%-8s: %s' % (name, sizes))
iB = [i for i, (Th, t) in enumerate(objs) if Th == (B,) and t == idarrow((B,))][0]
print('  at the terminal object (B, id): ' + ', '.join('%s %d' % (n, pres[n][iB]) for n in pres))
# naturality sanity: F_sigma is a presheaf (u o rho is a section over sigma o tau o rho)
bad = 0
for Th, t in objs:
    for Th2 in [(U,), (B,), (U, U)]:
        for rho in homs(Th2, Th):
            for name, s in consts.items():
                st = comp(s, t)
                for u in uss[Th]:
                    if comp(p_arr, u) == st:
                        if comp(p_arr, comp(u, rho)) != comp(st, rho):
                            bad += 1
print('  presheaf action u |-> u o rho preserves sections: failures %d' % bad)

print('== (4) J4.1: sections of pred')
# stage U: closed points
print('  stage U: ' + ', '.join('over %d: %d' % (n, sum(1 for m in range(12) if ev(PRED, m) == n)) for n in range(5)))
ok = True
for G in [(U,), (B,), (E,)]:
    for s in homs(G, (N,), V=3):
        us = homs(G, (N,), V=5)
        cnt = sum(1 for u in us if comp(pred_arr, u) == s)
        zeros = sum(1 for d in range(G[0][1]) if ev(s[1][0], d) == 0)
        ok &= (cnt == 2 ** zeros)
print('  finite stages U, B, E, sigma values <= 3, u values <= 5: count == 2^#zeros for all sigma: %s' % ok)
uNN = maps1(N, N, K=4, V=6, D=4)
print('  stage N: %d maps N -> N enumerated (depth <= 4, values <= 6, shifts -k..4)' % len(uNN))
sig = {
    'id': ident(N), 's': SUCC, 'pred': PRED, 's o pred': comp1(SUCC, PRED),
    'const 1': mk_pat(0, (), ('c', 1)), 'const 0': mk_pat(0, (), ('c', 0)),
    '0->1,1->0,s^2(x)->s(x)': mk_pat(2, (1, 0), ('s', -1)),
}
for name, s in sig.items():
    secs = [u for u in uNN if comp1(PRED, u) == s]
    counts = [sum(1 for u in secs if depth(u) <= k) for k in range(5)]
    extra = ''
    if name == 'id':
        extra = ' ; sections: ' + ' | '.join(show1(u) for u in secs)
    print('  over %-24s: depth<=0..4: %s%s' % (name, counts, extra))

print('== (5) J5.1: the comparison functor Phi to FinSet: |arrows| / |images| / |functions|')
objs5 = [(U,), (B,), (E,), (U, U), (U, B), (B, B), (B, E)]
for G in objs5:
    row = []
    for D in objs5:
        hs = homs(G, D)
        imgs = set(phi_fun(a, G) for a in hs)
        nfun = 1
        for _ in itertools.product(*[range(A[1]) for A in G]):
            pass
        dom = 1
        for A in G: dom *= A[1]
        cod = 1
        for A in D: cod *= A[1]
        nfun = cod ** dom
        tag = ('F' if len(imgs) == nfun else 'f') + ('I' if len(imgs) == len(hs) else 'i')
        row.append('%s:%d/%d/%d%s' % (nm(D), len(hs), len(imgs), nfun, tag))
    print('  from %-8s: %s' % (nm(G), ' '.join(row)))
print('  (tag: F = full, f = not full; I = faithful, i = not faithful)')

print('== (6) J6.1: is a unary family between finite types "a proposition times a constant"?')
# single-leaf stages: fibre sizes over inhabited sigma at one stage
def fibre_sizes(pm, X, A, G):
    parr = ((0,), (pm,))
    us = homs(G, (X,))
    res = {}
    for s in homs(G, (A,)):
        c = sum(1 for u in us if comp(parr, u) == s)
        if c:
            res[(s[0], s[1][0][1])] = c
    return res
cases = [('p: E -> B', P_MAP, E, B), ('!: E -> U', ('fun', (0, 0, 0)), E, U),
         ('q: P4 -> B (fibres 2,2)', ('fun', (0, 0, 1, 1)), Fn(4), B)]
for name, pm, X, A in cases:
    for G in [(U,), (B,), (U, B)]:
        fs = fibre_sizes(pm, X, A, G)
        print('  %-24s stage %-8s inhabited fibre sizes: %s' % (name, nm(G), sorted(set(fs.values()))))
print('  At stage U par B, any "P(sigma) x Q(Theta)" family has one inhabited size per stage;')
print('  a "P x Hom(-,K)" family has even sizes at U par U:')
for name, pm, X, A in cases:
    fs = fibre_sizes(pm, X, A, (U, U))
    print('  %-24s stage U par U inhabited fibre sizes: %s' % (name, sorted(set(fs.values()))))
print('  |Hom(U par U, K)| for K = U, B, E, U par U: %s' % [len(homs((U, U), K)) for K in [(U,), (B,), (E,), (U, U)]])
