"""k0: smoke test of iklib on N, on both executors. Evidence only."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from iklib import *  # noqa: F401,F403
import iklib as L

T0 = time.time()
TY = {'i': NAT, 'o': NAT}
pred = [(Z, Z), (S(var('x', NAT)), var('x', NAT))]
succ = [(var('x', NAT), S(var('x', NAT)))]
idN = [(var('x', NAT), var('x', NAT))]
etaN = [(Z, Z), (S(var('x', NAT)), S(var('x', NAT)))]

print('== typing: pred on E1 typed:', L.vh.typed(arrow(pred), TY), ' on E2:',
      L.vtb.typed(const2(arrow(pred)), TY2(TY)))
# probes
for f, name in [(pred, 'pred'), (succ, 'succ'), (idN, 'id'), (etaN, 'eta')]:
    row = []
    for c in range(3):
        for d in range(3):
            a, b, ag = both(arrow(f), point(num(c)) + consumers([num(d)]), TY)
            if ag == 'pass':
                row.append('%d->%d' % (c, d))
    print('probes passed by %-5s:' % name, row)

# sequent tests for pred with the generic point and a split co-point
v = var('v', NAT)
for C in [[], [[ray(+1, 'o', var('w', NAT))]], consumers([Z, S(var('y', NAT))]),
          consumers([Z, num(1), S(var('y', NAT), 2)])]:
    print('pred vs [-i(v)] + %s :' % L.vh.cstr(C), both(arrow(pred), point(v) + C, TY))

# composition
for (f, g, nm) in [(pred, pred, 'pred.pred'), (succ, pred, 'pred.succ'), (pred, succ, 'succ.pred')]:
    c1, fr1 = compose1(arrow(f), arrow(g), NAT)
    c2, fr2 = compose2(arrow(f), arrow(g), NAT)
    p1, p2 = present(c1), present(c2)
    bw = branchwise(f, g)
    print('%s: E1 %s | E2 %s | branchwise %s | same ps: %s frozen %d %d' % (
        nm, arrow_str(p1), arrow_str(p2), arrow_str(bw),
        canon(c1) == canon(c2) == canon_f(bw), fr1, fr2))

# compound sorts
N2 = PROD(NAT, TWO)
NN = SUM(NAT, NAT)
x = var('x', NAT)
f = [(PAIR(x, A_), INL(x)), (PAIR(x, B_), INR(x))]
print('N x 2 -> N + N typed E1/E2:', L.vh.typed(arrow(f), {'i': N2, 'o': NN}),
      L.vtb.typed(const2(arrow(f)), TY2({'i': N2, 'o': NN})))
print('member-ish test generic:', both(arrow(f), point(var('v', N2)) + [[ray(+1, 'o', var('w', NN))]],
                                     {'i': N2, 'o': NN}))
print('time %.1fs' % (time.time() - T0))
