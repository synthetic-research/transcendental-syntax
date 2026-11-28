"""e0: smoke test of et.py (over vta.py) and gcx0.py (over gcx.py): sorts with 0 under Z2, basic
verdicts on both executors, and the first composites with the empty arrow."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et
from et import ONE, ZERO, TWO, Sum, Prod, Vr, UNIT, A_, B_, ray, values, terms
import gcx0

print('== terms (Z2) ==')
for s in [ZERO, Sum(ONE, ZERO), Sum(ZERO, ONE), Prod(TWO, ZERO), Sum(TWO, ZERO), Prod(Sum(ONE, ZERO), TWO)]:
    ts = terms(s)
    print('  T_%s: %d terms, %d closed values: %s' % (et.sname(s), len(ts), len(values(s)),
                                                   ', '.join(et.vta.tstr(t) for t in ts[:6])))

print('== verdicts on both executors: points of 2 against consumer tests at {q} ==')
TY = {'q': TWO}
pts = [et.point(A_, 'q'), et.point(B_, 'q'), et.point(Vr('v', TWO), 'q')]
tests = et.consumer_families(TWO, 'q')
agree = dis = 0
for P in pts:
    for T in tests:
        a = et.p_vta(P, T, TY)
        b = et.p_gcx(P, T, TY)
        agree += (a == b)
        dis += (a != b)
print('  %d agreements, %d disagreements' % (agree, dis))

print('== composites ==')
idB = et.ident(TWO)
h = et.arrow([(A_, B_), (B_, A_)])          # swap on 2
for mode in ('conceal', 'freeze'):
    R, info = et.compose(h, idB, TWO, TWO, TWO, mode=mode)
    print('  swap o id_2 [%s]: %s  %s' % (mode, et.vta.cstr(et.unlabel(R)), info))
    R, info = et.compose(h, [], ZERO, TWO, TWO, mode=mode)
    print('  swap o (empty 0->2) [%s]: %s  %s' % (mode, et.vta.cstr(et.unlabel(R)), info))
    R, info = et.compose([], [], ZERO, ZERO, ZERO, mode=mode)
    print('  empty o empty through 0, exempt wire [%s]: %s  %s' % (mode, et.vta.cstr(et.unlabel(R)), info))
    R, info = et.compose([], [], ZERO, ZERO, ZERO, mode=mode, wire_on_empty=False)
    print('  empty o empty through 0, empty wiring [%s]: %s  %s' % (mode, et.vta.cstr(et.unlabel(R)), info))

print('== gcx0 composites ==')
g_h = et.to_gcx(h)
g_id = et.to_gcx(idB)
for d in ('conceal', 'freeze', 'dead'):
    R, info = gcx0.compose0(g_h, [], '0', gcx0.TWO, gcx0.TWO, dangling=d)
    print('  swap o empty [%s]: %s  %s' % (d, R if R == gcx0.DEAD else gcx0.cstr(R), info))
    R, info = gcx0.compose0(g_h, g_id, gcx0.TWO, gcx0.TWO, gcx0.TWO, dangling=d)
    print('  swap o id_2 [%s]: %s  %s' % (d, R if R == gcx0.DEAD else gcx0.cstr(R), info))
