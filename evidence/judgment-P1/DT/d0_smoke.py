"""DT smoke test: my execution versus the hand formulas and VTb's execution (vtb.execute via
varrows.cut); the two verdict engines on graph probes and on the shared/independent test."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'ex'))
import dt  # noqa: E402
from dt import V, ray, pair, inl, inr, UNIT, A_, B_, ONE, TWO, THREE, Prod  # noqa: E402
import varrows  # noqa: E402

print('== 1. composites of f = [+i(x), -o(v)] (A = 1, B = 2): Study 8 example')
x1, v2 = V('x', ONE), V('v', TWO)
f = dt.cand([(x1, v2)])
L, R = dt.copy_par_sides(f, ONE, TWO)
print('delta_B o f       :', dt.cstr(L[0]), '| ovf', L[1], 'diagrams', L[2], 'frozen', L[3])
print('(f par f) o delta :', dt.cstr(R[0]), '| ovf', R[1], 'diagrams', R[2], 'frozen', R[3])
Lx, Rx = dt.copy_times_sides(f, ONE, TWO)
print('Diag_B o f        :', dt.cstr(Lx[0]), '| frozen', Lx[3])
print('(f x f) o Diag_A  :', dt.cstr(Rx[0]), '| frozen', Rx[3])
E = dt.discard_side(f, TWO)
print('eps_B o f         :', dt.cstr(E[0]), '| frozen', E[3])

print('\n== 2. the same through VTb execution (varrows.cut), compared up to ~ps')
def vtb_cut(F, G, pairs):
    Fb, Gb = dt.to_vtb(F), dt.to_vtb(G)
    pb = [(a, b, dt._ty_vtb(s)) for a, b, s in pairs]
    stars, n, frozen = varrows.cut(Fb, Gb, pb, VB=12)
    return stars, n, frozen

import vtb  # noqa: E402
def ps_vtb(X):
    return vtb.canon_ps(X)

cases = []
x2 = V('x', TWO)
y2 = V('y', TWO)
cases.append(('id_2', dt.cand([(x2, x2)]), TWO, TWO))
cases.append(('swap', dt.cand([(A_, B_), (B_, A_)]), TWO, TWO))
cases.append(('fresh 1->2', dt.cand([(x1, v2)]), ONE, TWO))
cases.append(('partial a->v', dt.cand([(A_, v2)]), TWO, TWO))
cases.append(('a->a, b->v', dt.cand([(A_, A_), (B_, v2)]), TWO, TWO))
w22 = V('w', Prod(TWO, TWO))
cases.append(('2 -> 2x2 pair(x,v)', dt.cand([(x2, pair(x2, v2))]), TWO, Prod(TWO, TWO)))
ok_all = True
for name, g, A, B in cases:
    # delta side
    mine = dt.wired_cut(g, dt.delta(B), [('o', 'i', B)])[0]
    theirs = vtb_cut(g, dt.delta(B), [('o', 'i', B)])[0]
    e1 = dt.canon_ps(mine)
    e2 = ps_vtb(theirs)
    # compare by converting mine to vtb and canonising there
    e1b = ps_vtb(dt.to_vtb(mine))
    m2 = dt.wired_cut(dt.delta(A, i='i', o0='c0', o1='c1'), dt.par2(g), [('c0', 'i0', A), ('c1', 'i1', A)])[0]
    t2 = vtb_cut(dt.delta(A, i='i', o0='c0', o1='c1'), dt.par2(g), [('c0', 'i0', A), ('c1', 'i1', A)])[0]
    same1 = (e1b == e2)
    same2 = (ps_vtb(dt.to_vtb(m2)) == ps_vtb(t2))
    ok_all &= same1 and same2
    print('%-22s delta o f: mine == VTb %s | (f par f) o delta: mine == VTb %s' % (name, same1, same2))
    print('    delta o f       =', dt.cstr(mine))
    print('    (f par f) o del =', dt.cstr(m2))
print('all composites agree with VTb execution:', ok_all)

print('\n== 3. verdict engines: graph probes on f = [+i(x), -o(v)] at {i:1, o:2}')
TY = {'i': ONE, 'o': TWO}
for d in (A_, B_):
    T = [[ray(-1, 'i', UNIT)], [ray(+1, 'o', d)]]
    print('probe d=%s:' % dt.tstr(d), dt.both(f, T, TY))

print('\n== 4. the shared/independent tree test at {i:1, o0:2, o1:2}')
TY3 = {'i': ONE, 'o0': TWO, 'o1': TWO}
T = [[ray(-1, 'i', UNIT)], [ray(+1, 'o0', A_)], [ray(+1, 'o1', B_)]]
print('delta o f        :', dt.both(L[0], T, TY3))
print('(f par f) o delta:', dt.both(R[0], T, TY3))
T2 = [[ray(-1, 'i', UNIT)], [ray(+1, 'o0', A_)], [ray(+1, 'o1', A_)]]
print('same values a,a  :', dt.both(L[0], T2, TY3), dt.both(R[0], T2, TY3))

print('\n== 5. x-form graph probe at {i:1, o:2x2}, d = pair(a,b)')
TYx = {'i': ONE, 'o': Prod(TWO, TWO)}
T = [[ray(-1, 'i', UNIT)], [ray(+1, 'o', pair(A_, B_))]]
print('Diag o f        :', dt.both(Lx[0], T, TYx))
print('(f x f) o Diag  :', dt.both(Rx[0], T, TYx))

print('\n== 6. typed-universe check of the composites alone')
for nm, X, TYc in (('delta o f', L[0], TY3), ('(f par f) o delta', R[0], TY3),
                   ('Diag o f', Lx[0], TYx), ('(f x f) o Diag', Rx[0], TYx),
                   ('eps o f', E[0], {'i': ONE})):
    print('%-18s' % nm, dt.in_Uc_alone(X, TYc))
