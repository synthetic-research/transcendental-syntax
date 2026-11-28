"""VDT: (A) the two-input star pack: is (pack par pack) o delta finite? On DT's own execution (copy of
dt.py) with its overflow flag printed, at several vertex bounds, and on mine.
(B) pads and the copy law on the nose (~ps): padded candidates, on DT's execution and on mine."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'dtcopy'))
import vx  # noqa: E402
import dt  # noqa: E402  (DT's code, unmodified copy)

print('== (A) pack = [+i0(x), +i1(y), -o(pair(x, y))] at {i0:2, i1:2, o:2x2}')
x2, y2 = dt.V('x', dt.TWO), dt.V('y', dt.TWO)
pack = [[dt.ray(+1, 'i0', x2), dt.ray(+1, 'i1', y2), dt.ray(-1, 'o', dt.pair(x2, y2))]]
A0 = A1 = dt.TWO
D = [[dt.ray(+1, 'i0', dt.V('x', A0)), dt.ray(-1, 'c00', dt.V('x', A0)), dt.ray(-1, 'c10', dt.V('x', A0))],
     [dt.ray(+1, 'i1', dt.V('y', A1)), dt.ray(-1, 'c01', dt.V('y', A1)), dt.ray(-1, 'c11', dt.V('y', A1))]]
F0 = dt.relabel(pack, {'i0': 'j00', 'i1': 'j01', 'o': 'o0'})
F1 = dt.relabel([dt.fresh_star(s) for s in pack], {'i0': 'j10', 'i1': 'j11', 'o': 'o1'})
for VB in (8, 12, 16, 20, 24):
    st, ovf, nd, fr = dt.wired_cut(D, F0 + F1, [('c00', 'j00', A0), ('c01', 'j01', A1), ('c10', 'j10', A0), ('c11', 'j11', A1)], VB=VB)
    print('  DT execution, VB=%2d: overflow=%s, correct saturated diagrams=%d, frozen=%d, stars:' % (VB, ovf, nd, fr))
    for s in st:
        print('       ', dt.cstr([s]))
# mine
X2, Y2 = vx.V('x', vx.TWO), vx.V('y', vx.TWO)
mpack = [[vx.ray(+1, 'i0', X2), vx.ray(+1, 'i1', Y2), vx.ray(-1, 'o', vx.pair(X2, Y2))]]
mD = [[vx.ray(+1, 'i0', X2), vx.ray(-1, 'c00', X2), vx.ray(-1, 'c10', X2)],
      [vx.ray(+1, 'i1', Y2), vx.ray(-1, 'c01', Y2), vx.ray(-1, 'c11', Y2)]]
mF = vx.relabel(mpack, {'i0': 'j00', 'i1': 'j01', 'o': 'o0'}) + vx.relabel(mpack, {'i0': 'j10', 'i1': 'j11', 'o': 'o1'})
for VB in (8, 12, 16):
    r = vx.wired_cut(mD, mF, [('c00', 'j00', A0), ('c01', 'j01', A1), ('c10', 'j10', A0), ('c11', 'j11', A1)], VB=VB)
    print('  my execution, VB=%2d: overflow=%s, infinite (a correct saturated diagram with a cycle)=%s, diagrams=%d'
          % (VB, r['overflow'], r['infinite'], r['ndiag']))
# delta o pack is finite
r = vx.wired_cut(mpack, vx.delta(vx.Prod(vx.TWO, vx.TWO)), [('o', 'i', vx.Prod(vx.TWO, vx.TWO))])
print('  delta o pack (mine):', vx.cstr(r['stars']), 'overflow', r['overflow'], 'infinite', r['infinite'])

print('\n== (B) pads and the copy law on the nose')
cands = [('2->2 id with a pad  [+i(x), -o(x), pad(l)]', dt.TWO, dt.TWO,
          [[dt.ray(+1, 'i', x2), dt.ray(-1, 'o', x2), dt.padr(('F', 'l', ()))]]),
         ('2->2 swap, one alternative padded', dt.TWO, dt.TWO,
          [[dt.ray(+1, 'i', dt.A_), dt.ray(-1, 'o', dt.B_), dt.padr(('F', 'l', ()))],
           [dt.ray(+1, 'i', dt.B_), dt.ray(-1, 'o', dt.A_)]]),
         ('1->2 const a with pad(h(r:R))', dt.ONE, dt.TWO,
          [[dt.ray(+1, 'i', dt.V('x', dt.ONE)), dt.ray(-1, 'o', dt.A_), dt.padr(('F', 'h', (('V', 'r', None),)))]])]
for name, A, B, f in cands:
    (L, oL, nL, zL), (R, oR, nR, zR) = dt.copy_par_sides(f, A, B)
    print('  %s' % name)
    print('    DT: delta o f        =', dt.cstr(L))
    print('    DT: (f par f) o delta =', dt.cstr(R))
    try:
        eqps = dt.canon_ps(L) == dt.canon_ps(R)
    except TypeError as e:
        eqps = "DT canon_ps crashed: %s" % e
    print("    DT canon_ps equal: %s ; equal after strip_pads: %s ; my canon_ps equal: %s ; determinate: %s"
          % (eqps, dt.canon_ps(dt.strip_pads(L)) == dt.canon_ps(dt.strip_pads(R)),
             vx.canon_ps(L) == vx.canon_ps(R), dt.determinate(f)))
    (Lx, *_), (Rx, *_) = dt.copy_times_sides(f, A, B)
    print('    DT: Diag o f =', dt.cstr(Lx), '| (f x f) o Diag =', dt.cstr(Rx), '| my ~ps:', vx.canon_ps(Lx) == vx.canon_ps(Rx))
# mine, with R00 pads
pl_ = vx.pad(vx.LJ)
mc = [('2->2 id with a pad', vx.TWO, vx.TWO, [[vx.ray(+1, 'i', X2), vx.ray(-1, 'o', X2), pl_]])]
for name, A, B, f in mc:
    L, R = vx.copy_par(f, A, B)
    print('  mine: %s: delta o f = %s | (f par f) o delta = %s | ~ps %s | typed %s %s'
          % (name, vx.cstr(L['stars']), vx.cstr(R['stars']), vx.canon_ps(L['stars']) == vx.canon_ps(R['stars']),
             vx.typed(L['stars'], {'i': A, 'o0': B, 'o1': B}), vx.typed(R['stars'], {'i': A, 'o0': B, 'o1': B})))
    Lx, Rx = vx.copy_times(f, A, B, keep_pads=True)
    print('  mine (f x f keeping pads): Diag o f = %s | (f x f) o Diag = %s | ~ps %s'
          % (vx.cstr(Lx['stars']), vx.cstr(Rx['stars']), vx.canon_ps(Lx['stars']) == vx.canon_ps(Rx['stars'])))
    # and the padded arrow is a member, ~=_c id: sample
    TY = {'i': A, 'o': B}
    print('  padded id is a member against [-i(c)]+eps and [-i(c)]+0:',
          [vx.verdict(f, [[vx.ray(-1, 'i', c)]] + C, TY) for c in vx.values(A) for C in ([], [[vx.ray(+1, 'o', vx.V('w', B))]])])
