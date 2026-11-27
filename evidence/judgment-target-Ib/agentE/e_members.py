"""Agent E: the example arrows of the report pass agent K's finite membership family (a necessary
condition only) and K's executed delta- and epsilon-preservation checks. Evidence only.
Uses unchanged copies of agent K's kexec.py and k3_morphisms.py."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K
import k3_morphisms as KM

V, r_, l_, dot, IDX = KM.V, KM.r_, KM.l_, KM.dot, KM.IDX
x = V('x')


def check(name, i_in, i_out, t):
    ins, outs = ['p0'], ['q0']
    stars = [[('s', 1, 'p0', x), ('s', -1, 'q0', t)]]
    fam = KM.family(ins, outs, [i_in], [i_out])
    mem = KM.is_member(stars, fam)
    # delta-preservation and epsilon-preservation, executed as in K's script
    dN = [[('s', 1, 'p0', V('y')), ('s', -1, 'c_p0', V('y')), ('s', -1, 'd_p0', V('y'))]]
    dNp = [[('s', 1, 'w_q0', V('y')), ('s', -1, 'a_q0', V('y')), ('s', -1, 'b_q0', V('y'))]]
    lhs = K.wcut(stars, dNp, [('q0', 'w_q0', -1)])
    h1 = [[('s', 1, 'C_p0', x), ('s', -1, 'a_q0', t)]]
    h2 = [[('s', 1, 'D_p0', x), ('s', -1, 'b_q0', t)]]
    s1 = K.wcut(dN, h1, [('c_p0', 'C_p0', -1)])
    rhs = K.wcut(s1, h2, [('d_p0', 'D_p0', -1)])
    dpres = K.canon_ps(lhs) == K.canon_ps(rhs)
    eo = [[('s', 1, 'e_q0', V('u'))]]
    epres = K.canon_ps(K.wcut(stars, eo, [('q0', 'e_q0', -1)])) == K.canon_ps([[('s', 1, 'p0', V('u'))]])
    print('%-40s sorts %d->%d  tests %4d  member %s  delta %s  eps %s  in_M %s' % (
        name, i_in, i_out, len(fam), mem, dpres, epres, KM.in_M(t, i_in, i_out)))


r0, r1 = IDX[0], IDX[1]
check('p_e: x |-> r.x', 1, 0, dot(r0, x))
check("sigma': constant r.((l.r).l)", 0, 0, dot(r0, dot(r1, l_)))
check('sigma_2: constant r.l', 0, 0, dot(r0, l_))
check('E-projection: constant (l.r).l', 0, 1, dot(r1, l_))
check('forced point f: x |-> r.(x.(r.l))', 1, 0, dot(r0, dot(x, dot(r0, l_))))
check('forced point g: y |-> r.(((l.r).l).y)', 0, 0, dot(r0, dot(dot(r1, l_), x)))
check('r.h(x) (h unary)', 0, 0, dot(r0, ('f', 'h', (x,))))
check('control, not in M: x.x', 0, 0, dot(x, x))
check('control, not in M: r.x at 0->1', 0, 1, dot(r0, x))
