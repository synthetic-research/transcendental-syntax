"""Agent E: stellar-level checks of the E1-E4 examples in R00's admissible category, with agent K's
independent executor kexec.py (copied unchanged). Evidence only.

Arrows between negative par-products N -> N' are constellations with one star per input leaf j,
[+in_j(x), -out_k(t_k) : phi(k) = j] (agent K's Theorem K3). Composition g o f is the executed wired
cut along the middle object (kexec.wcut, frozen at the cut sites). Equality is ~ps (kexec.canon_ps).

S1  the pullback squares of p_e = [x |-> r.x] : Y1 -> Y0 along id and along the constant
    r.((l.r).l) commute; along the constant r.l there is no cone in a pool of candidates.
S2  attached constants: c o pi_1 and c o pi_2 : Y0 par Y0 -> Y0 differ up to ~ps; a universe test
    passes the first and fails the second (agent D's case alpha).
S3  the equality star eq = [+a(w), +b(w)] is not a member of |- X0, X0.
S4  representability for Delta = Y0 par Y1, Gamma = Y0, A = Y1: h |-> (pi_1 h, pi_2 h) is a
    bijection onto C(Delta, Gamma) x C(Delta, A) on a pool, with inverse <f, a> = (f par a) o delta.
S5  the forced point and the two-free-variable cospans: the predicted cones commute.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K

V = lambda n: ('v', n)
r_ = ('f', 'r', ())
l_ = ('f', 'l', ())
dot = lambda a, b: ('f', '.', (a, b))
h_ = lambda a: ('f', 'h', (a,))
IDX = {0: r_, 1: dot(l_, r_)}
X = V('x')


def subst(t, u):
    if t[0] == 'v':
        return u if t[1] == 'x' else t
    return ('f', t[1], tuple(subst(a, u) for a in t[2]))


def arrow(ins, outs, phi_t):
    """phi_t[k] = (j, t): output k attached to input j with payload t (in x)."""
    stars = []
    for j, p in enumerate(ins):
        st = [('s', 1, p, V('x'))]
        st += [('s', -1, outs[k], t) for k, (jj, t) in enumerate(phi_t) if jj == j]
        stars.append(st)
    return stars


def comp(f, f_outs, g, g_ins):
    """g o f along f_outs = g_ins (each f output cut against the g input of the same position)."""
    return K.wcut(f, g, [(a, b, -1) for a, b in zip(f_outs, g_ins)])


def same(a, b):
    return K.canon_ps(a) == K.canon_ps(b)


def relabel(stars, mp):
    return [[(r[0], r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 's' else r for r in st] for st in stars]


def nclasses(X_):
    v, out = K.execute(X_)
    return v, (len(out) if out is not None else None)


def S1():
    print('S1: p_e = x |-> r.x : Y1 -> Y0')
    r0 = IDX[0]
    pe = arrow(['pe_in'], ['pe_out'], [(0, dot(r0, X))])
    # along id_(Y0): the pullback object is Y1, with projections id (to E) and p_e (to Delta)
    sig = arrow(['s_in'], ['s_out'], [(0, X)])
    u = arrow(['P'], ['u_out'], [(0, X)])            # P -> E = Y1 : identity
    v = arrow(['P'], ['v_out'], [(0, dot(r0, X))])   # P -> Delta = Y0 : p_e
    lhs = comp(u, ['u_out'], pe, ['pe_in'])
    rhs = comp(v, ['v_out'], sig, ['s_in'])
    lhs = relabel(lhs, {'pe_out': 'O'})
    rhs = relabel(rhs, {'s_out': 'O'})
    print('  along id:            p_e o u =', K.show(lhs), '| sigma o v =', K.show(rhs), '| equal:', same(lhs, rhs))
    # along the constant r.((l.r).l) : Y0 -> Y0: pullback object Y0 = Delta, E-projection constant (l.r).l
    sig2 = arrow(['s_in'], ['s_out'], [(0, dot(r0, dot(IDX[1], l_)))])
    u2 = arrow(['P'], ['u_out'], [(0, dot(IDX[1], l_))])   # Delta -> E = Y1 : the constant (l.r).l
    v2 = arrow(['P'], ['v_out'], [(0, X)])                # identity of Delta
    lhs = relabel(comp(u2, ['u_out'], pe, ['pe_in']), {'pe_out': 'O'})
    rhs = relabel(comp(v2, ['v_out'], sig2, ['s_in']), {'s_out': 'O'})
    print('  along r.((l.r).l):   p_e o u =', K.show(lhs), '| sigma o v =', K.show(rhs), '| equal:', same(lhs, rhs))
    # along the constant r.l: search a pool of one-leaf cones from Y0 and Y1
    sig3 = arrow(['s_in'], ['s_out'], [(0, dot(r0, l_))])
    bs = [X, l_, r_, h_(X), dot(X, X), dot(X, l_), dot(l_, X), dot(r_, X), dot(IDX[1], X), dot(IDX[1], l_)]
    found = 0
    tried = 0
    for e in (0, 1):
        pool_E = ([X] if e == 1 else []) + [dot(IDX[1], b) for b in bs]
        pool_D = ([X] if e == 0 else []) + [dot(IDX[0], b) for b in bs]
        for tu in pool_E:
            for tv in pool_D:
                tried += 1
                uu = arrow(['P'], ['u_out'], [(0, tu)])
                vv = arrow(['P'], ['v_out'], [(0, tv)])
                a = relabel(comp(uu, ['u_out'], pe, ['pe_in']), {'pe_out': 'O'})
                b = relabel(comp(vv, ['v_out'], sig3, ['s_in']), {'s_out': 'O'})
                if same(a, b):
                    found += 1
    print('  along r.l (sigma_2): commuting squares among %d pool candidates: %d' % (tried, found))


def S2():
    print('S2: attached constants')
    r0 = IDX[0]
    c = arrow(['c_in'], ['c_out'], [(0, dot(r0, l_))])
    pi1 = arrow(['p1', 'p2'], ['o'], [(0, X)])     # [+p1(x), -o(x)] + [+p2(x)]
    pi2 = arrow(['p1', 'p2'], ['o'], [(1, X)])     # [+p1(x)] + [+p2(x), -o(x)]
    a = comp(pi1, ['o'], c, ['c_in'])
    b = comp(pi2, ['o'], c, ['c_in'])
    print('  c o pi_1 =', K.show(a))
    print('  c o pi_2 =', K.show(b))
    print('  equal up to ~ps:', same(a, b), '| up to ~E:', K.canon_E(a) == K.canon_E(b))
    T = [[('s', -1, 'p2', V('w1')), ('s', 1, 'c_out', V('w2'))], [('s', -1, 'p1', V('w3'))]]
    print('  test T =', K.show(T))
    print('  T with c o pi_1:', nclasses(a + T), '| T with c o pi_2:', nclasses(b + T))
    # the product cone (pi_1, pi_2) over the cospan (c, c) does not commute; cones from one leaf do
    ok = 0
    tot = 0
    pool = [X] + [dot(r0, bb) for bb in (X, l_, h_(X), dot(X, X))]
    for tu in pool:
        for tv in pool:
            tot += 1
            uu = arrow(['P'], ['u_out'], [(0, tu)])
            vv = arrow(['P'], ['v_out'], [(0, tv)])
            if same(comp(uu, ['u_out'], c, ['c_in']), comp(vv, ['v_out'], c, ['c_in'])):
                ok += 1
    print('  one-leaf cones (u, v) over (c, c) that commute: %d of %d (prediction: all)' % (ok, tot))


def S3():
    print('S3: the equality star')
    eq = [[('s', 1, 'a', V('w')), ('s', 1, 'b', V('w'))]]
    T = [[('s', -1, 'a', dot(r_, l_))], [('s', -1, 'b', dot(r_, r_))]]
    print('  eq =', K.show(eq), '| T =', K.show(T), '| eq with T:', nclasses(eq + T),
          '(0 classes: not orthogonal)')
    T2 = [[('s', -1, 'a', dot(r_, V('u')))], [('s', -1, 'b', dot(r_, l_))]]
    print('  control T2 =', K.show(T2), '| eq with T2:', nclasses(eq + T2))


def S4():
    print('S4: representability, Delta = Y0 par Y1, Gamma = Y0, A = Y1')
    pool = {(0, 0): [X, dot(IDX[0], X), dot(IDX[0], l_), dot(IDX[0], h_(X))],
            (1, 0): [dot(IDX[0], X), dot(IDX[0], l_), dot(IDX[0], dot(X, X))],
            (0, 1): [dot(IDX[1], X), dot(IDX[1], l_), dot(IDX[1], h_(X))],
            (1, 1): [X, dot(IDX[1], X), dot(IDX[1], r_)]}
    dsort = [0, 1]
    din = ['d0', 'd1']
    homs_G = [(j, t) for j in (0, 1) for t in pool[(dsort[j], 0)]]
    homs_A = [(j, t) for j in (0, 1) for t in pool[(dsort[j], 1)]]
    n_h = 0
    bad = 0
    images = set()
    delta = [[('s', 1, din[j], V('y')), ('s', -1, 'c1_' + din[j], V('y')), ('s', -1, 'c2_' + din[j], V('y'))]
             for j in (0, 1)]
    for (jg, tg) in homs_G:
        for (ja, ta) in homs_A:
            n_h += 1
            h = arrow(din, ['G', 'A'], [(jg, tg), (ja, ta)])
            p1 = arrow(['qG', 'qA'], ['G1'], [(0, X)])   # pi_1 = [+qG(x), -G1(x)] + [+qA(x)]
            p2 = arrow(['qG', 'qA'], ['A1'], [(1, X)])
            f = comp(h, ['G', 'A'], p1, ['qG', 'qA'])
            a = comp(h, ['G', 'A'], p2, ['qG', 'qA'])
            f_pred = arrow(din, ['G1'], [(jg, tg)])
            a_pred = arrow(din, ['A1'], [(ja, ta)])
            if not (same(f, f_pred) and same(a, a_pred)):
                bad += 1
                print('  projection mismatch', K.show(h), K.show(f), K.show(a))
            images.add((K.canon_ps(f), K.canon_ps(a)))
            # the pairing <f, a> = (f par a) o delta, with f on the c1 copies and a on the c2 copies
            fr = relabel(f, {'d0': 'C1_d0', 'd1': 'C1_d1', 'G1': 'G'})
            ar = relabel(a, {'d0': 'C2_d0', 'd1': 'C2_d1', 'A1': 'A'})
            pairing = K.wcut(delta, fr + ar, [('c1_d0', 'C1_d0', -1), ('c1_d1', 'C1_d1', -1),
                                               ('c2_d0', 'C2_d0', -1), ('c2_d1', 'C2_d1', -1)])
            if not same(pairing, h):
                bad += 1
                print('  pairing mismatch', K.show(h), K.show(pairing))
    print('  arrows h in the pool: %d; distinct (pi_1 h, pi_2 h): %d; mismatches: %d' % (n_h, len(images), bad))
    print('  |pool C(Delta,Gamma)| x |pool C(Delta,A)| = %d x %d = %d' % (len(homs_G), len(homs_A), len(homs_G) * len(homs_A)))


def S5():
    print('S5: the forced point and the two-free-variable cospans')
    r0 = IDX[0]
    f = arrow(['fa'], ['fo'], [(0, dot(r0, dot(X, dot(IDX[0], l_))))])        # Y1 -> Y0
    g = arrow(['gc'], ['go'], [(0, dot(r0, dot(dot(IDX[1], l_), X)))])        # Y0 -> Y0
    for e_in in (['P0'],):
        u = arrow(e_in, ['u_out'], [(0, dot(IDX[1], l_))])
        v = arrow(e_in, ['v_out'], [(0, dot(IDX[0], l_))])
        a = relabel(comp(u, ['u_out'], f, ['fa']), {'fo': 'O'})
        b = relabel(comp(v, ['v_out'], g, ['gc']), {'go': 'O'})
        print('  forced point: f o u =', K.show(a), '| g o v =', K.show(b), '| equal:', same(a, b))


if __name__ == '__main__':
    S1()
    S2()
    S3()
    S4()
    S5()


def S6():
    print('S6: the two generalised points of E2 are observationally distinct')
    r0 = IDX[0]
    sig = arrow(['in'], ['o'], [(0, X)])                                 # id of Y0
    sigp = arrow(['in'], ['o'], [(0, dot(r0, dot(IDX[1], l_)))])         # the constant r.((l.r).l)
    T = [[('s', -1, 'in', V('w'))], [('s', 1, 'o', l_)]]
    print('  T =', K.show(T), '| with id:', nclasses(sig + T), '| with the constant:', nclasses(sigp + T))
    T2 = [[('s', -1, 'in', dot(r0, l_))], [('s', 1, 'o', dot(r0, dot(IDX[1], l_)))]]
    print('  T2 =', K.show(T2), '| with id:', nclasses(sig + T2), '| with the constant:', nclasses(sigp + T2))


S6()


def S7():
    print("S7: sigma' = r.((l.r).l) and sigma_2 = r.l are observationally distinct")
    r0 = IDX[0]
    sigp = arrow(['in'], ['o'], [(0, dot(r0, dot(IDX[1], l_)))])
    sig2 = arrow(['in'], ['o'], [(0, dot(r0, l_))])
    T = [[('s', -1, 'in', V('w'))], [('s', 1, 'o', dot(r0, l_))]]
    T2 = [[('s', -1, 'in', V('w'))], [('s', 1, 'o', dot(r0, dot(IDX[1], l_)))]]
    print('  T =', K.show(T), "| sigma':", nclasses(sigp + T), '| sigma_2:', nclasses(sig2 + T))
    print('  T2 =', K.show(T2), "| sigma':", nclasses(sigp + T2), '| sigma_2:', nclasses(sig2 + T2))


S7()
