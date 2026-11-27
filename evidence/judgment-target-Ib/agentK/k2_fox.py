"""Agent K, tasks K2, K4, K5: Fox's universal property computed in R00's admissible category on
par-powers of Y = X_0^perp (evidence only; the proof is by hand).

An arrow Y^{par n} -> Y^{par m} with the shape of Lemma S is given by (phi, s, t): one star per
input j, [+in_j(s_j), -out_k(t_k) : phi(k) = j]. Composition is the executed wired cut along all
the leaves of the middle object at once (the wiring of a par-product is the union of the leaf
wirings), computed by my executor kexec.wcut.

Checks, on random comonoid morphisms (s_j variables, t_k in M = {x} u {r.b(x)}):
 P1  the projections are comonoid morphisms;   P2  <f,g> is a comonoid morphism;
 P3  pi_1 <f,g> = f and pi_2 <f,g> = g;          P4  <pi_1 h, pi_2 h> = h;
 F   (f' par g') o (f par g) = (f' o f) par (g' o g), for arbitrary admissible arrows of the shape;
 C   composites of comonoid morphisms are comonoid morphisms, and composition is substitution;
 N   no terminal object: pi_1 != pi_2 : T par T -> T for T = Y^{par n};
 U   the comonoid structure on Y and on Y par Y is unique among small candidates.
Counterexamples outside C: f_z-like h breaks P4; a typed g breaks P3.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K

V = lambda n: ('v', n)
r_ = ('f', 'r', ())
l_ = ('f', 'l', ())
dot = lambda a, b: ('f', '.', (a, b))
rx = lambda t: dot(r_, t)
M_TERMS = [V('x'), rx(V('x')), rx(dot(V('x'), V('x'))), rx(l_), rx(rx(V('x'))), rx(dot(l_, V('x')))]


def subst(t, u):
    """t[u/x]."""
    if t[0] == 'v':
        return u if t[1] == 'x' else t
    return ('f', t[1], tuple(subst(a, u) for a in t[2]))


class Arr:
    """An arrow Y^{par n} -> Y^{par m}: phi[k] in range(n), s[j] input payloads, t[k] output
    payloads (variables are those of the star of phi[k]); pads[j] plain rays of star j."""

    def __init__(self, n, m, phi, s=None, t=None, pads=None):
        self.n, self.m, self.phi = n, m, list(phi)
        self.s = list(s) if s is not None else [V('x')] * n
        self.t = list(t) if t is not None else [V('x')] * m
        self.pads = pads or [[] for _ in range(n)]

    def stars(self, ins, outs):
        out = []
        for j in range(self.n):
            st = [('s', 1, ins[j], self.s[j])]
            st += [('s', -1, outs[k], self.t[k]) for k in range(self.m) if self.phi[k] == j]
            st += self.pads[j]
            out.append(st)
        return out


def sites(tag, n):
    return ['%s%d' % (tag, j) for j in range(n)]


def compose(f_stars, f_outs, g_stars, g_ins):
    return K.wcut(f_stars, g_stars, [(a, b, -1) for a, b in zip(f_outs, g_ins)])


def relabel(stars, mp):
    return [[(r[0], r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 's' else r for r in st] for st in stars]


def delta(n, ins, o1, o2):
    return [[('s', 1, ins[j], V('y')), ('s', -1, o1[j], V('y')), ('s', -1, o2[j], V('y'))] for j in range(n)]


def eps(n, ins):
    return [[('s', 1, ins[j], V('u'))] for j in range(n)]


def is_comon(f, ins, outs):
    """delta- and eps-preservation of the arrow f_stars(ins, outs) between par-powers."""
    n, m = len(ins), len(outs)
    fs = f(ins, outs)
    dW = delta(m, sites('W', m), sites('A', m), sites('B', m))
    lhs = compose(fs, outs, dW, sites('W', m))
    dG = delta(n, ins, sites('C', n), sites('D', n))
    f1 = relabel(f(sites('Cc', n), outs), {o: a for o, a in zip(outs, sites('A', m))})
    f2 = relabel(f(sites('Dd', n), outs), {o: b for o, b in zip(outs, sites('B', m))})
    rhs = compose(compose(dG, sites('C', n), f1, sites('Cc', n)), sites('D', n), f2, sites('Dd', n))
    okD = K.canon_ps(lhs) == K.canon_ps(rhs)
    lhsE = compose(fs, outs, eps(m, sites('E', m)), sites('E', m))
    okE = K.canon_ps(lhsE) == K.canon_ps(eps(n, ins))
    return okD, okE


def pairing(f, g, a, b, c, ins, outs):
    """<f, g> = (f par g) o delta_Gamma : Y^a -> Y^{b+c}; outputs outs[:b] from f, outs[b:] from g."""
    dG = delta(a, ins, sites('C', a), sites('D', a))
    f1 = f(sites('Cc', a), outs[:b])
    g1 = g(sites('Dd', a), outs[b:])
    return compose(compose(dG, sites('C', a), f1, sites('Cc', a)), sites('D', a), g1, sites('Dd', a))


def proj(b, c, which):
    """pi_1 : Y^{b+c} -> Y^b (which = 1) or pi_2 : Y^{b+c} -> Y^c (which = 2)."""
    if which == 1:
        return Arr(b + c, b, list(range(b)))
    return Arr(b + c, c, [b + k for k in range(c)])


def rand_comon(n, m, rng):
    return Arr(n, m, [rng.randrange(n) for _ in range(m)], t=[rng.choice(M_TERMS) for _ in range(m)])


def main():
    rng = random.Random(58)
    cnt = dict(P1=0, P2=0, P3=0, P4=0, F=0, C=0, subst=0)
    bad = []
    for trial in range(150):
        a, b, c = rng.randint(1, 3), rng.randint(1, 2), rng.randint(1, 2)
        f, g = rand_comon(a, b, rng), rand_comon(a, c, rng)
        ins, outs = sites('g', a), sites('o', b + c)
        fg = pairing(f.stars, g.stars, a, b, c, ins, outs)
        # P3
        p1 = proj(b, c, 1).stars(sites('P', b + c), sites('o', b))
        p2 = proj(b, c, 2).stars(sites('P', b + c), sites('o', c))
        fg_out = relabel(fg, {o: 'Q%d' % k for k, o in enumerate(outs)})
        p1fg = compose(fg_out, sites('Q', b + c), relabel(p1, {'P%d' % k: 'R%d' % k for k in range(b + c)}), sites('R', b + c))
        p2fg = compose(fg_out, sites('Q', b + c), relabel(p2, {'P%d' % k: 'R%d' % k for k in range(b + c)}), sites('R', b + c))
        ok3 = (K.canon_ps(p1fg) == K.canon_ps(f.stars(ins, sites('o', b))) and
               K.canon_ps(p2fg) == K.canon_ps(g.stars(ins, sites('o', c))))
        cnt['P3'] += ok3
        if not ok3:
            bad.append(('P3', trial))
        # P2
        okD, okE = is_comon(lambda i_, o_: relabel(fg, dict(zip(ins + outs, i_ + o_))), ins, outs)
        cnt['P2'] += okD and okE
        if not (okD and okE):
            bad.append(('P2', trial))
        # P1
        for which, cc in ((1, b), (2, c)):
            pr = proj(b, c, which)
            d1, e1 = is_comon(pr.stars, sites('P', b + c), sites('o', cc))
            cnt['P1'] += d1 and e1
            if not (d1 and e1):
                bad.append(('P1', trial))
        # P4: h : Y^a -> Y^{b+c} a random comonoid morphism
        h = rand_comon(a, b + c, rng)
        hs = h.stars(ins, sites('Q', b + c))
        p1h = compose(hs, sites('Q', b + c), relabel(p1, {'P%d' % k: 'R%d' % k for k in range(b + c)}), sites('R', b + c))
        p2h = compose(hs, sites('Q', b + c), relabel(p2, {'P%d' % k: 'R%d' % k for k in range(b + c)}), sites('R', b + c))
        F1 = lambda i_, o_: relabel(p1h, dict(zip(ins + sites('o', b), i_ + o_)))
        F2 = lambda i_, o_: relabel(p2h, dict(zip(ins + sites('o', c), i_ + o_)))
        back = pairing(F1, F2, a, b, c, ins, outs)
        ok4 = K.canon_ps(back) == K.canon_ps(h.stars(ins, outs))
        cnt['P4'] += ok4
        if not ok4:
            bad.append(('P4', trial))
        # C: composition of comonoid morphisms is substitution and stays comonoid
        k_ = rng.randint(1, 2)
        e = rand_comon(b, k_, rng)
        comp_ = compose(f.stars(ins, sites('o', b)), sites('o', b), e.stars(sites('m', b), sites('z', k_)), sites('m', b))
        pred = Arr(a, k_, [f.phi[e.phi[l]] for l in range(k_)],
                   t=[subst(e.t[l], f.t[e.phi[l]]) for l in range(k_)])
        cnt['subst'] += K.canon_ps(comp_) == K.canon_ps(pred.stars(ins, sites('z', k_)))
        d2, e2 = is_comon(lambda i_, o_: relabel(comp_, dict(zip(ins + sites('z', k_), i_ + o_))), ins, sites('z', k_))
        cnt['C'] += d2 and e2
        # F: functoriality of par on arbitrary arrows of the shape (fresh variables, patterns allowed)
        pool_s = [V('x'), dot(V('x'), V('y')), rx(V('w'))]
        pool_t = M_TERMS + [V('z'), rx(V('z')), dot(V('z'), V('x'))]

        def rand_arr(n, m):
            s = [rng.choice(pool_s) for _ in range(n)]
            t = []
            phi = [rng.randrange(n) for _ in range(m)]
            for k in range(m):
                tk = rng.choice(pool_t)
                sj = s[phi[k]]
                # keep payload variables meaningful: replace x by the pattern's variables
                if sj == rx(V('w')):
                    tk = subst(tk, V('w'))
                t.append(tk)
            return Arr(n, m, phi, s, t)
        n1, n2 = rng.randint(1, 2), rng.randint(1, 2)
        m1, m2 = rng.randint(1, 2), rng.randint(1, 2)
        k1, k2 = rng.randint(1, 2), rng.randint(1, 2)
        F_, G_ = rand_arr(n1, m1), rand_arr(n2, m2)
        F2_, G2_ = rand_arr(m1, k1), rand_arr(m2, k2)
        i1, i2 = sites('a', n1), sites('b', n2)
        mid1, mid2 = sites('c', m1), sites('d', m2)
        o1, o2 = sites('e', k1), sites('h', k2)
        lhs = compose(F_.stars(i1, mid1) + G_.stars(i2, mid2), mid1 + mid2,
                      F2_.stars(sites('C', m1), o1) + G2_.stars(sites('D', m2), o2),
                      sites('C', m1) + sites('D', m2))
        rhs = compose(F_.stars(i1, mid1), mid1, F2_.stars(sites('C', m1), o1), sites('C', m1)) + \
            compose(G_.stars(i2, mid2), mid2, G2_.stars(sites('D', m2), o2), sites('D', m2))
        cnt['F'] += K.canon_ps(lhs) == K.canon_ps(rhs)
    print('150 random trials:', cnt, '| failures:', bad[:5])

    # N: no terminal object
    for n in (1, 2):
        T = sites('t', 2 * n)
        p1 = proj(n, n, 1).stars(T, sites('o', n))
        p2 = proj(n, n, 2).stars(T, sites('o', n))
        print('N: T = Y^{par %d}: pi_1 = pi_2 up to ~ps: %s ; up to ~E: %s' %
              (n, K.canon_ps(p1) == K.canon_ps(p2), K.canon_E(p1) == K.canon_E(p2)))

    # counterexamples outside C
    fz = Arr(1, 1, [0], t=[V('z')])
    print('f_z comonoid (delta, eps):', is_comon(fz.stars, ['i0'], ['o0']))
    gt = Arr(1, 1, [0], s=[rx(V('w'))], t=[rx(V('w'))])
    print('typed g comonoid (delta, eps):', is_comon(gt.stars, ['i0'], ['o0']))
    ident = Arr(1, 1, [0])
    fg = pairing(ident.stars, gt.stars, 1, 1, 1, ['i0'], ['o0', 'o1'])
    p1 = compose(relabel(fg, {'o0': 'Q0', 'o1': 'Q1'}), ['Q0', 'Q1'], proj(1, 1, 1).stars(['R0', 'R1'], ['o0']), ['R0', 'R1'])
    print('<id, g> =', K.show(fg), '| pi_1 <id, g> =', K.show(p1),
          '| = id:', K.canon_ps(p1) == K.canon_ps(ident.stars(['i0'], ['o0'])))

    # U: uniqueness of the comonoid structure on Y (one star delta, one-ray eps), small pools
    pool_in = [V('x'), dot(V('x'), V('y')), rx(V('x'))]
    pool_out = [V('x'), V('y'), rx(V('x')), dot(V('x'), V('y')), V('z')]
    pool_eps = [V('u'), dot(V('u'), V('v')), rx(V('u'))]
    found = []
    for s, ta, tb in itertools.product(pool_in, pool_out, pool_out):
        d = [[('s', 1, 'in', s), ('s', -1, 'a', ta), ('s', -1, 'b', tb)]]
        for e in pool_eps:
            E = [[('s', 1, 'e', e)]]
            la = K.wcut(d, E, [('a', 'e', -1)])
            lb = K.wcut(d, E, [('b', 'e', -1)])
            if K.canon_ps(relabel(la, {'b': 'o'})) == K.canon_ps([[('s', 1, 'in', V('x')), ('s', -1, 'o', V('x'))]]) and \
               K.canon_ps(relabel(lb, {'a': 'o'})) == K.canon_ps([[('s', 1, 'in', V('x')), ('s', -1, 'o', V('x'))]]):
                found.append(K.show(d) + ' | eps ' + K.show(E))
    print('U: counital (delta, eps) on Y in the pool (%d x %d):' % (len(pool_in) * len(pool_out) ** 2, len(pool_eps)), found)


if __name__ == '__main__':
    main()
