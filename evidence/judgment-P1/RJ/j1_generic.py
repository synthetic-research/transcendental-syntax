"""J1 evidence: Lemma G (generic domination) on random finite constellations located at
{p : N, o : 2} with an internal site k : N (cycles through k allowed), partner conditions off
(so the check covers every skeleton-determined universe), typed duality at p, o and k.

For each constellation f and each closed instance (c, d) of the generic test G = [-p(v)] + [+o(w)]
(and of G0 = [-p(v)] alone), with neither search overflowing:
   correct saturated diagrams of f + G(c,d)  ==  { delta in CSat(f + G) : delta correct at (c,d) }
as sets of exact diagrams (same star indices).  Hence the instance has at most as many shadow
classes as the generic test, and its verdict is read off the generic test's finitely many diagrams.
E1 = vh loop (rjlib.vh_diagrams); E2 = vtb loop (rjlib.vtb_diagrams) on a subsample.
"""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rjlib  # noqa: E402
from rjlib import ray, num, S, var, A_, B_, Z, NAT, TWO  # noqa: E402

T0 = time.time()
rng = random.Random(4141)
TY = {'p': NAT, 'o': TWO, 'k': NAT}
VB = 8
WIN = range(6)


def nat_term(rng, vname):
    k = rng.choice([0, 0, 1, 2])
    base = var(vname, NAT) if rng.random() < 0.6 else Z
    return S(base, k)


def out_term(rng, site, vs):
    if site == 'o':
        return rng.choice([A_, B_, A_, B_, var('wo', TWO)])
    if vs and rng.random() < 0.7:
        return S(var(vs[0], NAT), rng.choice([0, 0, 1]))
    return num(rng.choice([0, 1, 2]))


def random_f(rng):
    n = rng.choice([2, 3, 3, 4])
    f = []
    for j in range(n):
        site = 'p' if (j == 0 or rng.random() < 0.4) else 'k'
        g = nat_term(rng, 'x%d' % j)
        vs = list(rjlib.iklib.tvars(g).keys())
        st = [ray(+1, site, g)]
        for _ in range(rng.choice([1, 1, 1, 2])):
            s2 = rng.choice(['o', 'o', 'k'])
            st.append(ray(-1, s2, out_term(rng, s2, vs)))
        f.append(st)
    return f


def run(count, f, T, roots=None):
    return count(f, T, TY, VB, 'none', roots)


def check(f, count, diags, partners_of, mgu_ok, conv=lambda T: T):
    """returns (status, n_instances_checked, mismatches, passes_generic)"""
    res = {'ovf_gen': 0, 'checked': 0, 'mismatch': 0, 'ovf_inst': 0}
    for cons in (True, False):
        Tg = [[ray(-1, 'p', var('v', NAT))]] + ([[ray(+1, 'o', var('w', TWO))]] if cons else [])
        Xg = list(f) + [list(s) for s in conv(Tg)]
        Pg = partners_of(Xg)
        Dg, og = diags(Xg, Pg)
        if og:
            res['ovf_gen'] += 1
            continue
        for c in WIN:
            for d in ((A_, B_) if cons else (None,)):
                Ti = [[ray(-1, 'p', num(c))]] + ([[ray(+1, 'o', d)]] if cons else [])
                Xi = list(f) + [list(s) for s in conv(Ti)]
                Pi = partners_of(Xi)
                Di, oi = diags(Xi, Pi)
                if oi:
                    res['ovf_inst'] += 1
                    continue
                res['checked'] += 1
                ki = {count.key(Xi, dd) for dd in Di}
                kg = {count.key(Xi, dd) for dd in Dg if mgu_ok(Xi, dd)}
                if ki != kg:
                    res['mismatch'] += 1
    return res


class E1:
    @staticmethod
    def key(X, d):
        rjlib.vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
        return rjlib.vh.canon(d[0], d[1], lambda i: i, lambda i, p: p)[0]


class E2:
    @staticmethod
    def key(X, d):
        return rjlib.vtb.canon(X, d)


def e1_tools():
    return (lambda X, P: rjlib.vh_diagrams(X, P, None, VB),
            lambda X: rjlib.vh.partners(X, TY, 'Dc'),
            lambda X, d: rjlib.vh.mgu(rjlib.vh.equations(X, *d)) is not None)


def e2_tools():
    TY2 = rjlib.TY2(TY)
    return (lambda X, P: rjlib.vtb_diagrams(X, P, None, VB),
            lambda X: rjlib.vtb.partner_map(X, TY2, 'Dc'),
            lambda X, d: rjlib.vtb.unify(rjlib.vtb.diagram_eqs(X, d)) is not None)


NF = 600
tot = {'ovf_gen': 0, 'checked': 0, 'mismatch': 0, 'ovf_inst': 0}
tot2 = dict(tot)
passers = 0
pass_rel = []
for t in range(NF):
    f = random_f(rng)
    r = check(f, E1, *e1_tools())
    for k in tot:
        tot[k] += r[k]
    if t % 3 == 0:
        f2 = [list(s) for s in rjlib.const2(f)]
        r2 = check(f2, E2, *e2_tools(), conv=rjlib.const2)
        for k in tot2:
            tot2[k] += r2[k]
    g = rjlib.vh_count(f, [[ray(-1, 'p', var('v', NAT))], [ray(+1, 'o', var('w', TWO))]], TY, VB,
                       'none')
    if rjlib.sh_verdict(g) == 'pass':
        passers += 1
        rel = []
        for c in range(10):
            ds = [d for d in (A_, B_) if rjlib.sh_verdict(rjlib.vh_count(
                f, [[ray(-1, 'p', num(c))], [ray(+1, 'o', d)]], TY, VB, 'none')) == 'pass']
            rel.append(''.join('a' if d == A_ else 'b' for d in ds) or '-')
        pass_rel.append(rel)
print('random constellations: %d (2-4 stars, internal site k : N, partner conditions off, VB %d)'
      % (NF, VB))
print('E1: generic searches overflowing (skipped): %d; instances checked: %d; instance searches '
      'overflowing (skipped): %d; MISMATCHES with Lemma G: %d' % (
          tot['ovf_gen'], tot['checked'], tot['ovf_inst'], tot['mismatch']))
print('E2 (every third constellation, vtb loop): generic overflow %d; checked %d; instance overflow '
      '%d; MISMATCHES %d' % (tot2['ovf_gen'], tot2['checked'], tot2['ovf_inst'], tot2['mismatch']))
print('constellations passing the generic test [-p(v)] + eps (one class, no overflow): %d' % passers)
ec = sum(1 for rel in pass_rel if len(set(rel[3:])) == 1)
print('  of these, probe relation constant on c in [3, 10) (all guard depths here are <= 2): %d'
      % ec)
for rel in pass_rel[:8]:
    print('   probe relation on c = 0..9:', ' '.join(rel))
print('time %.1fs' % (time.time() - T0))
