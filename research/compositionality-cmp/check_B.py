"""Question B: the enriched execution Ex^ (private links executed, eligibility kept).

Modules use private colours a, b and the public colour c; contexts use c and their
own private colour x.  For a module Psi:
  Ex_B(Psi)        execution for the private selection {a, b}
  plain(Psi)       Ex_B(Psi) as a constellation (values only), no stubs
  stubbed(Psi)     plain(Psi) + one stub [r, +z, +z, -z] per public template ray r
  labelled(Psi)    Ex_B(Psi) with each free port carrying (value, template label) + stubs
  gadget(Psi)      per private class: [templates of its free ports, +d_k(xs)] + [-d_k(u(xs))]
                   (one frozen private link per class whose instantiation is proper) + stubs
and we compare Ex(K + T) with Ex(Psi + T) counting classes, for random contexts T.
Bounds: NMAX vertices; instances where some execution looks infinite (classes in the top
two sizes, or truncation) are discarded.  Bounded evidence only.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa

NMAX = 6
PRIV = {'a', 'b'}
STUB = lambda r: (r, ray(+1, 'z'), ray(+1, 'z'), ray(-1, 'z'))  # noqa


def public_templates(psi):
    seen, out = set(), []
    for s in psi:
        for (val, labl) in s:
            if labl[0] == 'c' and labl[2] not in PRIV:
                k = canon_star([labl])
                if k not in seen:
                    seen.add(k)
                    out.append((labl, labl))
    return out


def ex_private(psi, nmax=NMAX):
    return Execution(psi, nmax, sel=PRIV)


def plain(psi, exb):
    return exb.as_constellation(labelled=False)


def stubbed(psi, exb):
    return plain(psi, exb) + [STUB(r) for r in public_templates(psi)]


def labelled(psi, exb):
    return exb.as_constellation(labelled=True) + [STUB(r) for r in public_templates(psi)]


def gadget(psi, exb):
    out = []
    for k, c in enumerate(exb.classes):
        tmpl, xs = [], []
        for ((v, pos), val, label) in c['free']:
            t = r_rename(label, lambda x, v=v: ('g', v, x))
            tmpl.append((t, t))

            def collect(term):
                if term[0] == 'v':
                    if term[1] not in xs:
                        xs.append(term[1])
                else:
                    for a in term[2]:
                        collect(a)
            if t[0] == 'c':
                for a in t[3]:
                    collect(a)
            else:
                collect(t[1])
        if not xs:
            out.append(tuple((val, val) for (_, val, _) in c['free']))
            continue
        # values u(xs): the template variable ('g', v, x) is vertex v's variable x
        sol = c['sol']
        us = []
        names = {}

        def f(x):
            if x not in names:
                names[x] = 'w%d' % len(names)
            return names[x]
        for (_, v, x) in xs:
            us.append(t_rename(resolve(('v', (v, x)), sol), f))
        d = 'd%d' % k
        PRIV.add(d)
        g = ('c', +1, d, tuple(('v', x) for x in xs))
        w = ('c', -1, d, tuple(us))
        out.append(tuple(tmpl) + ((g, g),))
        out.append(((w, w),))
    return out + [STUB(r) for r in public_templates(psi)]


def rnd_module(rng, mode):
    def rr():
        u = rng.random()
        pol = rng.choice([+1, -1])
        if u < 0.1:
            return neutral(Fn('n'))
        col = rng.choice(['a', 'b', 'c']) if u < 0.75 else 'c'
        if mode == 'ground':
            return ray(pol, col)
        return ray(pol, col, rng.choice([ZERO, ONE, V('X'), V('Y'), V('X')]))
    return [tuple(rr() for _ in range(rng.randint(1, 3 if mode == 'ground' else 2)))
            for _ in range(rng.randint(1, 3))]


def rnd_context(rng, mode):
    def rr():
        u = rng.random()
        pol = rng.choice([+1, -1])
        if u < 0.15:
            return neutral(Fn('m'))
        col = 'c' if u < 0.8 else 'x'
        if mode == 'ground':
            return ray(pol, col)
        return ray(pol, col, rng.choice([ZERO, ONE, V('Z')]))
    return [tuple(rr() for _ in range(rng.randint(1, 2))) for _ in range(rng.randint(1, 2))]


def run(mode, modules, contexts, seed, variants):
    rng = random.Random(seed)
    stats = {v: [0, 0] for v in variants}
    kept = 0
    for _ in range(modules):
        psi = rnd_module(rng, mode)
        exb = ex_private(psi)
        if not exb.probably_finite():
            continue
        ks = {v: globals()[v](psi, exb) for v in variants}
        for _ in range(contexts):
            T = rnd_context(rng, mode)
            U = Execution(T + psi, NMAX)
            if not U.probably_finite():
                continue
            ok = True
            res = {}
            for v in variants:
                E = Execution(T + ks[v], NMAX)
                if not E.probably_finite():
                    ok = False
                    break
                res[v] = same_counts(E.entries(), U.entries())
            if not ok:
                continue
            kept += 1
            for v in variants:
                stats[v][0] += 1
                stats[v][1] += res[v]
    print('mode=%s seed=%d kept (module, context) pairs=%d' % (mode, seed, kept))
    for v in variants:
        print('  %-9s agrees counting classes in %d of %d' % (v, stats[v][1], stats[v][0]))


if __name__ == '__main__':
    run('ground', 120, 6, 11, ['plain', 'stubbed'])
    run('unary', 120, 6, 12, ['plain', 'stubbed', 'labelled', 'gadget'])
