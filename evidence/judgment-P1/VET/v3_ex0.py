"""VET, claim 2: Ex0 (R6).  Engine: vx.py.  Bounds: VB = 12 for executions, 10 for verdicts.
(A) dangling-ray lemma on random cut unions (any shapes, empty sides included);
(B) Ex0 = Ex (freezing) on composites of non-empty R_c-shaped candidates (partial, non-determinate);
(C) absorption h o0 empty = empty = empty o0 e for every R_c-shaped h, e (<= 2 stars);
(D) M0: closure, graphs, associativity and units on RA members over types with 0;
(E) GC's (Q): associativity of triples of R_c-shaped candidates under Ex0_sl and under freezing."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, A_, B_  # noqa: E402
from vxlib import R, tests_pq, tests_q, ra_arrows, cut_union  # noqa: E402

rng = random.Random(2611281)


def rc_candidates(A, B, maxstars=2, depth=2):
    """R_c-shaped candidates [+p(pi), -q(t)] (any guards, outputs with guard or fresh variables)."""
    if not vx.inhab(A) or not vx.inhab(B):
        return [[]]
    gs = [vx.rename_vars(t, 'G') for t in vx.terms(A, depth=depth)]
    outs = [vx.rename_vars(t, 'O') for t in vx.terms(B, depth=depth)]
    cands = []
    for g in gs:
        for t in outs:
            cands.append((g, t))
        for (n, s) in vx.tvars(g):
            if s == B:
                cands.append((g, ('v', n, s)))
    res = [[]]
    for n in range(1, maxstars + 1):
        for combo in itertools.combinations(cands, n):
            if any(vx.unifiable(a[0], b[0]) for a, b in itertools.combinations(combo, 2)):
                continue
            res.append([vx.st(vx.rename_vars(g, str(j)), vx.rename_vars(t, str(j)))
                        for j, (g, t) in enumerate(combo)])
    return res


def partA():
    st = {'unions': 0, 'diagrams': 0, 'free_cut_rays': 0, 'lemma_violations': 0,
          'onesided_unions': 0, 'cyclic_or_ovf': 0}
    pools = {}
    for (A, B, C) in [(TWO, TWO, TWO), (ONE, TWO, THREE), (ZERO, TWO, TWO), (TWO, ONE, ZERO)]:
        pools[(A, B, C)] = (rc_candidates(A, B), rc_candidates(B, C))
    for (A, B, C), (fs, gs) in pools.items():
        for _ in range(150):
            f = rng.choice(fs)
            g = rng.choice(gs)
            # perturb: sometimes add a bystander star or drop a ray
            if rng.random() < 0.3 and f:
                f = f + [(R(-1, 'q', vx.vals(B)[0]),)] if vx.inhab(B) else f
            if rng.random() < 0.3 and g:
                g = [s[:1] for s in g]
            fr, Kg = cut_union(f, g, B)
            X = fr + Kg
            TY = {'p': A, 'c': B, 'd': B, 'q': C}
            Pt = vx.partners(X, TY)
            ds, cyc, ovf = vx.diagrams(X, Pt, 12)
            st['unions'] += 1
            if cyc or ovf:
                st['cyclic_or_ovf'] += 1
                continue
            signs = {}
            for s_ in X:
                for r in s_:
                    if r[0] == 's':
                        signs.setdefault(r[2], set()).add(r[1])
            if any(len(signs.get(s, set())) == 1 for s in ('c', 'd')):
                st['onesided_unions'] += 1
            for verts, links in ds:
                st['diagrams'] += 1
                for v in range(len(verts)):
                    for p, r in enumerate(X[verts[v]]):
                        if r[0] != 's' or r[2] not in TY:
                            continue
                        free = (v, p) not in links
                        onesided = (-r[1]) not in signs.get(r[2], set())
                        if free and r[2] in ('c', 'd'):
                            st['free_cut_rays'] += 1
                        if free != onesided:
                            st['lemma_violations'] += 1
    print('(A) dangling-ray lemma:', st)


def partB():
    st = {'pairs': 0, 'differ': 0, 'concealed': 0, 'frozen': 0, 'undefined': 0}
    for (A, B, C) in [(TWO, TWO, TWO), (ONE, TWO, TWO), (TWO, THREE, TWO), (THREE, TWO, ONE),
                      (S(ONE, ZERO), TWO, TWO), (TWO, P(TWO, ONE), TWO), (P(TWO, ONE), TWO, THREE)]:
        fs = [f for f in rc_candidates(A, B) if f]
        gs = [g for g in rc_candidates(B, C) if g]
        for _ in range(60):
            f, g = rng.choice(fs), rng.choice(gs)
            st['pairs'] += 1
            try:
                r0, s0 = vx.compose(g, f, A, B, C, mode='conceal')
                r1, s1 = vx.compose(g, f, A, B, C, mode='freeze')
            except vx.Undefined:
                st['undefined'] += 1
                continue
            st['concealed'] += s0['concealed']
            st['frozen'] += s1['frozen']
            if vx.ps_form(r0) != vx.ps_form(r1):
                st['differ'] += 1
    print('(B) Ex0 = Ex on non-empty R_c-shaped composites:', st)


def partC():
    st = {'h': 0, 'conceal_nonempty': 0, 'freeze_empty': 0, 'freeze_sep_exempt': 0, 'freeze_untyped_r00': 0,
          'e': 0, 'pre_nonempty': 0}
    for (B, C) in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (S(ONE, ZERO), TWO), (THREE, ONE), (P(TWO, ONE), TWO)]:
        hs = [h for h in rc_candidates(B, C) if h]
        Tq = tests_q(C, ks=(0, 1))
        for h in hs:
            st['h'] += 1
            r0, _ = vx.compose(h, [], ZERO, B, C, mode='conceal')
            if r0:
                st['conceal_nonempty'] += 1
            r1, _ = vx.compose(h, [], ZERO, B, C, mode='freeze', label='multi')
            if not r1:
                st['freeze_empty'] += 1
            sep = any((vx.verdict(vx.stars(r1), T, {'p': ZERO, 'q': C}, pads='exempt',
                                  labels=vx.labs_of(r1) + [None] * len(T)) == 'pass') !=
                      (vx.verdict([], T, {'p': ZERO, 'q': C}) == 'pass') for T in Tq)
            st['freeze_sep_exempt'] += sep
            st['freeze_untyped_r00'] += vx.verdict(vx.stars(r1), [()], {'p': ZERO, 'q': C}, pads='r00') == 'untyped'
        # pre-composition: empty o0 e for e : A -> B
        for e in hs:
            st['e'] += 1
            r, _ = vx.compose([], e, B, C, ONE, mode='conceal')
            if r:
                st['pre_nonempty'] += 1
    print('(C) absorption:', st)


def partD():
    TYPES = [ZERO, ONE, TWO, S(ONE, ZERO), P(ZERO, TWO), THREE]
    hom = {}
    for A in TYPES:
        for B in TYPES:
            hom[(A, B)] = [f for f in ra_arrows(A, B, maxstars=2)
                           if (not vx.inhab(A) and not f) or (vx.inhab(A) and f)][:5]
    st = {'pairs': 0, 'not_RA': 0, 'not_exh': 0, 'graph_mismatch': 0, 'triples': 0, 'assoc_fail': 0,
          'unit_fail': 0}

    def gfun(f, A):
        return {c: d for c, d in vx.graph(f)} if f else {}
    for A, B, C in itertools.product(TYPES, repeat=3):
        for f in hom[(A, B)]:
            for g in hom[(B, C)]:
                st['pairs'] += 1
                r, _ = vx.compose(g, f, A, B, C, mode='conceal')
                comp = vx.stars(r)
                if not vx.is_RA(comp, A, C):
                    st['not_RA'] += 1
                if not vx.exhaustive(comp, A):
                    st['not_exh'] += 1
                if vx.inhab(A):
                    gf, gg, gc = gfun(f, A), gfun(g, B), gfun(comp, A)
                    if gc != {c: gg[d] for c, d in gf.items()}:
                        st['graph_mismatch'] += 1
        # units
        for f in hom[(A, B)]:
            idA = vx.ident(A)
            idB = vx.ident(B)
            r1, _ = vx.compose(f, idA, A, A, B)
            r2, _ = vx.compose(idB, f, A, B, B)
            if vx.ps_form(r1) != vx.ps_form([(s, None) for s in f]) or \
                    vx.ps_form(r2) != vx.ps_form([(s, None) for s in f]):
                st['unit_fail'] += 1
    for A, B, C, D in itertools.product([ZERO, ONE, TWO, S(ONE, ZERO), P(ZERO, TWO)], repeat=4):
        for f in hom[(A, B)][:3]:
            for g in hom[(B, C)][:3]:
                for h in hom[(C, D)][:2]:
                    st['triples'] += 1
                    gf = vx.stars(vx.compose(g, f, A, B, C)[0])
                    hg = vx.stars(vx.compose(h, g, B, C, D)[0])
                    l = vx.compose(h, gf, A, C, D)[0]
                    r = vx.compose(hg, f, A, B, D)[0]
                    if vx.ps_form(l) != vx.ps_form(r):
                        st['assoc_fail'] += 1
    print('(D) M0:', st)


def partE():
    out = {}
    for (A, B, C, D) in [(TWO, TWO, TWO, TWO), (TWO, THREE, TWO, TWO), (ONE, TWO, TWO, ONE), (THREE, TWO, THREE, TWO)]:
        pools = [rc_candidates(A, B), rc_candidates(B, C), rc_candidates(C, D)]
        for mode in ('conceal', 'freeze'):
            st = {'triples': 0, 'assoc_fail': 0, 'fail_with_empty_mid': 0, 'fail_without_empty_mid': 0,
                  'empty_mid': 0, 'rel_fail': 0, 'undefined': 0}
            rr = random.Random(77)
            for _ in range(200):
                f, g, h = [rr.choice([x for x in pl if x]) for pl in pools]
                st['triples'] += 1
                try:
                    gf = vx.compose(g, f, A, B, C, mode=mode, label='multi')[0]
                    hg = vx.compose(h, g, B, C, D, mode=mode, label='multi')[0]
                    l = vx.compose(h, vx.stars(gf), A, C, D, mode=mode, label='multi',
                                   fl=vx.labs_of(gf))[0]
                    r = vx.compose(vx.stars(hg), f, A, B, D, mode=mode, label='multi',
                                   gl=vx.labs_of(hg))[0]
                except vx.Undefined:
                    st['undefined'] += 1
                    continue
                em = (not gf) or (not hg)
                st['empty_mid'] += em
                # compare up to ~ps with labels forgotten as names: bundle partition
                if vx.ps_form(l) != vx.ps_form(r):
                    st['assoc_fail'] += 1
                    st['fail_with_empty_mid' if em else 'fail_without_empty_mid'] += 1
                # relation of the left side (pads dropped) against R_h R_g R_f
                if mode == 'conceal':
                    def rel(X):
                        return vx.graph([tuple(r_ for r_ in s if r_[0] == 's') for s in X]) if X else frozenset()
                    Rf, Rg, Rh = rel(f), rel(g), rel(h)
                    comp = {(a, d) for (a, b) in Rf for (b2, c) in Rg if b == b2 for (c2, d) in Rh if c == c2}
                    if rel(vx.stars(l)) != frozenset(comp):
                        st['rel_fail'] += 1
            out[(vx.sname(A), vx.sname(B), vx.sname(C), vx.sname(D), mode)] = st
    for k, v in out.items():
        print('(E)', k, v)


partA()
partB()
partC()
partD()
partE()

print('vx verdict counters (overflow counted apart):', vx.STATS)
