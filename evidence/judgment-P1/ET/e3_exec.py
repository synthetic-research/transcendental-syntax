"""e3 (gate E8): the concealing execution Ex0 against R00's freezing.

(A) Conservativity: for non-empty R_c-shaped candidates f: A -> B, g: B -> C (partial and
    non-determinate ones included) over inhabited types, Ex0 and Ex (freezing) give the same
    constellation, with 0 diagrams concealed and 0 rays frozen.  Cross-run: gcx0.ex_sl0 with
    dangling='raise' must never raise, and its unlabelled result must be ~ps equal to mine.
(B) Absorption: for every RA arrow h: B -> C over the small types, h o0 empty = empty on both
    executors; under freezing the composite is the frozen h, separated from the empty arrow by a test
    at {p: 0, q: C}, with pads exempt (both executors) and with VH's pad sorting.
(C) Pre-composition: empty o0 e = empty for RA e.
(D) M0: RA members are closed under Ex0, composites have the composite graph, and all triples
    associate on the nose (~ps), uninhabited types included.
Executors: my execution (et.compose over vta.search, VB 12) and gcx0.ex_sl0 / compose0; verdicts on
vta.py and gcx0.  Random sampling with fixed seeds; bounds stated in the output.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
import gcx0  # noqa: E402
from et import ONE, ZERO, TWO, THREE, Sum, Prod, values  # noqa: E402
from e1_ra import candidates  # noqa: E402


def g_compose(g, f, A, B, C, dangling, labels=False):
    R, info = gcx0.compose0(et.to_gcx(g), et.to_gcx(f), et.g_sort(A), et.g_sort(B), et.g_sort(C),
                            slice_=labels, dangling=dangling, wire_on_empty=False)
    return R, info


def g_canon(R):
    return gcx0.canon_ps(R)


def mine_as_gcx_canon(R):
    return gcx0.canon_ps(et.to_gcx(R))


def main():
    rng = et.rng(20261128)
    print('== (A) conservativity: Ex0 = Ex on non-empty candidates ==')
    TRIPLES = [(TWO, TWO, TWO), (ONE, TWO, TWO), (TWO, ONE, TWO), (Sum(ONE, ZERO), TWO, TWO),
               (TWO, Sum(TWO, ZERO), ONE), (TWO, TWO, Sum(ONE, ZERO)), (Sum(TWO, ZERO), TWO, TWO)]
    tot = dict(pairs=0, differ=0, concealed=0, frozen=0, gcx_raise=0, gcx_differ=0, inf_or_ovf=0)
    for A, B, C in TRIPLES:
        F = [f for f in candidates(A, B, 2) if f]
        G = [g for g in candidates(B, C, 2) if g]
        pairs = [(rng.choice(F), rng.choice(G)) for _ in range(60)]
        for f, g in pairs:
            R0, i0 = et.compose(g, f, A, B, C, mode='conceal')
            R1, i1 = et.compose(g, f, A, B, C, mode='freeze')
            tot['pairs'] += 1
            if R0 is None or R1 is None:
                tot['inf_or_ovf'] += 1
                continue
            tot['concealed'] += i0['concealed']
            tot['frozen'] += i1['frozen']
            if et.canon_ps(R0) != et.canon_ps(R1):
                tot['differ'] += 1
            try:
                Rg, ig = g_compose(g, f, A, B, C, 'raise')
            except ValueError:
                tot['gcx_raise'] += 1
                continue
            if g_canon(Rg) != mine_as_gcx_canon(R0):
                tot['gcx_differ'] += 1
    print('  %s' % tot)

    print('== (B) absorption: h o0 empty = empty; the frozen composite is separated from empty ==')
    TYPES = [ONE, TWO, Sum(ONE, ZERO), THREE, Prod(TWO, ONE)]
    totb = dict(h=0, conceal_nonempty=0, gcx_conceal_nonempty=0, freeze_equal_empty=0,
                sep_exempt_vta=0, sep_exempt_gcx=0, sep_r00=0, sep_dead_gcx=0)
    for B in TYPES:
        for C in TYPES:
            if len(values(B)) * len(values(C)) > 12:
                continue
            hs = [h for h in candidates(B, C, 2) if h and et.is_RA(h, B, C)]
            for h in hs:
                totb['h'] += 1
                R0, _ = et.compose(h, [], ZERO, B, C, mode='conceal')
                if R0:
                    totb['conceal_nonempty'] += 1
                Rg, _ = g_compose(h, [], ZERO, B, C, 'conceal')
                if Rg:
                    totb['gcx_conceal_nonempty'] += 1
                R1, _ = et.compose(h, [], ZERO, B, C, mode='freeze')
                if not R1:
                    totb['freeze_equal_empty'] += 1
                TY = {'p': ZERO, 'q': C}
                frozen = et.unlabel(R1)
                obs = [T for T, _ in et.observers(ZERO, C)]
                if any(et.p_vta(frozen, T, TY, pads_r00=False) != et.p_vta([], T, TY) for T in obs):
                    totb['sep_exempt_vta'] += 1
                if any(et.p_gcx(frozen, T, TY) != et.p_gcx([], T, TY) for T in obs):
                    totb['sep_exempt_gcx'] += 1
                if any(et.p_vta(frozen, T, TY, pads_r00=True) != et.p_vta([], T, TY) for T in obs):
                    totb['sep_r00'] += 1
                Rd, _ = g_compose(h, [], ZERO, B, C, 'dead')
                if Rd == gcx0.DEAD:
                    totb['sep_dead_gcx'] += 1     # DEAD fails every test; empty passes the blank star
    print('  %s' % totb)
    print('  (separations counted per h: some test of the battery at {p: 0, q: C} separates the frozen h o empty from empty)')

    print('== (C) pre-composition: empty o0 e = empty ==')
    totc = dict(e=0, nonempty=0, gcx_nonempty=0, freeze_nonempty=0)
    for A in TYPES:
        for B in TYPES:
            if len(values(A)) * len(values(B)) > 12:
                continue
            es = [e for e in candidates(A, B, 2) if e and et.is_RA(e, A, B)]
            for e in es:
                totc['e'] += 1
                R0, _ = et.compose([], e, A, B, TWO, mode='conceal')
                totc['nonempty'] += bool(R0)
                Rg, _ = g_compose([], e, A, B, TWO, 'conceal')
                totc['gcx_nonempty'] += bool(Rg)
                R1, _ = et.compose([], e, A, B, TWO, mode='freeze')
                totc['freeze_nonempty'] += bool(R1)
    print('  %s' % totc)

    print('== (D) M0: closure, graphs and associativity with uninhabited types ==')
    TYS = [ZERO, ONE, TWO, Sum(ONE, ZERO), Prod(ZERO, TWO)]
    mem = {}
    for A in TYS:
        for B in TYS:
            cs = [f for f in candidates(A, B, 2) if et.is_RA(f, A, B) and et.exhaustive(f, A)]
            mem[(A, B)] = cs
    totd = dict(pairs=0, not_RA=0, not_exh=0, graph_mismatch=0, gcx_mismatch=0, triples=0, assoc_fail=0)

    def gcomp(Gf, Gg):
        return {(c, e) for (c, d) in Gf for (d2, e) in Gg if d == d2}
    for A, B, C in itertools.product(TYS, repeat=3):
        for f in mem[(A, B)][:6]:
            for g in mem[(B, C)][:6]:
                R, info = et.compose(g, f, A, B, C, mode='conceal')
                h = et.unlabel(R)
                totd['pairs'] += 1
                if not et.is_RA(h, A, C):
                    totd['not_RA'] += 1
                if not et.exhaustive(h, A):
                    totd['not_exh'] += 1
                if et.graph(h) != gcomp(et.graph(f), et.graph(g)):
                    totd['graph_mismatch'] += 1
                Rg, _ = g_compose(g, f, A, B, C, 'conceal')
                if g_canon(Rg) != mine_as_gcx_canon(R):
                    totd['gcx_mismatch'] += 1
    for A, B, C, D in itertools.product(TYS, repeat=4):
        F, G, H = mem[(A, B)][:3], mem[(B, C)][:3], mem[(C, D)][:3]
        for f, g, h in itertools.product(F, G, H):
            gf = et.unlabel(et.compose(g, f, A, B, C)[0])
            hg = et.unlabel(et.compose(h, g, B, C, D)[0])
            l_ = et.compose(h, gf, A, C, D)[0]
            r_ = et.compose(hg, f, A, B, D)[0]
            totd['triples'] += 1
            if et.canon_ps(l_) != et.canon_ps(r_):
                totd['assoc_fail'] += 1
    print('  %s' % totd)
    print('  (RA members with at most 2 stars, at most 6 per hom-set for pairs and 3 for triples; types %s)'
          % ', '.join(et.sname(t) for t in TYS))


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
