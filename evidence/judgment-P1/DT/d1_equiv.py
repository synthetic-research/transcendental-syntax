"""D1 (evidence for the hand theorem): on R_c-shaped candidates at {i:A, o:B}, ~=_c is equality
of the closed relations R_f.
(a) R_f read by graph probes [-i(c)] + [+o(d)] on two engines (VTa's vta, VTb's vtb) equals the
    syntactic R_f (the matching alternative's output, all closed instances).
(b) R-equal but syntactically different candidates (eta-variants, ground forms, coincidences):
    batteries of random typed interface tests; separations counted, overflow counted apart.
Different R_f are separated by (a)'s probes. Seeds fixed."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from dt import V, ray, pair, ONE, TWO, THREE, Prod, Sum  # noqa: E402

NCAND = int(os.environ.get('DT_NCAND', '24'))
NTEST = int(os.environ.get('DT_NTEST', '120'))


def ground_variant(f, A):
    out = []
    for st in f:
        g = dt.guard(st)
        o = dt.outs(st, ['o'])[0]
        for c in dt.values(A):
            m = dt.match(g, c)
            if m is not None:
                out.append(dt.fresh_star([ray(+1, 'i', c), ray(-1, 'o', dt.subst(o, m))], 'q'))
    return out


def eta_out_variant(f):
    """expand fresh output variables: product sorts into pairs, the unit sort into *."""
    out = []
    for st in f:
        fr = dt.fresh_vars(st)
        m = {}
        for n, s in fr.items():
            if s == ONE:
                m[n] = dt.UNIT
            elif s[0] == 'x':
                m[n] = pair(V(n + 'L', s[1]), V(n + 'R', s[2]))
        out.append(dt.fresh_star([dt.subst_ray(r, m) if hasattr(dt, 'subst_ray') else
                                  (('S', r[1], r[2], dt.subst(r[3], m)) if r[0] == 'S' else r)
                                  for r in st], 'q'))
    return out


def refine_variant(f, rng):
    """refine one guard variable by its cases, substituting into the output."""
    cands = [(k, n, s) for k, st in enumerate(f) for n, s in dt.tvars(dt.guard(st)).items()]
    if not cands:
        return None
    k, n, s = rng.choice(cands)
    if s == ONE:
        ims = [dt.UNIT]
    elif s[0] == '+':
        ims = [dt.inl(G.fv(s[1])), dt.inr(G.fv(s[2]))]
    else:
        ims = [pair(G.fv(s[1]), G.fv(s[2]))]
    st = f[k]
    new = [dt.fresh_star([('S', r[1], r[2], dt.subst(r[3], {n: im})) if r[0] == 'S' else r for r in st], 'q')
           for im in ims]
    return f[:k] + new + f[k + 1:]


def probe_check(f, A, B, TY, stats):
    R = dt.single_out(dt.R_of(f, A))
    for c in dt.values(A):
        for d in dt.values(B):
            T = [[ray(-1, 'i', c)], [ray(+1, 'o', d)]]
            a, b, dec, agree = dt.both(f, T, TY)
            want = d in R[c]
            stats['probes'] += 1
            if not dec:
                stats['probe_overflow'] += 1
                continue
            if not agree:
                stats['engine_disagree'] += 1
            if (a == 'pass') != want or b != want:
                stats['probe_mismatch'] += 1
                if stats['probe_mismatch'] <= 5:
                    print('   MISMATCH', dt.cstr(f), dt.tstr(c), dt.tstr(d), a, b, want)
    return R


def battery(f, g, TY, rng, n, stats):
    sites = {'i': (+1, TY['i']), 'o': (-1, TY['o'])}
    for _ in range(n):
        T = G.rand_test(sites, rng)
        a1, b1, d1, ag1 = dt.both(f, T, TY)
        a2, b2, d2, ag2 = dt.both(g, T, TY)
        stats['tests'] += 1
        if not (d1 and d2):
            stats['overflow'] += 1
            continue
        stats['decided'] += 1
        tree = dt.vta.skeleton_component_is_tree(dt.to_vta(f), dt.to_vta(T), dict(TY))
        if tree is False:
            stats['cyclic'] = stats.get('cyclic', 0) + 1
            if (a1 == 'pass') or (a2 == 'pass'):
                stats['cyclic_informative'] = stats.get('cyclic_informative', 0) + 1
        if not (ag1 and ag2):
            stats['engine_disagree'] += 1
            if stats['engine_disagree'] <= 5:
                print('   ENGINES DISAGREE', dt.cstr(f), '|', dt.cstr(g), '|', dt.cstr(T), a1, b1, a2, b2)
        p1, p2 = (a1 == 'pass'), (a2 == 'pass')
        if p1 or p2:
            stats['informative'] += 1
        if p1 != p2:
            stats['separations'] += 1
            if stats['separations'] <= 5:
                print('   SEPARATION', dt.cstr(f), '|', dt.cstr(g), '|', dt.cstr(T))


def main():
    rng = random.Random(20261128)
    pairs_ = [(ONE, TWO), (TWO, ONE), (TWO, TWO), (TWO, THREE), (THREE, TWO),
              (ONE, Prod(TWO, TWO)), (TWO, Prod(TWO, TWO)), (Prod(TWO, TWO), TWO),
              (TWO, Prod(TWO, ONE)), (ONE, Prod(ONE, ONE)), (Sum(ONE, Prod(ONE, ONE)), TWO)]
    tot = {}
    t0 = time.time()
    for A, B in pairs_:
        TY = {'i': A, 'o': B}
        stats = dict(probes=0, probe_overflow=0, probe_mismatch=0, engine_disagree=0, tests=0,
                     decided=0, overflow=0, informative=0, separations=0, pairs=0, cands=0)
        cands = [G.rand_cand(A, B, rng) for _ in range(NCAND)]
        for f in cands:
            stats['cands'] += 1
            Rf = probe_check(f, A, B, TY, stats)
            variants = [ground_variant(f, A), eta_out_variant(f)]
            rv = refine_variant(f, rng)
            if rv:
                variants.append(rv)
            for g in variants:
                if dt.canon_ps(g) == dt.canon_ps(f):
                    continue
                if not dt.guards_ok([dt.guard(st) for st in g]):
                    continue
                Rg = dt.single_out(dt.R_of(g, A))
                assert Rg == Rf, (dt.cstr(f), dt.cstr(g))
                stats['pairs'] += 1
                battery(f, g, TY, rng, NTEST // len(variants), stats)
        # coincidental R-equal pairs among the random candidates
        byR = {}
        for f in cands:
            key = tuple(sorted((repr(c), tuple(sorted(map(repr, ds)))) for c, ds in dt.single_out(dt.R_of(f, A)).items()))
            byR.setdefault(key, []).append(f)
        for key, fs in byR.items():
            for f, g in zip(fs, fs[1:]):
                if dt.canon_ps(f) != dt.canon_ps(g):
                    stats['pairs'] += 1
                    battery(f, g, TY, rng, NTEST // 2, stats)
        print('%s -> %s: %s' % (dt.tname(A), dt.tname(B), stats), flush=True)
        for k, v in stats.items():
            tot[k] = tot.get(k, 0) + v
    print('TOTAL:', tot)
    print('engines (VTa, VTb):', dt.JSTATS)
    print('time %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
