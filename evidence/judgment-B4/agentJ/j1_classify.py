"""Agent J (B4), J1: the arrows of C_c out of finite types, Fox's pairing, and attachments.

Evidence only; bounds printed.
 (1) the semantic model (msem.comp) agrees with branchwise substitution (rclib.compose + sem);
 (2) every candidate case-defined arrow F -> A in a bounded syntactic class is sorted by
     exhaustiveness, typing and delta-naturality; the survivors' eta-normal forms are exactly the
     functions on constants;
 (3) pairing: (pi_1 h par pi_2 h) o delta = h up to eta-normal form, at the rclib level;
 (4) attachments: constant a attached to leaf 1 or 2 of B par B, against agent D's cycle test,
     with K's executor (single rule) and the thesis executor (split);
 (5) C_c(B par B, B) has 8 arrows, with 6 distinct underlying functions out of 16.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import rcexec as X  # noqa: E402
import rcgen as G  # noqa: E402
import msem as M  # noqa: E402
import kexec as K  # noqa: E402


def rand_sem_arrow(rng, dom, cod):
    phi = [rng.randrange(len(dom)) for _ in cod]
    us = [rng.choice(M.homs(dom[phi[k]], cod[k], kmax=2, vmax=3)) for k in range(len(cod))]
    return M.Arr(dom, cod, phi, us)


def part1(rng, trials):
    bad = 0
    for _ in range(trials):
        A, B, Cc = G.rand_obj(rng), G.rand_obj(rng), G.rand_obj(rng)
        h, g = rand_sem_arrow(rng, A, B), rand_sem_arrow(rng, B, Cc)
        s = M.comp(h, g)
        r = M.from_rc(L.compose(M.to_rc(h), M.to_rc(g)))
        if s != r:
            bad += 1
            print('  MISMATCH', h, g, s, r)
    print('(1) %d random pairs: msem.comp vs branchwise substitution: mismatches %d' % (trials, bad))


def is_delta_natural(h):
    return L.canon_ps(L.compose(h, L.delta(h.cod))) == L.canon_ps(L.compose(L.delta(h.dom), L.par(h, h)))


def classify(F, A, vmax=2):
    pool = [L.encode_point(A, v) for v in M.pts(A, vmax)]
    fresh = [L.V('w')]
    junk_out = [('f', 'l', ())]
    outs = pool + fresh + junk_out
    cands = []
    # single rules x |-> t
    for t in outs + ([L.V('x')] if F == A else []):
        cands.append(('single', L.single(F, A, t)))
    # full splits, optionally with one junk alternative, and partial splits
    cs = L.FIN[F]
    for ts in itertools.product(outs, repeat=len(cs)):
        base = [(L.C(F, c), {0: t}) for c, t in zip(cs, ts)]
        cands.append(('split', L.Arrow([F], [A], [0], [base])))
        cands.append(('split+junk', L.Arrow([F], [A], [0], [base + [(('f', 'l', ()), {0: pool[0]})]])))
        if len(cs) > 1:
            cands.append(('partial', L.Arrow([F], [A], [0], [base[:-1]])))
    stats = dict(cands=len(cands), partial=0, illtyped=0, fresh_not_delta=0, other_not_delta=0, ok=0)
    sems = set()
    for kind, h in cands:
        if kind == 'partial':
            stats['partial'] += 1
            continue
        try:
            vals = tuple(h.alts and L.eval_alt_on(h.alts[0], L.C(F, c))[0] for c in cs)
        except ValueError:
            stats['partial'] += 1
            continue
        has_fresh = any(L.term_vars(v) for v in vals)
        typed = all(v in pool for v in vals) if not has_fresh else False
        dn = is_delta_natural(h)
        if has_fresh:
            if dn:
                print('  UNEXPECTED: fresh output but delta-natural', h)
            stats['fresh_not_delta'] += (not dn)
            continue
        if not typed:
            stats['illtyped'] += 1
            continue
        if not dn:
            stats['other_not_delta'] += 1
            print('  UNEXPECTED: typed, total, no fresh variable, but not delta-natural', h)
            continue
        stats['ok'] += 1
        sems.add(L.sem(h))
    nfun = len(pool) ** len(cs)
    funs = {L.sem(L.from_function(F, A, dict(zip(cs, f)))) for f in itertools.product(M.pts(A, vmax), repeat=len(cs))}
    return stats, len(sems), nfun, sems == funs


def part2():
    for F in ['U', 'B', 'E']:
        for A in ['U', 'B', 'E', 'N']:
            if F == 'E' and A in ('E', 'N'):
                vm = 1
            else:
                vm = 2
            stats, nsem, nfun, same = classify(F, A, vmax=vm)
            print('(2) %s -> %s (N values <= %d): %s; eta-classes of survivors %d; functions %d; '
                  'equal sets: %s' % (F, A, vm, stats, nsem, nfun, same))


def part3(rng, trials):
    bad = 0
    for _ in range(trials):
        Gm = G.rand_obj(rng)
        D1, D2 = rng.choice(G.TYPES), rng.choice(G.TYPES)
        h = G.rand_arrow(rng, Gm, [D1, D2])
        p1 = L.compose(h, L.proj([D1, D2], [0]))
        p2 = L.compose(h, L.proj([D1, D2], [1]))
        pair = L.compose(L.delta(Gm), L.par(p1, p2))
        if L.sem(pair) != L.sem(h):
            bad += 1
            print('  PAIRING MISMATCH', h, pair)
    print('(3) pairing of the projections on %d random arrows into a binary par: mismatches %d' % (trials, bad))


def part4():
    a = L.C('B', 'a')
    single = L.single('B', 'B', a)
    split = L.from_function('B', 'B', {'a': 'a', 'b': 'a'})
    T = [[('s', -1, 'p1', L.V('w1')), ('s', 1, 'o', L.V('w2'))], [('s', -1, 'p0', L.V('w3'))]]
    for name, c in [('single rule x |-> a', single), ('split a |-> a, b |-> a', split)]:
        for leaf in (0, 1):
            arr = L.compose(L.proj(['B', 'B'], [leaf]), c)
            st, _ = L.to_stars(arr, insite=lambda j: 'p%d' % j, outsite=lambda k: 'o')
            if all(len(al) == 1 for al in arr.alts):
                v, out = K.execute(T + st)
                kres = '%s, %s classes' % (v, len(out) if out is not None else '-')
            else:
                kres = 'not run (H3 fails: alternatives)'
            out2, stats = X.execute(T + st)
            print('(4) %s attached to leaf %d: %s ; kexec: %s ; thesis executor: %d correct saturated '
                  'tree diagrams, cyclic %s' % (name, leaf + 1, arr, kres, stats['correct'], stats['cyclic']))


def part5():
    arrs = M.all_arrows(['B', 'B'], ['B'])
    funs = set()
    for h in arrs:
        funs.add(tuple(h.us[0](v[h.phi[0]]) for v in itertools.product(L.FIN['B'], repeat=2)))
    print('(5) |C_c(B par B, B)| = %d (distinct: %d); distinct underlying functions B x B -> B: %d of %d'
          % (len(arrs), len(set(arrs)), len(funs), 2 ** 4))


def main():
    rng = random.Random(11)
    part1(rng, 400)
    part2()
    part3(rng, 200)
    part4()
    part5()


if __name__ == '__main__':
    main()
