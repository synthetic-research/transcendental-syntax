"""Agent J (B4), J1 / (J-H1): composition of case-defined arrows, executed as the thesis does.

Checks (evidence only; bounds printed):
 (a) the executed wired cut (rcexec, thesis execution, no H3) of random case-defined arrows equals
     the branchwise substitution (rclib.compose) up to ~ps; no frozen ray, no cyclic or unbounded
     diagram;
 (b) on alternative-free pairs, rcexec agrees with agent K's kexec (an R00 executor under H3);
 (c) delta-naturality: delta o h = (h par h) o delta up to ~ps for every case-defined h;
 (d) eps-naturality fails up to ~ps for every proper split, and holds on eta-normal forms;
 (e) the deep eta step: pi_2 o (split_1 par id) o <pred, id> = split_2 (and the analogues k -> k+1);
 (f) junk alternatives: h_junk o split = h_clean o split up to ~ps, while h_junk o id = h_junk;
 (g) the pole without wiring: inactive alternatives give extra correct saturated diagrams.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import rcexec as X  # noqa: E402
import rcgen as G  # noqa: E402
import kexec as K  # noqa: E402


def stellar_compose(h, g):
    fs, _ = L.to_stars(h, insite=lambda j: 'i%d' % j, outsite=lambda k: 'm%d' % k)
    gs, _ = L.to_stars(g, insite=lambda k: 'n%d' % k, outsite=lambda l: 'o%d' % l)
    pairs = [('m%d' % k, 'n%d' % k, -1) for k in range(len(h.cod))]
    res, stats = X.wired_cut(fs, gs, pairs)
    arr = L.from_stars(res, h.dom, g.cod, insite=lambda j: 'i%d' % j, outsite=lambda l: 'o%d' % l)
    return arr, stats


def part_a(rng, trials):
    bad = flags = frozen = 0
    sat = cor = 0
    for _ in range(trials):
        A, B, Cc = G.rand_obj(rng), G.rand_obj(rng), G.rand_obj(rng)
        h, g = G.rand_arrow(rng, A, B), G.rand_arrow(rng, B, Cc)
        abstract = L.compose(h, g)
        st, stats = stellar_compose(h, g)
        sat += stats['saturated']
        cor += stats['correct']
        if stats['cyclic'] or stats['unbounded']:
            flags += 1
        frozen += stats['frozen']
        if L.canon_ps(abstract) != L.canon_ps(st):
            bad += 1
            print('  MISMATCH', h, '|', g)
            print('    abstract', abstract)
            print('    stellar ', st)
    print('(a) %d random composable pairs (objects of 1-2 leaves over U, B, E, N): '
          'mismatches %d, cyclic/unbounded %d, frozen rays %d; saturated diagrams %d, correct %d'
          % (trials, bad, flags, frozen, sat, cor))


def rand_single(rng, dom, cod):
    """Alternative-free arrows: one rule per input (constants, x |-> x, x |-> S^j(x))."""
    phi = [rng.randrange(len(dom)) for _ in cod]
    alts = []
    for j, T in enumerate(dom):
        outs = {}
        for k in range(len(cod)):
            if phi[k] != j:
                continue
            A = cod[k]
            opts = [L.encode_point(A, G.rand_point(rng, A))]
            if A == T:
                opts.append(L.V('x'))
            if A == T == 'N':
                opts.append(L.num(rng.randint(1, 2), L.V('x')))
            outs[k] = rng.choice(opts)
        alts.append([(L.V('x'), outs)])
    return L.Arrow(dom, cod, phi, alts)


def part_b(rng, trials):
    bad = 0
    n = 0
    for _ in range(trials):
        A, B, Cc = G.rand_obj(rng), G.rand_obj(rng), G.rand_obj(rng)
        h, g = rand_single(rng, A, B), rand_single(rng, B, Cc)
        if any(len(al) != 1 for al in h.alts + g.alts):
            continue
        n += 1
        fs, _ = L.to_stars(h, insite=lambda j: 'i%d' % j, outsite=lambda k: 'm%d' % k)
        gs, _ = L.to_stars(g, insite=lambda k: 'n%d' % k, outsite=lambda l: 'o%d' % l)
        pairs = [('m%d' % k, 'n%d' % k, -1) for k in range(len(h.cod))]
        mine, _ = X.wired_cut(fs, gs, pairs)
        ks = K.wcut(fs, gs, pairs)
        if K.canon_ps(mine) != K.canon_ps(ks):
            bad += 1
            print('  KEXEC MISMATCH', h, '|', g)
    print('(b) %d alternative-free pairs: rcexec vs kexec mismatches %d' % (n, bad))


def part_c(rng, trials):
    bad = bad_st = 0
    for _ in range(trials):
        A, B = G.rand_obj(rng), G.rand_obj(rng)
        h = G.rand_arrow(rng, A, B)
        lhs = L.compose(h, L.delta(B))
        rhs = L.compose(L.delta(A), L.par(h, h))
        if L.canon_ps(lhs) != L.canon_ps(rhs):
            bad += 1
            print('  DELTA MISMATCH', h)
        sl, s1 = stellar_compose(h, L.delta(B))
        sr, s2 = stellar_compose(L.delta(A), L.par(h, h))
        if L.canon_ps(sl) != L.canon_ps(sr) or s1['cyclic'] or s2['cyclic']:
            bad_st += 1
    print('(c) delta-naturality on %d random case-defined arrows: abstract mismatches %d, '
          'stellar mismatches %d' % (trials, bad, bad_st))
    # control: overlapping alternatives (not alternatives in R_c^0's sense) break it
    ov = L.Arrow(['B'], ['B'], [0], [[(L.V('x'), {0: L.C('B', 'a')}), (L.C('B', 'a'), {0: L.C('B', 'b')})]])
    lhs = L.compose(ov, L.delta(['B']))
    rhs = L.compose(L.delta(['B']), L.par(ov, ov))
    print('    control, overlapping patterns x and a:', ov)
    print('      delta o h       =', lhs)
    print('      (h par h) o delta =', rhs, '  equal:', L.canon_ps(lhs) == L.canon_ps(rhs))


def part_d(rng, trials):
    proper = syn_eq = sem_eq = 0
    for _ in range(trials):
        A, B = G.rand_obj(rng), G.rand_obj(rng)
        h = G.rand_arrow(rng, A, B)
        lhs, rhs = L.compose(h, L.eps(B)), L.eps(A)
        if any(len(al) > 1 for al in h.alts):
            proper += 1
            if L.canon_ps(lhs) == L.canon_ps(rhs):
                syn_eq += 1
        if L.sem(lhs) == L.sem(rhs):
            sem_eq += 1
    print('(d) eps-naturality on %d random arrows: %d have a proper split, of which %d are '
          'eps-natural up to ~ps; eta-normal forms agree in %d of %d'
          % (trials, proper, syn_eq, sem_eq, trials))


def pair_via_delta(f, g):
    return L.compose(L.delta(f.dom), L.par(f, g))


def part_e():
    pred = L.Arrow(['N'], ['N'], [0], [[(L.Z, {0: L.Z}), (L.S(L.V('x')), {0: L.V('x')})]])
    idN = L.identity('N')
    s1 = L.split_of('N', 1)
    pi2 = L.proj(['N', 'N'], [1])
    ok = True
    for k in range(1, 5):
        # g_k = <pred_k, split_k>, with pred_k : S^i(0) -> 0 (i < k), S^k(x) -> x
        pk = L.Arrow(['N'], ['N'], [0], [[(L.num(i), {0: L.Z}) for i in range(k)] +
                                         [(L.num(k, L.V('x')), {0: L.V('x')})]])
        gk = pair_via_delta(pk, L.split_of('N', k)) if k > 1 else pair_via_delta(pred, idN)
        left = L.compose(gk, pi2)
        right = L.compose(L.compose(gk, L.par(s1, idN)), pi2)
        a = L.canon_ps(left) == L.canon_ps(L.split_of('N', k))
        b = L.canon_ps(right) == L.canon_ps(L.split_of('N', k + 1))
        st_l, _ = stellar_compose(gk, pi2)
        mid, _ = stellar_compose(gk, L.par(s1, idN))
        st_r, _ = stellar_compose(mid, pi2)
        c = (L.canon_ps(st_l) == L.canon_ps(left)) and (L.canon_ps(st_r) == L.canon_ps(right))
        print('(e) k=%d: pi2 o g_k = split_%d: %s; pi2 o (split_1 par id) o g_k = split_%d: %s; '
              'stellar agrees: %s' % (k, k, a, k + 1, b, c))
        ok = ok and a and b and c
        if k == 1:
            print('      g_1 = <pred, id> =', gk)
            print('      (split_1 par id) o g_1 =', L.compose(gk, L.par(s1, idN)))
    return ok


def part_f(rng, trials):
    bad = 0
    for _ in range(trials):
        F = rng.choice(['U', 'B', 'E'])
        A = rng.choice(['B', 'E', 'N'])
        f = {c: G.rand_point(rng, A) for c in L.FIN[F]}
        clean = G.present_fin(rng, F, A, f, 'split')
        junk = G.present_fin(rng, F, A, f, 'junk')
        sp = L.split_of(F)
        if L.canon_ps(L.compose(sp, junk)) != L.canon_ps(L.compose(sp, clean)):
            bad += 1
        if L.canon_ps(L.compose(L.identity(F), junk)) != L.canon_ps(junk):
            bad += 1
    print('(f) junk alternatives on %d random maps out of U, B, E: failures %d' % (trials, bad))


def part_g():
    p = L.from_function('E', 'B', {'x': 'a', 'y': 'a', 'z': 'b'})
    ps, _ = L.to_stars(p, insite=lambda j: 'i', outsite=lambda k: 'o')
    for name, tin in [('ground input x', L.C('E', 'x')), ('generic input', L.V('u'))]:
        T = [[('s', -1, 'i', tin)], [('s', 1, 'o', L.V('w'))]]
        out, stats = X.execute(T + ps)
        print('(g) p + [-i(%s)] + [+o(w)] (%s): %d saturated, %d correct, cyclic %s; actualisations:'
              % (L.tstr(tin), name, stats['saturated'], stats['correct'], stats['cyclic']),
              ' ; '.join(K.show([st]) for st in out))


def main():
    rng = random.Random(4)
    print('p as an arrow:', L.from_function('E', 'B', {'x': 'a', 'y': 'a', 'z': 'b'}))
    part_a(rng, 400)
    part_b(rng, 300)
    part_c(rng, 300)
    part_d(rng, 300)
    part_e()
    part_f(rng, 200)
    part_g()


if __name__ == '__main__':
    main()
