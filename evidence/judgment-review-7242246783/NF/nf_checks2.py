"""Agent NF, checks C4-C9: counterexamples to the naive conventions, idempotence, stepwise
execution with and without pruning, coherence with the cut-union, the closure principle in block
form, and Theorem C as a corollary. Run: python3 -I nf_checks2.py"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf_engine import (V, F, Z, S, A_, B_, PAIR, num, nf_int, raw_pole, ext_pole, partners,
                       diagrams, actualise, star_key, typed, side_splits, h3c, canon, cstr, sstr,
                       tvars, brec_report, Result, values, in_T, mgu, scoped, resolve)
from nf_zoo import MEMBERS, tests, pl, mi, st, x, y, z, w, xb, yb, wb, TY_NB, TY_NB2

t0 = time.time()
VB = 8
L = 10


def ms(stars):
    """multiset of stars up to renaming"""
    out = {}
    for s in stars:
        k = star_key(s)
        out[k] = out.get(k, 0) + 1
    return out


def show_ms(m):
    return ' + '.join('%s%s' % (sstr(k), '' if n == 1 else ' x%d' % n) for k, n in sorted(m.items()))

# ------------------------------------------------------------------ C4 counterexamples -------
print('== C4. Counterexamples to naive conventions ==')
f, TY, K = MEMBERS['cyc']
stars, prov, ov, ports = nf_int(f, K, L)
sset, _, _, _ = nf_int(f, K, L, multiset=False)
T = [st(mi('i', A_)), st(pl('o', B_))]
print('X1 (multiplicity). f = %s at {i:2, o:2; k:2}; T = %s' % (cstr(f), cstr(T)))
print('   NF_int as an indexed family: %d stars, %d blank (one per correct cycle diagram, covers included)'
      % (len(stars), sum(1 for s in stars if not s)))
print('   NF_int as a set of stars:    %s' % cstr(sset))
print('   (i): %s   (ii): %s   P_ext (family): %s   P_ext (set): %s'
      % (raw_pole(f, T, TY, K, VB, 'i').tag(), raw_pole(f, T, TY, K, VB, 'ii').tag(),
         ext_pole(stars, T, TY, VB).tag(), ext_pole(sset, T, TY, VB).tag()))
print('   -> the set convention turns a member with a correct cycle into one that passes T.')

f, TY, K = MEMBERS['dom0']
stars, prov, ov, ports = nf_int(f, K, L)
print('X2 (ghost ports). f = %s at {i:N, o:2; k:N}; NF_int(f) = %s; ports %s'
      % (cstr(f), cstr(stars), sorted(ports)))
for T in ([st(mi('i', Z))], [st(pl('o', A_))], [st(mi('i', x)), st(pl('o', wb))]):
    print('   T = %-26s (i): %-8s P_ext without ghosts: %-8s with ghosts: %s'
          % (cstr(T), raw_pole(f, T, TY, K, VB, 'i').tag(), ext_pole(stars, T, TY, VB).tag(),
             ext_pole(stars, T, TY, VB, ghost=frozenset(ports)).tag()))
print('   -> without the ports, an everywhere-stuck member is judged as the empty constellation.')

# ------------------------------------------------------------------ stepwise execution -------


def relabel(f, mp):
    return [tuple((sg, mp.get(site, site), t) for (sg, site, t) in s) for s in f]


def nf_sites(f, sites, Lb):
    """One-shot execution at the given sites, as an indexed family with expansion sizes."""
    X = list(f)
    P = partners(X, sites=set(sites))
    ds, ov = diagrams(X, P, Lb)
    out = []
    for n, (verts, links) in enumerate(ds):
        out.append((actualise(X, verts, links, ('s', n, len(verts))), verts))
    return out, ov


def prune(stars, K, mode, orig=None):
    """mode 'none' | 'head' (VR: drop stars whose + ray sits at an internal site with no - ray)
    | 'two' (also drop stars whose - ray sits at an internal site with no + ray) | 'rel' (two-sided,
    but only at sites that had such a ray in the original constellation orig)."""
    if mode == 'none':
        return stars
    cur = list(stars)
    if orig is not None:
        had = {(site, sg) for s in orig for (sg, site, t) in s}
    while True:
        have = {(site, sg) for (s, _) in cur for (sg, site, t) in s}
        keep = []
        for (s, pv) in cur:
            bad = False
            for (sg, site, t) in s:
                if site not in K:
                    continue
                if (site, -sg) in have:
                    continue
                if mode == 'head' and sg < 0:
                    continue
                if mode == 'rel' and (site, -sg) not in had:
                    continue
                bad = True
            if not bad:
                keep.append((s, pv))
        if len(keep) == len(cur):
            return cur
        cur = keep


def stepwise(f, K1, K2, mode, Lb):
    s1, ov1 = nf_sites(f, K1, Lb)
    s1 = prune(s1, set(K1) | set(K2), mode, orig=f)
    X = [s for (s, _) in s1]
    sizes = [len(pv) for (_, pv) in s1]
    P = partners(X, sites=set(K2))
    ds, ov2 = diagrams(X, P, Lb)
    out = []
    for n, (verts, links) in enumerate(ds):
        size = sum(sizes[i] for i in verts)
        if size <= Lb:
            out.append(actualise(X, verts, links, ('t', n)))
    return out, ov1 or ov2


print()
print('== C5. Stepwise execution of the internal sites ==')
# VR's orphan: g1 o const0 as a cut-union; execute the cut sites c, d first, then k
g1 = [st(pl('d', Z), mi('o', A_)), st(pl('d', S(y)), mi('k', y)), st(pl('k', x), mi('o', B_))]
const0 = [st(pl('i', x), mi('c', Z))]
W = [st(pl('c', z), mi('d', z))]
cu = const0 + W + g1
TYc = {'i': 'N', 'o': 'B', 'c': 'N', 'd': 'N', 'k': 'N'}
one = [s for s in nf_int(cu, ['c', 'd', 'k'], L)[0]]
print("VR's orphan: g1 . const0 = %s" % cstr(cu))
print('   one-shot NF_int: %s' % show_ms(ms(one)))
for mode in ('none', 'head', 'two'):
    s, _ = stepwise(cu, ['c', 'd'], ['k'], mode, L)
    print('   cut sites first, then k, pruning %-5s: %s   %s' % (mode, show_ms(ms(s)),
          'equal' if ms(s) == ms(one) else 'DIFFERENT'))
T = [st(mi('i', num(2))), st(pl('o', wb))]
for mode in ('none', 'two'):
    s, _ = stepwise(cu, ['c', 'd'], ['k'], mode, L)
    print('   against %s: one-shot %s, stepwise(%s) %s' % (cstr(T), ext_pole(one, T, TYc, VB).tag(),
          mode, ext_pole(s, T, TYc, VB).tag()))

fde = [st(pl('i', x), mi('k2', x)), st(pl('k2', y), mi('k1', S(y))), st(pl('k1', Z), mi('o', A_))]
one = nf_int(fde, ['k1', 'k2'], L)[0]
ports = {('i', 1), ('o', -1)}
print('Dead end: f = %s (B_rec: %s)' % (cstr(fde), brec_report(fde, ['k1', 'k2'])))
print('   one-shot NF_int: %s' % (show_ms(ms(one)) or '(empty)'))
for mode in ('none', 'head', 'two'):
    s, _ = stepwise(fde, ['k1'], ['k2'], mode, L)
    T = [st(mi('i', Z))]
    print('   k1 first, then k2, pruning %-5s: %-22s against [-i(0)]: %s (one-shot with ports: %s; (i): %s)'
          % (mode, show_ms(ms(s)) or '(empty)', ext_pole(s, T, TY_NB2, VB, ghost=frozenset(ports)).tag(),
             ext_pole(one, T, TY_NB2, VB, ghost=frozenset(ports)).tag(),
             raw_pole(fde, T, TY_NB2, ['k1', 'k2'], VB, 'i').tag()))

# random two-ray constellations with two internal sites
random.seed(20261130)
GUARDS_N = [[Z, S(x)], [Z, S(Z), S(S(x))], [x], [S(x), Z]]


def rand_term(vars_, depth=2):
    r = random.random()
    if vars_ and r < 0.5:
        t = random.choice(vars_)
        for _ in range(random.randint(0, 2)):
            t = S(t)
        return t
    return num(random.randint(0, depth))


def rand_member(det=True, s67=True):
    sites_h = ['i', 'k1', 'k2']
    stars = []
    for h in sites_h:
        fam = random.choice(GUARDS_N)
        for g in fam:
            if random.random() < 0.25 and h != 'i':
                continue
            tail = random.choice(['o', 'k1', 'k2', 'k1', 'k2'])
            vs = list(tvars(g).keys())
            if tail == 'o':
                t = random.choice([A_, B_])
            else:
                t = rand_term([V(n, 'N') for n in vs]) if det else rand_term([V('fresh', 'N')] + [V(n, 'N') for n in vs])
            stars.append(st(pl(h, g), mi(tail, t)))
    if s67:
        rep = brec_report(stars, ['k1', 'k2'])
        if not (rep['S6'] and rep['S7'] and rep['S2'] and rep['S4']):
            return None
    return stars


trials, agree, n_s67 = 0, {'none': 0, 'head': 0, 'two': 0}, 0
fails = []
while trials < 120:
    f = rand_member()
    if f is None:
        continue
    trials += 1
    one = nf_int(f, ['k1', 'k2'], L)[0]
    for mode in ('none', 'head', 'two'):
        for (K1, K2) in ((['k1'], ['k2']), (['k2'], ['k1'])):
            s, _ = stepwise(f, K1, K2, mode, L)
            ok = ms(s) == ms(one)
            agree[mode] += ok
            if not ok and mode == 'two':
                fails.append(cstr(f))
print('Random B_rec constellations with (S2), (S4), (S6), (S7), two internal sites, both orders:')
print('   %d constellations x 2 orders: equal to one-shot NF_int: no pruning %d, one-sided %d, two-sided %d (of %d)'
      % (trials, agree['none'], agree['head'], agree['two'], 2 * trials))
for fs in fails[:3]:
    print('   two-sided mismatch:', fs)
trials2, agree2 = 0, 0
while trials2 < 120:
    f = rand_member(s67=False)
    rep = brec_report(f, ['k1', 'k2'])
    if rep['S6'] and rep['S7']:
        continue
    trials2 += 1
    one = nf_int(f, ['k1', 'k2'], L)[0]
    for (K1, K2) in ((['k1'], ['k2']), (['k2'], ['k1'])):
        s, _ = stepwise(f, K1, K2, 'rel', L)
        agree2 += ms(s) == ms(one)
print('   %d constellations violating (S6) or (S7), relative two-sided pruning: %d of %d equal'
      % (trials2, agree2, 2 * trials2))

# ------------------------------------------------------------------ idempotence --------------
print()
print('== C6. Idempotence: NF_int(NF_int(f)) = NF_int(f), as indexed families ==')
cnt = 0
for name, (f, TY, K) in MEMBERS.items():
    s1 = nf_int(f, K, L)[0]
    s2 = nf_int(s1, K, L)[0]
    ok = ms(s1) == ms(s2) and len(s1) == len(s2)
    cnt += ok
    print('   %-12s |NF| = %2d, |NF(NF)| = %2d, equal: %s' % (name, len(s1), len(s2), ok))
orph = [st(pl('i', x), mi('o', A_)), st(pl('k', x), mi('o', B_))]
s1 = nf_int(orph, ['k'], L)[0]
s2 = nf_int(s1, ['k'], L)[0]
print('   orphan %s: NF = %s, NF(NF) equal: %s' % (cstr(orph), cstr(s1), ms(s1) == ms(s2)))

# ------------------------------------------------------------------ coherence -----------------
print()
print('== C7. Coherence with the cut-union: NF_int(g . f) = Ex_W(NF_int(f) + W + NF_int(g)) ==')


def cut_union(f, Kf, g, Kg):
    fr = relabel(f, {'o': 'c'} | {k: 'f' + k for k in Kf})
    gr = relabel(g, {'i': 'd'} | {k: 'g' + k for k in Kg})
    return fr, gr, ['f' + k for k in Kf], ['g' + k for k in Kg]


def coherence(f, TYf, Kf, g, TYg, Kg, Lb):
    fr, gr, Kf2, Kg2 = cut_union(f, Kf, g, Kg)
    wire = [st(pl('c', V('zz', TYf['o'])), mi('d', V('zz', TYf['o'])))]
    cu = fr + wire + gr
    one = nf_int(cu, Kf2 + Kg2 + ['c', 'd'], Lb)[0]
    nff, pf, _, _ = nf_int(fr, Kf2, Lb)
    nfg, pg, _, _ = nf_int(gr, Kg2, Lb)
    X = list(nff) + wire + list(nfg)
    sizes = [len(p[0]) for p in pf] + [1] + [len(p[0]) for p in pg]
    P = partners(X, sites={'c', 'd'})
    ds, _ = diagrams(X, P, 5)
    comp = []
    for n, (verts, links) in enumerate(ds):
        if sum(sizes[i] for i in verts) <= Lb:
            comp.append(actualise(X, verts, links, ('w', n)))
    return one, comp


pairs = [('D1', 'is-even'), ('Fold(N,0,s)', 'is-even'), ('id_N', 'rec-const-a'), ('D3', 'is-even_E'),
         ('id_N', 'is-even'), ('D1', 'D1')]
for fn, gn in pairs:
    f, TYf, Kf = MEMBERS[fn]
    g, TYg, Kg = MEMBERS[gn]
    one, comp = coherence(f, TYf, Kf, g, TYg, Kg, 12)
    print('   %-12s then %-12s: one-shot %2d stars, composite of normal forms %2d stars, equal: %s'
          % (fn, gn, len(one), len(comp), ms(one) == ms(comp)))
# VR's g1 after const 0, with g1 at {i, o; k}
g1i = [st(pl('i', Z), mi('o', A_)), st(pl('i', S(y)), mi('k', y)), st(pl('k', x), mi('o', B_))]
c0 = [st(pl('i', x), mi('o', Z))]
one, comp = coherence(c0, {'i': 'N', 'o': 'N'}, [], g1i, TY_NB, ['k'], 12)
print('   const 0      then g1          : one-shot %s ; composite of normal forms %s' % (cstr(one), cstr(comp)))

# ------------------------------------------------------------------ closure principle ---------
print()
print('== C8. The closure principle in block form, under P_ext ==')


def trace_pole(parts, TY, VBb, ghost=frozenset()):
    """P_trace on a union of several sides (splits inferred per side), literal H3_c."""
    X = [s for p in parts for s in p]
    side = [k for k, p in enumerate(parts) for _ in p]
    if not typed(X, TY):
        return Result(False, set(), 0, False, 'untyped')
    P = partners(X)
    alts = {}
    for k in range(len(parts)):
        idx = [i for i in range(len(X)) if side[i] == k]
        a, ok = side_splits(X, idx, TY)
        if not ok:
            return Result(False, set(), 0, False, 'split %d' % k)
        alts.update({i: ('alt', k, d) for i, d in a.items()})

    def skel(i, p):
        if i in alts:
            return ('S',) + alts[i] + (X[i][p][1], X[i][p][0])
        return ('s', i, p)
    if not h3c(X, P, skel):
        return Result(False, set(), 0, False, 'H3c')
    ds, ov = diagrams(X, P, VBb, ghost=set(ghost))
    keys = {canon(X, v, l, lambda i: alts.get(i, ('star', i, '')), lambda i, p: (X[i][p][1], X[i][p][0]))
            for (v, l) in ds}
    return Result(True, keys, len(ds), ov)


def tests_io(TYi, TYo):
    return [t for t in tests({'i': TYi, 'o': TYo})]


agree_b, tot_b, rows = 0, 0, []
for fn, gn in [('D1', 'is-even'), ('Fold(N,0,s)', 'is-even'), ('id_N', 'rec-const-a'),
               ('D3', 'is-even_E'), ('id_N', 'is-even')]:
    f, TYf, Kf = MEMBERS[fn]
    g, TYg, Kg = MEMBERS[gn]
    fr, gr, Kf2, Kg2 = cut_union(f, Kf, g, Kg)
    wire = [st(pl('c', V('zz', 'N')), mi('d', V('zz', 'N')))]
    TYall = {'i': TYf['i'], 'o': TYg['o'], 'c': 'N', 'd': 'N'}
    nff = nf_int(fr, Kf2, L)[0]
    nfg = nf_int(gr, Kg2, L)[0]
    cu = fr + wire + gr
    nfc = nf_int(cu, Kf2 + Kg2 + ['c', 'd'], 14)[0]
    for tn, T in tests_io(TYf['i'], TYg['o']):
        left = trace_pole([nff, wire, nfg, T], TYall, VB)
        right = ext_pole(nfc, T, {'i': TYf['i'], 'o': TYg['o']}, VB)
        tot_b += 1
        agree_b += left.passes == right.passes
        if left.passes != right.passes:
            rows.append((fn, gn, tn, left.tag(), right.tag()))
print('   f, g in {D1, Fold(N,0,s), id_N, D3} x {is-even, is-even_E, rec-const-a}: %d tests of g o f;' % tot_b)
print('   P_trace(NF(f) + W + NF(g) + T) = P_trace(NF(g . f) + T) in %d of %d' % (agree_b, tot_b))
for r in rows[:6]:
    print('      differs:', r)

# ------------------------------------------------------------------ Theorem C as a corollary --
print()
print('== C9. Theorem C recovered: P_ext(f, T) = P_trace(Gr(f) + T) (ground graph, numerals <= 6) ==')


def graph_of(NF, TY, depth):
    out = []
    for c in values(TY['i'], depth):
        for s in NF:
            if not s:
                continue
            hi = [r for r in s if r[0] > 0 and r[1] == 'i'][0]
            lo = [r for r in s if r[0] < 0 and r[1] == 'o'][0]
            b = mgu([(scoped(hi[2], 0), c)])
            if b is not None:
                out.append(st(pl('i', c), mi('o', resolve(scoped(lo[2], 0), b))))
    return out


agree_c, tot_c = 0, 0
for name in ('is-even', 'is-even_E', 'rec-const-a', 'const-a', "Phi'", 'Psi', 'id_N', 'Fold(N,0,s)',
             'D1', 'D3', 'stuck', 'partial', 'div'):
    f, TY, K = MEMBERS[name]
    NF = nf_int(f, K, 16)[0]
    G = graph_of(NF, TY, 6)
    a = 0
    n = 0
    for tn, T in tests(TY):
        if any(r[1] == 'i' and r[0] < 0 and not tvars(r[2]) and r[2] not in values(TY['i'], 6)
               for s in T for r in s):
            continue
        r1 = ext_pole(nf_int(f, K, L)[0], T, TY, VB)
        r2 = ext_pole(G, T, TY, VB)
        n += 1
        a += r1.passes == r2.passes
    tot_c += n
    agree_c += a
    print('   %-12s Gr has %2d stars; %d of %d tests agree' % (name, len(G), a, n))
print('   total %d of %d' % (agree_c, tot_c))
print('time %.1fs' % (time.time() - t0))
