"""TFb tf1: G3, elimination on the arrow side, in M_c^gen, under P_sh with nested sorts.
A. M_c^gen(2x2, 2): the 16 ground splits are typed, disjoint, exhaustive, determinate members of the
   sequent (points x co-points); pairwise separated in both directions by closed probes; random
   admissible presentations (nested and non-linear patterns) are never separated from the ground
   split of their function. XOR in three presentations.
B. Copairing: C(1+2, 2) = C(1, 2) x C(2, 2): [f, g] o inl ~ps f and [f, g] o inr ~ps g by execution;
   h ~c [h o inl, h o inr] on random tests; tables.
C. The contrast C_c(2 par 2, 2): two-input stars fail the par-point test; the separable arrows
   (output attached to one leaf) are members; 8 classes, 6 functions.
Bounds and overflow counts are printed. Evidence only."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, gen_closed, tstr  # noqa: E402

VB = 8
T22 = PROD(TWO, TWO)
CP22 = gen_closed(T22)
t0 = time.time()


def run(M, T, TY):
    r, info = verdict(M, T, TY, VB=VB, detail=True)
    return r, bool(info.get('overflow'))


def campaign(M1, M2, TY, sites, n, seed):
    """random interface-located tests; returns (decided, overflow, separations among decided)."""
    rng = random.Random(seed)
    dec = ov = sep = 0
    ex = None
    for _ in range(n):
        T = R.struct_test(sites, rng)
        r1, o1 = run(M1, T, TY)
        r2, o2 = run(M2, T, TY)
        if o1 or o2:
            ov += 1
            continue
        dec += 1
        if r1 != r2:
            sep += 1
            ex = ex or T
    return dec, ov, sep, ex


print('== A. M_c^gen(2x2, 2) ==')
fun_names = {}
funcs = []
for outs in itertools.product([A_, B_], repeat=4):
    tab = dict(zip(CP22, outs))
    funcs.append(R.from_table(T22, TWO, tab))
TY = R.TYof([T22], [TWO])
rng = random.Random(1)
pts = R.point_pool(T22, rng, n=8)
print('  point pool (%d): %s' % (len(pts), ', '.join(tstr(t) for t in pts)))
S = R.sequent_tests(T22, TWO, pts, n_cons=3, rng=random.Random(2))
nmem = 0
for f in funcs:
    assert G.typed(f[2], TY) and R.disjoint(f[2]) and R.determinate(f[2])
    ok = all(run(f[2], T, TY)[0] for T in S)
    nmem += ok
print('  16 ground splits: all typed, disjoint, determinate; members of the sequent (%d tests each:'
      ' points x {empty, eps, ground split, 3 random exhaustive splits}): %d of 16' % (len(S), nmem))
sep_ok = 0
for f, g in itertools.permutations(funcs, 2):
    tf, tg = R.table(f), R.table(g)
    found = False
    for (a, fa), (_, ga) in zip(tf, tg):
        if fa != ga:
            T = R.probe(T22, TWO, a, fa[0])
            if run(f[2], T, TY)[0] and not run(g[2], T, TY)[0]:
                found = True
                break
    sep_ok += found
print('  ordered pairs (f, g), f != g, with a closed probe passing f and failing g: %d of %d'
      % (sep_ok, 16 * 15))
# XOR in three presentations
x, y = Var('x', TWO), Var('y', TWO)
xor_g = R.from_table(T22, TWO, {PAIR(A_, A_): A_, PAIR(A_, B_): B_, PAIR(B_, A_): B_, PAIR(B_, B_): A_})
xor_nl = ([T22], [TWO], [[ray(+1, 'p0', PAIR(x, x)), ray(-1, 'q0', A_)], [ray(+1, 'p0', PAIR(A_, B_)), ray(-1, 'q0', B_)],
                         [ray(+1, 'p0', PAIR(B_, A_)), ray(-1, 'q0', B_)]])
xor_case = ([T22], [TWO], [[ray(+1, 'p0', PAIR(A_, y)), ray(-1, 'q0', y)], [ray(+1, 'p0', PAIR(B_, A_)), ray(-1, 'q0', B_)],
                           [ray(+1, 'p0', PAIR(B_, B_)), ray(-1, 'q0', A_)]])
print('  XOR presentations: ground %s' % cstr(xor_g[2]))
print('                     non-linear %s' % cstr(xor_nl[2]))
print('                     case on the first component %s' % cstr(xor_case[2]))
for nm, h in (('non-linear', xor_nl), ('case', xor_case)):
    assert G.typed(h[2], TY) and R.disjoint(h[2]) and R.determinate(h[2]), nm
    print('    %-10s table = XOR: %s; member: %s' % (nm, R.table(h) == R.table(xor_g),
                                                  all(run(h[2], T, TY)[0] for T in S)))
sites = {'p0': (+1, T22), 'q0': (-1, TWO)}
for nm, h in (('non-linear', xor_nl), ('case', xor_case)):
    d, o, s, ex = campaign(xor_g[2], h[2], TY, sites, 1500, 11)
    print('    ground XOR vs %-10s: 1500 random interface tests, %d decided, %d overflow, %d separate'
          % (nm, d, o, s))
# random admissible presentations against the ground split of their function
rng = random.Random(3)
nt = ns = nd = no = 0
classes = set()
for it in range(60):
    pats = R.rand_split_patterns(T22, rng, steps=rng.randint(1, 3))
    stars = []
    for p in pats:
        vs = [Var(n, s) for n, s in G.tvar_occ(p) if s == TWO]
        out = rng.choice(vs) if vs and rng.random() < 0.5 else rng.choice([A_, B_])
        stars.append([ray(+1, 'p0', p), ray(-1, 'q0', out)])
    h = ([T22], [TWO], stars)
    tab = R.table(h)
    classes.add(tab)
    gsplit = R.from_table(T22, TWO, {a: fa[0] for a, fa in tab})
    d, o, s, ex = campaign(h[2], gsplit[2], TY, sites, 60, 100 + it)
    nt += 1
    nd += d
    no += o
    ns += s
    if s:
        print('    SEPARATED', cstr(h[2]), '|', cstr(ex))
print('  %d random admissible presentations (nested linear patterns, outputs closed or a guard variable):'
      ' %d distinct functions; vs their ground splits: %d decided tests, %d overflow, %d separations'
      % (nt, len(classes), nd, no, ns))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== B. copairing: C(1+2, 2) = C(1, 2) x C(2, 2) ==')
A, B, C = ONE, TWO, TWO
AB = SUM(A, B)
fs = [R.from_table(A, C, dict(zip(gen_closed(A), o))) for o in itertools.product([A_, B_], repeat=1)]
gs = [R.from_table(B, C, dict(zip(gen_closed(B), o))) for o in itertools.product([A_, B_], repeat=2)]
# generic presentations too: the identity on 2 and a constant with a generic guard
gs += [R.ident(TWO), R.const(TWO, TWO, A_)]
fs += [R.const(ONE, TWO, B_)]
inl, inr = R.inj(A, B, 1), R.inj(A, B, 2)
beta = 0
tables = set()
for f in fs:
    for g in gs:
        h = R.copair(f, g)
        assert G.typed(h[2], R.TYof([AB], [C])) and R.disjoint(h[2]) and R.determinate(h[2])
        b1 = G.canon_ps(R.comp(h, inl)[2]) == G.canon_ps(f[2])
        b2 = G.canon_ps(R.comp(h, inr)[2]) == G.canon_ps(g[2])
        beta += b1 and b2
        tables.add(R.table(h))
print('  %d copairings [f, g] (f over 1 -> 2, g over 2 -> 2, ground and generic presentations):'
      ' [f,g] o inl ~ps f and [f,g] o inr ~ps g in %d; distinct functions 1+2 -> 2: %d (expected 8)'
      % (len(fs) * len(gs), beta, len(tables)))
TYab = R.TYof([AB], [C])
sitesab = {'p0': (+1, AB), 'q0': (-1, C)}
rng = random.Random(4)
tot_d = tot_o = tot_s = 0
for it in range(25):
    pats = R.rand_split_patterns(AB, rng, steps=rng.randint(0, 2))
    stars = [[ray(+1, 'p0', p), ray(-1, 'q0', rng.choice([A_, B_]))] for p in pats]
    h = ([AB], [C], stars)
    eta = R.copair(R.comp(h, inl), R.comp(h, inr))
    d, o, s, ex = campaign(h[2], eta[2], TYab, sitesab, 60, 200 + it)
    tot_d += d
    tot_o += o
    tot_s += s
    if s:
        print('    SEPARATED', cstr(h[2]), '|', cstr(eta[2]), '|', cstr(ex))
print('  h ~c [h o inl, h o inr], 25 random h: %d decided tests, %d overflow, %d separations' % (tot_d, tot_o, tot_s))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== C. the contrast C_c(2 par 2, 2) ==')
TYpp = {'p0': TWO, 'p1': TWO, 'q0': TWO}
closed2 = gen_closed(TWO)
parpts = [[[ray(-1, 'p0', s), ray(-1, 'p1', t)]] for s in closed2 + [Var('u', TWO)] for t in closed2 + [Var('v', TWO)]]
cons = [[], [[ray(+1, 'q0', Var('w', TWO))]], [[ray(+1, 'q0', c)] for c in closed2]]
Spp = [P + c for P in parpts for c in cons]


def member(M):
    res = [run(M, T, TYpp) for T in Spp]
    return all(r for r, o in res), sum(o for r, o in res)


xor2 = [[ray(+1, 'p0', s), ray(+1, 'p1', t), ray(-1, 'q0', A_ if s == t else B_)] for s in closed2 for t in closed2]
r, o = member(xor2)
print('  XOR as two-input stars %s: member %s (overflowing tests: %d of %d)' % (cstr(xor2), r, o, len(Spp)))
T1 = [[ray(-1, 'p0', A_), ray(-1, 'p1', B_)], [ray(+1, 'q0', Var('w', TWO))]]
for vb in (6, 8, 10):
    X = xor2 + T1
    P = G.partners(X, TYpp, 'Dc')
    ds, ov = G.diagrams(X, P, vb)
    print('    against the par-point (a, b) with eps, VB=%d: %d correct saturated diagrams, overflow %s'
          % (vb, len(ds), ov))
seps = []
for att in (0, 1):
    for o_ in itertools.product([A_, B_], repeat=2):
        tab = dict(zip(closed2, o_))
        other = 1 - att
        M = [[ray(+1, 'p%d' % att, c), ray(-1, 'q0', tab[c])] for c in closed2] + [[ray(+1, 'p%d' % other, Var('z', TWO))]]
        seps.append((att, tuple(tstr(tab[c]) for c in closed2), M))
mem = [member(M)[0] for _, _, M in seps]
print('  separable arrows (output attached to leaf p0 or p1, 4 functions each; the other leaf eps): members %d of 8'
      % sum(mem))
pairs_sep = 0
for (a1, f1, M1), (a2, f2, M2) in itertools.combinations(seps, 2):
    rng = random.Random(7)
    hit = False
    cand = [[[ray(-1, 'p%d' % (1 - a1), Var('h', TWO)), ray(+1, 'q0', Var('w', TWO))], [ray(-1, 'p%d' % a1, Var('g', TWO))]]]
    cand += [[[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'q0', c)]] for s in closed2 for t in closed2 for c in closed2]
    for T in cand:
        if run(M1, T, TYpp)[0] != run(M2, T, TYpp)[0]:
            hit = True
            break
    pairs_sep += hit
fnset = set()
for att, f, _ in seps:      # f lists the outputs on (a, b) of the attached leaf
    fnset.add(tuple(f[closed2.index(s if att == 0 else t)] for s in closed2 for t in closed2))
print('  pairs of the 8 separated by a hub/double-link or closed par-point test: %d of 28; distinct functions'
      ' 2 x 2 -> 2 among them: %d (expected 6)' % (pairs_sep, len(fnset)))
pack = [[ray(+1, 'p0', Var('x', TWO)), ray(+1, 'p1', Var('y', TWO)), ray(-1, 'q0', PAIR(Var('x', TWO), Var('y', TWO)))]]
TYpk = {'p0': TWO, 'p1': TWO, 'q0': T22}
for vb in (6, 8, 10):
    X = pack + [[ray(-1, 'p0', A_), ray(-1, 'p1', B_)], [ray(+1, 'q0', Var('w', T22))]]
    ds, ov = G.diagrams(X, G.partners(X, TYpk, 'Dc'), vb)
    print('  pack %s vs the par-point (a, b) with eps, VB=%d: %d correct saturated diagrams (cyclic covers),'
          ' overflow %s; P_sh %s' % (cstr(pack), vb, len(ds), ov, verdict(pack, X[1:], TYpk, VB=vb)))
print('  (%.0fs)' % (time.time() - t0))
