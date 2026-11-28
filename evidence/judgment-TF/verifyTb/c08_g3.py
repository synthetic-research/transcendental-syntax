"""VTb c08: R1, R2 (T1 form, partial and empty arrows), congruence, R3-R7 on my executor.
Cover counter, K = 2 sheets; bounded verdicts counted apart. Types: 3 := 1+2 as in TFb."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
import vterms  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD, A_, B_  # noqa: E402

THREE = SUM(ONE, TWO)
T22 = PRD(TWO, TWO)


def run(M, T, TY):
    r, info = V.verdict(M, T, TY, method='cover', K=2, detail=True)
    return r, info.get('exact') is False and info.get('classes') != 'inf'


def sep_random(M1, M2, A, B, n, rng):
    dec = sep = 0
    for _ in range(n):
        T = R.rand_test({'p': (+1, A), 'q': (-1, B)}, rng)
        r1, b1 = run(M1, T, {'p': A, 'q': B})
        r2, b2 = run(M2, T, {'p': A, 'q': B})
        if b1 or b2:
            continue
        dec += 1
        sep += r1 != r2
    return dec, sep


def ground_of(f):
    tab = R.fn(f)
    return (f[0], f[1], [[ray(+1, 'p', a), ray(-1, 'q', d)] for a, d in tab.items()])


print('== R1: admissible arrows vs their ground splits ==')
rng = random.Random(1)
tot = [0, 0, 0]
for it in range(40):
    A = rng.choice([TWO, THREE, T22, SUM(T22, ONE)])
    B = rng.choice([TWO, THREE, PRD(TWO, ONE)])
    f = R.rand_arrow(A, B, rng, partial=0.3)
    g = ground_of(f)
    d, s = sep_random(f[2], g[2], A, B, 25, rng)
    tot[0] += 1
    tot[1] += d
    tot[2] += s
print('  %d arrows (some partial): %d decided tests, %d separations' % tuple(tot))

print('== R2: separation in T1 form, with the three probe shapes ==')


def probes(A, B):
    out = []
    for a in V.values(A):
        for d in V.values(B):
            out.append(('probe', [[ray(-1, 'p', a)], [ray(+1, 'q', d)]]))
            out.append(('probe+[]', [[ray(-1, 'p', a)], [ray(+1, 'q', d)], []]))
    out.append(('[]', [[]]))
    return out


rng = random.Random(2)
stats = dict(same=0, same_dec=0, same_sep=0, diff=0, diff_both=0, needed=dict())
for it in range(90):
    A = rng.choice([TWO, THREE, T22])
    B = rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng, partial=0.3)
    if rng.random() < 0.5:
        g = ground_of(f) if rng.random() < 0.5 else R.rand_arrow(A, B, rng, partial=0.3)
    else:
        g = R.rand_arrow(A, B, rng, partial=0.4)
    if rng.random() < 0.08:
        g = (A, B, [])
    if R.fn(f) == R.fn(g):
        stats['same'] += 1
        d, s = sep_random(f[2], g[2], A, B, 25, rng)
        stats['same_dec'] += d
        stats['same_sep'] += s
        for nm, T in probes(A, B):
            stats['same_sep'] += run(f[2], T, {'p': A, 'q': B})[0] != run(g[2], T, {'p': A, 'q': B})[0]
        continue
    stats['diff'] += 1
    fg = gf = None
    for nm, T in probes(A, B):
        rf = run(f[2], T, {'p': A, 'q': B})[0]
        rg = run(g[2], T, {'p': A, 'q': B})[0]
        if rf and not rg and fg is None:
            fg = nm
        if rg and not rf and gf is None:
            gf = nm
    if fg and gf:
        stats['diff_both'] += 1
        key = tuple(sorted({fg, gf}))
        stats['needed'][key] = stats['needed'].get(key, 0) + 1
    else:
        print('   NOT SEPARATED BOTH WAYS:', V.cstr(f[2]), '|', V.cstr(g[2]), fg, gf)
print('  same function: %(same)d pairs, %(same_dec)d decided random tests + probes, %(same_sep)d separations' % stats)
print('  different functions: %(diff)d pairs, separated both ways by the probe shapes: %(diff_both)d' % stats)
print('  probe shapes used (first found, per direction):', stats['needed'])

print('== congruence for composition (f ~=c f\' => g o f ~=c g o f\', and on the other side) ==')
rng = random.Random(3)
dec = sep = 0
for it in range(30):
    A, B, C = rng.choice([TWO, T22]), rng.choice([TWO, THREE]), rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng)
    f2 = ground_of(f)
    g = R.rand_arrow(B, C, rng)
    g2 = ground_of(g)
    for (x1, x2) in ((R.compose(g, f)[0], R.compose(g, f2)[0]), (R.compose(g, f)[0], R.compose(g2, f)[0])):
        d, s = sep_random(x1[2], x2[2], A, C, 15, rng)
        dec += d
        sep += s
print('  %d decided tests, %d separations' % (dec, sep))

print('== R3: copairing ==')
rng = random.Random(4)
ok = [0, 0, 0]
for it in range(18):
    A, B, C = rng.choice([ONE, TWO]), rng.choice([TWO, THREE]), TWO
    f = R.rand_arrow(A, C, rng)
    g = R.rand_arrow(B, C, rng)
    cp = R.copair(f, g)
    b1 = V.canon_ps(R.compose(cp, R.inj(A, B, 1))[0][2]) == V.canon_ps(f[2])
    b2 = V.canon_ps(R.compose(cp, R.inj(A, B, 2))[0][2]) == V.canon_ps(g[2])
    ok[0] += b1 and b2
    ok[1] += R.exhaustive(cp) and R.disjoint(cp) and R.determinate(cp)
for it in range(25):
    S = rng.choice([THREE, SUM(T22, ONE), SUM(TWO, TWO)])
    h = R.rand_arrow(S, TWO, rng)
    hc = R.copair(R.compose(h, R.inj(S[1], S[2], 1))[0], R.compose(h, R.inj(S[1], S[2], 2))[0])
    d, s = sep_random(h[2], hc[2], S, TWO, 20, rng)
    ok[2] += s
print('  18 copairings: beta ~ps on both sides %d; admissible, exhaustive %d; 25 random h vs [h o inl, h o inr]: '
      '%d separations' % tuple(ok))

print('== R5: XOR and the 16 functions 2x2 -> 2 ==')
pts22 = vterms.all_terms(T22)
cops = [[], [[ray(+1, 'q', R.fv(TWO, 'e'))]], [[ray(+1, 'q', A_)], [ray(+1, 'q', B_)]],
        [[ray(+1, 'q', inl(R.fv(ONE)))], [ray(+1, 'q', inr(R.fv(ONE)))]]]
funcs = []
for vals in itertools.product((A_, B_), repeat=4):
    funcs.append(R.from_table(T22, TWO, dict(zip(V.values(T22), vals))))
members = sum(all(run(f[2], [[ray(-1, 'p', s)]] + C, {'p': T22, 'q': TWO})[0] for s in pts22 for C in cops)
              for f in funcs)
seppairs = 0
for f, g in itertools.permutations(funcs, 2):
    if any(run(f[2], [[ray(-1, 'p', a)], [ray(+1, 'q', d)]], {'p': T22, 'q': TWO})[0] and
           not run(g[2], [[ray(-1, 'p', a)], [ray(+1, 'q', d)]], {'p': T22, 'q': TWO})[0]
           for a in V.values(T22) for d in (A_, B_)):
        seppairs += 1
print('  16 ground splits: members of the sequent (all %d typed points x %d co-points): %d; ordered pairs '
      'separated by a closed probe: %d of 240' % (len(pts22), len(cops), members, seppairs))
x, y = R.fv(TWO, 'x'), R.fv(TWO, 'y')
xor_g = R.from_table(T22, TWO, {pair(A_, A_): A_, pair(A_, B_): B_, pair(B_, A_): B_, pair(B_, B_): A_})
xor_nl = (T22, TWO, [[ray(+1, 'p', pair(x, x)), ray(-1, 'q', A_)], [ray(+1, 'p', pair(A_, B_)), ray(-1, 'q', B_)],
                     [ray(+1, 'p', pair(B_, A_)), ray(-1, 'q', B_)]])
xor_cf = (T22, TWO, [[ray(+1, 'p', pair(A_, y)), ray(-1, 'q', y)], [ray(+1, 'p', pair(B_, A_)), ray(-1, 'q', B_)],
                     [ray(+1, 'p', pair(B_, B_)), ray(-1, 'q', A_)]])
rng = random.Random(5)
for nm, X in (('non-linear', xor_nl), ('case-first', xor_cf)):
    mem = all(run(X[2], [[ray(-1, 'p', s)]] + C, {'p': T22, 'q': TWO})[0] for s in pts22 for C in cops)
    d, s = sep_random(xor_g[2], X[2], T22, TWO, 400, rng)
    print('  XOR %s: member %s; same table %s; vs ground: %d decided, %d separate'
          % (nm, mem, R.fn(X) == R.fn(xor_g), d, s))

print('== R6: the par contrast at {p0: 2, p1: 2, q: 2} ==')
TYp = {'p0': TWO, 'p1': TWO, 'q': TWO}
par_pts = [(s, t) for s in V.values(TWO) + [R.fv(TWO, 'g')] for t in V.values(TWO) + [R.fv(TWO, 'h')]]
vv = R.fv(TWO, 'v')
par_pts.append((vv, vv))
cq = [[], [[ray(+1, 'q', R.fv(TWO, 'e'))]], [[ray(+1, 'q', A_)], [ray(+1, 'q', B_)]]]
seq = [[[ray(-1, 'p0', s), ray(-1, 'p1', t)]] + C for (s, t) in par_pts for C in cq]
sep_arrows = []
for att in ('p0', 'p1'):
    other = 'p1' if att == 'p0' else 'p0'
    for fa, fb in itertools.product((A_, B_), repeat=2):
        stars = [[ray(+1, att, A_), ray(-1, 'q', fa)], [ray(+1, att, B_), ray(-1, 'q', fb)], [ray(+1, other, R.fv(TWO, 'y'))]]
        sep_arrows.append(((att, V.tstr(fa), V.tstr(fb)), stars))
nmem = sum(all(run(st, T, TYp)[0] for T in seq) for _, st in sep_arrows)
xor2 = [[ray(+1, 'p0', a), ray(+1, 'p1', b), ray(-1, 'q', A_ if a == b else B_)] for a in (A_, B_) for b in (A_, B_)]
pk = [[ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'q', x)]]
print('  separable arrows: %d of 8 members (%d sequent tests); XOR as two-input stars passes %d; the two-input '
      'star [+p0(x),+p1(y),-q(x)] passes %d' % (nmem, len(seq), sum(run(xor2, T, TYp)[0] for T in seq),
                                                  sum(run(pk, T, TYp)[0] for T in seq)))
print('  XOR two-input stars against [-p0(a),-p1(b)] + eps:', V.verdict(xor2, seq[4], TYp, detail=True)[1])
hubs = []
for qq in ('p0', 'p1'):
    other = 'p1' if qq == 'p0' else 'p0'
    hubs.append([[ray(-1, other, R.fv(TWO, 'h')), ray(+1, 'q', R.fv(TWO, 'w'))], [ray(-1, qq, R.fv(TWO, 'k'))]])
probes_par = [[[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'q', d)]] for s in (A_, B_) for t in (A_, B_) for d in (A_, B_)]
fam = probes_par + hubs
npairs = sepd = 0
for (k1, s1), (k2, s2) in itertools.combinations(sep_arrows, 2):
    npairs += 1
    v1 = [run(s1, T, TYp)[0] for T in fam]
    v2 = [run(s2, T, TYp)[0] for T in fam]
    sepd += v1 != v2
fns = set()
for k, st in sep_arrows:
    tab = []
    for s in (A_, B_):
        for t in (A_, B_):
            tab.append(tuple(d for d in (A_, B_) if run(st, [[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'q', d)]], TYp)[0]))
    fns.add(tuple(tab))
print('  %d pairs of separable arrows, separated by probes and hub tests: %d; distinct functions: %d'
      % (npairs, sepd, len(fns)))

print('== R7: product, coproduct, terminal ==')
rng = random.Random(7)
st = dict(n=0, adm=0, mem=0, beta_fn=0, beta_dec=0, beta_sep=0, uniq_dec=0, uniq_sep=0, term_dec=0, term_sep=0)
for it in range(24):
    C = rng.choice([T22, THREE])
    f = R.rand_arrow(C, TWO, rng)
    g = R.rand_arrow(C, THREE, rng)
    pr = R.pairing(f, g)
    st['n'] += 1
    st['adm'] += R.exhaustive(pr) and R.disjoint(pr) and R.determinate(pr)
    ptsC = vterms.all_terms(C)[:12]
    copC = [[], [[ray(+1, 'q', R.fv(PRD(TWO, THREE), 'e'))]], [[ray(+1, 'q', c)] for c in V.values(PRD(TWO, THREE))]]
    st['mem'] += all(run(pr[2], [[ray(-1, 'p', s)]] + K, {'p': C, 'q': PRD(TWO, THREE)})[0] for s in ptsC for K in copC)
    for i, fi in ((1, f), (2, g)):
        c = R.compose(R.proj(TWO, THREE, i), pr)[0]
        st['beta_fn'] += R.fn(c) == R.fn(fi)
        d, s = sep_random(c[2], fi[2], C, fi[1], 10, rng)
        st['beta_dec'] += d
        st['beta_sep'] += s
    h = R.rand_arrow(C, PRD(TWO, THREE), rng)
    hh = R.pairing(R.compose(R.proj(TWO, THREE, 1), h)[0], R.compose(R.proj(TWO, THREE, 2), h)[0])
    d, s = sep_random(h[2], hh[2], C, PRD(TWO, THREE), 10, rng)
    st['uniq_dec'] += d
    st['uniq_sep'] += s
    k = R.rand_arrow(C, ONE, rng)
    d, s = sep_random(k[2], R.bang(C)[2], C, ONE, 10, rng)
    st['term_dec'] += d
    st['term_sep'] += s
print('  %(n)d pairings: admissible and exhaustive %(adm)d, members %(mem)d; beta: same function %(beta_fn)d of 48, '
      '%(beta_dec)d decided, %(beta_sep)d separate; uniqueness: %(uniq_dec)d decided, %(uniq_sep)d separate; '
      'terminal: %(term_dec)d decided, %(term_sep)d separate' % st)
print('  <pi1, pi2> =', V.cstr(R.pairing(R.proj(TWO, TWO, 1), R.proj(TWO, TWO, 2))[2]))
