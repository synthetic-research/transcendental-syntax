"""TFb tf5: separation (G5) and TS's Lemmas A-D, checked independently. Evidence only.
A. Execution: associativity and units up to ~ps, nothing frozen, composites typed/disjoint/
   exhaustive (determinate first factor); calibration with a non-determinate first factor.
C. Probe: f passes [-p0(c)] + [+q0(d)] iff f(c) = d, on random arrows (exhaustive or partial,
   determinate or not).
D. Separation: same function => never separated (random tests); different => closed probes
   separate in both directions (probe + blank star where one arrow is undefined).
N. Comonoid structure: delta-naturality on the nose for C_c's delta (f par f) o delta = delta o f
   and for the one-leaf diagonal (f x f) o Diag = Diag o f; eps-naturality only up to ~c;
   calibration with fresh outputs.
Bounds printed; overflowing tests counted separately."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, relabel, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, \
    gen_closed, canon_ps  # noqa: E402

VB = 8
t0 = time.time()
THREE = SUM(ONE, TWO)
TYPES = [TWO, THREE, PROD(TWO, TWO), SUM(PROD(TWO, ONE), ONE), PROD(ONE, THREE)]


def run(M, T, TY):
    r, info = verdict(M, T, TY, VB=VB, detail=True)
    return r, bool(info.get('overflow'))


def exhaustive(f):
    return all(R.evaluate(f, 0, a) != ('bad', 0) for a in gen_closed(f[0][0]))


print('== A. execution (Lemma A) ==')
rng = random.Random(51)
st = dict(n=0, assoc=0, lunit=0, runit=0, frozen=0, disj=0, exh=0, typed=0, fun=0)
for it in range(150):
    A, B, C, D = (rng.choice(TYPES) for _ in range(4))
    f, g, h = R.rand_arrow(A, B, rng), R.rand_arrow(B, C, rng), R.rand_arrow(C, D, rng)
    st['n'] += 1
    gf, n1, _, fr1 = R.compose(g, f)
    hg = R.comp(h, g)
    left, right = R.comp(h, gf), R.comp(hg, f)
    st['assoc'] += canon_ps(left[2]) == canon_ps(right[2])
    st['lunit'] += canon_ps(R.comp(R.ident(B), f)[2]) == canon_ps(f[2])
    st['runit'] += canon_ps(R.comp(f, R.ident(A))[2]) == canon_ps(f[2])
    st['frozen'] += fr1
    st['disj'] += R.disjoint(gf[2])
    st['exh'] += exhaustive(gf)
    st['typed'] += G.typed(gf[2], R.TYof([A], [C]))
    tg = dict((a, o) for a, o in R.table(g))
    st['fun'] += all(o == tg[fo[0]] for (a, fo), (_, o) in zip(R.table(f), R.table(gf)))
print('  %(n)d random triples over 2, 1+2, 2x2, (2x1)+1, 1x(1+2): associativity ~ps %(assoc)d; id o f ~ps f %(lunit)d;'
      ' f o id ~ps f %(runit)d; frozen rays %(frozen)d; g o f disjoint %(disj)d, exhaustive %(exh)d, typed %(typed)d,'
      ' computes the composite function %(fun)d' % st)
nd = 0
rng = random.Random(52)
for it in range(60):
    A, B, C = (rng.choice(TYPES) for _ in range(3))
    f = R.rand_arrow(A, B, rng, fresh_out=0.7)
    g = R.rand_arrow(B, C, rng)
    if not R.determinate(f[2]):
        nd += not R.disjoint(R.comp(g, f)[2])
print('  calibration: non-determinate first factors whose composite is NOT disjoint: %d of the sampled' % nd)
print('  (%.0fs)' % (time.time() - t0))

print()
print('== C. the probe (Lemma C) ==')
rng = random.Random(53)
st = dict(arrows=0, probes=0, agree=0, det_mis=0, nondet_mis=0)
for it in range(120):
    A, B = rng.choice(TYPES), rng.choice(TYPES)
    f = R.rand_arrow(A, B, rng, fresh_out=0.15, partial=0.3)
    TY = R.TYof([A], [B])
    det = R.determinate(f[2])
    st['arrows'] += 1
    for c in gen_closed(A):
        e = R.evaluate(f, 0, c)
        for d in gen_closed(B):
            r = run(f[2], R.probe(A, B, c, d), TY)[0]
            pred = (not isinstance(e, tuple)) and e['q0'] == d
            st['probes'] += 1
            st['agree'] += r == pred
            if r != pred:
                st['det_mis' if det else 'nondet_mis'] += 1
print('  %(arrows)d arrows, %(probes)d closed probes: verdict = [f(c) = d] in %(agree)d; mismatches on determinate arrows'
      ' %(det_mis)d, on non-determinate ones %(nondet_mis)d' % st)

print()
print('== D. separation (Lemma D, the D2 analogue in T1 form) ==')
rng = random.Random(54)
st = dict(same=0, same_dec=0, same_ov=0, same_sep=0, diff=0, both=0, onlyone=0)
for it in range(70):
    A, B = rng.choice(TYPES[:4]), rng.choice(TYPES[:4])
    f = R.rand_arrow(A, B, rng, partial=0.25)
    TY = R.TYof([A], [B])
    tab = {a: o[0] for a, o in R.table(f) if o is not None}
    g_same = R.from_table(A, B, tab)                      # the ground split of f's (partial) function
    st['same'] += 1
    sites = {'p0': (+1, A), 'q0': (-1, B)}
    for k in range(30):
        T = R.struct_test(sites, rng)
        r1, o1 = run(f[2], T, TY)
        r2, o2 = run(g_same[2], T, TY)
        if o1 or o2:
            st['same_ov'] += 1
            continue
        st['same_dec'] += 1
        st['same_sep'] += r1 != r2
    # a different function: change one value or drop one point
    tab2 = dict(tab)
    a0 = rng.choice(gen_closed(A))
    if a0 in tab2 and rng.random() < 0.3:
        del tab2[a0]
    else:
        others = [d for d in gen_closed(B) if d != tab2.get(a0)]
        tab2[a0] = rng.choice(others)
    g_diff = R.from_table(A, B, tab2)
    st['diff'] += 1
    fw = bw = False
    for a in gen_closed(A):
        fa, ga = tab.get(a), tab2.get(a)
        if fa == ga:
            continue
        for M1, M2, x1, x2 in ((f[2], g_diff[2], fa, ga), (g_diff[2], f[2], ga, fa)):
            if x1 is not None:
                T = R.probe(A, B, a, x1)
                hit = run(M1, T, TY)[0] and not run(M2, T, TY)[0]
            else:
                T = R.probe(A, B, a, x2) + [[]]
                hit = run(M1, T, TY)[0] and not run(M2, T, TY)[0]
            if M1 is f[2]:
                fw = fw or hit
            else:
                bw = bw or hit
    st['both'] += fw and bw
    st['onlyone'] += fw != bw
    if fw != bw:
        # diagnose: is one of the two arrows the EMPTY arrow (no star at all)? then the blank star
        # alone separates in the missing direction
        blank = [[]]
        print('    ONE DIRECTION: f = %s | g = %s; the blank star alone: f %s, g %s'
              % (cstr(f[2]) or '(empty)', cstr(g_diff[2]) or '(empty)', run(f[2], blank, TY)[0],
                 run(g_diff[2], blank, TY)[0]))
print('  same function, different presentations: %(same)d pairs, %(same_dec)d decided tests, %(same_ov)d overflow,'
      ' %(same_sep)d separations' % st)
print('  different (partial) functions: %(diff)d pairs; separated in both directions by closed probes (with a blank'
      ' star where one arrow is undefined) %(both)d; one direction only %(onlyone)d' % st)
print('  (%.0fs)' % (time.time() - t0))

print()
print('== N. comonoid structure ==')


def par(f, g):
    """f par g: two-leaf arrow; f on p0 -> q0, g on p1 -> q1."""
    return ([f[0][0], g[0][0]], [f[1][0], g[1][0]], f[2] + relabel(g[2], {'p0': 'p1', 'q0': 'q1'}))


def delta(A):
    x = Var('x', A)
    return ([A], [A, A], [[ray(+1, 'p0', x), ray(-1, 'q0', x), ray(-1, 'q1', x)]])


def diag(A):
    x = Var('x', A)
    return ([A], [PROD(A, A)], [[ray(+1, 'p0', x), ray(-1, 'q0', PAIR(x, x))]])


def times(f, g):
    (A,), (B,), _ = f
    (C,), (D,), _ = g
    return R.pairing(R.comp(f, R.proj(A, C, 1)), R.comp(g, R.proj(A, C, 2)))


rng = random.Random(55)
st = dict(n=0, dnat=0, Dnat=0, eps_ps=0, eps_c=0, eps_dec=0, eps_ov=0, nd=0, nd_fail=0)
for it in range(80):
    A, B = rng.choice(TYPES[:4]), rng.choice(TYPES[:4])
    f = R.rand_arrow(A, B, rng, steps=rng.randint(1, 3))
    st['n'] += 1
    lhs = R.comp(par(f, f), delta(A))
    rhs = R.comp(delta(B), f)
    st['dnat'] += canon_ps(lhs[2]) == canon_ps(rhs[2])
    st['Dnat'] += canon_ps(R.comp(times(f, f), diag(A))[2]) == canon_ps(R.comp(diag(B), f)[2])
    ef = R.comp(R.bang(B), f)
    st['eps_ps'] += canon_ps(ef[2]) == canon_ps(R.bang(A)[2])
    TY = R.TYof([A], [ONE])
    for k in range(15):
        T = R.struct_test({'p0': (+1, A), 'q0': (-1, ONE)}, rng)
        r1, o1 = run(ef[2], T, TY)
        r2, o2 = run(R.bang(A)[2], T, TY)
        if o1 or o2:
            st['eps_ov'] += 1
            continue
        st['eps_dec'] += 1
        st['eps_c'] += r1 != r2
    fn = R.rand_arrow(A, B, rng, fresh_out=1.0)
    st['nd'] += 1
    st['nd_fail'] += canon_ps(R.comp(par(fn, fn), delta(A))[2]) != canon_ps(R.comp(delta(B), fn)[2])
print('  %(n)d random determinate arrows (nested linear patterns):' % st)
print('    (f par f) o delta ~ps delta o f: %(dnat)d;  (f x f) o Diag ~ps Diag o f: %(Dnat)d' % st)
print('    bang o f ~ps bang: %(eps_ps)d (only where f is a single star); bang o f vs bang on random tests:'
      ' %(eps_dec)d decided, %(eps_ov)d overflow, %(eps_c)d separations' % st)
print('  calibration: arrows with fresh outputs that are NOT delta-natural on the nose: %(nd_fail)d of %(nd)d' % st)
x2 = Var('x', TWO)
nl = ([PROD(TWO, TWO)], [TWO], [[ray(+1, 'p0', PAIR(x2, x2)), ray(-1, 'q0', A_)],
                                [ray(+1, 'p0', PAIR(A_, B_)), ray(-1, 'q0', B_)], [ray(+1, 'p0', PAIR(B_, A_)), ray(-1, 'q0', B_)]])
print('  non-linear guards (the equality test on 2x2): delta-natural ~ps %s; Diag-natural ~ps %s'
      % (canon_ps(R.comp(par(nl, nl), delta(PROD(TWO, TWO)))[2]) == canon_ps(R.comp(delta(TWO), nl)[2]),
         canon_ps(R.comp(times(nl, nl), diag(PROD(TWO, TWO)))[2]) == canon_ps(R.comp(diag(TWO), nl)[2])))
print('  (%.0fs)' % (time.time() - t0))
