"""a4: gate A4, composition of finitely patterned arrows by execution, and congruence.  Evidence.

(1) Random admissible exhaustive presentations f: A -> B, g: B -> C over types with N components.
    g o f is executed as R00's wired cut on E1 (vh.wired_cut) and on E2 (vtb.execute), and computed
    by my branchwise formula.  Checked: the three agree up to ~ps; nothing is frozen; the composite
    is typed, determinate, has pairwise non-unifiable guards, is exhaustive on a window, and
    computes gbar o fbar on that window.
(2) Associativity (h o g) o f ~ps h o (g o f), and units with the single-star identity, on E1.
(3) Congruence: f' an eta-refinement of f (same function).  g o f' and g o f have the same function
    and are not separated by random batteries (both executors).
(4) The broader class: a first factor with a fresh output variable (a non-determinate member)
    composed with pred leaves the universe (overlapping guards; H3_c fails), on both executors.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from iklib_vik import *  # noqa: F401,F403
import iklib_vik as L

T0 = time.time()
rng = random.Random(4242)
N = NAT
TYPES = [N, TWO, SUM(ONE, N), PROD(N, TWO), SUM(N, N), PROD(N, N)]


def eta_refine(f, rng, steps=1):
    """refine one guard variable of a random star (an eta-ref step), applying it to the output."""
    f = list(f)
    for _ in range(steps):
        cand = [k for k, (g, _) in enumerate(f) if tvars(g)]
        if not cand:
            break
        k = rng.choice(cand)
        g, t = f[k]
        vs = list(tvars(g).items())
        n, s = rng.choice(vs)
        fr = Fresh('e%d_' % rng.randint(0, 10 ** 6))
        p = parse(s)
        if p == 'N':
            ims = [Z, S(fr(N))]
        elif p == '1':
            ims = [STAR]
        elif p[0] == '+':
            ims = [INL(fr(p[1])), INR(fr(p[2]))]
        else:
            ims = [PAIR(fr(p[1]), fr(p[2]))]
        f = f[:k] + [(subst(g, {n: im}), subst(t, {n: im})) for im in ims] + f[k + 1:]
    return f


st = dict(pairs=0, e1_e2_bw_ps_mismatch=0, frozen=0, untyped=0, nondet=0, overlap=0,
          nonexh=0, fun_mismatch=0)
for _ in range(120):
    A, B, C = rng.choice(TYPES), rng.choice(TYPES), rng.choice(TYPES)
    f = random_arrow(A, B, rng, steps=rng.randint(1, 3), nat_depth=2)
    g = random_arrow(B, C, rng, steps=rng.randint(1, 3), nat_depth=2)
    st['pairs'] += 1
    c1, fr1 = compose1(arrow(f), arrow(g), B)
    c2, fr2 = compose2(arrow(f), arrow(g), B)
    bw = branchwise(f, g)
    st['frozen'] += fr1 + fr2
    if not (canon(c1) == canon(c2) == canon_f(bw)):
        st['e1_e2_bw_ps_mismatch'] += 1
        print('  MISMATCH', arrow_str(f), '||', arrow_str(g))
    p = present(c1)
    if not L.vh.typed(c1, {'i': A, 'o': C}):
        st['untyped'] += 1
    st['nondet'] += (not determinate(p))
    st['overlap'] += (not disjoint(p))
    st['nonexh'] += (not exhaustive_window(p, A, 6))
    if any(fun(p, c) != fun(g, fun(f, c)) for c in values(A, 6)):
        st['fun_mismatch'] += 1
print('(1) composition by execution over %s: %s' % ([sname(t) for t in TYPES], st))

# (2) associativity and units -------------------------------------------------------------
asc = dict(triples=0, assoc_fail=0, unit_fail=0)
for _ in range(60):
    A, B, C, D = (rng.choice(TYPES) for _ in range(4))
    f = random_arrow(A, B, rng, steps=rng.randint(1, 3))
    g = random_arrow(B, C, rng, steps=rng.randint(1, 3))
    h = random_arrow(C, D, rng, steps=rng.randint(1, 3))
    gf, _ = compose1(arrow(f), arrow(g), B)
    hg, _ = compose1(arrow(g), arrow(h), C)
    l1, _ = compose1(gf, arrow(h), C)
    l2, _ = compose1(arrow(f), hg, B)
    asc['triples'] += 1
    asc['assoc_fail'] += canon(l1) != canon(l2)
    ida = [(var('ix', A), var('ix', A))]
    idb = [(var('ix', B), var('ix', B))]
    u1, _ = compose1(arrow(ida), arrow(f), A)
    u2, _ = compose1(arrow(f), arrow(idb), B)
    asc['unit_fail'] += (canon(u1) != canon_f(f)) + (canon(u2) != canon_f(f))
print('(2) associativity and units, up to ~ps (E1): %s' % asc)

# (3) congruence ----------------------------------------------------------------------------
cg = dict(pairs=0, fun_mismatch=0, tests=0, sep=0, undecided=0)
VB, K = 8, 3
for _ in range(16):
    A, B, C = rng.choice(TYPES), rng.choice(TYPES), rng.choice([N, TWO, SUM(ONE, N)])
    f = random_arrow(A, B, rng, steps=rng.randint(1, 3))
    f2 = eta_refine(f, rng, rng.randint(1, 3))
    g = random_arrow(B, C, rng, steps=rng.randint(1, 3))
    gf = compose1(arrow(f), arrow(g), B)[0]
    gf2 = compose1(arrow(f2), arrow(g), B)[0]
    cg['pairs'] += 1
    p1, p2 = present(gf), present(gf2)
    if any(fun(p1, c) != fun(p2, c) for c in values(A, 6)):
        cg['fun_mismatch'] += 1
    TY = {'i': A, 'o': C}
    for T in battery(A, C, rng, n=30, d=2):
        r1 = both(gf, T, TY, VB, K)[2]
        r2 = both(gf2, T, TY, VB, K)[2]
        cg['tests'] += 1
        if r1 is None or r2 is None or 'DISAGREE' in (r1, r2):
            cg['undecided'] += 1
            continue
        cg['sep'] += (r1 != r2)
print('(3) congruence (f vs an eta-refinement of f, then g o -): %s' % cg)

# (4) the broader class -------------------------------------------------------------------
x, w = var('x', N), var('w', N)
fnd = [(x, w)]
pred = [(Z, Z), (S(var('y', N)), var('y', N))]
c1, _ = compose1(arrow(fnd), arrow(pred), N)
c2, _ = compose2(arrow(fnd), arrow(pred), N)
p = present(c1)
print('(4) [x -> w] (w : N fresh) then pred, executed: E1 %s | E2 %s; guards pairwise '
      'non-unifiable: %s' % (arrow_str(p), arrow_str(present(c2)), disjoint(p)))
for T in [point(num(2)) + consumers([num(0)]), point(num(2)), point(var('v', N))]:
    print('    against %-24s E1 %s, E2 %s; E1 why: %s' % (
        vh.cstr(T), v1(c1, T, {'i': N, 'o': N}), v2(c1, T, {'i': N, 'o': N}),
        vh.verdict(c1, T, {'i': N, 'o': N}, 8, detail=True)[1].get('why')))
print('time %.1fs' % (time.time() - T0))
