"""VTb c00: cross-validation of four P_sh deciders on the same random (member, test) pairs:
my cover counter (K = 3 sheets), my brute enumerator (VB = 8), and copies of TFb's gvh.py and TFa's
tfsorts.py (both VB = 8). A pair is 'decided' when no decider overflows and the cover counter is
exact. Families: single-leaf arrows (total, partial, fresh outputs, non-linear guards) against
interface tests; arrows with an extra untyped R00 output site; two-input stars against par-points;
constellations with an internal case-typed site and double links."""
import os
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
import bridge as Bg  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, THREE, SUM, PRD, A_, B_  # noqa: E402

rng = random.Random(4242)


def fam_arrows():
    A = rng.choice([TWO, THREE, PRD(TWO, TWO), SUM(PRD(TWO, ONE), ONE)])
    B = rng.choice([TWO, THREE, PRD(TWO, ONE)])
    f = R.rand_arrow(A, B, rng, fresh_out=0.15, partial=0.2)
    if rng.random() < 0.15 and A == PRD(TWO, TWO):
        x = R.fv(TWO, 'n')
        f = (A, B, [[ray(+1, 'p', pair(x, x)), ray(-1, 'q', rng.choice(V.values(B)))],
                    [ray(+1, 'p', pair(A_, B_)), ray(-1, 'q', rng.choice(V.values(B)))],
                    [ray(+1, 'p', pair(B_, A_)), ray(-1, 'q', rng.choice(V.values(B)))]])
    T = R.rand_test({'p': (+1, A), 'q': (-1, B)}, rng)
    return f[2], T, {'p': A, 'q': B}


def fam_r00():
    """an arrow with an extra untyped output y carrying R00 constants (payload-dependent duality)."""
    A = TWO
    stars = []
    for g in rng.choice([[R.fv(A)], [A_, B_]]):
        stars.append([ray(+1, 'p', g), ray(-1, 'q', rng.choice(V.values(TWO))),
                      ray(-1, 'y', rng.choice([V.F('l'), V.F('r'), V.V('u0')]))])
    T = R.rand_test({'p': (+1, A), 'q': (-1, TWO)}, rng)
    if rng.random() < 0.7:
        T.append([ray(+1, 'y', rng.choice([V.F('l'), V.F('r'), V.V('u1')]))])
    return stars, T, {'p': A, 'q': TWO}


def fam_par():
    """two-input stars and separable arrows against par-points at {p0, p1, q}."""
    xs = [R.fv(TWO, 'x'), R.fv(TWO, 'y')]
    shape = rng.random()
    if shape < 0.4:
        stars = [[ray(+1, 'p0', xs[0]), ray(+1, 'p1', xs[1]), ray(-1, 'q', rng.choice([xs[0], xs[1], A_]))]]
    elif shape < 0.7:
        stars = [[ray(+1, 'p0', g), ray(-1, 'q', rng.choice(V.values(TWO)))] for g in (A_, B_)]
        stars.append([ray(+1, 'p1', R.fv(TWO))])
    else:
        stars = [[ray(+1, 'p0', a), ray(+1, 'p1', b), ray(-1, 'q', rng.choice(V.values(TWO)))]
                 for a in (A_, B_) for b in (A_, B_)]
    T = [[ray(-1, 'p0', rng.choice(V.values(TWO) + [R.fv(TWO, 'g')])),
          ray(-1, 'p1', rng.choice(V.values(TWO) + [R.fv(TWO, 'g')]))]]
    T += R.rand_consumer('q', TWO, rng)
    if rng.random() < 0.2:
        T.append([])
    return stars, T, {'p0': TWO, 'p1': TWO, 'q': TWO}


def fam_internal():
    """an internal case-typed site k and a relay, as in the coordinator's mechanism, smaller."""
    x, y = R.fv(TWO, 'x'), R.fv(TWO, 'y')
    Y = [ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'k', pair(x, y))]
    guards = rng.sample([pair(A_, A_), pair(A_, B_), pair(B_, A_), pair(B_, B_), pair(A_, R.fv(TWO)),
                         pair(B_, R.fv(TWO))], rng.randint(1, 3))
    guards = [g for i, g in enumerate(guards) if all(not V.unifiable(g, h) for h in guards[:i])]
    stars = [Y] + [[ray(+1, 'k', g)] for g in guards]
    if rng.random() < 0.5:
        stars.append([])
    T = [[ray(-1, 'p0', rng.choice(V.values(TWO))), ray(-1, 'p1', rng.choice(V.values(TWO)))]]
    return stars, T, {'p0': TWO, 'p1': TWO, 'k': PRD(TWO, TWO)}


fams = (('arrows', fam_arrows, 700), ('R00 output', fam_r00, 250), ('par', fam_par, 300),
        ('internal k', fam_internal, 200))
for name, gen, n in fams:
    st = dict(n=0, dec=0, cover_brute=0, cover_gvh=0, cover_tfa=0, brute_gvh=0, passes=0, fallback=0)
    bad = []
    for _ in range(n):
        M, T, TY = gen()
        st['n'] += 1
        c, ci = V.verdict(M, T, TY, method='cover', K=3, detail=True)
        b, bi = V.verdict(M, T, TY, method='brute', VB=8, detail=True)
        g, gi = Bg.gvh_verdict(M, T, TY, VB=8)
        a, ai = Bg.tfa_verdict(M, T, TY, VB=8)
        st['fallback'] += 'fallback' in ci
        if bi.get('overflow') or gi.get('overflow') or ai.get('overflow') or \
                (ci.get('exact') is False and ci.get('classes') != 'inf'):
            continue
        st['dec'] += 1
        st['passes'] += c
        st['cover_brute'] += c == b
        st['cover_gvh'] += c == g
        st['cover_tfa'] += c == a
        st['brute_gvh'] += b == g
        if len({c, b, g, a}) > 1 and len(bad) < 3:
            bad.append((V.cstr(M), V.cstr(T), c, ci, b, bi, g, gi, a, ai))
    print('%-11s pairs %4d decided %4d (passes %3d, fallbacks %3d): cover=brute %4d, cover=gvh %4d, '
          'cover=tfsorts %4d, brute=gvh %4d' % (name, st['n'], st['dec'], st['passes'], st['fallback'],
                                               st['cover_brute'], st['cover_gvh'], st['cover_tfa'], st['brute_gvh']))
    for row in bad:
        print('   DISAGREE', row)

print('lenient comparison (overflow counts as failure, bounded 0 counts as 0), all pairs:')
rng.seed(99)
for name, gen, n in fams:
    agree = [0, 0, 0]
    tot = 0
    for _ in range(n):
        M, T, TY = gen()
        c = V.verdict(M, T, TY, method='cover', K=3)
        b = V.verdict(M, T, TY, method='brute', VB=8)
        g, _ = Bg.gvh_verdict(M, T, TY, VB=8)
        a, _ = Bg.tfa_verdict(M, T, TY, VB=8)
        tot += 1
        agree[0] += c == b
        agree[1] += c == g
        agree[2] += c == a
    print('%-11s %4d pairs: cover=brute %4d, cover=gvh %4d, cover=tfsorts %4d' % (name, tot, *agree))
