"""v10: cross-run. The same members and tests through my executor (vts.py) and through TFa's
executor (an unmodified copy of TFa's vh.py + tfsorts.py in tfa_copy/), via a term adapter.
Members: p, legs and executed mediators of TS's pullbacks, empty mediators, the empty arrow, the
non-determinate member [x |-> inl(v)], eta pairs. Tests: S and random interface tests (blank stars,
cyclic combined stars, non-exhaustive splits). Counts verdict disagreements (overflow excluded)."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'tfa_copy'))
import tfsorts  # noqa: E402,F401  (patches tfa_copy/vh.py for nested sorts)
import vh as tfa_vh  # noqa: E402
from vts import *  # noqa: F401,F403,E402
from v3_lib import rand_arrow  # noqa: E402

assert tfa_vh.__file__.startswith(os.path.join(HERE, 'tfa_copy'))
t0 = time.time()
rng = random.Random(1010)


def s2t(s):
    if s == ONE:
        return '1'
    return '(%s%s%s)' % (s2t(s[1]), '+' if s[0] == '+' else '*', s2t(s[2]))


def t2t(t):
    if isvar(t):
        return ('v', repr(t[1]), s2t(t[2]))
    return ('f', t[0], tuple(t2t(x) for x in t[1:]))


def X2t(X):
    return [[('ray', sg, site, t2t(pl)) for (sg, site, pl) in st] for st in X]


def both(M, T, TY, VB=8):
    mine = verdict(M, T, TY, VB)
    theirs = tfa_vh.verdict(X2t(M), X2t(T), {k: s2t(v) for k, v in TY.items()}, VB=VB, detail=True)
    return mine, theirs


stats = dict(pairs=0, agree=0, disagree=0, overflow_either=0)
examples = []


def run(name, M, tests, TY):
    loc = dict(n=0, dis=0)
    for T in tests:
        (v1, i1), (v2, i2) = both(M, T, TY)
        stats['pairs'] += 1
        loc['n'] += 1
        if i1.get('overflow') or i2.get('overflow'):
            stats['overflow_either'] += 1
            continue
        if v1 == v2:
            stats['agree'] += 1
        else:
            stats['disagree'] += 1
            loc['dis'] += 1
            if len(examples) < 5:
                examples.append((name, cstr(M), cstr(T), v1, v2))
    print('   %-58s %4d tests, disagreements %d' % (name, loc['n'], loc['dis']))


def rtests(dom, cod, n, seed):
    r = random.Random(seed)
    pin = all_points(dom) + closed(dom)
    pout = all_points(cod) + closed(cod)
    return [fresh_copy(random_test(r, dom, cod, pin, pout, exhaustive_splits(cod, 25))) for _ in range(n)]


p = p_family()
members = [('p', p), ('full split of p', full_split(p))]
y, z = var(ONE, 'y'), var(ONE, 'z')
members += [('id_B', ident(B)), ('eta_B', arrow(B, B, [(inl(y), inl(y)), (inr(z), inr(z))]))]
ee = var(B, 'e')
for desc, s in [('const a', const(B, B, a)), ('id_B', ident(B)), ('p (kernel pair)', p_family()),
                ('EQ', arrow(BB, B, [(pair(ee, ee), a), (pair(a, b), b), (pair(b, a), b)]))]:
    assert admissible(s)[0] and exhaustive(s), desc
    PB = pullback(s, p)
    members += [('pi1 of PB(%s)' % desc, PB['pi1']), ('pi2 of PB(%s)' % desc, PB['pi2'])]
    Th = B
    for _ in range(2):
        tau = rand_arrow(rng, Th, s[0])
        st = fn(compose(s, tau)[0])
        xs = [next(e for e in closed(E) if ev(p, e) == st[i]) for i in range(len(st))]
        u = from_values(Th, E, xs)
        m = mediator(tau, u, PB)
        members.append(('mediator for %s' % desc, m))
# non-cone with an empty mediator, the empty arrow, the non-determinate member
PB = pullback(const(B, B, a), p)
m_empty = mediator(ident(B), from_values(B, E, [inr(STAR), inr(STAR)]), PB)
assert m_empty[2] == []
members.append(('EMPTY mediator (non-cone)', m_empty))
members.append(('non-determinate [x |-> inl(v)] : 1 -> E', arrow(ONE, E, [(var(ONE, 'x'), inl(var(A_a, 'v')))])))
members.append(('non-determinate [x |-> v] : B -> B', arrow(B, B, [(var(B, 'x'), var(B, 'v'))])))

print('cross-run, my executor vs TFa\'s (copy), VB 8')
for name, A in members:
    dom, cod = A[0], A[1]
    pts = all_points(dom)
    if len(pts) > 30:
        pts = pts[:30]
    tests = sequent_tests(dom, cod, pts, cons_cap=8)
    if len(tests) > 150:
        tests = rng.sample(tests, 150)
    tests += rtests(dom, cod, 60, len(members) + len(name))
    run(name, stars_of(A), tests, TYof(A))
print()
print('totals:', stats)
for ex in examples:
    print('  EXAMPLE', ex)
print('v10 done in %.1fs' % (time.time() - t0))
