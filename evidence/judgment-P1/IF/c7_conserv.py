"""IF c7: conservativity of the extension (sorts N, nested sorts with N, L2; constructors z, s, nil,
cons, sorted). Verdicts on finite-type and R00 constellations are computed with the three executors
BEFORE the extension is loaded, then AFTER (import of nx.py, which wraps in_T, inhabited and the
generated-constructor sets), on the same native inputs, in one process. Expected: identical.
Inputs (random, seeded): points of 2, 3, 2x2 and 1+(1x1) at L = {l} against tests (G, k);
arrows 2 -> 2 and 2x2 -> 2 (one-star-per-guard splits) against sequent tests [-i(a)] + C at {i, o};
R00-only unions (no case-typed site) of one- and two-ray stars with function symbols."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import vh        # noqa: E402
import tfsorts   # noqa: E402
import vta       # noqa: E402
import vtb       # noqa: E402

T0 = time.time()
rng = random.Random(3)
ONE = '1'
TWO = ('+', ONE, ONE)
THREE = ('+', TWO, ONE)
T22 = ('x', TWO, TWO)
S11 = ('+', ONE, ('x', ONE, ONE))


def sA(so):
    return so if so == ONE else '(%s%s%s)' % (sA(so[1]), '+' if so[0] == '+' else '*', sA(so[2]))


def sB(so):
    return vta.ONE if so == ONE else (so[0], sB(so[1]), sB(so[2]))


def sC(so):
    return so if so == ONE else (so[0] if so[0] == '+' else '*', sC(so[1]), sC(so[2]))


def tr(t, fmt):
    k = t[0]
    if k == 'V':
        so = t[2]
        if so is None:
            return {'A': ('v', t[1], None), 'B': ('V', t[1], None), 'C': ('V', t[1], None)}[fmt]
        return {'A': ('v', t[1], sA(so)), 'B': ('V', t[1], sB(so)), 'C': ('V', t[1], sC(so))}[fmt]
    f = 'f' if fmt == 'A' else 'F'
    if k == 'U':
        return (f, '*' if fmt != 'B' else 'unit', ())
    if k in ('L', 'R'):
        return (f, 'inl' if k == 'L' else 'inr', (tr(t[1], fmt),))
    if k == 'P':
        return (f, 'pair', (tr(t[1], fmt), tr(t[2], fmt)))
    if k == 'FN':   # R00 function symbol
        return (f, t[1], tuple(tr(a, fmt) for a in t[2]))
    raise ValueError(t)


def cons_(X, fmt):
    tag = 'S' if fmt == 'B' else 'ray'
    return [[(tag, r[0], r[1], tr(r[2], fmt)) for r in st] for st in X]


def sort_terms(so, depth=2, names=('x', 'y')):
    out = [('V', names[0], so)]
    if so == ONE:
        return out + [('U',)]
    if so[0] == '+':
        return out + [('L', a) for a in sort_terms(so[1], depth, names)] + [
            ('R', b) for b in sort_terms(so[2], depth, names)]
    return out + [('P', a, b) for a in sort_terms(so[1], depth, (names[0] + '1', names[1] + '1'))
                  for b in sort_terms(so[2], depth, (names[0] + '2', names[1] + '2'))] + [
        ('P', a, a) for a in [('V', 'z', so[1])] if so[1] == so[2]]


cases = []
for so in (TWO, THREE, T22, S11):
    ts = sort_terms(so)
    gs = sort_terms(so, names=('g', 'h'))
    for _ in range(60):
        t = rng.choice(ts)
        G = rng.sample(gs, rng.randint(0, 2))
        k = rng.randint(0, 2)
        cases.append(({'l': so}, [[(-1, 'l', t)]], [[(+1, 'l', g)] for g in G] + [[]] * k))
a, b = ('L', ('U',)), ('R', ('U',))
for so_in in (TWO, T22):
    ins = sort_terms(so_in, names=('p', 'q'))
    for _ in range(60):
        nst = rng.randint(1, 2)
        f = [[(+1, 'i', rng.choice(ins)), (-1, 'o', rng.choice([a, b, ('V', 'o1', TWO)]))]
             for _ in range(nst)]
        pt = rng.choice([a, b] if so_in == TWO else [('P', a, b), ('P', b, b)])
        C = rng.choice([[], [[(+1, 'o', ('V', 'e', TWO))]], [[(+1, 'o', a)], [(+1, 'o', b)]],
                        [[(+1, 'o', a)]], [[(+1, 'o', a)], []]])
        cases.append(({'i': so_in, 'o': TWO}, f, [[(-1, 'i', pt)]] + C))
fx = ('V', 'x', None)
r00 = [('FN', 'f', (fx,)), ('FN', 'g', (fx, ('V', 'y', None))), fx, ('FN', 'c', ())]
for _ in range(80):
    M = [[(rng.choice([1, -1]), rng.choice(['p', 'q']), rng.choice(r00))
          for _ in range(rng.randint(1, 2))]]
    T = [[(rng.choice([1, -1]), rng.choice(['p', 'q']), rng.choice(r00))
          for _ in range(rng.randint(1, 2))] for _ in range(rng.randint(1, 2))]
    cases.append(({}, M, T))


def run_all():
    out = []
    for TY, M, T in cases:
        TA = {k: sA(v) for k, v in TY.items()}
        TB = {k: sB(v) for k, v in TY.items()}
        TC = {k: sC(v) for k, v in TY.items()}
        ra = vh.verdict(cons_(M, 'A'), cons_(T, 'A'), TA, 10)
        rb = vta.verdict(cons_(M, 'B'), cons_(T, 'B'), TB, 10)
        rc = vtb.verdict(cons_(M, 'C'), cons_(T, 'C'), TC, method='cover', K=3)
        out.append((ra, rb, rc))
    return out


before = run_all()
import nx  # noqa: E402,F401  (loads the extension)
after = run_all()
diff = sum(1 for x, y in zip(before, after) if x != y)
npass = [sum(1 for r in before if r[i] in (True, 'pass')) for i in range(3)]
print('cases: %d (points %d, arrows %d, R00 %d); passing before: A %d, B %d, C %d'
      % (len(cases), 240, 120, 80, npass[0], npass[1], npass[2]))
print('verdict differences before/after loading the extension: %d' % diff)
agree = sum(1 for (ra, rb, rc) in before if (ra is True) == (rb == 'pass') == (rc is True))
print('three-executor agreement on these cases (before): %d of %d' % (agree, len(cases)))
print('elapsed %.0f s' % (time.time() - T0))
