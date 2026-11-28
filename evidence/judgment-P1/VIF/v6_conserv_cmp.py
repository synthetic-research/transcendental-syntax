"""VIF v6: IF's c7 conservativity cases (generation code copied verbatim from IF's c7_conserv.py,
lines 19-103, seed 3) run through MY executor, on the 360 typed cases (240 points at 2, 3, 2x2,
1+(1x1); 120 arrows 2 -> 2 and 2x2 -> 2 against sequent tests). My executor knows N, z, s, nil, cons
at all times, so agreement with IF's executor A (vh + tfsorts, imported from my copy ifcopy/exec,
without nx) shows that finite-type verdicts are the same in a regime that contains N. The 80
R00-only unions are skipped: my executor implements case-typed sites only."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, 'ifcopy', 'exec'))
import vif  # noqa: E402
import vh  # noqa: E402
import tfsorts  # noqa: E402,F401

# ---- copied verbatim from IF c7_conserv.py (lines 19-103), except the executor-specific helpers --
T0 = time.time()
rng = random.Random(3)
ONE = '1'
TWO = ('+', ONE, ONE)
THREE = ('+', TWO, ONE)
T22 = ('x', TWO, TWO)
S11 = ('+', ONE, ('x', ONE, ONE))


def sA(so):
    return so if so == ONE else '(%s%s%s)' % (sA(so[1]), '+' if so[0] == '+' else '*', sA(so[2]))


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
# ---- end of the copied part (the 80 R00 cases are generated after this point in c7 and skipped) --


def mine(t):
    k = t[0]
    if k == 'V':
        return ('v', t[1], t[2])
    if k == 'U':
        return vif.U
    if k == 'L':
        return vif.inl(mine(t[1]))
    if k == 'R':
        return vif.inr(mine(t[1]))
    if k == 'P':
        return vif.pair(mine(t[1]), mine(t[2]))
    raise ValueError(t)


def trA(t):
    k = t[0]
    if k == 'V':
        return ('v', t[1], sA(t[2]))
    if k == 'U':
        return ('f', '*', ())
    if k in ('L', 'R'):
        return ('f', 'inl' if k == 'L' else 'inr', (trA(t[1]),))
    return ('f', 'pair', (trA(t[1]), trA(t[2])))


agree = npass = ovf = 0
dis = []
for TY, M, T in cases:
    v_m = vif.verdict([[(r[0], r[1], mine(r[2])) for r in st] for st in M],
                      [[(r[0], r[1], mine(r[2])) for r in st] for st in T], TY, VB=10)
    ra = vh.verdict([[('ray', r[0], r[1], trA(r[2])) for r in st] for st in M],
                    [[('ray', r[0], r[1], trA(r[2])) for r in st] for st in T],
                    {k: sA(v) for k, v in TY.items()}, 10)
    ovf += v_m == 'overflow'
    npass += v_m == 'pass'
    if (v_m == 'pass') == (ra is True):
        agree += 1
    elif len(dis) < 5:
        dis.append((TY, M, T, v_m, ra))
print('typed cases from IF c7: %d; my executor passes %d; agreement with executor A: %d of %d; '
      'overflow %d' % (len(cases), npass, agree, len(cases), ovf))
for d in dis:
    print('  DISAGREEMENT', d)
print('elapsed %.0f s' % (time.time() - T0))
