# VDG's independent checks for DG's record (issue #58, comment 7283809000).
# Written from RE's E1/E2.2/E2.4/E3 definitions, not from DG's script.
# Standard library only.  Run: python3 -I vdg_checks.py
#
# Terms: ('v', name) | ('n', k) closed numeral | ('0',) | ('s', t) | ('inl', t) | ('inr', t)
#        | ('pair', a, b) | ('*',)
# Types: '1' | 'N' | ('+', A, B) | ('x', A, B)
# A B_rec constellation: dict(sites={site: type}, stars=[(hs, hp, ts, tp)]), input site 'i',
# output site 'o'; every other site is internal.

import itertools
import random
import sys
from math import comb

sys.setrecursionlimit(10000)

def V(n): return ('v', n)
Z0 = ('0',)
def S(t): return ('s', t)
def INL(t): return ('inl', t)
def INR(t): return ('inr', t)
def P(a, b): return ('pair', a, b)
STAR = ('*',)
def num(k): return ('n', k)
A_ = INL(STAR)   # the closed value a of 2 = 1 + 1
B_ = INR(STAR)   # the closed value b
TWO = ('+', '1', '1')

def norm(t):
    """normalise numerals: 0 -> ('n',0), s(('n',k)) -> ('n',k+1)."""
    h = t[0]
    if h == '0':
        return ('n', 0)
    if h == 's':
        a = norm(t[1])
        return ('n', a[1] + 1) if a[0] == 'n' else ('s', a)
    if h in ('inl', 'inr'):
        return (h, norm(t[1]))
    if h == 'pair':
        return ('pair', norm(t[1]), norm(t[2]))
    return t

def tvars(t, acc=None):
    if acc is None:
        acc = []
    h = t[0]
    if h == 'v':
        acc.append(t[1])
    elif h in ('s', 'inl', 'inr'):
        tvars(t[1], acc)
    elif h == 'pair':
        tvars(t[1], acc); tvars(t[2], acc)
    return acc

def rename(t, f):
    h = t[0]
    if h == 'v':
        return ('v', f(t[1]))
    if h in ('s', 'inl', 'inr'):
        return (h, rename(t[1], f))
    if h == 'pair':
        return ('pair', rename(t[1], f), rename(t[2], f))
    return t

# ---------------- unification (open terms, occurs check) ----------------
def walk(t, sub):
    while t[0] == 'v' and t[1] in sub:
        t = sub[t[1]]
    return t

def occurs(x, t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t[1] == x
    if t[0] in ('s', 'inl', 'inr'):
        return occurs(x, t[1], sub)
    if t[0] == 'pair':
        return occurs(x, t[1], sub) or occurs(x, t[2], sub)
    return False

def unify(a, b, sub=None):
    if sub is None:
        sub = {}
    a = walk(a, sub); b = walk(b, sub)
    if a[0] == 'v' and b[0] == 'v' and a[1] == b[1]:
        return sub
    if a[0] == 'v':
        if occurs(a[1], b, sub):
            return None
        s2 = dict(sub); s2[a[1]] = b
        return s2
    if b[0] == 'v':
        return unify(b, a, sub)
    if a[0] == 'n' or b[0] == 'n':
        if a[0] == 'n' and b[0] == 'n':
            return sub if a[1] == b[1] else None
        if a[0] == 'n':
            a, b = b, a
        k = b[1]
        if a[0] == '0':
            return sub if k == 0 else None
        if a[0] == 's':
            return unify(a[1], ('n', k - 1), sub) if k > 0 else None
        return None
    if a[0] != b[0]:
        return None
    for x, y in zip(a[1:], b[1:]):
        sub = unify(x, y, sub)
        if sub is None:
            return None
    return sub

# ---------------- one-way matching against closed values ----------------
def match(p, v, env):
    h = p[0]
    if h == 'v':
        if p[1] in env:
            return env[p[1]] == v
        env[p[1]] = v
        return True
    if h == 'n':
        return v == p
    if h == '0':
        return v == ('n', 0)
    if h == 's':
        return v[0] == 'n' and v[1] > 0 and match(p[1], ('n', v[1] - 1), env)
    if h in ('inl', 'inr'):
        return v[0] == h and match(p[1], v[1], env)
    if h == 'pair':
        return v[0] == 'pair' and match(p[1], v[1], env) and match(p[2], v[2], env)
    if h == '*':
        return v == STAR
    raise ValueError(p)

def subst(t, env):
    h = t[0]
    if h == 'v':
        return env[t[1]]
    if h in ('s', 'inl', 'inr'):
        return norm((h, subst(t[1], env)))
    if h == 'pair':
        return ('pair', subst(t[1], env), subst(t[2], env))
    return norm(t)

# ---------------- closed values of a type ----------------
def values(T, B):
    if T == '1':
        return [STAR]
    if T == 'N':
        return [num(k) for k in range(B + 1)]
    if T[0] == '+':
        return [INL(a) for a in values(T[1], B)] + [INR(b) for b in values(T[2], B)]
    if T[0] == 'x':
        return [P(a, b) for a in values(T[1], B) for b in values(T[2], B)]
    raise ValueError(T)

def nvals(T):
    """number of closed values, or None if infinite"""
    if T == '1':
        return 1
    if T == 'N':
        return None
    a, b = nvals(T[1]), nvals(T[2])
    if a is None or b is None:
        return None
    return a + b if T[0] == '+' else a * b

# ---------------- running a B_rec constellation on a closed input ----------------
def run(C, value, max_steps=10 ** 6):
    site = 'i'
    value = norm(value)
    for _ in range(max_steps):
        hits = []
        for (hs, hp, ts, tp) in C['stars']:
            if hs != site:
                continue
            env = {}
            if match(hp, value, env):
                hits.append((ts, tp, env))
        if len(hits) != 1:
            raise AssertionError(("not exactly one head", site, value, len(hits)))
        ts, tp, env = hits[0]
        value = subst(tp, env)
        site = ts
        if site == 'o':
            return value
    raise RuntimeError("no output")

# ---------------- B_rec shape clauses (RE E1) ----------------
def shape_report(C, B=3):
    sites = C['sites']
    internal = [s for s in sites if s not in ('i', 'o')]
    stars = C['stars']
    rep = {}
    # (S2): exactly a head (+ at i or internal) and a tail (- at internal or o); no pads
    rep['S2'] = all(hs in sites and hs != 'o' and ts in sites and ts != 'i' for (hs, hp, ts, tp) in stars)
    # (S3): vars(tail) <= vars(head)
    rep['S3'] = all(set(tvars(tp)) <= set(tvars(hp)) for (hs, hp, ts, tp) in stars)
    # (S4): heads at each site pairwise non-unifiable (renamed apart)
    ok = True
    for a, b in itertools.combinations(range(len(stars)), 2):
        if stars[a][0] != stars[b][0]:
            continue
        ha = rename(stars[a][1], lambda x: 'L.' + x)
        hb = rename(stars[b][1], lambda x: 'R.' + x)
        if unify(ha, hb) is not None:
            ok = False
    rep['S4'] = ok
    # (S6): every internal site has a caller; (S7): every internal site has a head
    rep['S6'] = all(any(ts == k for (hs, hp, ts, tp) in stars) for k in internal)
    rep['S7'] = all(any(hs == k for (hs, hp, ts, tp) in stars) for k in internal)
    # exhaustiveness of every split, on closed values with numerals <= B
    ex = True
    for site in ['i'] + internal:
        for v in values(sites[site], B):
            n = 0
            for (hs, hp, ts, tp) in stars:
                if hs == site and match(hp, v, {}):
                    n += 1
            if n != 1:
                ex = False
    rep['exh'] = ex
    rep['SCT'] = sct(C)
    return rep

# ---------------- size-change termination (RE E2.2) ----------------
def positions(t, pre=(), acc=None):
    if acc is None:
        acc = []
    h = t[0]
    if h == 'v':
        acc.append((t[1], pre))
    elif h in ('s', 'inl', 'inr'):
        positions(t[1], pre + (1,), acc)
    elif h == 'pair':
        positions(t[1], pre + (1,), acc); positions(t[2], pre + (2,), acc)
    return acc

def scg(tail, guard):
    """size-change graph from the tail's variables to the guard's variables"""
    arcs = {}
    tp = positions(tail)
    gp = positions(guard)
    for (y, p) in gp:
        for (x, q) in tp:
            if q == p:
                arcs[(x, y)] = arcs.get((x, y), False) or False
            elif len(q) < len(p) and p[:len(q)] == q:
                arcs[(x, y)] = True
    return frozenset((x, y, s) for (x, y), s in arcs.items())

def compose(G, H):
    out = {}
    for (x, y, s1) in G:
        for (y2, z, s2) in H:
            if y == y2:
                out[(x, z)] = out.get((x, z), False) or s1 or s2
    return frozenset((x, z, s) for (x, z), s in out.items())

def sct(C):
    stars = C['stars']
    internal = [s for s in C['sites'] if s not in ('i', 'o')]
    # rename each star's variables apart: star j's variable x becomes 'j.x'
    rs = []
    for j, (hs, hp, ts, tp) in enumerate(stars):
        f = (lambda jj: (lambda x: f"{jj}.{x}"))(j)
        rs.append((hs, rename(hp, f), ts, rename(tp, f)))
    base = set()
    for a, (hs, hp, ts, tp) in enumerate(rs):
        if ts not in internal:
            continue
        for b, (hs2, hp2, ts2, tp2) in enumerate(rs):
            if hs2 != ts:
                continue
            # rename the callee apart for the unification test (a == b is a self-call)
            if unify(tp, rename(hp2, lambda x: 'callee.' + x)) is None:
                continue
            base.add((a, b, scg(tp, hp2)))
    closure = set(base)
    frontier = set(base)
    while frontier:
        new = set()
        for (a, b, G) in frontier:
            for (b2, c, H) in base:
                if b2 != b:
                    continue
                t = (a, c, compose(G, H))
                if t not in closure:
                    new.add(t)
        closure |= new
        frontier = new
    for (a, b, G) in closure:
        if a == b and compose(G, G) == G:
            if not any(x == y and s for (x, y, s) in G):
                return False
    return True

# ---------------- constructions ----------------
def pm(A, Bt, clauses):
    """a PM arrow A -> B as one-step stars [+i(pi), -o(t)]"""
    return dict(sites={'i': A, 'o': Bt}, stars=[('i', p, 'o', t) for (p, t) in clauses])

def fold(C_t, c0, step):
    """RE E2.4: Fold(C, c0, step) at {i : N, o : C; k : N x C}"""
    stars = [('i', V('x'), 'k', P(V('x'), c0)),
             ('k', P(Z0, V('z')), 'o', V('z'))]
    for (pi, t) in step:
        stars.append(('k', P(S(V('x')), pi), 'k', P(V('x'), t)))
    return dict(sites={'i': 'N', 'o': C_t, 'k': ('x', 'N', C_t)}, stars=stars)

def cut_union(g, f):
    """RE E3: g . f ; f's o renamed c, g's i renamed d, wiring [+c(z), -d(z)]; sites renamed apart"""
    def rs(site, pre, io):
        if site == io[0]:
            return io[1]
        if site == io[2]:
            return io[3]
        return pre + site
    fstars = [(rs(hs, 'f.', ('i', 'i', 'o', 'c')), hp, rs(ts, 'f.', ('i', 'i', 'o', 'c')), tp)
              for (hs, hp, ts, tp) in f['stars']]
    gstars = [(rs(hs, 'g.', ('i', 'd', 'o', 'o')), hp, rs(ts, 'g.', ('i', 'd', 'o', 'o')), tp)
              for (hs, hp, ts, tp) in g['stars']]
    sites = {'i': f['sites']['i'], 'o': g['sites']['o'], 'c': f['sites']['o'], 'd': g['sites']['i']}
    for s, T in f['sites'].items():
        if s not in ('i', 'o'):
            sites['f.' + s] = T
    for s, T in g['sites'].items():
        if s not in ('i', 'o'):
            sites['g.' + s] = T
    return dict(sites=sites, stars=fstars + [('c', V('z'), 'd', V('z'))] + gstars)

def tensor(C, D, left=False):
    """DG's Lemma P: Phi (x) D (left=False) or D (x) Phi (left=True)"""
    def site(s):
        return s if s in ('i', 'o') else s + '_D'
    def wrap(t, y):
        return P(V(y), t) if left else P(t, V(y))
    stars = []
    for j, (hs, hp, ts, tp) in enumerate(C['stars']):
        y = f"__y{j}"
        assert y not in tvars(hp) + tvars(tp)
        stars.append((site(hs), wrap(hp, y), site(ts), wrap(tp, y)))
    sites = {}
    for s, T in C['sites'].items():
        sites[site(s)] = ('x', D, T) if left else ('x', T, D)
    return dict(sites=sites, stars=stars)

NOT = pm(TWO, TWO, [(A_, B_), (B_, A_)])
def ident(T): return pm(T, T, [(V('x'), V('x'))])
def delta(T): return pm(T, ('x', T, T), [(V('x'), P(V('x'), V('x')))])

def product_arrow(f, g):
    """f x g := (B (x) g) . (f (x) C)  (DG §1.3)"""
    Bt = f['sites']['o']; Ct = g['sites']['i']
    return cut_union(tensor(g, Bt, left=True), tensor(f, Ct))

def pairing(f, g):
    A = f['sites']['i']
    return cut_union(product_arrow(f, g), delta(A))

# ---------------- test zoo ----------------
# is-even at {i : N, o : 2; k : N}, my own presentation (recursion through k)
IS_EVEN = dict(sites={'i': 'N', 'o': TWO, 'k': 'N'},
               stars=[('i', Z0, 'o', A_), ('i', S(Z0), 'o', B_), ('i', S(S(V('y'))), 'k', V('y')),
                      ('k', Z0, 'o', A_), ('k', S(Z0), 'o', B_), ('k', S(S(V('y'))), 'k', V('y'))])
PARITY_WALK = fold(('+', 'N', 'N'), INL(Z0), [(INL(V('m')), INR(V('m'))), (INR(V('m')), INL(S(V('m'))))])
CANTOR_WALK = fold(('x', 'N', 'N'), P(Z0, Z0), [(P(S(V('y')), V('z')), P(V('y'), S(V('z')))),
                                                (P(Z0, V('z')), P(S(V('z')), Z0))])
DOUBLING = fold('N', Z0, [(V('m'), S(S(V('m'))))])
HALVING_RAW = fold(('x', 'N', TWO), P(Z0, A_), [(P(V('h'), A_), P(V('h'), B_)), (P(V('h'), B_), P(S(V('h')), A_))])
HALVING = cut_union(pm(('x', 'N', TWO), 'N', [(P(V('h'), V('w')), V('h'))]), HALVING_RAW)
# VR's D3: doubling answering 0 and 1 directly, entering D1's loop at 2 (k : N x N)
D3 = dict(sites={'i': 'N', 'o': 'N', 'k': ('x', 'N', 'N')},
          stars=[('i', Z0, 'o', Z0), ('i', S(Z0), 'o', num(2)), ('i', S(S(V('y'))), 'k', P(V('y'), num(4))),
                 ('k', P(Z0, V('x')), 'o', V('x')), ('k', P(S(V('y')), V('x')), 'k', P(V('y'), S(S(V('x')))))])
# swap loop, accepted by SCT though no single argument decreases (RE's calibration)
SWAP = dict(sites={'i': ('x', 'N', 'N'), 'o': 'N', 'k': ('x', 'N', 'N')},
            stars=[('i', V('w'), 'k', V('w')), ('k', P(Z0, V('n')), 'o', V('n')),
                   ('k', P(S(V('m')), V('n')), 'k', P(V('n'), V('m')))])
# two non-SCT loops (RE's calibration rejects them)
BAD1 = dict(sites={'i': 'N', 'o': 'N', 'k': 'N'},
            stars=[('i', V('x'), 'k', V('x')), ('k', V('y'), 'k', V('y'))])
BAD2 = dict(sites={'i': 'N', 'o': 'N', 'k': 'N'},
            stars=[('i', V('x'), 'k', V('x')), ('k', Z0, 'o', Z0), ('k', S(V('y')), 'k', S(S(V('y'))))])
EVEN_DOUBLING = cut_union(IS_EVEN, DOUBLING)

def is_even_f(n): return A_ if n % 2 == 0 else B_
def parity_walk_f(n): return INL(num(n // 2)) if n % 2 == 0 else INR(num(n // 2))

def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        raise SystemExit(1)

print("== 0. engine calibration")
for n in range(60):
    check(run(IS_EVEN, num(n)) == is_even_f(n), "is-even")
    check(run(PARITY_WALK, num(n)) == parity_walk_f(n), "parity walk")
    check(run(DOUBLING, num(n)) == num(2 * n), "doubling")
    check(run(D3, num(n)) == num(2 * n), "D3")
    check(run(HALVING, num(n)) == num(n // 2), "halving")
    check(run(EVEN_DOUBLING, num(n)) == A_, "is-even . doubling")
for a in range(12):
    for b in range(12):
        check(run(SWAP, P(num(a), num(b))) is not None, "swap halts")
zoo = dict(IS_EVEN=IS_EVEN, PARITY_WALK=PARITY_WALK, CANTOR_WALK=CANTOR_WALK, DOUBLING=DOUBLING,
           HALVING=HALVING, D3=D3, SWAP=SWAP, EVEN_DOUBLING=EVEN_DOUBLING, NOT=NOT)
for name, C in zoo.items():
    rep = shape_report(C)
    check(all(rep.values()), f"{name} should be in B_rec, exhaustive and SCT: {rep}")
for name, C in dict(BAD1=BAD1, BAD2=BAD2).items():
    rep = shape_report(C)
    check(rep['SCT'] is False, f"{name} should fail SCT: {rep}")
print("   runs, B_rec clauses (S2,S3,S4,S6,S7), exhaustiveness and SCT agree with RE's calibration;"
      " BAD1 [+k(y),-k(y)] and BAD2 [+k(s y),-k(ss y)] fail SCT")

print("== 1. Lemma P: Phi (x) D, clause by clause, and f x id_D")
Ds = ['1', 'N', TWO, ('+', 'N', '1'), ('x', 'N', 'N')]
count = 0
for name, C in zoo.items():
    for D in Ds:
        for left in (False, True):
            T = tensor(C, D, left)
            rep = shape_report(T, B=2)
            check(all(rep.values()), f"{name} (x) {D} left={left}: {rep}")
            for a in values(C['sites']['i'], 6)[:40]:
                fa = run(C, a)
                for d in values(D, 2):
                    inp = P(d, a) if left else P(a, d)
                    out = P(d, fa) if left else P(fa, d)
                    check(run(T, inp) == norm(out), f"{name} (x) {D}: computes f x id")
            count += 1
# failing SCT is also preserved (Phi (x) D is SCT iff Phi is), on the two bad loops
for C in (BAD1, BAD2):
    for D in Ds:
        check(shape_report(tensor(C, D), B=2)['SCT'] is False, "bad loop stays non-SCT")
print(f"   {count} tensors (9 constellations x 5 parameter types x both sides): (S2),(S3),(S4),(S6),(S7),"
      " exhaustiveness and SCT hold, and each computes f x id_D (resp. id_D x f)")

print("== 2. products and pairing of recursive arrows through Lemma P")
FxG = product_arrow(IS_EVEN, HALVING)
rep = shape_report(FxG, B=2)
check(all(rep.values()), f"is-even x halving: {rep}")
for a in range(25):
    for b in range(25):
        check(run(FxG, P(num(a), num(b))) == P(is_even_f(a), num(b // 2)), "f x g")
PAIR = pairing(IS_EVEN, HALVING)
rep = shape_report(PAIR, B=2)
check(all(rep.values()), f"<is-even, halving>: {rep}")
for n in range(80):
    check(run(PAIR, num(n)) == P(is_even_f(n), num(n // 2)), "<f, g>")
print("   is-even x halving and <is-even, halving> are in B_rec, exhaustive, SCT, and compute the product/pairing")

print("== 3. sigma_k as pattern clauses on right-nested N^k; colex successor; disjointness")
def nest(cs):
    return cs[0] if len(cs) == 1 else P(cs[0], nest(cs[1:]))
def Nk(k):
    return 'N' if k == 1 else ('x', 'N', Nk(k - 1))
def sigma_clauses(k):
    cl = []
    for j in range(1, k):
        zs = [V(f"z{i}") for i in range(j + 1, k + 1)]
        pat = [Z0] * (j - 1) + [S(V('y'))] + zs
        out = [V('y')] + [Z0] * (j - 1) + [S(zs[0])] + zs[1:]
        cl.append((nest(pat), nest(out)))
    cl.append((nest([Z0] * (k - 1) + [V('z')]), nest([S(V('z'))] + [Z0] * (k - 1))))
    return cl
def tup(v, k):
    out = []
    for _ in range(k - 1):
        out.append(v[1][1]); v = v[2]
    out.append(v[1])
    return tuple(out)
def untup(t):
    return nest([num(x) for x in t])
def colex_key(t):
    return tuple(reversed(t))
for k in range(1, 6):
    cl = sigma_clauses(k)
    # linear, determinate, pairwise non-unifiable
    for (p, t) in cl:
        vs = tvars(p)
        check(len(vs) == len(set(vs)) and set(tvars(t)) <= set(vs), "sigma clause linear/determinate")
    for (p1, _), (p2, _) in itertools.combinations(cl, 2):
        check(unify(rename(p1, lambda x: 'L' + x), rename(p2, lambda x: 'R' + x)) is None, "sigma disjoint")
    sig = pm(Nk(k), Nk(k), cl)
    D = {1: 40, 2: 18, 3: 10, 4: 7, 5: 6}[k]
    for d in range(D + 1):
        shell = sorted((t for t in itertools.product(range(d + 1), repeat=k) if sum(t) == d), key=colex_key)
        for a, b in zip(shell, shell[1:]):
            check(tup(run(sig, untup(a)), k) == b, f"sigma_{k} is the colex successor on S_{d}")
        check(tup(run(sig, untup(shell[-1])), k) == (d + 1,) + (0,) * (k - 1), "sigma_k leaves the shell at its max")
        check(shell[0] == (d,) + (0,) * (k - 1) and shell[-1] == (0,) * (k - 1) + (d,), "shell ends")
    # exhaustive on a box
    for t in itertools.product(range(4), repeat=k):
        check(sum(1 for (p, _) in cl if match(p, untup(t), {})) == 1, "sigma exhaustive")
print("   for k = 1..5: clauses linear, determinate, pairwise non-unifiable, exhaustive on boxes;"
      " sigma_k is exactly the colex successor on every shell S_d (d up to 40/18/10/7/6) and maps max S_d to min S_{d+1}")

print("== 4. route B: pi_E as clauses, e_E = pi_E . Fold(N^k, 0, sigma_k), <e_E, id> as one carried fold")
cnt = [0]
def fresh():
    cnt[0] += 1
    return V(f"w{cnt[0]}")
def pi_clauses(E):
    """returns (k, clauses) with patterns as lists of k N-patterns"""
    if E == '1':
        return 1, [([fresh()], STAR)]
    if E == 'N':
        x = fresh()
        return 1, [([x], x)]
    if E[0] == 'x':
        ka, ca = pi_clauses(E[1]); kb, cb = pi_clauses(E[2])
        return ka + kb, [(pa + pb, P(ta, tb)) for (pa, ta) in ca for (pb, tb) in cb]
    if E[0] == '+':
        ka, ca = pi_clauses(E[1]); kb, cb = pi_clauses(E[2])
        m = max(ka, kb)
        cl = [([Z0] + pa + [fresh() for _ in range(m - ka)], INL(ta)) for (pa, ta) in ca]
        cl += [([S(fresh())] + pb + [fresh() for _ in range(m - kb)], INR(tb)) for (pb, tb) in cb]
        return 1 + m, cl
    raise ValueError(E)
def tsize(v):
    h = v[0]
    if h == 'n':
        return v[1]
    if h in ('inl', 'inr'):
        return tsize(v[1])
    if h == 'pair':
        return max(tsize(v[1]), tsize(v[2]))
    return 0
Es = ['1', 'N', TWO, ('+', 'N', '1'), ('+', 'N', 'N'), ('x', 'N', 'N'), ('x', 'N', TWO),
      ('+', ('x', 'N', 'N'), '1'), ('x', ('+', 'N', 'N'), 'N'), ('+', ('+', 'N', '1'), ('x', TWO, 'N')),
      ('x', ('x', 'N', 'N'), 'N')]
for E in Es:
    k, cls = pi_clauses(E)
    piE = pm(Nk(k), E, [(nest(p), t) for (p, t) in cls])
    rep = shape_report(piE, B=2)
    check(all(rep.values()), f"pi_{E}: {rep}")
    for (hs, p, ts, t) in piE['stars']:
        vs = tvars(p)
        check(len(vs) == len(set(vs)), "pi linear")
    walk_ = fold(Nk(k), nest([Z0] * k), sigma_clauses(k))
    check(all(shape_report(walk_, B=2).values()), "sigma fold in B_rec")
    eE = cut_union(piE, walk_)
    rep = shape_report(eE, B=2)
    check(all(rep.values()), f"e_{E}: {rep}")
    # surjectivity onto the values with numerals <= Bv
    Bv = 2
    target = set(values(E, Bv))
    Dsum = Bv * k + 1
    steps = comb(Dsum + k, k)
    hit = set()
    for n in range(steps):
        v = run(eE, num(n))
        if tsize(v) <= Bv:
            hit.add(v)
    check(target <= hit, f"e_{E} surjective up to {Bv}")
    # <e_E, id_N> as one fold of sigma_k x s, then pi_E x id_N
    step = [(P(p, V('cnt')), P(t, S(V('cnt')))) for (p, t) in sigma_clauses(k)]
    carried = fold(('x', Nk(k), 'N'), P(nest([Z0] * k), Z0), step)
    piid = pm(('x', Nk(k), 'N'), ('x', E, 'N'), [(P(nest(p), V('cnt')), P(t, V('cnt'))) for (p, t) in cls])
    eid = cut_union(piid, carried)
    rep = shape_report(eid, B=1)
    check(all(rep.values()), f"<e_{E}, id>: {rep}")
    for n in range(min(steps, 400)):
        check(run(eid, num(n)) == P(run(eE, num(n)), num(n)), "<e, id> = pair(e n, n)")
    print(f"   E = {E}: k = {k}, |pi clauses| = {len(cls)}; e_E hits all {len(target)} values with numerals <= {Bv}"
          f" within {steps} steps; <e_E, id_N> correct")

print("== 5. Corollary D': N a PM retract of X; t_Y fixed-point free")
def retract(X, B=None):
    """(s_X, r_X) as Python functions on closed values, built from PM clauses as described by DG"""
    if X == 'N':
        return (lambda n: n), (lambda x: x)
    if X[0] == 'x':
        for side in (1, 2):
            if nvals(X[side]) is None:
                s_, r_ = retract(X[side])
                other = values(X[3 - side], 0)[0]
                if side == 1:
                    return (lambda n: P(s_(n), other)), (lambda v: r_(v[1]))
                return (lambda n: P(other, s_(n))), (lambda v: r_(v[2]))
    if X[0] == '+':
        for side, tag in ((1, 'inl'), (2, 'inr')):
            if nvals(X[side]) is None:
                s_, r_ = retract(X[side])
                return (lambda n: (tag, s_(n))), (lambda v: r_(v[1]) if v[0] == tag else num(0))
    raise ValueError(X)
for X in ['N', ('x', TWO, 'N'), ('+', '1', ('x', 'N', 'N')), ('x', ('+', 'N', 'N'), TWO)]:
    s_, r_ = retract(X)
    for n in range(40):
        check(r_(s_(num(n))) == num(n), f"r_X s_X = id on {X}")
def complement(T, c):
    """linear patterns covering V_T minus {c}, pairwise disjoint"""
    if T == '1':
        return []
    if T == 'N':
        k = c[1]
        return [num(i) for i in range(k)] + [nest_s(k + 1, fresh())]
    if T[0] == '+':
        if c[0] == 'inl':
            return [INL(p) for p in complement(T[1], c[1])] + [INR(fresh())]
        return [INL(fresh())] + [INR(p) for p in complement(T[2], c[1])]
    if T[0] == 'x':
        return [P(p, fresh()) for p in complement(T[1], c[1])] + [P(c[1], p) for p in complement(T[2], c[2])]
    raise ValueError(T)
def nest_s(j, t):
    for _ in range(j):
        t = S(t)
    return t
for Y in [TWO, ('+', TWO, '1'), 'N', ('x', 'N', TWO), ('+', ('x', 'N', 'N'), '1')]:
    vals = values(Y, 3)
    y0, y1 = vals[0], vals[1]
    pats = [y0] + complement(Y, y0)
    tY = pm(Y, Y, [(y0, y1)] + [(p, y0) for p in complement(Y, y0)])
    rep = shape_report(tY, B=3)
    check(all(rep.values()), f"t_Y on {Y}: {rep}")
    for v in vals:
        check(run(tY, v) != v, "t_Y has no fixed point")
print("   retracts r_X s_X = id on 4 types; t_Y is a PM split (disjoint, exhaustive) with no fixed point on 5 types")

print("== 6. Proposition S on richer random PM families (non-grid partitions, variable patterns, Y = N, N x N, 2)")
random.seed(7283809000)
def rand_split(T, depth):
    """a random exhaustive, pairwise disjoint family of linear patterns of sort T (independent refinements)"""
    if depth <= 0 or random.random() < 0.3:
        return [fresh()]
    if T == '1':
        return [STAR] if random.random() < 0.5 else [fresh()]
    if T == 'N':
        # split x into {0, s(x')} and refine s(x') further
        rest = rand_split('N', depth - 1)
        return [Z0] + [S(p) for p in rest]
    if T[0] == '+':
        return [INL(p) for p in rand_split(T[1], depth - 1)] + [INR(p) for p in rand_split(T[2], depth - 1)]
    if T[0] == 'x':
        # refine the first component, then refine the second independently per piece
        out = []
        for p in rand_split(T[1], depth - 1):
            for q in rand_split(T[2], depth - 1):
                out.append(P(p, q))
        return out
    raise ValueError(T)
def sort_vars(p, T, acc):
    h = p[0]
    if h == 'v':
        acc.append((p[1], T))
    elif h == 's':
        sort_vars(p[1], 'N', acc)
    elif h == 'inl':
        sort_vars(p[1], T[1], acc)
    elif h == 'inr':
        sort_vars(p[1], T[2], acc)
    elif h == 'pair':
        sort_vars(p[1], T[1], acc); sort_vars(p[2], T[2], acc)
    return acc
def rand_term(Y, env_vars):
    cands = [x for (x, T) in env_vars if T == Y]
    if Y == 'N':
        base = V(random.choice(cands)) if cands and random.random() < 0.6 else Z0
        return nest_s(random.randint(0, 3), base)
    if cands and random.random() < 0.3:
        return V(random.choice(cands))
    if Y == '1':
        return STAR
    if Y[0] == '+':
        return INL(rand_term(Y[1], env_vars)) if random.random() < 0.5 else INR(rand_term(Y[2], env_vars))
    if Y[0] == 'x':
        return P(rand_term(Y[1], env_vars), rand_term(Y[2], env_vars))
    raise ValueError(Y)
def depth_c(q):
    c = 0
    while q[0] == 's':
        c += 1; q = q[1]
    return c
E_ = ('x', 'N', 'N')
EN = ('x', E_, 'N')
trials = 0
stats = dict(const=0, inj=0, topvar=0, topvar_used=0, nongrid=0)
for Y in [TWO, 'N', ('x', 'N', 'N'), EN]:
    for trial in range(150):
        fam = rand_split(EN, 4)
        clauses = [(p, rand_term(Y, sort_vars(p, EN, []))) for p in fam]
        if len(fam) == 1 and fam[0][0] == 'v':
            stats['topvar'] += 1
            if fam[0][1] in tvars(clauses[0][1]):
                stats['topvar_used'] += 1
        firsts = {repr(p[1]) for p in fam if p[0] == 'pair'}
        seconds = {repr(p[2]) for p in fam if p[0] == 'pair'}
        if len(fam) != len(firsts) * len(seconds):
            stats['nongrid'] += 1
        ev = pm(EN, Y, clauses)
        rep = shape_report(ev, B=2)
        check(rep['S4'] and rep['exh'] and rep['S3'], f"random family is a PM split: {rep}")
        K = 1 + max([depth_c(p[2]) for (p, _) in clauses if p[0] == 'pair'] + [0])
        for pv in values(E_, 4):
            row = [run(ev, P(pv, num(n))) for n in range(K, K + 25)]
            const = all(r == row[0] for r in row)
            inj = len(set(row)) == len(row)
            check(const or inj, f"ev(p,-) on [K,oo) is constant or injective (Y={Y})")
            stats['const' if const else 'inj'] += 1
            # DG's missed arrow: y0 up to K, y1 after K
            y0, y1 = values(Y, 1)[0], values(Y, 1)[1]
            drow = [y0] + [y1] * 24
            check(row != drow, "the arrow y0..K, y1 after K is missed")
        trials += 1
print(f"   {trials} random PM families ev : (N x N) x N -> Y (tree-refined, not only grids): every row is constant"
      " or injective from K on, and misses the arrow y0 up to K, y1 after")
print(f"   coverage: rows constant {stats['const']}, injective {stats['inj']}; single whole-pair-variable families"
      f" {stats['topvar']} (output uses it: {stats['topvar_used']}); non-grid families {stats['nongrid']}")

print("== 7. Proposition F on a finite exponent: Y^m with ev(pair(y, x_j)) = y_j, transposes by pairing")
X3 = ('+', TWO, '1')
xs = values(X3, 0)
m = len(xs)
def Ym(Y, m):
    return Y if m == 1 else ('x', Y, Ym(Y, m - 1))
ycl = []
yvars = [V(f"y{j}") for j in range(m)]
for j, x in enumerate(xs):
    ycl.append((P(nest(yvars), x), yvars[j]))
EV = pm(('x', Ym('N', m), X3), 'N', ycl)
check(all(shape_report(EV, B=2).values()), "Prop F's ev is a PM split")
# g : N x X3 -> N, recursive in its first argument: g(z, x_j) = halving(z) + j via a fold-free formula
def g(z, j): return (z // 2) + j
for z in range(30):
    lam = nest([num(g(z, j)) for j in range(m)])
    for j, x in enumerate(xs):
        check(run(EV, P(lam, x)) == num(g(z, j)), "ev . (lambda g x id) = g")
print("   ev is a PM split on Y^3 x X (|X| = 3), and ev(lambda g(z), x_j) = g(z, x_j)")
print("all VDG checks passed")
