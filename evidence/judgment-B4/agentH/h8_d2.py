"""H8, the observation gate: a D2 analogue on determinate R_c arrows between par-products of the
finite types B and E, under the pole sh.

An arrow G -> D (inputs p1..pn of types tau_j, member sign +; outputs q1..qm of types tau'_k,
member sign -) is given by its key (phi, f): phi(k) is the input the output k depends on, and
f_k : tau_phi(k) -> tau'_k a function. Each key has several presentations: per input, either one
generic star (when every attached output is the identity or a constant, as a term in x) or the
full ground split (one alternative per value). Claim checked: two presentations are never
separated when their keys agree (eta-ref and ~E), and are separated in both directions by the
hub and probe tests when the keys differ (T1 form). Evidence only; bounds printed below."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, hat, show, pole_sh  # noqa: E402

VALS = {'B': ['a', 'b'], 'E': ['x', 'y', 'z']}


def R(sign, site, t):
    return ('s', sign, site, t)


def functions(t1, t2):
    vs1, vs2 = VALS[t1], VALS[t2]
    for img in itertools.product(vs2, repeat=len(vs1)):
        yield dict(zip(vs1, img))


def keys(G, D):
    for phi in itertools.product(range(len(G)), repeat=len(D)):
        for fs in itertools.product(*[list(functions(G[phi[k]], D[k])) for k in range(len(D))]):
            yield (phi, tuple(tuple(sorted(f.items())) for f in fs))


def term_of(f, tin, tout, var):
    """The function f as a term in var, if it is the identity or a constant; else None."""
    f = dict(f)
    vals = set(f.values())
    if len(vals) == 1:
        return hat(vals.pop())
    if tin == tout and all(f[v] == v for v in f):
        return var
    return None


def present(G, D, key, choice):
    """choice[j] in {'gen', 'split'}: how input j is presented ('gen' only if possible)."""
    phi, fs = key
    stars = []
    for j, tj in enumerate(G):
        outs = [k for k in range(len(D)) if phi[k] == j]
        var = V('%s_x%d' % (tj, j))
        terms = [term_of(fs[k], tj, D[k], var) for k in outs]
        if choice[j] == 'gen' and all(t is not None for t in terms):
            stars.append([R(+1, 'p%d' % j, var)] + [R(-1, 'q%d' % k, t) for k, t in zip(outs, terms)])
        else:
            for v in VALS[tj]:
                stars.append([R(+1, 'p%d' % j, hat(v))] +
                             [R(-1, 'q%d' % k, hat(dict(fs[k])[v])) for k in outs])
    return stars


def types_of(G, D):
    TY = {'p%d' % j: t for j, t in enumerate(G)}
    TY.update({'q%d' % k: t for k, t in enumerate(D)})
    return TY


def hub_probe(G, D, key, j0=None, v0=None, wrong=None):
    """The probe: one hub star holding every input leaf (one leaf per block), presenting v0 at
    p_j0 and fresh variables at the others; consumers at the outputs: f_k(v0) for the outputs of
    block j0 (or 'wrong' values), fresh variables elsewhere."""
    phi, fs = key
    hub = []
    for j, tj in enumerate(G):
        hub.append(R(-1, 'p%d' % j, hat(v0) if j == j0 else V('%s_h%d' % (tj, j))))
    T = [hub]
    for k, tk in enumerate(D):
        if phi[k] == j0:
            val = dict(fs[k])[v0] if wrong is None else wrong[k]
            T.append([R(+1, 'q%d' % k, hat(val))])
        else:
            T.append([R(+1, 'q%d' % k, V('%s_w%d' % (tk, k)))])
    return T


def double_link(G, D, k, j, j1):
    """D2's case alpha: q_k is attached to input j in one arrow and to input j1 != j in the
    other. The hub holds p_j, q_k and the input leaf of every block other than j and j1, with
    fresh variables; pendants elsewhere. It passes the arrow with q_k in block j1 (a tree) and
    fails the arrow with q_k in block j (a double link: a solvable cycle)."""
    hub = [R(-1, 'p%d' % jj, V('%s_h%d' % (t, jj))) for jj, t in enumerate(G) if jj != j1]
    hub.append(R(+1, 'q%d' % k, V('%s_w%d' % (D[k], k))))
    T = [hub] + [[R(+1, 'q%d' % kk, V('%s_v%d' % (t, kk)))] for kk, t in enumerate(D) if kk != k]
    T += [[R(-1, 'p%d' % j1, V('%s_g%d' % (G[j1], j1)))]]
    return T


def separating_tests(G, D, k1, k2):
    """Constructed tests for keys k1 != k2: (pass k1, fail k2) candidates."""
    out = []
    phi1, f1 = k1
    phi2, f2 = k2
    for k in range(len(D)):
        if phi1[k] != phi2[k]:
            out.append(double_link(G, D, k, phi2[k], phi1[k]))   # passes k1, fails k2
    for j, tj in enumerate(G):
        for v in VALS[tj]:
            out.append(hub_probe(G, D, k1, j, v))
    return out


random.seed(2026)
shapes = [(('B',), ('B',)), (('E',), ('B',)), (('B',), ('E',)), (('B', 'B'), ('B',)),
          (('B',), ('B', 'B')), (('E',), ('B', 'E')), (('B', 'E'), ('E', 'B'))]
stats = dict(pairs_same=0, sep_same=0, pairs_diff=0, t0_fail=0, t1_fail=0, rnd=0, rnd_sep_same=0)
for G, D in shapes:
    TY = types_of(G, D)
    ks = list(keys(G, D))
    sample = ks if len(ks) <= 40 else random.sample(ks, 40)
    # random typed tests for the soundness direction
    rays = [R(-1, 'p%d' % j, t) for j, tj in enumerate(G) for t in [hat(v) for v in VALS[tj]] + [V(tj + '_u')]] + \
           [R(+1, 'q%d' % k, t) for k, tk in enumerate(D) for t in [hat(v) for v in VALS[tk]] + [V(tk + '_w')]]
    rtests = []
    for _ in range(60):
        n = random.randint(1, 3)
        T = []
        for _ in range(n):
            T.append(random.sample(rays, random.randint(1, 2)))
        rtests.append(T)
    for key in sample:
        pres = [rc.Mem(present(G, D, key, ch)) for ch in itertools.product(['gen', 'split'], repeat=len(G))]
        pres = list({repr(rc.canon_E(p)): p for p in pres}.values())
        for P1, P2 in itertools.combinations(pres, 2):
            stats['pairs_same'] += 1
            for T in rtests + separating_tests(G, D, key, key):
                stats['rnd'] += 1
                if pole_sh(P1 + T, TY) != pole_sh(P2 + T, TY):
                    stats['sep_same'] += 1
                    print('  SEPARATED SAME KEY', G, D, show(P1), '|', show(P2), '|', show(T))
    for k1, k2 in itertools.combinations(sample, 2):
        if random.random() > 0.35:
            continue
        stats['pairs_diff'] += 1
        A = rc.Mem(present(G, D, k1, ['split'] * len(G)))
        Bp = rc.Mem(present(G, D, k2, ['split'] * len(G)))
        fwd = any(pole_sh(A + T, TY) and not pole_sh(Bp + T, TY) for T in separating_tests(G, D, k1, k2))
        bwd = any(pole_sh(Bp + T, TY) and not pole_sh(A + T, TY) for T in separating_tests(G, D, k2, k1))
        if not (fwd or bwd):
            stats['t0_fail'] += 1
            print('  NOT SEPARATED', G, D, k1, k2)
        elif not (fwd and bwd):
            stats['t1_fail'] += 1
            print('  ONE DIRECTION ONLY', G, D, k1, k2)
print('shapes:', shapes)
print('same key, different presentations: %d pairs, %d tests run, %d separations'
      % (stats['pairs_same'], stats['rnd'], stats['sep_same']))
print('different keys: %d pairs; not separated by the constructed tests: %d; one direction only: %d'
      % (stats['pairs_diff'], stats['t0_fail'], stats['t1_fail']))

print()
print('== the two named cases ==')
TY = {'p0': 'B', 'q0': 'E'}
X1 = rc.Mem([[R(-1, 'q0', hat('x'))]])
Y1 = rc.Mem([[R(-1, 'q0', hat('y'))]])
T = [[R(+1, 'q0', hat('x'))]]
print("points x^ and y^ of E against [+q0(x^)]:", pole_sh(X1 + T, {'q0': 'E'}), pole_sh(Y1 + T, {'q0': 'E'}))
T = [[R(+1, 'q0', hat('y'))]]
print("points x^ and y^ of E against [+q0(y^)]:", pole_sh(X1 + T, {'q0': 'E'}), pole_sh(Y1 + T, {'q0': 'E'}))
s1 = rc.Mem([[R(+1, 'p0', hat('a')), R(-1, 'q0', hat('x'))], [R(+1, 'p0', hat('b')), R(-1, 'q0', hat('z'))]])
s2 = rc.Mem([[R(+1, 'p0', hat('a')), R(-1, 'q0', hat('y'))], [R(+1, 'p0', hat('b')), R(-1, 'q0', hat('z'))]])
for val in ['x', 'y']:
    T = [[R(-1, 'p0', hat('a'))], [R(+1, 'q0', hat(val))]]
    print('sections sigma1, sigma2 against %s:' % show(T), pole_sh(s1 + T, TY), pole_sh(s2 + T, TY))
