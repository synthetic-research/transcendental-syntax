# vj_pullbacks.py -- comprehension for p and pred (J3.2-J3.4, J4.2), the pullback criterion in
# C_c^fin (J1.8(e)), and the coordinator's reading of M_c^fin.  Model: vjlib.  Bounds printed.
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vjlib import *

random.seed(20261127)

def nm(G):
    names = {1: 'U', 2: 'B', 3: 'E'}
    return ' par '.join(names.get(A[1], 'P%d' % A[1]) if isF(A) else 'N' for A in G)

def universal(P, a, b, s, q, Delta, X, stages, bounds, formula=None):
    """Cones (tau, u) from each stage: tau: Theta -> Delta, u: Theta -> X, s o tau = q o u.
       Count mediators m: Theta -> P (bounded enumeration) with a o m = tau, b o m = u.
       If formula is given, also build the mediator by formula and check it exactly."""
    st = {'cones': 0, 'unique': 0, 'none': 0, 'many': 0, 'formula_ok': 0, 'formula_bad': 0}
    for Th in stages:
        idx = {}
        for m in homs(Th, P, **bounds):
            key = (comp(a, m), comp(b, m))
            idx[key] = idx.get(key, 0) + 1
        taus = homs(Th, Delta, **bounds)
        us = homs(Th, X, **bounds)
        qu = {}
        for u in us:
            qu.setdefault(comp(q, u), []).append(u)
        for t in taus:
            for u in qu.get(comp(s, t), []):
                st['cones'] += 1
                c = idx.get((t, u), 0)
                st['unique' if c == 1 else ('none' if c == 0 else 'many')] += 1
                if formula is not None:
                    m = formula(Th, t, u)
                    if comp(a, m) == t and comp(b, m) == u:
                        st['formula_ok'] += 1
                    else:
                        st['formula_bad'] += 1
    return st

# ---------------------------------------------------------------- J3.2 finite leaf
print('== (1) J3.2: pullback of p along sigma attached to a finite leaf l: Delta with l replaced by T, |T| = n_sigma')
def pb_finite(Delta, s):
    l = s[0][0]; sl = s[1][0]
    Pset = [(d, e) for d in range(Delta[l][1]) for e in range(3) if ev(sl, d) == ev(P_MAP, e)]
    n = len(Pset)
    P = tuple(Fn(n) if i == l else Delta[i] for i in range(len(Delta)))
    a = (tuple(range(len(Delta))), tuple(('fun', tuple(d for d, e in Pset)) if i == l else ident(Delta[i]) for i in range(len(Delta))))
    b = ((l,), (('fun', tuple(e for d, e in Pset)),))
    return P, a, b, Pset
stages_fin = [(U,), (B,), (E,), (U, U), (U, B), (B, B)]
stages_N = [(N,), (U, N)]
tot = {'sigma': 0, 'commute': 0, 'universal': 0}
for Delta in [(U,), (B,), (E,), (B, B), (B, U), (U, B), (B, N)]:
    for s in homs(Delta, (B,)):
        if not isF(Delta[s[0][0]]):
            continue
        P, a, b, Pset = pb_finite(Delta, s)
        tot['sigma'] += 1
        ok_comm = comp(s, a) == comp(p_arr, b)
        tot['commute'] += ok_comm
        st = universal(P, a, b, s, p_arr, Delta, (E,), stages_fin + stages_N, dict(K=2, V=2, D=2))
        good = ok_comm and st['none'] == 0 and st['many'] == 0
        tot['universal'] += good
        print('  Delta=%-8s sigma=%s@%d n_sigma=%d P=%-9s commutes=%s %s' % (
            nm(Delta), ''.join('ab'[ev(s[1][0], d)] for d in range(Delta[s[0][0]][1])), s[0][0], len(Pset), nm(P), ok_comm, st))
print('  totals: %s  (test stages U,B,E,UparU,UparB,BparB,N,UparN; N-maps depth<=2)' % tot)

print('== (2) J3.2 with supply {U,B,E}: sigma = const a: B -> B has no pullback among <=2-leaf objects')
sup = [U, B, E]
cands = [(A,) for A in sup] + [(A, C) for A in sup for C in sup]
s_ca = ((0,), (('fun', (0, 0)),))
ncomm = 0; nuniv = 0
for P in cands:
    As = homs(P, (B,)); Bs = homs(P, (E,))
    for a in As:
        sa = comp(s_ca, a)
        for b in Bs:
            if sa != comp(p_arr, b):
                continue
            ncomm += 1
            st = universal(P, a, b, s_ca, p_arr, (B,), (E,), [(U,), (B,), (U, U), (B, B)], {})
            if st['none'] == 0 and st['many'] == 0:
                nuniv += 1
print('  commuting candidate squares: %d; universal at stages U, B, UparU, BparB: %d' % (ncomm, nuniv))

# ---------------------------------------------------------------- J3.3 stage N
print('== (3) J3.3: sigma: N -> B eventually b; total space N via beta')
def pb_N_p(s):
    k = s[1]; assert s[3] == ('c', 1)
    F0 = [(n, e) for n in range(k) for e in range(3) if ev(s, n) == ev(P_MAP, e)]
    h = len(F0)
    a = mk_pat(h, tuple(n for n, e in F0), ('s', k - h))
    b = mk_pat(h, tuple(e for n, e in F0), ('c', 2))
    inv = {pe: i for i, pe in enumerate(F0)}
    def binv(n, e):
        if n < k:
            return inv[(n, e)]
        assert e == 2
        return h + n - k
    return a, b, binv, k, h
def mediator_N_p(binv, k, h):
    def f(Th, t, u):
        j = t[0][0]; assert u[0][0] == j
        tj, uj = t[1][0], u[1][0]
        if isF(Th[j]):
            m = ('fun', tuple(binv(ev(tj, d), ev(uj, d)) for d in range(Th[j][1])))
        else:
            K = max(depth(tj), depth(uj))
            if tj[3][0] == 'c':
                m = mk_pat(K, tuple(binv(ev(tj, q), ev(uj, q)) for q in range(K)), ('c', binv(tj[3][1], uj[3][1])))
            else:
                d = tj[3][1]; K = max(K, k - d, 0)
                m = mk_pat(K, tuple(binv(ev(tj, q), ev(uj, q)) for q in range(K)), ('s', d + h - k))
        return ((j,), (m,))
    return f
sigs = {'iz': mk_pat(1, (0,), ('c', 1)), 'const b': mk_pat(0, (), ('c', 1)),
        '0->a,1->b,2->a,s^3->b': mk_pat(3, (0, 1, 0), ('c', 1)),
        '0->b,1->a,s^2->b': mk_pat(2, (1, 0), ('c', 1)),
        'a,a,a,b,a,s^5->b': mk_pat(5, (0, 0, 0, 1, 0), ('c', 1))}
stagesN3 = [(U,), (B,), (E,), (N,), (U, N), (N, N)]
for name, s in sigs.items():
    a, b, binv, k, h = pb_N_p(s)
    sa = ((0,), (s,))
    A = ((0,), (a,)); Bl = ((0,), (b,))
    comm = comp(sa, A) == comp(p_arr, Bl)
    st = universal((N,), A, Bl, sa, p_arr, (N,), (E,), stagesN3, dict(K=2, V=3, D=3), formula=mediator_N_p(binv, k, h))
    print('  sigma=%-22s legs a=%s b=%s commutes=%s %s' % (name, show1(a), show1(b), comm, st))
print('  (cones from U,B,E,N,UparN,NparN with N-maps depth<=2, values<=3, shifts<=3; formula mediators unbounded)')
print('  J\'s "is zero?" legs: a = [0->0, 1->0, n>=2 -> n-1], b = [0->x, 1->y, n>=2 -> z]:',
      show1(pb_N_p(sigs['iz'])[0]), show1(pb_N_p(sigs['iz'])[1]))

print('== (4) J3.3 "only if": sigma eventually a; no single-leaf candidate (bounded search)')
# finite candidates: cones from U are infinite (hand).  N candidates: legs a: N -> N, b: N -> E;
# the cone map at stage U, q |-> (a(q), b(q)), must be a bijection onto P_sigma.
for name, s in {'const a': mk_pat(0, (), ('c', 0)), '0->b, s(x)->a': mk_pat(1, (1,), ('c', 0))}.items():
    A_all = maps1(N, N, K=3, V=4, D=3); B_all = maps1(N, E, K=3)
    ncomm = 0; nbij = 0
    W = 60
    target = set((n, e) for n in range(4) for e in range(3) if ev(s, n) == ev(P_MAP, e))
    for a in A_all:
        sa = comp1(s, a)
        for b in B_all:
            if sa != comp1(P_MAP, b):
                continue
            ncomm += 1
            img = [(ev(a, q), ev(b, q)) for q in range(W)]
            if len(set(img)) == W and target <= set(img):
                nbij += 1
    print('  sigma=%-14s commuting leg pairs (depth<=3, values<=4, shifts<=3): %d; injective on [0,60) and onto P_sigma restricted to n<=3: %d' % (name, ncomm, nbij))

# ---------------------------------------------------------------- J4.2 pred
print('== (5) J4.2: pullback of pred along sigma: N -> N with finitely many zeros; total space N')
def pb_N_pred(s):
    # zeros of s: finite; M0 beyond all zeros and beyond s's depth
    k = s[1]
    if s[3] == ('c', 0):
        raise ValueError('infinitely many zeros')
    M0 = k
    if s[3][0] == 's':
        M0 = max(M0, -s[3][1] + 1)  # n + d >= 1
    Z = [m for m in range(M0) if ev(s, m) == 0]
    lst = []
    for m in range(M0):
        if ev(s, m) == 0:
            lst += [(m, 0), (m, 1)]
        else:
            lst.append((m, ev(s, m) + 1))
    H = len(lst)
    z = len(Z)
    a = mk_pat(H, tuple(m for m, n in lst), ('s', -z))
    if s[3][0] == 'c':
        bt = ('c', s[3][1] + 1)
    else:
        bt = ('s', s[3][1] + 1 - z)
    b = mk_pat(H, tuple(n for m, n in lst), bt)
    def binv(m, n):
        before = m + sum(1 for x in Z if x < m)
        return before + (1 if (ev(s, m) == 0 and n == 1) else 0)
    return a, b, binv, z, M0
def mediator_N_pred(binv, z, M0):
    def f(Th, t, u):
        j = t[0][0]; assert u[0][0] == j
        tj, uj = t[1][0], u[1][0]
        if isF(Th[j]):
            m = ('fun', tuple(binv(ev(tj, d), ev(uj, d)) for d in range(Th[j][1])))
        else:
            K = max(depth(tj), depth(uj))
            if tj[3][0] == 'c':
                m = mk_pat(K, tuple(binv(ev(tj, q), ev(uj, q)) for q in range(K)), ('c', binv(tj[3][1], uj[3][1])))
            else:
                d = tj[3][1]; K = max(K, M0 - d, 0)
                m = mk_pat(K, tuple(binv(ev(tj, q), ev(uj, q)) for q in range(K)), ('s', d + z))
        return ((j,), (m,))
    return f
sigsP = {'id': ident(N), 's': SUCC, 'pred': PRED, 'const 1': mk_pat(0, (), ('c', 1)),
         '0->1,1->0,s^2->s(x)': mk_pat(2, (1, 0), ('s', -1)), 's o pred': comp1(SUCC, PRED),
         '0->0,1->3,2->0,n->n-2': mk_pat(3, (0, 3, 0), ('s', -2))}
stagesP = [(U,), (B,), (N,), (U, N)]
fto_bad = 0
for name, s in sigsP.items():
    a, b, binv, z, M0 = pb_N_pred(s)
    sa = ((0,), (s,)); A = ((0,), (a,)); Bl = ((0,), (b,))
    comm = comp(sa, A) == comp(pred_arr, Bl)
    st = universal((N,), A, Bl, sa, pred_arr, (N,), (N,), stagesP, dict(K=2, V=4, D=3), formula=mediator_N_pred(binv, z, M0))
    legs_fto = finite_to_one1(a) and finite_to_one1(b)
    print('  sigma=%-22s a=%s b=%s commutes=%s legs finite-to-one=%s (sigma fto=%s) %s' % (
        name, show1(a), show1(b), comm, legs_fto, finite_to_one1(s), st))
    if finite_to_one1(s) and not legs_fto:
        fto_bad += 1
print('  (cones from U,B,N,UparN with N-maps depth<=2, values<=4, shifts<=3; formula mediators unbounded)')

print('== (6) J3.4: the finite-to-one subcategory C_fto')
objs = [(U,), (B,), (E,), (N,), (U, N), (N, B), (N, N), (B, E)]
H = {}
for G in objs:
    for D in objs:
        H[(G, D)] = homs(G, D, K=1, V=2, D=1)
tested = 0; closed_bad = 0
for _ in range(40000):
    G, D, T = random.choice(objs), random.choice(objs), random.choice(objs)
    f = random.choice(H[(G, D)]); g = random.choice(H[(D, T)])
    if finite_to_one(f) and finite_to_one(g):
        tested += 1
        if not finite_to_one(comp(g, f)):
            closed_bad += 1
print('  closure under composition: %d random composable fto pairs (objects %s; N-maps depth<=1), failures %d' % (tested, [nm(o) for o in objs], closed_bad))
contains = all(finite_to_one(idarrow(G)) for G in objs)
contains &= all(finite_to_one(proj(G, i)) for G in objs for i in range(len(G)))
contains &= all(finite_to_one(pair(idarrow(G), idarrow(G))) for G in objs)
print('  identities, projections and delta = <id, id> are fto: %s' % contains)
nfto_NB = sum(1 for f in homs((N,), (B,), K=3) if finite_to_one(f))
print('  fto arrows N -> B (depth<=3): %d of %d' % (nfto_NB, len(homs((N,), (B,), K=3))))
nfto_NN = [f for f in homs((N,), (N,), K=2, V=3, D=2) if finite_to_one(f)]
print('  fto arrows N -> N (depth<=2): %d, all with finitely many zeros: %s' % (
    len(nfto_NN), all(f[1][0][3][0] == 's' for f in nfto_NN)))
# pullbacks along fto sigma: legs and mediators of fto cones are fto
bad_legs = 0; bad_med = 0; ncone = 0
for Delta in [(B,), (E,), (B, N), (N, B)]:
    for s in homs(Delta, (B,), K=1):
        if not finite_to_one(s):
            continue
        P, a, b, Pset = pb_finite(Delta, s)
        if not (finite_to_one(a) and finite_to_one(b)):
            bad_legs += 1
        for Th in [(U,), (B,), (N,), (U, N), (N, N)]:
            idx = {}
            for m in homs(Th, P, K=1, V=2, D=1):
                idx.setdefault((comp(a, m), comp(b, m)), []).append(m)
            for t in homs(Th, Delta, K=1, V=2, D=1):
                if not finite_to_one(t):
                    continue
                for u in homs(Th, (E,), K=1):
                    if comp(s, t) == comp(p_arr, u):
                        if not finite_to_one(u):
                            bad_med += 1   # a section over an fto sigma o tau must itself be fto
                        ncone += 1
                        ms = idx.get((t, u), [])
                        if len(ms) != 1 or not finite_to_one(ms[0]):
                            bad_med += 1
print('  p along fto sigma (Delta in B, E, BparN, NparB): legs not fto: %d; fto cones %d, bad mediators/sections %d' % (bad_legs, ncone, bad_med))
print('  pred along fto sigma: legs not fto in (5): %d' % fto_bad)

# ---------------------------------------------------------------- J1.8(e) criterion in C_c^fin
print('== (7) J1.8(e): pullback of f: A -> Bo along g: C -> Bo in C_c^fin; criterion by components of the attachment graph')
def pb_general(A, C, f, g):
    nA = len(A); nC = len(C)
    parent = list(range(nA + nC))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for k in range(len(f[0])):
        x, y = find(f[0][k]), find(nA + g[0][k])
        parent[x] = y
    comps = {}
    for v in range(nA + nC):
        comps.setdefault(find(v), []).append(v)
    comps = list(comps.values())
    Ls = []
    for K in comps:
        Ks = sorted(K)
        doms = [range(A[v][1]) if v < nA else range(C[v - nA][1]) for v in Ks]
        sols = []
        for asg in itertools.product(*doms):
            val = dict(zip(Ks, asg))
            ok = True
            for k in range(len(f[0])):
                va = f[0][k]; vc = nA + g[0][k]
                if va in val:
                    if ev(f[1][k], val[va]) != ev(g[1][k], val[vc]):
                        ok = False; break
            if ok:
                sols.append(asg)
        Ls.append((Ks, sols))
    return Ls
def build_P(A, C, Ls):
    P = tuple(Fn(len(sols)) for Ks, sols in Ls)
    xphi = [None] * len(A); xc = [None] * len(A); yphi = [None] * len(C); yc = [None] * len(C)
    for li, (Ks, sols) in enumerate(Ls):
        for pos, v in enumerate(Ks):
            fun = ('fun', tuple(sol[pos] for sol in sols))
            if v < len(A):
                xphi[v] = li; xc[v] = fun
            else:
                yphi[v - len(A)] = li; yc[v - len(A)] = fun
    return P, (tuple(xphi), tuple(xc)), (tuple(yphi), tuple(yc))
fin_objs = [(U,), (B,), (E,), (U, B), (B, B), (B, E)]
nex = 0; nnone = 0; bad = 0; nsamples = 0
tstages = [(U,), (B,), (U, U), (U, B), (B, B), (N,)]
for _ in range(220):
    A = random.choice(fin_objs); C = random.choice(fin_objs); Bo = random.choice([(U,), (B,), (U, B), (B, B), (E,)])
    f = random.choice(homs(A, Bo)); g = random.choice(homs(C, Bo))
    nsamples += 1
    Ls = pb_general(A, C, f, g)
    if all(len(sols) > 0 for Ks, sols in Ls):
        nex += 1
        P, x, y = build_P(A, C, Ls)
        if comp(f, x) != comp(g, y):
            bad += 1; continue
        st = universal(P, x, y, f, g, A, C, tstages, dict(K=1, V=2, D=1))
        if st['none'] or st['many']:
            bad += 1
        # Phi(P) has the size of the FinSet pullback
        fs = 0
        for pa in itertools.product(*[range(X[1]) for X in A]):
            for pc in itertools.product(*[range(X[1]) for X in C]):
                if all(ev(f[1][k], pa[f[0][k]]) == ev(g[1][k], pc[g[0][k]]) for k in range(len(f[0]))):
                    fs += 1
        sz = 1
        for X in P: sz *= X[1]
        if sz != fs:
            bad += 1
    else:
        nnone += 1
        # no cones at all from the test stages
        for Th in [(U,), (B,), (U, U), (N,)]:
            for t in homs(Th, A, K=1):
                ft = comp(f, t)
                for u in homs(Th, C, K=1):
                    if comp(g, u) == ft:
                        bad += 1
print('  %d random cospans over %s: %d with all L_K nonempty (universal, Phi = FinSet pullback), %d with an empty L_K (no cones); failures %d'
      % (nsamples, [nm(o) for o in fin_objs], nex, nnone, bad))
print('  (test stages U, B, UparU, UparB, BparB, N with N-maps depth<=1)')

# ---------------------------------------------------------------- the coordinator's reading
print('== (8) the coordinator\'s reading: M_c^fin inside M_c and C_c')
P4 = Fn(4); pi1 = ('fun', (0, 0, 1, 1)); pi2 = ('fun', (0, 1, 0, 1))
# P4 with (pi1, pi2) is a product of B and B in M_c: single-leaf cones from U, B, E, P4, N
bad = 0; nc = 0
for Th in [(U,), (B,), (E,), (P4,), (N,)]:
    for x in homs(Th, (B,), K=3):
        for y in homs(Th, (B,), K=3):
            nc += 1
            ms = [m for m in homs(Th, (P4,), K=3) if comp(((0,), (pi1,)), m) == x and comp(((0,), (pi2,)), m) == y]
            if len(ms) != 1:
                bad += 1
print('  P4 with (pi1, pi2) as a product of B, B in M_c: %d cones from U, B, E, P4, N (depth<=3), failures %d' % (nc, bad))
# in C_c: cones from two-leaf stages
nc = 0; nomed = 0
for Th in [(B, B), (U, U), (U, B)]:
    for x in homs(Th, (B,)):
        for y in homs(Th, (B,)):
            nc += 1
            ms = [m for m in homs(Th, (P4,)) if comp(((0,), (pi1,)), m) == x and comp(((0,), (pi2,)), m) == y]
            if len(ms) != 1:
                nomed += 1
print('  the same in C_c: %d cones from BparB, UparU, UparB; cones without a unique mediator: %d' % (nc, nomed))
x = proj((B, B), 0); y = proj((B, B), 1)
print('  e.g. the cone (pi_1, pi_2) from B par B has %d mediators into P4' % sum(
    1 for m in homs((B, B), (P4,)) if comp(((0,), (pi1,)), m) == x and comp(((0,), (pi2,)), m) == y))
print('  U is terminal in M_c (one arrow from U, B, E, P4, N): %s; |Hom(U par U, U)| = %d in C_c' % (
    all(len(homs((X,), (U,), K=3)) == 1 for X in [U, B, E, P4, N]), len(homs((U, U), (U,)))))
# single-leaf pullbacks of M_c^fin are pullbacks in C_c, also against N and two-leaf stages
bad = 0; nsp = 0
pool = []
for A in [U, B, E, P4]:
    for C in [U, B, E]:
        for Bo in [U, B, E]:
            for f in homs((A,), (Bo,)):
                for g in homs((C,), (Bo,)):
                    pool.append((A, C, f, g))
for A, C, f, g in random.sample(pool, 150):
    Ls = pb_general((A,), (C,), f, g)
    if not all(len(s) for K, s in Ls):
        continue
    nsp += 1
    P, xx, yy = build_P((A,), (C,), Ls)
    st = universal(P, xx, yy, f, g, (A,), (C,), [(U,), (B,), (U, U), (U, B), (N,), (U, N)], dict(K=1, V=2, D=1))
    if st['none'] or st['many'] or len(P) != 1:
        bad += 1
print('  %d sampled nonempty single-leaf pullbacks in M_c^fin, tested against U, B, UparU, UparB, N, UparN: single leaf and universal in C_c, failures %d' % (nsp, bad))
