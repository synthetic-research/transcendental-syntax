"""Agent E, task E1: pullbacks in C ~ Fam_x(M) (nonempty families), by the attachment graph and
most general unifiers. Evidence only; the theorems are proved by hand in the report.

Model (agent K's Theorem K3, with agent D's Theorem D4 for the objects):
  objects  = nonempty lists of sorts (indices) i; sort i has index term IDX[i];
  arrows   = for each output k a pair (j, t): the input leaf j it is attached to, and a term t in
             the one variable x with t in M(dom[j], cod[k]);
  M(e, i)  = {x | e = i} u {IDX[i] . b(x) : b any term in x, ground allowed};
  g o f    = substitution, attachments composed.

Checks:
  V1  for random cospans f: A -> B <- C : g, the cones from one-leaf objects (e), enumerated in a
      bounded pool, are exactly the theta[tau] predicted by the componentwise mgu analysis:
      'nocone' gives none; otherwise every cone is theta[tau] with tau in prod_{w in W_K} M(e, i_w),
      and every such theta[tau] (within the pool) is a cone.
  V2  the classification of stable display maps: for each p: E -> B in a bounded family, the
      proof's sigma (steps 1-3) makes the criterion fail exactly when p is not a projection up to
      a permutation; for projections, random sigma always give a pullback with object Delta + A.
  V3  the unary lemma: every mgu value theta(w) has at most one variable.
"""
import itertools
import random
import sys
import time

V = lambda n: ('v', n)
l_ = ('f', 'l', ())
r_ = ('f', 'r', ())
g_ = ('f', 'g', ())
dot = lambda a, b: ('f', '.', (a, b))
h_ = lambda a: ('f', 'h', (a,))
IDX = {0: r_, 1: dot(l_, r_)}
SORTS = [0, 1]
X = V('x')


def subst(t, m):
    if t[0] == 'v':
        return m.get(t[1], t)
    return ('f', t[1], tuple(subst(a, m) for a in t[2]))


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == 'v':
        acc.add(t[1])
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def walk(t, s):
    while t[0] == 'v' and t[1] in s:
        t = s[t[1]]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t[1] == x
    return any(occurs(x, a, s) for a in t[2])


def resolve(t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, s) for a in t[2]))


def unify(eqs):
    """Robinson unification with occurs check; returns an idempotent mgu (dict) or None."""
    s = {}
    todo = list(eqs)
    while todo:
        a, b = todo.pop()
        a, b = walk(a, s), walk(b, s)
        if a[0] == 'v' and b[0] == 'v' and a[1] == b[1]:
            continue
        if a[0] == 'v':
            if occurs(a[1], b, s):
                return None
            s[a[1]] = b
        elif b[0] == 'v':
            if occurs(b[1], a, s):
                return None
            s[b[1]] = a
        else:
            if a[1] != b[1] or len(a[2]) != len(b[2]):
                return None
            todo.extend(zip(a[2], b[2]))
    return {k: resolve(V(k), s) for k in s}


def in_M(t, e, i):
    """t (a term in x) is in M(e, i)."""
    if not tvars(t) <= {'x'}:
        return False
    if t[0] == 'v':
        return e == i
    return t[1] == '.' and t[2][0] == IDX[i]


class Arr:
    def __init__(self, dom, cod, outs):
        self.dom, self.cod, self.outs = list(dom), list(cod), [tuple(o) for o in outs]
        assert len(self.outs) == len(self.cod)
        for k, (j, t) in enumerate(self.outs):
            assert 0 <= j < len(self.dom), (dom, cod, outs)
            assert in_M(t, self.dom[j], self.cod[k]), ('ill-typed', dom, cod, outs, k)

    def key(self):
        return (tuple(self.dom), tuple(self.cod), tuple(self.outs))

    def __eq__(self, other):
        return self.key() == other.key()

    def __hash__(self):
        return hash(self.key())

    def __repr__(self):
        return 'Arr(%s->%s: %s)' % (self.dom, self.cod, ', '.join('%d:%s' % (j, show(t)) for j, t in self.outs))


def compose(g, f):
    """g o f."""
    assert g.dom == f.cod
    outs = []
    for (j, s) in g.outs:
        jf, t = f.outs[j]
        outs.append((jf, subst(s, {'x': t})))
    return Arr(f.dom, g.cod, outs)


def show(t):
    if t[0] == 'v':
        return str(t[1]) if not isinstance(t[1], tuple) else '%s%d' % t[1]
    if not t[2]:
        return t[1]
    if t[1] == '.':
        return '(%s.%s)' % (show(t[2][0]), show(t[2][1]))
    return '%s(%s)' % (t[1], ','.join(show(a) for a in t[2]))


# ---------------- the criterion ----------------

def analyse(f, g):
    """Componentwise analysis of the cospan f: A -> B <- C: g. Returns (verdict, comps) with
    verdict in {'pullback', 'nocone', 'nonrep'}; each comp is a dict with its vertices, mgu theta,
    free variables W and status in {'ok', 'nocone', 'point', 'multi'}."""
    assert f.cod == g.cod
    sort = {}
    for j, a in enumerate(f.dom):
        sort[('A', j)] = a
    for l, c in enumerate(g.dom):
        sort[('C', l)] = c
    par = {v: v for v in sort}

    def find(v):
        while par[v] != v:
            par[v] = par[par[v]]
            v = par[v]
        return v
    edges = []
    for k in range(len(f.cod)):
        (j, t), (l, s) = f.outs[k], g.outs[k]
        a, c = ('A', j), ('C', l)
        par[find(a)] = find(c)
        edges.append((a, c, subst(t, {'x': V(a)}), subst(s, {'x': V(c)})))
    groups = {}
    for v in sort:
        groups.setdefault(find(v), []).append(v)
    comps = []
    for vs in groups.values():
        vset = set(vs)
        eqs = [(lt, rt) for a, c, lt, rt in edges if a in vset]
        th = unify(eqs)
        comp = dict(vertices=sorted(vs), theta=th, W=None, status=None, unary_ok=True)
        if th is None:
            comp['status'] = 'nocone'
            comps.append(comp)
            continue
        W = [v for v in vs if v not in th]
        comp['W'] = sorted(W)
        typed = True
        for v in vs:
            tv = th.get(v, V(v))
            fv = tvars(tv)
            if len(fv) > 1:
                comp['unary_ok'] = False
            if tv[0] == 'v':
                if sort[tv[1]] != sort[v]:
                    typed = False
            elif not (tv[1] == '.' and tv[2][0] == IDX[sort[v]]):
                typed = False
        if not typed:
            comp['status'] = 'nocone'
        elif len(W) == 0:
            comp['status'] = 'point'
        elif len(W) == 1:
            comp['status'] = 'ok'
        else:
            comp['status'] = 'multi'
        comps.append(comp)
    sts = [c['status'] for c in comps]
    if 'nocone' in sts:
        verdict = 'nocone'
    elif all(s == 'ok' for s in sts):
        verdict = 'pullback'
    else:
        verdict = 'nonrep'
    return verdict, comps, sort


# ---------------- pools ----------------

B_POOL = [X, l_, r_, h_(X), h_(l_)] + [dot(a, b) for a in (X, l_, r_) for b in (X, l_, r_)] + \
    [dot(IDX[0], X), dot(IDX[1], X)]


def M_list(e, i):
    out = [X] if e == i else []
    out += [dot(IDX[i], b) for b in B_POOL]
    return out


GEN_B = [X, l_, h_(X), dot(X, X), dot(X, l_), dot(l_, X), dot(IDX[0], X), dot(IDX[1], X),
         dot(X, dot(IDX[0], l_)), dot(dot(IDX[0], l_), X), dot(IDX[0], l_), dot(IDX[1], l_)]


def gen_terms(e, i):
    out = [X] if e == i else []
    out += [dot(IDX[i], b) for b in GEN_B]
    return out


def rand_arrow(rng, dom, cod):
    outs = []
    for k, b in enumerate(cod):
        j = rng.randrange(len(dom))
        outs.append((j, rng.choice(gen_terms(dom[j], b))))
    return Arr(dom, cod, outs)


def rand_cospan(rng, A, C, B):
    """f: A -> B and g: C -> B with g's terms biased towards unifying with f's."""
    fo, go = [], []
    for k, b in enumerate(B):
        j = rng.randrange(len(A))
        t = rng.choice(gen_terms(A[j], b))
        fo.append((j, t))
        l = rng.randrange(len(C))
        c = C[l]
        cands = [s for s in gen_terms(c, b)]
        biased = []
        if in_M(t, c, b):
            biased += [t] * 3                                  # the same term
        if c == b:
            biased += [X] * 2                                  # the identity
        biased += [dot(IDX[b], X)] * 2                         # the generic typed term
        inst = subst(t, {'x': dot(IDX[A[j]], l_)})             # a constant in f's image
        biased += [inst] * 2
        if tvars(t):
            biased.append(subst(t, {'x': dot(IDX[A[j]], X)}))  # an instance of t, non-ground
        s = rng.choice(biased + cands)
        go.append((l, s))
    return Arr(A, B, fo), Arr(C, B, go)


# ---------------- V1: cones from one-leaf objects ----------------

def cones_from(e, f, g):
    """All cones (u, v) from (e) with every value in the bounded pool."""
    found = set()
    Us = [M_list(e, a) for a in f.dom]
    Vs = [M_list(e, c) for c in g.dom]
    fu_map = {}
    for us in itertools.product(*Us):
        u = Arr([e], f.dom, [(0, t) for t in us])
        fu_map.setdefault(compose(f, u).key(), []).append(us)
    for vs in itertools.product(*Vs):
        v = Arr([e], g.dom, [(0, t) for t in vs])
        for us in fu_map.get(compose(g, v).key(), []):
            found.add((us, vs))
    return found


def check_V1(rng, ncases):
    stats = dict(cases=0, verdict={}, comp_status={}, cones=0, mismatch=0, missing=0, unary_bad=0)
    for _ in range(ncases):
        na, nc, nb = rng.choice([1, 2]), rng.choice([1, 2]), rng.choice([1, 2])
        A = [rng.choice(SORTS) for _ in range(na)]
        C = [rng.choice(SORTS) for _ in range(nc)]
        B = [rng.choice(SORTS) for _ in range(nb)]
        f, g = rand_cospan(rng, A, C, B)
        verdict, comps, sort = analyse(f, g)
        stats['cases'] += 1
        stats['verdict'][verdict] = stats['verdict'].get(verdict, 0) + 1
        for c in comps:
            stats['comp_status'][c['status']] = stats['comp_status'].get(c['status'], 0) + 1
            if not c['unary_ok']:
                stats['unary_bad'] += 1
        for e in SORTS:
            cones = cones_from(e, f, g)
            stats['cones'] += len(cones)
            if verdict == 'nocone':
                if cones:
                    stats['mismatch'] += 1
                    print('MISMATCH nocone but cones:', f, g, e, list(cones)[:2])
                continue
            # every enumerated cone is theta[tau], tau in prod M(e, i_w)
            for us, vs in cones:
                val = {('A', j): us[j] for j in range(len(us))}
                val.update({('C', l): vs[l] for l in range(len(vs))})
                ok = True
                for c in comps:
                    tau = {w: val[w] for w in c['W']}
                    for w in c['W']:
                        if not in_M(tau[w], e, sort[w]):
                            ok = False
                    for v in c['vertices']:
                        tv = c['theta'].get(v, V(v))
                        if subst(tv, {w: tau[w] for w in c['W']}) != val[v]:
                            ok = False
                if not ok:
                    stats['mismatch'] += 1
                    print('MISMATCH cone not of the predicted form:', f, g, e, us, vs)
            # every theta[tau] within the pool is a cone and was enumerated
            Ws = [w for c in comps for w in c['W']]
            pools = [M_list(e, sort[w]) for w in Ws]
            prod = list(itertools.product(*pools))
            rng.shuffle(prod)
            for taus in prod[:400]:
                tau = dict(zip(Ws, taus))
                val = {}
                for c in comps:
                    for v in c['vertices']:
                        tv = c['theta'].get(v, V(v))
                        val[v] = subst(tv, {w: tau[w] for w in c['W']})
                us = tuple(val[('A', j)] for j in range(len(f.dom)))
                vs = tuple(val[('C', l)] for l in range(len(g.dom)))
                try:
                    u = Arr([e], f.dom, [(0, t) for t in us])
                    v = Arr([e], g.dom, [(0, t) for t in vs])
                except AssertionError:
                    stats['mismatch'] += 1
                    print('MISMATCH theta[tau] ill-typed:', f, g, e, us, vs)
                    continue
                if compose(f, u) != compose(g, v):
                    stats['mismatch'] += 1
                    print('MISMATCH theta[tau] not a cone:', f, g, e, us, vs)
                    continue
                inpool = all(us[j] in M_list(e, f.dom[j]) for j in range(len(us))) and \
                    all(vs[l] in M_list(e, g.dom[l]) for l in range(len(vs)))
                if inpool and (us, vs) not in cones:
                    stats['missing'] += 1
                    print('MISSING:', f, g, e, us, vs)
    return stats


# ---------------- V2: stable display maps ----------------

def is_projection(p):
    """phi injective and every term the variable x."""
    js = [j for j, _ in p.outs]
    return len(set(js)) == len(js) and all(t == X for _, t in p.outs)


def proof_sigma(p):
    """The sigma of the proof (steps 1-3) for a p that is not a projection: (Delta, sigma)."""
    B = p.cod
    m = len(B)
    # step 1: a constant output k
    for k, (j, t) in enumerate(p.outs):
        if not tvars(t):
            Delta = B + [B[k]]
            outs = [(kk, X) for kk in range(m)]
            outs[k] = (m, t)
            return 'step1', Arr(Delta, B, outs)
    # step 2: two outputs at one input (equal ground values attached to two leaves)
    seen = {}
    for k, (j, t) in enumerate(p.outs):
        if j in seen:
            k0 = seen[j]
            gnd = dot(IDX[p.dom[j]], l_)
            outs = [(kk, X) for kk in range(m)]
            outs[k0] = (k0, subst(p.outs[k0][1], {'x': gnd}))
            outs[k] = (k, subst(t, {'x': gnd}))
            return 'step2', Arr(B, B, outs)
        seen[j] = k
    # step 3: a term other than x
    for k, (j, t) in enumerate(p.outs):
        if t != X:
            outs = [(kk, X) for kk in range(m)]
            outs[k] = (k, dot(IDX[B[k]], l_))
            return 'step3', Arr(B, B, outs)
    return None, None


def check_V2(rng, nrand):
    stats = dict(maps=0, projections=0, nonproj=0, proof_sigma_fails=0, proof_sigma_ok=0,
                 proj_sigma_trials=0, proj_bad=0, steps={})
    terms_small = lambda e, i: ([X] if e == i else []) + [dot(IDX[i], b) for b in
                                                        (X, l_, h_(X), dot(X, X), dot(IDX[0], X))]
    maps = []
    for ne in (1, 2):
        for nb in (1, 2):
            for E in itertools.product(SORTS, repeat=ne):
                for B in itertools.product(SORTS, repeat=nb):
                    for phi in itertools.product(range(ne), repeat=nb):
                        pools = [terms_small(E[phi[k]], B[k]) for k in range(nb)]
                        for ts in itertools.product(*pools):
                            maps.append(Arr(list(E), list(B), list(zip(phi, ts))))
    for p in maps:
        stats['maps'] += 1
        if is_projection(p):
            stats['projections'] += 1
            for _ in range(nrand):
                nd = rng.choice([1, 2])
                Delta = [rng.choice(SORTS) for _ in range(nd)]
                sigma = rand_arrow(rng, Delta, p.cod)
                verdict, comps, sort = analyse(p, sigma)
                stats['proj_sigma_trials'] += 1
                used = {j for j, _ in p.outs}
                A = [p.dom[j] for j in range(len(p.dom)) if j not in used]
                # the pullback object: one leaf per component; expect sorts(Delta) + sorts(A)
                if verdict != 'pullback':
                    stats['proj_bad'] += 1
                    print('PROJECTION NOT STABLE?', p, sigma, verdict)
                    continue
                leaves = sorted(sort[c['W'][0]] for c in comps)
                if leaves != sorted(Delta + A):
                    stats['proj_bad'] += 1
                    print('PROJECTION PULLBACK OBJECT?', p, sigma, leaves)
        else:
            stats['nonproj'] += 1
            step, sigma = proof_sigma(p)
            stats['steps'][step] = stats['steps'].get(step, 0) + 1
            verdict, comps, sort = analyse(p, sigma)
            if verdict == 'pullback':
                stats['proof_sigma_ok'] += 1
                print('PROOF SIGMA GIVES A PULLBACK?', p, sigma)
            else:
                stats['proof_sigma_fails'] += 1
    return stats


def describe(name, f, g):
    verdict, comps, sort = analyse(f, g)
    parts = []
    for c in comps:
        th = ', '.join('%s%d:=%s' % (v[0], v[1], show(c['theta'][v])) for v in c['vertices']
                       if c['theta'] is not None and v in c['theta'])
        parts.append('{%s | %s | W=%s | %s}' % (' '.join('%s%d' % v for v in c['vertices']), th,
                                               c['W'], c['status']))
    print('  %-34s %-8s %s' % (name, verdict, ' '.join(parts)))
    return verdict


def named_examples():
    print('Named examples (sorts 0, 1; index terms r and l.r; A-leaves A*, C-leaves C*):')
    r0 = IDX[0]
    one = lambda t: Arr([0], [0], [(0, t)])
    # K's example: no cone (ill-typed mgu)
    describe("K: r.x vs r.(y.y) over Y0", one(dot(r0, X)), one(dot(r0, dot(X, X))))
    # two equal constants: a component with two free variables
    c = dot(r0, l_)
    describe('equal constants c, c', one(c), one(c))
    describe('different constants', one(c), one(dot(r0, r_)))
    # a forced point: both sides ground, well typed
    f = Arr([1], [0], [(0, dot(r0, dot(X, dot(IDX[0], l_))))])
    g = Arr([0], [0], [(0, dot(r0, dot(dot(IDX[1], l_), X)))])
    describe('forced point', f, g)
    # p_e = x |-> r.x : (0) -> (0) (e = b = 0) and x |-> r.x : (1) -> (0) (e = 1, b = 0)
    pe = Arr([1], [0], [(0, dot(r0, X))])
    describe('p_e (1)->(0) along id_(0)', pe, one(X))
    describe('p_e along const r.((l.r).l)', pe, one(dot(r0, dot(IDX[1], l_))))
    describe('p_e along const r.l (sigma_2)', pe, one(dot(r0, l_)))
    describe('p_e along r.((l.r).z) from (0)', pe, one(dot(r0, dot(IDX[1], X))))
    describe('p_e along r.(r.z) from (0)', pe, one(dot(r0, dot(IDX[0], X))))
    # the diagonal of Y0
    diag = Arr([0], [0, 0], [(0, X), (0, X)])
    describe('diagonal along (c, c) at one leaf', diag, Arr([0], [0, 0], [(0, c), (0, c)]))
    describe("diagonal along (c, c') at one leaf", diag, Arr([0], [0, 0], [(0, c), (0, dot(r0, r_))]))
    describe('diagonal along (c@z1, c@z2)', diag, Arr([0, 0], [0, 0], [(0, c), (1, c)]))
    describe('diagonal along (z, r.h(z))', diag, Arr([0], [0, 0], [(0, X), (0, dot(r0, h_(X)))]))
    describe('diagonal along id', diag, Arr([0, 0], [0, 0], [(0, X), (1, X)]))
    # a projection (0,1) -> (0) along a constant and along a term map
    pr = Arr([0, 1], [0], [(0, X)])
    describe('projection along const', pr, Arr([1], [0], [(0, c)]))
    describe('projection along r.h(z)', pr, Arr([1], [0], [(0, dot(r0, h_(X)))]))


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 58
    n1 = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(seed)
    t0 = time.time()
    print('seed', seed)
    named_examples()
    print('V1 (cones from one-leaf objects):', check_V1(rng, n1))
    print('V2 (stable display maps):', check_V2(rng, 12))
    print('elapsed %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
