"""VTb c02: R8's behavioural form for constellations LOCATED at the interface {p0, p1, o} (no
internal sites), without the epsilon hypothesis.
(A) The rectangle lemma: no typed term of a product sort AxB with |A|,|B| >= 2 has as instance set
    the complement of one closed value. Exhaustive over all terms (sharing included) of several sorts.
(B) The cyclic single-star case: Y = [+p0(phi), +p1(psi), -o(chi)], all typed triples with sharing,
    at A = B = 2. Against the probe, Y's component is a double-link cycle, solvable iff (s,t,d) is an
    instance of (phi,psi,chi). With a blank star, Y + [] passes iff (s,t,d) is NOT an instance. Check
    that no triple has, for every (s,t), exactly one d outside its instances.
(C) A random search over located constellations (1-4 stars, member signs and the other sign, splits
    at p0/p1, pads), on my cover counter, for any P that passes the probe for exactly one d at every
    (s,t) with c jointly dependent."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, THREE, T22, SUM, PRD  # noqa: E402

_cnt = itertools.count()


def linear_terms(ty):
    """all linear typed terms of sort ty (each variable fresh), as a list."""
    out = [V.V('x%d' % next(_cnt), ty)]
    if ty == ONE:
        out.append(STAR)
    elif ty[0] == '+':
        out += [inl(t) for t in linear_terms(ty[1])] + [inr(t) for t in linear_terms(ty[2])]
    else:
        out += [pair(a, b) for a in linear_terms(ty[1]) for b in linear_terms(ty[2])]
    return out


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def with_sharing(terms):
    """all identifications of same-sorted variables across a tuple of linear terms."""
    vs = []
    for t in terms:
        for n, s in V.occ(t):
            vs.append((n, s))
    bysort = {}
    for n, s in vs:
        bysort.setdefault(s, []).append(n)
    sorts = sorted(bysort, key=repr)
    for parts in itertools.product(*[list(set_partitions(bysort[s])) for s in sorts]):
        m = {}
        for s, part in zip(sorts, parts):
            for block in part:
                for n in block:
                    m[n] = V.V(block[0], s)
        yield tuple(V.subst(t, m) for t in terms)


def inst_tuple(ts):
    vs = {}
    for t in ts:
        for n, s in V.occ(t):
            vs[n] = s
    names = sorted(vs, key=repr)
    out = set()
    for combo in itertools.product(*[V.values(vs[n]) for n in names]):
        m = dict(zip(names, combo))
        out.add(tuple(V.subst(t, m) for t in ts))
    return out


# (A) the rectangle lemma
print('(A) rectangle lemma: instance sets of terms at AxB versus complements of a point')
for A, B in ((TWO, TWO), (TWO, THREE), (THREE, THREE), (T22, TWO), (SUM(ONE, PRD(ONE, ONE)), TWO),
             (SUM(TWO, TWO), TWO)):
    ty = PRD(A, B)
    allv = set(V.values(ty))
    n_terms = 0
    bad = 0
    sizes = set()
    for lt in linear_terms(ty):
        for (t,) in with_sharing((lt,)):
            n_terms += 1
            I = V.inst(t)
            sizes.add(len(I))
            if len(allv - I) == 1:
                bad += 1
    print('   %s: %d terms (sharing included), instance-set sizes %s, complements of a point: %d'
          % (V.tyname(ty), n_terms, sorted(sizes), bad))

# (B) the cyclic single star at 2, 2, 2x2
print('(B) single star Y = [+p0(phi), +p1(psi), -o(chi)] at A = B = 2')
vals2 = V.values(TWO)
vals22 = V.values(T22)
n_triples = 0
n_func = 0
n_func_joint = 0
some_point_compl = 0
for phi in linear_terms(TWO):
    for psi in linear_terms(TWO):
        for chi in linear_terms(T22):
            for trip in with_sharing((phi, psi, chi)):
                n_triples += 1
                acc = inst_tuple(trip)
                c = {}
                func = True
                for s in vals2:
                    for t in vals2:
                        outside = [d for d in vals22 if (s, t, d) not in acc]
                        if len(outside) == 1:
                            some_point_compl += 1
                            c[(s, t)] = outside[0]
                        else:
                            func = False
                if func:
                    n_func += 1
                    if any(c[(s, t)] != c[(s, t2)] for s in vals2 for t in vals2 for t2 in vals2) and \
                            any(c[(s, t)] != c[(s2, t)] for s in vals2 for s2 in vals2 for t in vals2):
                        n_func_joint += 1
print('   %d triples; functional (exactly one d outside at every (s,t)): %d; jointly dependent: %d;'
      ' (s,t) cells with exactly one d outside: %d' % (n_triples, n_func, n_func_joint,
                                                     some_point_compl))
# spot check of the structural reading on the executor: Y + [] versus instance sets
rng = random.Random(7)
TY = {'p0': TWO, 'p1': TWO, 'o': T22}
mism = 0
checked = 0
trips = []
for phi in linear_terms(TWO):
    for psi in linear_terms(TWO):
        for chi in linear_terms(T22):
            trips.extend(with_sharing((phi, psi, chi)))
for trip in rng.sample(trips, 60):
    acc = inst_tuple(trip)
    Y = [ray(+1, 'p0', trip[0]), ray(+1, 'p1', trip[1]), ray(-1, 'o', trip[2])]
    for s in vals2:
        for t in vals2:
            for d in vals22:
                r = V.verdict([Y, []], [[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'o', d)]], TY)
                checked += 1
                if r != ((s, t, d) not in acc):
                    mism += 1
print('   executor check (cover counter) of "Y + [] passes iff not an instance": %d probes, %d '
      'mismatches' % (checked, mism))

# (C) random located constellations
print('(C) random located constellations at {p0:2, p1:2, o:2x2}')


def rterm(ty, rng, names, depth=2):
    if rng.random() < 0.4 or depth == 0:
        if rng.random() < 0.5:
            return V.V(rng.choice(names.get(ty, ['z'])) + '_' + V.tyname(ty), ty)
        return rng.choice(V.values(ty))
    if ty == ONE:
        return STAR
    if ty[0] == '+':
        return inl(rterm(ty[1], rng, names, depth - 1)) if rng.random() < 0.5 else \
            inr(rterm(ty[2], rng, names, depth - 1))
    return pair(rterm(ty[1], rng, names, depth - 1), rterm(ty[2], rng, names, depth - 1))


def rstar(rng):
    names = {TWO: ['u', 'v'], T22: ['w'], ONE: ['e']}
    st = []
    for site, ty in (('p0', TWO), ('p1', TWO), ('o', T22)):
        r = rng.random()
        if r < 0.45:
            st.append(ray(+1 if site != 'o' else -1, site, rterm(ty, rng, names)))
        elif r < 0.52:
            st.append(ray(-1 if site != 'o' else +1, site, rterm(ty, rng, names)))
    if rng.random() < 0.1:
        st.append(V.pad(V.V('r')))
    return st


def rsplit(rng, site):
    """a split at site (p0 or p1): alternatives [+site(g)] + common other rays."""
    gs = rng.choice([[V.A_, V.B_], [V.A_], [V.B_], [inl(V.V('e', ONE)), inr(V.V('e', ONE))]])
    other = [s for s in ('p0', 'p1') if s != site][0]
    alts = []
    for g in gs:
        st = [ray(+1, site, g)]
        names = {TWO: ['u'], T22: ['w']}
        if rng.random() < 0.7:
            st.append(ray(-1, 'o', rterm(T22, rng, names)))
        if rng.random() < 0.2:
            st.append(ray(+1, other, rterm(TWO, rng, names)))
        alts.append(st)
    # keep the profile even
    prof = {tuple(sorted((r[2], r[1]) for r in a)) for a in alts}
    if len(prof) != 1:
        alts = alts[:1]
    return alts


N = 6000
n_universe = 0
n_func = 0
joint = []
kinds = {}
for it in range(N):
    P = []
    for _ in range(rng.randint(1, 3)):
        if rng.random() < 0.3:
            P += rsplit(rng, rng.choice(['p0', 'p1']))
        else:
            P.append(rstar(rng))
    if rng.random() < 0.4:
        P.append([])
    if not V.typed(P, TY):
        continue
    table = {}
    anyu = False
    for s in vals2:
        for t in vals2:
            passing = []
            for d in vals22:
                r, info = V.verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'o', d)]],
                                    TY, detail=True)
                if info.get('why') is None:
                    anyu = True
                if r:
                    passing.append(d)
            table[(s, t)] = passing
    n_universe += anyu
    if all(len(v) == 1 for v in table.values()):
        n_func += 1
        c = {k: v[0] for k, v in table.items()}
        dep_s = any(c[(s, t)] != c[(s2, t)] for s in vals2 for s2 in vals2 for t in vals2)
        dep_t = any(c[(s, t)] != c[(s, t2)] for s in vals2 for t in vals2 for t2 in vals2)
        kind = 'joint' if dep_s and dep_t else ('s' if dep_s else ('t' if dep_t else 'const'))
        kinds[kind] = kinds.get(kind, 0) + 1
        if kind == 'joint':
            joint.append(P)
print('   %d random constellations; in the universe for some probe: %d; functional: %d; by '
      'dependence: %s' % (N, n_universe, n_func, kinds))
for P in joint[:3]:
    print('   JOINT:', V.cstr(P))
