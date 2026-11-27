"""Agent N, Target I(a1): brute-force evidence for the no-duplicator theorem in R00 (evidence only).

Setting (sites are tuples): a member a of |- A sits at ('a', j); the wiring K has one star per leaf,
[-s_j ('a',j)(z), +s_j ('k',j)(z)]; a candidate duplicator d sits at ('k', j) (A^perp at w') and at
the output sites ('o1', j), ('o2', j) (the two copies of A in A (x) A). The executed wired cut runs
a + K + d with every site selected and freezes the sites ('a', j), ('k', j). Outputs are compared
with the separate copies rho1 a + rho2 a up to ~E (erase plain rays, then presentation
equivalence: per star, sites fixed, variables renamed).

Classes are computed under AtMostOnePartner by components (Lemma D / class-linearity); a cyclic
component with a solvable base gives infinitely many classes; otherwise covers of degree 2..3 are
searched (agent M's evaluator). A cross-check against agent M's brute-force diagram enumerator is
in cl_check().
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
import stellar as M
from gnets import Sequent, gnets, net_constellation
import mll


OPTIMISTIC = [0]


def resolve(t, sub):
    t = M.walk(t, sub)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, sub) for a in t[2]))


def execute(X, frozen):
    """('ok', output stars after ~E-erasure) | ('infinite', None) | ('notamop', None)."""
    edges, partners = M.links(X)
    if any(c > 1 for c in partners.values()):
        return 'notamop', None
    out = []
    for comp in M.components(len(X), edges):
        cs = set(comp)
        ce = [e for e in edges if e[0][0] in cs]
        if len(ce) == len(comp) - 1:
            sub = {}
            ok = True
            for (i, p), (j, q) in ce:
                if not M.unify_into(M.scope(X[i][p][3], i), M.scope(X[j][q][3], j), sub):
                    ok = False
                    break
            if not ok:
                continue          # an incorrect tree: no class
            linked = {a for e in ce for a in e}
            star = []
            for i in sorted(comp):
                for p, r in enumerate(X[i]):
                    if (i, p) in linked or r[0] == 'p' or r[2] in frozen:
                        continue  # linked, plain, or frozen (hence plain): erased by ~E
                    star.append((r[2], r[1], resolve(M.scope(r[3], i), sub)))
            out.append(star)
        else:
            if M.solvable(M.cover_equations(X, comp, ce, {v: v for v in comp})):
                return 'infinite', None
            # unsolvable base: treated as producing no class (optimistic: if some cover were
            # solvable the true output would be infinite, so this can only enlarge D(d))
            OPTIMISTIC[0] += 1
            continue
    return 'ok', out


def canon_star(star):
    rays = sorted(star, key=lambda r: (repr(r[0]), r[1]))
    ren = {}

    def ct(t):
        if t[0] == 'v':
            if t[1] not in ren:
                ren[t[1]] = len(ren)
            return ('v', ren[t[1]])
        return ('f', t[1], tuple(ct(a) for a in t[2]))
    return tuple((r[0], r[1], ct(r[2])) for r in rays)


def canon(stars):
    return tuple(sorted((canon_star(s) for s in stars), key=repr))


class Setting:
    def __init__(self, A):
        self.A = A
        self.seqA = Sequent([A])
        self.n = self.seqA.n
        self.s = self.seqA.sign
        self.K = [[('s', -self.s[j], ('a', j), ('v', 'z')), ('s', self.s[j], ('k', j), ('v', 'z'))]
                  for j in range(self.n)]
        self.frozen = {('a', j) for j in range(self.n)} | {('k', j) for j in range(self.n)}
        self.members = []
        for net in gnets(self.seqA):
            stars = net_constellation(self.seqA, net)
            self.members.append([[('s', r[1], ('a', r[2]), r[3]) for r in st] for st in stars])
        self.target = [canon(self.copies(a)) for a in self.members]

    def copies(self, a):
        return [[((tag, r[2][1]), r[1], r[3]) for r in st if r[0] == 's']
                for tag in ('o1', 'o2') for st in a]

    def site_of_leaf(self, L):
        n = self.n
        return ('k', L) if L < n else (('o1', L - n) if L < 2 * n else ('o2', L - 2 * n))

    def duplicated(self, d, members=None):
        """The indices of the members a with exWiredCut(a, d) ~E rho1 a + rho2 a."""
        out = []
        for idx, a in enumerate(self.members if members is None else members):
            verdict, stars = execute(a + self.K + d, self.frozen)
            if verdict == 'ok' and canon(stars) == self.target[idx]:
                out.append(idx)
        return out

    def id_tensor(self, a):
        """d_a = id_A (x) a: eta-wires from ('k', j) to ('o1', j), and a relocated to 'o2'."""
        wires = [[('s', -self.s[j], ('k', j), ('v', 'x')), ('s', self.s[j], ('o1', j), ('v', 'x'))]
                 for j in range(self.n)]
        return wires + [[('s', r[1], ('o2', r[2][1]), r[3]) if r[0] == 's' else r for r in st]
                        for st in a]

    def gnet_duplicators(self):
        C = [mll.dual(self.A), ('t', self.A, self.A)]
        if mll.defect(C) == 0:
            S = mll.Seq(C)
            out = []
            for L in S.nets():
                out.append([[('s', 1 if S.lit[x][1] == 1 else -1, self.site_of_leaf(x), ('v', 'x'))
                             for x in sorted(pr)] for pr in L])
            return out
        seqC = Sequent(C)
        return [[[('s', r[1], self.site_of_leaf(r[2]), r[3]) for r in st]
                 for st in net_constellation(seqC, net)] for net in gnets(seqC)]

    def random_d(self, rng):
        n = self.n
        sites = [('k', j) for j in range(n)] + [('o1', j) for j in range(n)] + \
                [('o2', j) for j in range(n)]
        msign = {}
        for j in range(n):
            msign[('k', j)] = -self.s[j]
            msign[('o1', j)] = self.s[j]
            msign[('o2', j)] = self.s[j]
        present = [x for x in sites if rng.random() < 0.85]
        if not present:
            return []
        m = rng.randint(1, len(present))
        stars = [[] for _ in range(m)]
        for x in present:
            stars[rng.randrange(m)].append(x)
        out = []
        for k, st in enumerate(stars):
            if not st:
                continue
            pool = rng.randint(1, len(st))
            rays = []
            for x in st:
                sign = msign[x] if rng.random() < 0.92 else -msign[x]
                v = ('v', 'y%d' % rng.randrange(pool))
                u = rng.random()
                if u < 0.04:
                    t = M.colour(rng.randrange(2))
                elif u < 0.08:
                    t = ('f', '.', (M.colour(rng.randrange(2)), v))
                else:
                    t = v
                rays.append(('s', sign, x, t))
            if rng.random() < 0.1:
                rays.append(('p', ('v', 'pad')))
            out.append(rays)
        return out

    def perturbed_d(self, rng):
        """Start from id (x) b for a random member b, then merge, split or rename at random."""
        d = [list(st) for st in self.id_tensor(rng.choice(self.members))]
        for _ in range(rng.randint(1, 3)):
            op = rng.randrange(4)
            if op == 0 and len(d) >= 2:
                i, j = rng.sample(range(len(d)), 2)

                def ren(r):
                    if r[0] == 's' and r[3][0] == 'v':
                        return ('s', r[1], r[2], ('v', ('m', r[3][1])))
                    return r
                d[i] = d[i] + [ren(r) for r in d[j]]
                del d[j]
            elif op == 1:
                i = rng.randrange(len(d))
                if len(d[i]) >= 2:
                    k = rng.randrange(1, len(d[i]))
                    d.append(d[i][k:])
                    d[i] = d[i][:k]
            elif op == 2:
                i = rng.randrange(len(d))
                d[i] = [('s', r[1], r[2], ('v', 'w%d' % rng.randrange(2))) if r[0] == 's' else r
                        for r in d[i]]
            else:
                i = rng.randrange(len(d))
                d[i] = [r for r in d[i] if rng.random() < 0.8] or d[i]
        return [st for st in d if st]


def run(A, nrand, seed=1):
    S = Setting(A)
    st = Counter()
    print('Sector |- %s: %d sign-tested members (G-nets) up to ~E' % (mll.show(A), len(S.members)))
    # validation: id (x) a duplicates a, and only a
    for idx, a in enumerate(S.members):
        D = S.duplicated(S.id_tensor(a))
        st['id(x)a duplicates exactly a'] += (D == [idx])
    # padding: members with plain padding are duplicated by the same d_a
    padded = [[st_ + [('p', ('v', 'pad'))] for st_ in a] for a in S.members]
    for idx, a in enumerate(S.members):
        st['padded member still duplicated by id(x)a'] += (idx in S.duplicated(S.id_tensor(a), padded))
    # every G-net of the copy placement
    G = S.gnet_duplicators()
    st['G-net duplicators tried'] = len(G)
    for d in G:
        D = S.duplicated(d)
        st['G-net d with |D(d)| = %d' % len(D)] += 1
    rng = random.Random(seed)
    for t in range(nrand):
        d = S.random_d(rng) if t % 2 == 0 else S.perturbed_d(rng)
        D = S.duplicated(d)
        st['random/perturbed d with |D(d)| = %d' % len(D)] += 1
        if len(D) >= 2:
            print('COUNTEREXAMPLE', d, D)
    st['cyclic components with unsolvable base (treated as dead)'] = OPTIMISTIC[0]
    OPTIMISTIC[0] = 0
    for k, v in sorted(st.items()):
        print('  ', k, v, flush=True)
    return S


def cl_check(A, ntrials, vmax, seed=2):
    """Cross-check execute()'s classes (components) against agent M's brute-force enumerator."""
    import diagrams
    S = Setting(A)
    rng = random.Random(seed)
    st = Counter()
    for _ in range(ntrials):
        a = rng.choice(S.members)
        d = S.random_d(rng) if rng.random() < 0.5 else S.perturbed_d(rng)
        X = a + S.K + d
        verdict, stars = execute(X, set())
        if verdict != 'ok':
            st[verdict] += 1
            continue
        cls, _ = diagrams.classes_upto(X, vmax)
        sizes = [len(c[0]) for c in cls]
        st['agree' if len(cls) == len(stars) else 'DISAGREE'] += 1
        st['classes with a repeated star'] += sum(1 for c in cls if len(set(c[0])) < len(c[0]))
    print('Class-linearity cross-check on |- %s (vmax %d):' % (mll.show(A), vmax), dict(st), flush=True)


if __name__ == '__main__':
    X, Xn = ('a', 0, 1), ('a', 0, -1)
    nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    S1 = ('p', ('p', Xn, Xn), ('t', X, X))       # two linkings: different star partitions
    S2 = ('p', Xn, ('p', Xn, X))                  # one star, three class partitions (degree 1)
    run(S1, nrand)
    run(S2, nrand)
    cl_check(S2, int(sys.argv[2]) if len(sys.argv) > 2 else 150, 8)
