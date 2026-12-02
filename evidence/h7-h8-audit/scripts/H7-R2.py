"""Checks of the finite claims in H7-R2 (issue #58, comment 7328458014), sections R2b and R2c.

H7-R2 reports no executed computation ("Hand theorems/operational fixtures; not Lean proofs").
Its central statement, R2b's rule for the verdict of a one-site test on a point, is a hand
theorem about the repository's PSh; THIS SCRIPT DOES NOT TEST THAT RULE.  It computes what the
rule implies, which is how R2c is derived.

The model (my reading of R2b, "Angelic vs universal"):
* a point is represented by its instance set F (nonempty, realizable by one typed pattern);
* tests: for every nonempty W inside the closed values, P_W (no blank: pass iff F meets W) and
  N_W (one blank: pass iff F misses W); the empty test (pass); two blanks (fail);
* a behaviour is a Galois-closed set of points.

Computed, for B = 2, 1+(1+1), 2x2:
* R2c: the closure B_S of the closed points of S is exactly the points with F inside S, for every
  subset S (the empty one included);
* R2c: B_S meet B_S' = B_(S meet S'), and the join of B_S and B_S' is B_(S union S');
* R2c: on B = 2 the closure of the generic point has no closed point;
* R2b's fixture: for F = {a, b}, the test [+o(a)] passes although not every closed output passes.

Usage: python3 -I scripts/H7-R2.py
"""
import itertools
import platform

UNIT = ('1',)
BOOL = ('+', UNIT, UNIT)


def values(s):
    if s == UNIT:
        return ['*']
    if s[0] == '+':
        return [('inl', v) for v in values(s[1])] + [('inr', v) for v in values(s[2])]
    return [(x, y) for x in values(s[1]) for y in values(s[2])]


def shapes(s):
    out = [('var', s)]
    if s == UNIT:
        out.append(('unit',))
    elif s[0] == '+':
        out += [('inl', p) for p in shapes(s[1])] + [('inr', p) for p in shapes(s[2])]
    else:
        out += [('pair', p, q) for p in shapes(s[1]) for q in shapes(s[2])]
    return out


def occurrences(p, acc):
    if p[0] == 'var':
        acc.append(p[1])
    elif p[0] in ('inl', 'inr'):
        occurrences(p[1], acc)
    elif p[0] == 'pair':
        occurrences(p[1], acc)
        occurrences(p[2], acc)
    return acc


def rgs(k):
    def go(pre, mx):
        if len(pre) == k:
            yield tuple(pre)
            return
        for j in range(mx + 2):
            yield from go(pre + [j], max(mx, j))
    return list(go([], -1))


def inst(p, env, counter):
    if p[0] == 'var':
        i = counter[0]
        counter[0] += 1
        return env[i]
    if p[0] == 'unit':
        return '*'
    if p[0] in ('inl', 'inr'):
        return (p[0], inst(p[1], env, counter))
    return (inst(p[1], env, counter), inst(p[2], env, counter))


def realizable(T):
    sets = set()
    for sh in shapes(T):
        occ = occurrences(sh, [])
        by = {}
        for i, s in enumerate(occ):
            by.setdefault(s, []).append(i)
        sorts = list(by)
        for choice in itertools.product(*[rgs(len(by[s])) for s in sorts]):
            names = [None] * len(occ)
            for s, rg in zip(sorts, choice):
                for pos, blk in zip(by[s], rg):
                    names[pos] = (s, blk)
            vs = sorted(set(names), key=repr)
            I = set()
            for vals in itertools.product(*[values(s) for s, _ in vs]):
                e = dict(zip(vs, vals))
                I.add(inst(sh, [e[nm] for nm in names], [0]))
            sets.add(frozenset(I))
    return sorted(sets, key=lambda I: (len(I), sorted(map(repr, I))))


class Model:
    def __init__(self, T):
        self.V = values(T)
        self.R = realizable(T)
        subsets = [frozenset(v for v, b in zip(self.V, bits) if b) for bits in itertools.product((0, 1), repeat=len(self.V))]
        self.W = [w for w in subsets if w]
        self.tests = [('P', w) for w in self.W] + [('N', w) for w in self.W] + [('empty', None), ('two blanks', None)]

    def passes(self, F, t):
        kind, w = t
        if kind == 'P':
            return bool(F & w)
        if kind == 'N':
            return not (F & w)
        return kind == 'empty'

    def closure(self, X, pool=None):
        tests = [t for t in self.tests if all(self.passes(F, t) for F in X)]
        return frozenset(F for F in self.R if all(self.passes(F, t) for t in tests))

    def formula(self, X):
        if not X:
            return frozenset()
        U = frozenset().union(*X)
        return frozenset(F for F in self.R if F <= U and any(Fi <= F for Fi in X))

    def virtual(self, S):
        tests = [t for t in self.tests if self.passes(S, t)]
        return frozenset(F for F in self.R if all(self.passes(F, t) for t in tests))




def main():
    out = [f"Python {platform.python_version()}", ""]
    for name, T in (("2", BOOL), ("1+(1+1)", ('+', UNIT, BOOL)), ("2x2", ('x', BOOL, BOOL))):
        M = Model(T)
        subsets = [frozenset()] + M.W
        bs = {}
        ok = True
        for S in subsets:
            X = [frozenset([v]) for v in S]
            bs[S] = M.closure(X)
            if bs[S] != frozenset(F for F in M.R if F <= S):
                ok = False
        meets = all(bs[S] & bs[S2] == bs[S & S2] for S in subsets for S2 in subsets)
        joins = all(M.closure(list(bs[S] | bs[S2])) == bs[S | S2] for S in subsets for S2 in subsets)
        distinct = len(set(bs.values())) == len(subsets)
        out.append(f"B = {name}: subsets S {len(subsets)}; B_S = the points with instance set inside S, for every S: {ok}; "
                   f"B_empty has {len(bs[frozenset()])} members; distinct subsets give distinct behaviours: {distinct}; "
                   f"meets are intersections: {meets}; joins are B_union: {joins}")
    M = Model(BOOL)
    a, b = frozenset([('inl', '*')]), frozenset([('inr', '*')])
    gen = M.closure([a | b])
    out.append(f"B = 2: the closure of the generic point has {len(gen)} member(s); closed points among them: "
               f"{sum(1 for F in gen if len(F) == 1)}")
    F = a | b
    out.append(f"F = {{a, b}} against the positive test at a: passes {M.passes(F, ('P', a))}; "
               f"does every closed output pass it: {all(M.passes(frozenset([v]), ('P', a)) for v in F)}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
