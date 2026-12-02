"""Checks of the finite claims in H7-R3 (issue #58, comment 7328562578), sections R3d and R3e.

H7-R3 reports no executed computation ("New hand consequences and comparison theorems").  Its
finite claims are consequences of H7-R2's hand rule for test verdicts.  This script computes
them INSIDE THAT RULE; it does not run stellar execution, and it does not check the rule itself
against the repository's PSh.

The model (my reading of R2b's "Angelic vs universal" rule and R3d):
* A point is represented by its instance set F, a nonempty realizable subset of the closed
  values V_B ("realizable" = the instance set of one typed pattern; enumerated by brute force).
* Tests, by R2b's normal form: for every nonempty W inside V_B (a union of closed singleton
  consumers), the positive test P_W (pass iff F meets W) and the negative test N_W (one blank;
  pass iff F misses W); the empty test (passed by every point); a test with two blanks (passed
  by none).
* A behaviour is a Galois-closed set of points: X^perp = the tests passed by all of X,
  X^perp-perp = the points passing all of X^perp.

Computed, for B = 2, B = 1+(1+1) and B = 2x2:
* R3d's formula: X^perp-perp = {F : F inside the union U of X and some member of X inside F},
  for every family X of realizable sets;
* the lattice of closed behaviours, and the non-distributive triple on B = 2;
* R3e: the points passing every test passed by a "virtual point" with range S.

Usage: python3 -I scripts/H7-R3.py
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
    sorts = [("2", BOOL), ("1+(1+1)", ('+', UNIT, BOOL)), ("2x2", ('x', BOOL, BOOL))]
    models = {}
    for name, T in sorts:
        M = Model(T)
        models[name] = M
        fams = 0
        agree = True
        closed = set()
        for bits in itertools.product((0, 1), repeat=len(M.R)):
            X = [F for F, b in zip(M.R, bits) if b]
            fams += 1
            c = M.closure(X)
            closed.add(c)
            if c != M.formula(X):
                agree = False
        virt_ok = True
        virt_empty = 0
        for S in M.W:
            got = M.virtual(S)
            want = frozenset([S]) if S in M.R else frozenset()
            if got != want:
                virt_ok = False
            if not got:
                virt_empty += 1
        out.append(f"B = {name}: closed values {len(M.V)}; realizable instance sets {len(M.R)}; families X tested {fams}; "
                   f"R3d's formula equals the Galois closure for every X: {agree}; closed behaviours {len(closed)} "
                   f"({len(closed) - 1} inhabited); R3e (virtual range S gives the class S if realizable, else empty) holds for all "
                   f"{len(M.W)} nonempty S: {virt_ok}; ranges collapsing to the empty behaviour: {virt_empty}")
        models[name + ':closed'] = closed

    out.append("")
    out.append("## The non-distributive triple on B = 2 (R3d)")
    M = models["2"]
    a = frozenset([('inl', '*')])
    b = frozenset([('inr', '*')])
    ab = a | b
    A, C, G = M.closure([a]), M.closure([b]), M.closure([ab])
    meet = lambda x, y: x & y
    join = lambda x, y: M.closure(list(x | y))
    name = lambda beh: sorted(''.join(sorted('a' if v == ('inl', '*') else 'b' for v in F)) for F in beh)
    lhs = meet(G, join(A, C))
    rhs = join(meet(G, A), meet(G, C))
    out.append(f"A = {name(A)}, C = {name(C)}, G = {name(G)}; A meet G = {name(meet(A, G))}; C meet G = {name(meet(C, G))}; "
               f"A join C = {name(join(A, C))}; G meet (A join C) = {name(lhs)}; (G meet A) join (G meet C) = {name(rhs)}; "
               f"distributivity fails: {lhs != rhs}")
    out.append(f"closed behaviours on B = 2: {sorted(name(c) for c in models['2:closed'])}")
    M22 = models["2x2"]
    aa, bb = ((('inl', '*'), ('inl', '*')), (('inr', '*'), ('inr', '*')))
    abv, bav = ((('inl', '*'), ('inr', '*')), (('inr', '*'), ('inl', '*')))
    anti = frozenset([abv, bav])
    out.append(f"2x2: anti-diagonal realizable: {anti in M22.R}; its virtual-point behaviour has {len(M22.virtual(anti))} members; "
               f"closure of its two closed points has {len(M22.closure([frozenset([abv]), frozenset([bav])]))} members")
    print("\n".join(out))


if __name__ == "__main__":
    main()
