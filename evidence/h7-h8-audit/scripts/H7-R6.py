"""Checks of the counts stated in H7-R6 (issue #58, comment 7329079058), sections R6c and R6d.

H7-R6 reports no executed computation ("New hand results / externally orchestrated protocols").
It states counts by hand.  This script computes them.

My reading of the note's definitions.
* B = 2^n, a fixed nesting of n copies of 2 = 1 + 1.  A typed pattern is built from sorted
  variables (at every sort), the unit, inl/inr and pairs; variables of one sort may be shared.
  Its instance set is the set of closed instances.  "Observable point classes" = distinct
  instance sets (R6c: "Count exact number of observable point classes").
* R6c's normal form: an instance set is given by disjoint sets C0, C1 of coordinates fixed to a, b
  and a partition of the other coordinates; N_n = sum_k C(n,k) 2^(n-k) Bell(k)
  = Bell(n+2) - Bell(n+1).
* R6d's protocol: two queries per coordinate (can it be a? can it be b?), then, for each free
  coordinate after the first, one query against all current representatives and a binary search
  among them.  A query is a guard fixing some coordinates and leaving the others free and
  independent; its verdict is "the point's instance set meets the guard's instance set".
  Bound: 2n + (n-1)(1 + ceil(log2 n)).

Computed: the class count by brute force over patterns (n = 1..4, two nestings for n = 3, 4);
the two closed formulas for n up to 12; the normal form for every class found; the protocol run
against every class for n = 1..6, with its worst query count; the n = 16 arithmetic.

Usage: python3 -I scripts/H7-R6.py
"""
import itertools
import math
import platform

UNIT = ('1',)
BOOL = ('+', UNIT, UNIT)


def Prod(a, b):
    return ('x', a, b)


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


def bits(v):
    """Flatten a value of a product of Booleans to a tuple of 0/1 (a = inl = 0, b = inr = 1)."""
    if v[0] == 'inl':
        return (0,)
    if v[0] == 'inr':
        return (1,)
    return bits(v[0]) + bits(v[1])


def instance_sets(T):
    sets = set()
    npat = 0
    for sh in shapes(T):
        occ = occurrences(sh, [])
        by = {}
        for i, s in enumerate(occ):
            by.setdefault(s, []).append(i)
        sorts = list(by)
        for choice in itertools.product(*[rgs(len(by[s])) for s in sorts]):
            npat += 1
            names = [None] * len(occ)
            for s, rg in zip(sorts, choice):
                for pos, blk in zip(by[s], rg):
                    names[pos] = (s, blk)
            vs = sorted(set(names), key=repr)
            I = set()
            for vals in itertools.product(*[values(s) for s, _ in vs]):
                e = dict(zip(vs, vals))
                I.add(bits(inst(sh, [e[nm] for nm in names], [0])))
            sets.add(frozenset(I))
    return npat, sets


def bell(n):
    row = [1]
    for _ in range(n):
        new = [row[-1]]
        for x in row:
            new.append(new[-1] + x)
        row = new
    return row[0]


def partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def normal_forms(n):
    """Every (C0, C1, partition) and its instance set."""
    out = {}
    for assign in itertools.product((0, 1, None), repeat=n):
        free = [i for i in range(n) if assign[i] is None]
        for part in partitions(free):
            I = set()
            for vals in itertools.product((0, 1), repeat=len(part)):
                v = list(assign)
                for blk, x in zip(part, vals):
                    for i in blk:
                        v[i] = x
                I.add(tuple(v))
            out[(assign, tuple(sorted(tuple(sorted(b)) for b in part)))] = frozenset(I)
    return out


def protocol(F, n):
    """R6d's adaptive protocol against the instance set F; returns (recovered description, queries)."""
    q = [0]

    def ask(fixed):                      # guard: coordinates in `fixed` constant, others free and independent
        q[0] += 1
        return any(all(v[i] == x for i, x in fixed.items()) for v in F)
    assign = [None] * n
    for i in range(n):
        can_a, can_b = ask({i: 0}), ask({i: 1})
        if can_a and not can_b:
            assign[i] = 0
        elif can_b and not can_a:
            assign[i] = 1
    free = [i for i in range(n) if assign[i] is None]
    reps, blocks = [], {}
    for i in free:
        if not reps:
            reps.append(i)
            blocks[i] = [i]
            continue

        def new_class_wrt(S):            # true iff i's class meets no representative in S
            fixed = {i: 0}
            fixed.update({r: 1 for r in S})
            return ask(fixed)
        if new_class_wrt(reps):
            reps.append(i)
            blocks[i] = [i]
        else:
            cand = list(reps)
            while len(cand) > 1:
                half = cand[:len(cand) // 2]
                cand = half if not new_class_wrt(half) else cand[len(cand) // 2:]
            blocks[cand[0]].append(i)
    return (tuple(assign), tuple(sorted(tuple(sorted(b)) for b in blocks.values()))), q[0]


def main():
    out = [f"Python {platform.python_version()}", "", "## Observable point classes of 2^n, by brute force over patterns"]
    comb = {1: BOOL}
    for n in range(2, 5):
        comb[n] = Prod(BOOL, comb[n - 1])
    brute = {}
    for n in range(1, 5):
        npat, sets = instance_sets(comb[n])
        brute[n] = sets
        out.append(f"n = {n} (right-nested): patterns {npat}; distinct instance sets {len(sets)}")
    alt3 = Prod(Prod(BOOL, BOOL), BOOL)
    alt4 = Prod(Prod(BOOL, BOOL), Prod(BOOL, BOOL))
    for name, T, n in (("(2x2)x2", alt3, 3), ("(2x2)x(2x2)", alt4, 4)):
        npat, sets = instance_sets(T)
        out.append(f"n = {n} ({name}): patterns {npat}; distinct instance sets {len(sets)}; the same sets as right-nested: {sets == brute[n]}")
    out.append("")
    out.append("## Closed formulas and the normal form")
    formula_ok = True
    vals = []
    for n in range(0, 13):
        a = sum(math.comb(n, k) * 2 ** (n - k) * bell(k) for k in range(n + 1))
        b = bell(n + 2) - bell(n + 1)
        formula_ok = formula_ok and a == b
        vals.append(a)
    out.append(f"sum_k C(n,k) 2^(n-k) Bell(k) = Bell(n+2) - Bell(n+1) for n = 0..12: {formula_ok}; values n = 1..6: {vals[1:7]}")
    nf_ok = True
    for n in range(1, 5):
        nf = normal_forms(n)
        if set(nf.values()) != brute[n] or len(set(nf.values())) != len(nf):
            nf_ok = False
    out.append(f"for n = 1..4 the normal forms (C0, C1, partition) give exactly the brute-force instance sets, one each: {nf_ok}")
    out.append(f"2 x 2: singletons {sum(1 for I in brute[2] if len(I) == 1)}; two-element sets {sorted(sorted(I) for I in brute[2] if len(I) == 2)}; "
               f"four-element sets {sum(1 for I in brute[2] if len(I) == 4)}; anti-diagonal present: {frozenset([(0, 1), (1, 0)]) in brute[2]}")
    out.append("")
    out.append("## R6d's protocol against every class")
    prot_ok = True
    for n in range(1, 7):
        nf = normal_forms(n)
        worst = 0
        for desc, F in nf.items():
            got, queries = protocol(F, n)
            worst = max(worst, queries)
            if got != desc:
                prot_ok = False
        bound = 2 * n + (n - 1) * (1 + math.ceil(math.log2(n))) if n > 1 else 2 * n
        lower = math.ceil(math.log2(len(nf)))
        out.append(f"n = {n}: classes {len(nf)}; worst queries {worst}; the note's bound {bound}; information lower bound {lower}; within the bound: {worst <= bound}")
        prot_ok = prot_ok and worst <= bound
    out.append(f"the protocol recovers every class exactly and stays within the bound (n = 1..6): {prot_ok}")
    n = 16
    out.append(f"n = 16: bound {2 * n + (n - 1) * (1 + math.ceil(math.log2(n)))}; singleton enumeration {2 ** n}")
    out.append("")
    out.append("## Comparison with H7-R6 as posted")
    rep = [
        ("N_1, N_2, N_3", [3, 10, 37], [len(brute[1]), len(brute[2]), len(brute[3])]),
        ("2 x 2: 4 singleton, 4 edges, diagonal, square",
         [4, 5, 1], [sum(1 for I in brute[2] if len(I) == 1), sum(1 for I in brute[2] if len(I) == 2), sum(1 for I in brute[2] if len(I) == 4)]),
        ("formula identity", True, formula_ok),
        ("n = 16: 107 queries vs 65,536", [107, 65536], [2 * 16 + 15 * (1 + 4), 2 ** 16]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
