"""Blind reproduction of the computations reported in H8-14 (issue #58, comment 7341973333).

My reading of the note's definitions (H8-14b and "Actual verification this turn"):

* Sorts: 1 (unit), sums, products.  D = 1 + (1 + 1) with values 0 = inl *, 1 = inr(inl *),
  j = inr(inr *) (the reserve).  T = D x (D x D), right-bracketed; a value is a triple (e, a, z).
* Patterns ("finite generated term grammar with same 1/sum/product constructors and sorted
  variables"): at every sort a variable of that sort; at 1 the constant *; at A + B inl/inr of a
  pattern; at A x B a pair of patterns.  No base constructors.  "All sharing patterns among used
  variables up to first-occurrence renaming": for each constructor shape, every way of
  identifying variable occurrences OF THE SAME SORT (a set partition per sort), one
  representative per renaming class.
  MY CONVENTION: a variable may stand at the unit sort 1 and at the inner sum 1+1 as well as at
  D, D x D and T.  Variants (no variables at 1; no variables at 1 or 1+1) are also counted.
* Instance set of a pattern: all values obtained by sorted closed substitutions.
* Guards (H8-14b): (j,x,y), (x,j,y), (x,y,j), (1,1,x), fresh D-variables elsewhere.
* A pattern is "admitted" iff its instance set is disjoint from every guard's instance set
  (H8-14a: member(point t) iff no instance of t is an instance of a guard).
* Valid codes: triples with e, a, z in {0,1} and e*a = 0 (H8-14b).
* Lift-table law (H8-13d / H8-14b): E_a is C2 x C2 as a set with (h,z)(k,w) = (h+k, z+w+a*h*k);
  a lift table (z0, z1) is valid iff theta |-> (e*theta, z_theta) is a homomorphism C2 -> E_a.
* Cyclic generator check: E_a over C_n with the carry cocycle c_a(k,h) = a*floor((k+h)/n)
  (H8-13d); a candidate (eps, a, z) is valid iff the lift (eps, z) of the generator has n-th
  power the identity.  Also the full table law for every n (all n^n tables).
* Closed rows (H8-14c): F = [((e,a),(e,a,z)) for admitted triples], G = [((e,a,z), *) for the
  eight binary triples]; a pair of rows is compatible iff F's output equals G's input.
* Axis-aligned cylinders at T: each coordinate fixed to a value of D or free; "safe" = contains
  no valid code; a cover = a set of safe cylinders whose union is all 21 invalid values.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-14.py
"""
import itertools
import platform

UNIT = ('1',)


def Sum(a, b):
    return ('+', a, b)


def Prod(a, b):
    return ('x', a, b)


BOOL = Sum(UNIT, UNIT)
D = Sum(UNIT, BOOL)
DD = Prod(D, D)
T = Prod(D, DD)


def values(s):
    if s == UNIT:
        return ['*']
    if s[0] == '+':
        return [('inl', v) for v in values(s[1])] + [('inr', v) for v in values(s[2])]
    return [(x, y) for x in values(s[1]) for y in values(s[2])]


def shapes(s, var_sorts):
    """All constructor shapes at sort s; a variable occurrence is ('var', sort)."""
    out = []
    if s in var_sorts:
        out.append(('var', s))
    if s == UNIT:
        out.append(('unit',))
    elif s[0] == '+':
        out += [('inl', p) for p in shapes(s[1], var_sorts)]
        out += [('inr', p) for p in shapes(s[2], var_sorts)]
    else:
        out += [('pair', p, q) for p in shapes(s[1], var_sorts) for q in shapes(s[2], var_sorts)]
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


def restricted_growth(n):
    """All set partitions of n ordered positions, as first-occurrence-numbered strings."""
    def go(prefix, mx):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for k in range(mx + 2):
            yield from go(prefix + [k], max(mx, k))
    return list(go([], -1))


def name_variables(p, names):
    """Replace the i-th variable occurrence (left to right) by ('var', sort, names[i])."""
    it = iter(names)

    def go(q):
        if q[0] == 'var':
            return ('var', q[1], next(it))
        if q[0] in ('inl', 'inr'):
            return (q[0], go(q[1]))
        if q[0] == 'pair':
            return ('pair', go(q[1]), go(q[2]))
        return q
    return go(p)


def patterns(s, var_sorts):
    out = []
    for sh in shapes(s, var_sorts):
        occ = occurrences(sh, [])
        by_sort = {}
        for i, srt in enumerate(occ):
            by_sort.setdefault(srt, []).append(i)
        sorts = list(by_sort)
        for choice in itertools.product(*[restricted_growth(len(by_sort[srt])) for srt in sorts]):
            names = [None] * len(occ)
            for srt, rg in zip(sorts, choice):
                for pos, blk in zip(by_sort[srt], rg):
                    names[pos] = blk
            out.append(name_variables(sh, names))
    return out


def variables(p, acc):
    if p[0] == 'var':
        acc.add((p[1], p[2]))
    elif p[0] in ('inl', 'inr'):
        variables(p[1], acc)
    elif p[0] == 'pair':
        variables(p[1], acc)
        variables(p[2], acc)
    return acc


def instantiate(p, env):
    if p[0] == 'var':
        return env[(p[1], p[2])]
    if p[0] == 'unit':
        return '*'
    if p[0] in ('inl', 'inr'):
        return (p[0], instantiate(p[1], env))
    return (instantiate(p[1], env), instantiate(p[2], env))


def instances(p):
    vs = sorted(variables(p, set()), key=repr)
    return frozenset(instantiate(p, dict(zip(vs, ch)))
                     for ch in itertools.product(*[values(s) for s, _ in vs]))


# ---- the code D and its three values ----
V0, V1, VJ = ('inl', '*'), ('inr', ('inl', '*')), ('inr', ('inr', '*'))
NAME = {V0: '0', V1: '1', VJ: 'j'}


def triple(v):
    return (NAME[v[0]], NAME[v[1][0]], NAME[v[1][1]])


def ground(v):
    """The ground pattern of a value of sort D."""
    return {V0: ('inl', ('unit',)), V1: ('inr', ('inl', ('unit',))), VJ: ('inr', ('inr', ('unit',)))}[v]


def tpat(e, a, z):
    return ('pair', e, ('pair', a, z))


def dvar(n):
    return ('var', D, n)


def main():
    out = [f"Python {platform.python_version()}", ""]
    ambient = values(T)
    out.append(f"ambient ground values at T = D x (D x D): {len(ambient)}")

    guards = {
        '(j,x,y)': tpat(ground(VJ), dvar('x'), dvar('y')),
        '(x,j,y)': tpat(dvar('x'), ground(VJ), dvar('y')),
        '(x,y,j)': tpat(dvar('x'), dvar('y'), ground(VJ)),
        '(1,1,x)': tpat(ground(V1), ground(V1), dvar('x')),
    }
    ginst = {n: instances(g) for n, g in guards.items()}
    guard_sizes = [len(ginst[n]) for n in guards]
    union = frozenset().union(*ginst.values())
    complement = [v for v in ambient if v not in union]
    out.append(f"guard instance-set sizes {guard_sizes}; union {len(union)} distinct values; "
               f"complement {len(complement)}: {sorted(triple(v) for v in complement)}")

    valid = [v for v in ambient
             if all(c in '01' for c in triple(v)) and int(triple(v)[0]) * int(triple(v)[1]) == 0]
    out.append(f"valid codes (e,a,z in {{0,1}}, e*a = 0): {len(valid)}; "
               f"equal to the guards' complement: {set(valid) == set(complement)}")
    valid_set = frozenset(valid)

    # ---- pattern census ----
    out.append("")
    out.append("## Pattern census at T")
    variants = {
        'variables at every sort (1, 1+1, D, DxD, T) [my reading]': {UNIT, BOOL, D, DD, T},
        'no variables at the unit sort': {BOOL, D, DD, T},
        'no variables at 1 or 1+1': {D, DD, T},
        'variables at D only': {D},
    }
    main_stats = None
    for label, vs in variants.items():
        pats = patterns(T, vs)
        n_shapes = len(shapes(T, vs))
        comparisons = 0
        admitted = []
        iff_ok = True
        distinct_sets = set()
        for p in pats:
            I = instances(p)
            distinct_sets.add(I)
            disjoint = True
            for g in guards:
                comparisons += 1
                if I & ginst[g]:
                    disjoint = False
            if disjoint != (I <= valid_set):
                iff_ok = False
            if disjoint:
                admitted.append((p, I))
        with_vars = sum(1 for p, _ in admitted if variables(p, set()))
        singleton = all(len(I) == 1 for _, I in admitted)
        classes = {I for _, I in admitted}
        class_sizes = sorted(sum(1 for _, J in admitted if J == I) for I in classes)
        nonsingleton_without_reserve = sum(
            1 for p in pats
            if len(instances(p)) > 1 and not any('j' in triple(v) for v in instances(p)))
        out.append(f"* {label}: constructor shapes {n_shapes}; patterns {len(pats)}; "
                   f"guard comparisons {comparisons}; admitted {len(admitted)} "
                   f"({with_vars} with used variables); rejected {len(pats) - len(admitted)}; "
                   f"all admitted singleton: {singleton}; "
                   f"'disjoint from all guards iff all instances valid' holds for every pattern: {iff_ok}; "
                   f"distinct instance sets of admitted patterns (classes): {len(classes)}, with {class_sizes} patterns each; "
                   f"distinct instance sets of all patterns: {len(distinct_sets)}; "
                   f"nonsingleton instance sets with no reserve j: {nonsingleton_without_reserve}")
        if main_stats is None:
            main_stats = dict(patterns=len(pats), comparisons=comparisons, admitted=len(admitted),
                              with_vars=with_vars, rejected=len(pats) - len(admitted),
                              singleton=singleton, iff=iff_ok, classes=len(classes))

    # ---- the lift-table law on C2 ----
    out.append("")
    out.append("## Lift-table law, C2 (16 binary candidates (e, a, z0, z1))")

    def mul2(a, x, y):
        return ((x[0] + y[0]) % 2, (x[1] + y[1] + a * x[0] * y[0]) % 2)

    lift_valid = []
    lift_valid_alt = []
    for e, a, z0, z1 in itertools.product(range(2), repeat=4):
        z = (z0, z1)
        f = lambda th: ((e * th) % 2, z[th])
        hom = all(mul2(a, f(s), f(t)) == f((s + t) % 2) for s in range(2) for t in range(2))
        if hom:
            lift_valid.append((e, a, z0, z1))
        # alternative reading: normalised (z0 = 0) and the generator's lift squares to the identity
        if z0 == 0 and mul2(a, f(1), f(1)) == (0, 0):
            lift_valid_alt.append((e, a, z0, z1))
    out.append(f"candidates 16; valid as homomorphisms theta -> (e*theta, z_theta) into E_a: "
               f"{len(lift_valid)}: {lift_valid}")
    out.append(f"alternative reading (z0 = 0 and generator lift squares to identity): "
               f"{len(lift_valid_alt)}; same set: {lift_valid == lift_valid_alt}")
    out.append(f"valid (e, a, z1) equal to the six valid codes (e, a, z): "
               f"{sorted((str(e), str(a), str(z1)) for e, a, _, z1 in lift_valid) == sorted(triple(v) for v in valid)}")

    # ---- closed-row compatibility ----
    out.append("")
    out.append("## Closed-row compatibility (H8-14c)")
    F = [((t[0], t[1]), t) for t in sorted(triple(v) for v in valid)]
    G = [(t, '*') for t in itertools.product('01', repeat=3)]
    pairs = [(i, k) for i, (_, o) in enumerate(F) for k, (inp, _) in enumerate(G) if o == inp]
    fibres = {}
    for i, _ in pairs:
        fibres[F[i][0]] = fibres.get(F[i][0], 0) + 1
    counts = [fibres.get(p, 0) for p in itertools.product('01', repeat=2)]
    out.append(f"F rows {len(F)}; G rows {len(G)}; compatible row-index pairs {len(pairs)}; "
               f"counts over (e,a) = (0,0),(0,1),(1,0),(1,1): {counts}")

    # ---- cyclic generator checks ----
    out.append("")
    out.append("## Cyclic generator checks (E_a over C_n, carry cocycle)")
    gen_counts, gen_agree, table_ok = [], True, True
    for n in (2, 3, 4, 5):
        def mul(a, x, y, n=n):
            return ((x[0] + y[0]) % n, (x[1] + y[1] + a * ((x[0] + y[0]) // n)) % n)
        cands = 0
        nvalid = 0
        for eps in (0, 1):
            for a in range(n):
                for z in range(n):
                    cands += 1
                    g, acc = (eps % n, z), (0, 0)
                    for _ in range(n):
                        acc = mul(a, acc, g)
                    ok = acc == (0, 0)
                    nvalid += ok
                    if ok != ((a * eps) % n == 0):
                        gen_agree = False
        # the full table law: all n^n tables z, theta -> (eps*theta, z_theta) a homomorphism
        per = {}
        for eps in (0, 1):
            for a in range(n):
                cnt = 0
                for z in itertools.product(range(n), repeat=n):
                    f = lambda th: ((eps * th) % n, z[th])
                    if all(mul(a, f(s), f(t)) == f((s + t) % n) for s in range(n) for t in range(n)):
                        cnt += 1
                per[(eps, a)] = cnt
                if cnt != (n if (a * eps) % n == 0 else 0):
                    table_ok = False
        gen_counts.append(cands)
        out.append(f"n = {n}: candidates (eps, a, z) {cands}; valid {nvalid}; "
                   f"full-table homomorphism counts by (eps, a): {per}")
    out.append(f"generator criterion agrees with a*eps = 0 mod n everywhere: {gen_agree}; "
               f"full-table counts are n when a*eps = 0 mod n and 0 otherwise: {table_ok}")

    # ---- axis-aligned cylinders and covers ----
    out.append("")
    out.append("## Axis-aligned cylinders at T and covers of the invalid values")
    names = ['0', '1', 'j']
    cyls = list(itertools.product(names + ['*'], repeat=3))
    amb = [triple(v) for v in ambient]
    vt = {triple(v) for v in valid}
    invalid = frozenset(t for t in amb if t not in vt)

    def members(c):
        return frozenset(t for t in amb if all(ci == '*' or ci == ti for ci, ti in zip(c, t)))

    safe = [c for c in cyls if members(c) and not (members(c) & vt)]
    mem = {c: members(c) for c in safe}
    out.append(f"cylinders {len(cyls)} (all nonempty); safe (no valid code inside) {len(safe)}; "
               f"invalid values {len(invalid)}")
    cand_counts, covers = [], []
    for k in (1, 2, 3, 4):
        n = 0
        for combo in itertools.combinations(safe, k):
            n += 1
            if frozenset().union(*[mem[c] for c in combo]) == invalid:
                covers.append(combo)
        cand_counts.append(n)
    out.append(f"candidate covers of size 1,2,3,4: {cand_counts}; covers found: {len(covers)}")
    for c in covers:
        out.append(f"  cover: {[''.join(x) for x in c]}")
    displayed = {('j', '*', '*'), ('*', 'j', '*'), ('*', '*', 'j'), ('1', '1', '*')}
    out.append(f"the only cover is the four displayed guards: "
               f"{len(covers) == 1 and set(covers[0]) == displayed}")
    # H8-14b's hand witnesses
    wit = [('j', '0', '0'), ('0', 'j', '0'), ('0', '0', 'j'), ('1', '1', '0')]
    two = all(('0', '0', '0') in members(c) for c in cyls
              for w1, w2 in itertools.combinations(wit, 2) if w1 in members(c) and w2 in members(c))
    out.append(f"every cylinder containing two of the witnesses {wit} contains (0,0,0): {two}")

    # ---- comparison with the note (the only place its numbers appear) ----
    out.append("")
    out.append("## Comparison with H8-14 as posted")
    rep = [
        ("patterns enumerated", 814, main_stats['patterns']),
        ("guard-disjointness comparisons", 3256, main_stats['comparisons']),
        ("admitted patterns", 90, main_stats['admitted']),
        ("admitted with used variables", 84, main_stats['with_vars']),
        ("rejected patterns", 724, main_stats['rejected']),
        ("all admitted singleton", True, main_stats['singleton']),
        ("guard membership iff all instances valid", True, main_stats['iff']),
        ("ground ambient", 27, len(ambient)),
        ("guard sizes", [9, 9, 9, 3], guard_sizes),
        ("union of guards (H8-14b)", 21, len(union)),
        ("admissible triples", 6, len(valid)),
        ("lift-table candidates valid (of 16)", 6, len(lift_valid)),
        ("closed-row compatible pairs", 6, len(pairs)),
        ("closed-row counts", [2, 2, 2, 0], counts),
        ("cyclic candidates n=2..5", [8, 18, 32, 50], gen_counts),
        ("cyclic agreement with a*eps = 0 mod n", True, gen_agree),
        ("safe cylinders", 40, len(safe)),
        ("cover candidates sizes 1..4", [40, 780, 9880, 91390], cand_counts),
        ("covers of size <= 4", 1, len(covers)),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
