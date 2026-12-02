"""Blind reproduction of the computations reported in H8-3 (issue #58, comment 7340208200),
end of section H8-3a: "Python checked right-comb suffix pattern property n=0..7 and 1,678
function-composition triples for cardinalities 0..3".

My reading of the note's definitions (H8-3a).

* D_0 = 1, D_(n+1) = 1 + D_n; j_0 = unit, j_(n+1) = inr(j_n); valid codes S_n = values of D_n
  other than j_n (n of them).
* Patterns at D_n: a variable of the sort at hand, the unit constant at 1, inl/inr of a pattern
  (no base constructors, no case operations).  A pattern at D_n has at most one variable.
  MY CONVENTION: a variable may stand at the unit sort too.
* "Suffix pattern property": the note states the lemma "every typed generated term at D_n with
  more than one closed instance contains j_n among its instances".  I test that, and the
  stronger statement that every instance set is a singleton or a suffix {k-th value, ..., j_n}
  of the value list.
* Function-composition triples: for cardinalities m, n, p in 0..3 and all f : S_m -> S_n,
  g : S_n -> S_p, the extensions f+ (j_m |-> j_n) satisfy g+ f+ = (g f)+.  One "triple" =
  one composable pair (f, g) (with its composite).

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-3.py
"""
import itertools
import platform

UNIT = ('1',)


def comb(n):
    return UNIT if n == 0 else ('+', UNIT, comb(n - 1))


def values(s):
    if s == UNIT:
        return ['*']
    return [('inl', v) for v in values(s[1])] + [('inr', v) for v in values(s[2])]


def patterns(s):
    out = [('var', s)]
    if s == UNIT:
        out.append(('unit',))
    else:
        out += [('inl', p) for p in patterns(s[1])] + [('inr', p) for p in patterns(s[2])]
    return out


def instances(p):
    if p[0] == 'var':
        return set(values(p[1]))
    if p[0] == 'unit':
        return {'*'}
    return {(p[0], v) for v in instances(p[1])}


def main():
    out = [f"Python {platform.python_version()}", "", "## Right-comb codes D_n"]
    lemma_ok = suffix_ok = singleton_ok = True
    rows = []
    for n in range(8):
        s = comb(n)
        vals = values(s)                 # in order: inl *, inr(inl *), ..., j_n last
        j = vals[-1]
        pats = patterns(s)
        sets = set()
        for p in pats:
            I = instances(p)
            sets.add(frozenset(I))
            if len(I) > 1 and j not in I:
                lemma_ok = False
            if len(I) > 1 and I != set(vals[len(vals) - len(I):]):
                suffix_ok = False
            if j not in I and len(I) != 1:
                singleton_ok = False
        classes_valid = len({I for I in sets if j not in I})
        rows.append((n, len(vals), len(pats), len(sets), classes_valid))
        out.append(f"n = {n}: ambient values {len(vals)}; patterns {len(pats)}; distinct instance sets {len(sets)}; "
                   f"instance sets avoiding j_n {classes_valid} (all singletons)")
    out.append(f"every instance set with more than one element contains j_n (n = 0..7): {lemma_ok}; "
               f"every nonsingleton instance set is a suffix of the value list: {suffix_ok}; "
               f"every instance set inside S_n is a singleton: {singleton_ok}; "
               f"classes of typed points inside S_n equal n for every n: {all(r[4] == r[0] for r in rows)}")

    out.append("")
    out.append("## Function-composition triples, cardinalities 0..3")
    total = fails = 0
    by_card = {}
    for m in range(4):
        for n in range(4):
            fs = list(itertools.product(range(n), repeat=m))
            for p in range(4):
                gs = list(itertools.product(range(p), repeat=n))
                for f in fs:
                    fplus = list(f) + [n]                 # codes 0..m-1 valid, m = the reserve j_m
                    for g in gs:
                        gplus = list(g) + [p]
                        total += 1
                        gf = [g[f[x]] for x in range(m)]
                        if [gplus[fplus[x]] for x in range(m + 1)] != gf + [p]:
                            fails += 1
                by_card[(m, n, p)] = len(fs) * len(gs)
    homs = {(m, n): n ** m for m in range(4) for n in range(4)}
    # ambient functions preserving the reserve and the valid part, against functions S_m -> S_n
    restrict_ok = True
    for m in range(4):
        for n in range(4):
            amb = [F for F in itertools.product(range(n + 1), repeat=m + 1)
                   if F[m] == n and all(F[x] < n for x in range(m))]
            if len(amb) != n ** m:
                restrict_ok = False
    out.append(f"composable pairs (f, g) over all (m, n, p): {total}; failures of g+ f+ = (g f)+: {fails}")
    out.append(f"arrows 0 -> n: {[homs[(0, n)] for n in range(4)]}; arrows m -> 0 for m > 0: {[homs[(m, 0)] for m in range(1, 4)]}; "
               f"reserve-and-valid-preserving ambient functions biject with functions S_m -> S_n: {restrict_ok}")

    out.append("")
    out.append("## Comparison with H8-3 as posted")
    rep = [
        ("right-comb suffix pattern property n = 0..7", True, lemma_ok and suffix_ok),
        ("function-composition triples for cardinalities 0..3", 1678, total),
        ("composition preserved", 0, fails),
        ("one arrow from 0 to any n; none from m > 0 to 0", [[1, 1, 1, 1], [0, 0, 0]],
         [[homs[(0, n)] for n in range(4)], [homs[(m, 0)] for m in range(1, 4)]]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
