"""An ABSTRACT model of the pole and of composition by execution on per-star arrows, to compare candidate invariants.
It is my reading of three Lean facts, not Lean itself:
  (1) composite_perStarArrows: a composite's occurrences are the pairs of stars with a nonempty joined relation, each
      carrying that joined relation;
  (2) not_psh_of_not_splitsWellShaped: a constellation with two stars whose input guards share a closed value fails every test;
  (3) D1-b: on well-split arrows, the pole sees exactly the relation.
Sorts: 1 = {*}, 2 = {l, r}. A star A -> B is a nonempty relation {(t.s, u.s)} for patterns t, u: a rectangle P x Q of
pattern sets, or the diagonal when A = B = 2. A family is a finite multiset of stars.
Observation of a family: ILL if two of its stars have intersecting domains, else its relation (possibly empty).
Contexts: h after F after p, for families p : X -> A and h : B -> Y with at most two stars each, X, Y in {1, 2}.
Usage: python3 -I abstract_ctx.py"""
import itertools
VAL = {1: ('*',), 2: ('l', 'r')}
def pats(s): return [frozenset([v]) for v in VAL[s]] + ([frozenset(VAL[s])] if len(VAL[s]) > 1 else [])
def stars(a, b):
    out = {frozenset((x, y) for x in P for y in Q) for P in pats(a) for Q in pats(b)}
    if a == b == 2: out.add(frozenset((x, x) for x in VAL[2]))
    return sorted(out, key=sorted)
def comp(S, R):  # S after R
    return frozenset((x, z) for (x, y) in R for (y2, z) in S if y == y2)
def compose(G, F):
    return tuple(sorted((c for c in (comp(S, R) for R in F for S in G) if c), key=sorted))
def dom(R): return frozenset(x for x, _ in R)
def obs(F):
    for i in range(len(F)):
        for j in range(i + 1, len(F)):
            if dom(F[i]) & dom(F[j]): return 'ILL'
    return ('OK', frozenset().union(*F) if F else frozenset())
def families(a, b, n):
    S = stars(a, b)
    return [tuple(c) for k in range(n + 1) for c in itertools.combinations_with_replacement(S, k)]
def run(a, b, nmax):
    ctx = [(p, h) for X in (1, 2) for Y in (1, 2) for p in families(X, a, 2) for h in families(b, Y, 2)]
    fams = families(a, b, nmax)
    sig = {F: tuple(obs(compose(h, compose(F, p))) for p, h in ctx) for F in fams}
    rect = [(P, Q) for P in pats(a) for Q in pats(b)]
    hit = lambda F: tuple(min(2, sum(1 for R in F if any((x, y) in R for x in P for y in Q))) for P, Q in rect)
    trunc = lambda F: tuple(sorted((tuple(sorted(R)), min(2, F.count(R))) for R in set(F)))
    exact = lambda F: tuple(sorted(tuple(sorted(R)) for R in F))
    def classes(key): return len({key(F) for F in fams})
    def refines(fine, coarse):          # equal `fine` implies equal `coarse`
        m = {}
        return all(m.setdefault(fine(F), coarse(F)) == coarse(F) for F in fams)
    ctxkey = lambda F: sig[F]
    print(f"{a} -> {b}: {len(stars(a, b))} star relations; {len(fams)} families of at most {nmax} stars; {len(ctx)} contexts")
    print(f"  classes: contextual {classes(ctxkey)}; truncated hitting on pattern rectangles {classes(hit)}; "
          f"truncated branch multiset {classes(trunc)}; exact multiset {classes(exact)}")
    print(f"  hitting function = contextual equivalence: {refines(hit, ctxkey) and refines(ctxkey, hit)}; "
          f"truncated multiset sound: {refines(trunc, ctxkey)}; complete: {refines(ctxkey, trunc)}")
    well = [F for F in fams if obs(F) != 'ILL']
    part = lambda F: (frozenset().union(*F) if F else frozenset(), frozenset(dom(R) for R in F))
    m = {}; ok1 = all(m.setdefault(part(F), sig[F]) == sig[F] for F in well)
    m = {}; ok2 = all(m.setdefault(sig[F], part(F)) == part(F) for F in well)
    print(f"  well-split families: {len(well)}; (relation, guard partition) = contextual equivalence on them: {ok1 and ok2}")
    return fams, sig, trunc
fams, sig, trunc = run(2, 1, 3)
G = frozenset((x, '*') for x in VAL[2]); T = frozenset([('l', '*')])
key = lambda *rs: tuple(sorted(rs, key=sorted))
print(f"  two identical branches vs three: same contextual class: {sig[key(G, G)] == sig[key(G, G, G)]}")
print(f"  (R, R, T) with T inside R, vs (R, R): same contextual class: {sig[key(G, G, T)] == sig[key(G, G)]}; same truncated multiset: {trunc(key(G, G, T)) == trunc(key(G, G))}")
print(f"  one generic branch vs the two split branches: same class: {sig[key(G)] == sig[key(T, frozenset([('r', '*')]))]}")
run(2, 2, 3)
run(1, 2, 3)
