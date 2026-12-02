"""Product contexts in the ABSTRACT model of the pole on per-star arrows. Like abstract_ctx.py, this is my reading of
Lean facts, not Lean itself:
  (1) composite_perStarArrows: a composite's occurrences are the pairs of stars with a nonempty joined relation;
  (2) not_psh_of_not_splitsWellShaped: a constellation with two stars whose input guards share a closed value fails
      every test;
  (3) D1-b: on well-split arrows the pole sees exactly the relation;
  (4) pairing_bijection (#519): a pairing's occurrences are the compatible pairs of stars, each with the joint relation.
Sorts are powers of 2 = {0, 1}, written by their number of coordinates: 1 has none, 2 has one, 2 x 2 has two.
A star A -> B is the instance set of one pattern of sort A x B: each coordinate is a constant or a variable, and a
variable may repeat. A family is a finite multiset of stars.
Observation of a family: ILL if two of its stars have intersecting domains, else its relation (possibly empty).
Sequential contexts: h after F after p.   Product contexts: h after <F, G> after p, and h after <G, F> after p.
Usage: python3 -I product_ctx.py            (2 -> 1, 1 -> 2, 2 -> 2; contexts of at most two stars a piece)
       python3 -I product_ctx.py wide [n]   (2 x 2 -> 2, 2 -> 2 x 2; families of at most n stars, default 2; one-star contexts)"""
import itertools, sys

def partitions(xs):
    if not xs:
        yield []
        return
    for p in partitions(xs[1:]):
        yield [[xs[0]]] + p
        for i in range(len(p)):
            yield p[:i] + [[xs[0]] + p[i]] + p[i + 1:]

def pattern_sets(n):
    out = set()
    for consts in itertools.product((0, 1, None), repeat=n):
        free = [i for i in range(n) if consts[i] is None]
        for part in partitions(free):
            inst = set()
            for vals in itertools.product((0, 1), repeat=len(part)):
                t = list(consts)
                for block, v in zip(part, vals):
                    for i in block:
                        t[i] = v
                inst.add(tuple(t))
            out.add(frozenset(inst))
    return sorted(out, key=sorted)

_STARS = {}
def stars(a, b):
    if (a, b) not in _STARS:
        _STARS[a, b] = [frozenset((t[:a], t[a:]) for t in Z) for Z in pattern_sets(a + b)]
    return _STARS[a, b]

def families(a, b, n):
    return [tuple(c) for k in range(n + 1) for c in itertools.combinations_with_replacement(stars(a, b), k)]

_ID = {}
def rid(r):                       # a stable order on relations, to compare multisets
    return _ID.setdefault(r, len(_ID))
_COMP = {}
def comp(S, R):                   # S after R
    k = (S, R)
    if k not in _COMP:
        _COMP[k] = frozenset((x, z) for (x, y) in R for (y2, z) in S if y == y2)
    return _COMP[k]
def pair(R, S):                   # <R, S>: x |-> (y, z)
    return frozenset((x, y + z) for (x, y) in R for (x2, z) in S if x == x2)

def norm(rels):
    return tuple(sorted((r for r in rels if r), key=rid))
def post(vec, h):                 # vec: for each star of the hole's type, the multiset of its occurrences so far
    return tuple(norm(comp(S, R) for R in rels for S in h) for rels in vec)
def pre(vec, p):
    return tuple(norm(comp(R, P) for R in rels for P in p) for rels in vec)

def summary(rels):                # what an observation needs from one star's occurrences
    doms = [frozenset(x for x, _ in r) for r in rels]
    self_ill = any(doms[i] & doms[j] for i in range(len(doms)) for j in range(i + 1, len(doms)))
    return (frozenset().union(*doms) if doms else frozenset(), self_ill, frozenset().union(*rels) if rels else frozenset())

def columns(a, b, product, seq_sorts, nctx):
    """The distinct context actions on the stars a -> b, as tuples of summaries."""
    base = tuple((R,) for R in stars(a, b))
    mids, count = set(), 0
    for Y in seq_sorts:
        for h in families(b, Y, nctx):
            mids.add((0, post(base, h))); count += 1
    seq_mid = len(mids)
    if product:
        for C in (0, 1):
            for G in families(a, C, nctx):
                left = tuple(norm(pair(R, S) for S in G) for R in stars(a, b))
                right = tuple(norm(pair(S, R) for S in G) for R in stars(a, b))
                for Y in (0, 1):
                    for h in families(b + C, Y, nctx):
                        mids.add((1, post(left, h))); count += 1
                    for h in families(C + b, Y, nctx):
                        mids.add((1, post(right, h))); count += 1
    cols, total = set(), 0
    for tag, mid in mids:
        for X in (seq_sorts if tag == 0 else (0, 1)):
            for p in families(X, a, nctx):
                cols.add(tuple(summary(rels) for rels in pre(mid, p))); total += 1
    return cols, count, total

def observe(F, col, index):
    idx = [index[R] for R in F]
    if any(col[i][1] for i in idx):
        return 'ILL'
    for i in range(len(idx)):
        for j in range(i + 1, len(idx)):
            if col[idx[i]][0] & col[idx[j]][0]:
                return 'ILL'
    return frozenset().union(*(col[i][2] for i in idx)) if idx else frozenset()

def classes_of(fams, cols, index):
    cls = {F: 0 for F in fams}
    for col in cols:
        seen = {}
        for F in fams:
            cls[F] = seen.setdefault((cls[F], observe(F, col, index)), len(seen))
    return cls

def same_partition(fams, k1, k2):
    m12, m21 = {}, {}
    return all(m12.setdefault(k1(F), k2(F)) == k2(F) and m21.setdefault(k2(F), k1(F)) == k1(F) for F in fams)
def refines(fams, fine, coarse):
    m = {}
    return all(m.setdefault(fine(F), coarse(F)) == coarse(F) for F in fams)

def hit(F, windows):              # capped number of stars meeting each window
    return tuple(min(2, sum(1 for R in F if R & W)) for W in windows)

def show(R):
    return '{' + ', '.join(''.join('lr'[v] for v in x) + '>' + ''.join('lr'[v] for v in y) for x, y in sorted(R)) + '}'

def run(a, b, nmax, nctx):
    name = {0: '1', 1: '2', 2: '2x2'}
    fams = families(a, b, nmax)
    index = {R: i for i, R in enumerate(stars(a, b))}
    rect = [frozenset((x, y) for x in P for y in Q)
            for P in (frozenset(t for t in Z) for Z in pattern_sets(a)) for Q in (frozenset(t for t in Z) for Z in pattern_sets(b))]
    pats = stars(a, b)
    rect_key = lambda F: hit(F, rect)
    pat_key = lambda F: hit(F, pats)
    trunc = lambda F: tuple(sorted((rid(R), min(2, F.count(R))) for R in set(F)))
    seq_cols, n1, t1 = columns(a, b, False, (0, 1, 2), nctx)
    all_cols, n2, t2 = columns(a, b, True, (0, 1, 2), nctx)
    seq = classes_of(fams, seq_cols, index)
    both = classes_of(fams, all_cols, index)
    n = lambda key: len({key(F) for F in fams})
    print(f"{name[a]} -> {name[b]}: {len(pats)} star relations, {len(fams)} families of at most {nmax} stars; "
          f"pattern windows {len(pats)}, of which rectangles {len(set(rect))}")
    print(f"  sequential contexts: {t1} (distinct actions {len(seq_cols)}); with product contexts: {t2} (distinct actions {len(all_cols)})")
    print(f"  classes: sequential {n(seq.get)}; sequential and product {n(both.get)}; "
          f"capped hitting on rectangles {n(rect_key)}; capped hitting on all patterns {n(pat_key)}; capped multiset {n(trunc)}")
    print(f"  sequential = hitting on rectangles: {same_partition(fams, seq.get, rect_key)}")
    print(f"  sequential and product = hitting on all patterns: {same_partition(fams, both.get, pat_key)}")
    print(f"  capped multiset refines the product classes: {refines(fams, trunc, both.get)}; equals them: {same_partition(fams, trunc, both.get)}")
    groups = {}
    for F in fams:
        groups.setdefault(seq[F], []).append(F)
    order = {F: i for i, F in enumerate(fams)}       # tuples of sets are only partially ordered by <
    split = [(F, G) for g in groups.values() for F in g for G in g if order[F] < order[G] and both[F] != both[G]]
    if split:
        F, G = min(split, key=lambda fg: (len(fg[0]) + len(fg[1]), order[fg[0]], order[fg[1]]))
        print(f"  pairs equal for sequential contexts and separated by a product context: {len(split)}; a smallest:")
        print(f"    {' + '.join(show(R) for R in F)}   against   {' + '.join(show(R) for R in G)}")
        extra = [W for W in pats if W not in set(rect) and min(2, sum(1 for R in F if R & W)) != min(2, sum(1 for R in G if R & W))]
        print(f"    windows that are not rectangles and tell them apart: {'; '.join(show(W) for W in extra)}")
    well = [F for F in fams if observe(F, tuple(summary((R,)) for R in stars(a, b)), index) != 'ILL']
    wellset = set(well)
    print(f"  well-split families: {len(well)}; product contexts separate two that sequential contexts do not: "
          f"{any(F in wellset and G in wellset for F, G in split)}")
    sys.stdout.flush()
    return fams, seq, both, index

if len(sys.argv) > 1 and sys.argv[1] == 'wide':      # a second data point: a product sort at one end, one-star contexts
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    run(2, 1, n, 1)
    run(1, 2, n, 1)
    sys.exit(0)
run(1, 0, 3, 2)
run(0, 1, 3, 2)
fams, seq, both, index = run(1, 1, 3, 2)

# The hand example, and the context that separates it.
D = frozenset((((v,), (v,))) for v in (0, 1)); LR = frozenset([((0,), (1,))]); LL = frozenset([((0,), (0,))]); RR = frozenset([((1,), (1,))])
key = lambda *rs: tuple(sorted(rs, key=lambda R: stars(1, 1).index(R)))
canon = {tuple(sorted(F, key=lambda R: stars(1, 1).index(R))): F for F in fams}
F1, F2 = canon[key(D, LR)], canon[key(LL, LR, RR)]
print(f"hand example: identity + (l>r) against (l>l) + (l>r) + (r>r): sequentially equal {seq[F1] == seq[F2]}; separated with products {both[F1] != both[F2]}")
p = (frozenset([((), (0,)), ((), (1,))]),)                       # 1 -> 2, the generic star
h = (frozenset([((0, 0), ()), ((1, 1), ())]),)                   # 2 x 2 -> 1, the star whose input is the pattern (y, y)
for nm, F in (("identity + (l>r)", (D, LR)), ("(l>l) + (l>r) + (r>r)", (LL, LR, RR))):
    occ = [c for c in (comp(S, comp(pair(R, D), P)) for R in F for P in p for S in h) if c]
    print(f"  h after <F, id> after p, for F = {nm}: {len(occ)} occurrence(s) -> {'ILL' if len(occ) > 1 else 'a member of 1 -> 1' if occ else 'empty'}")
