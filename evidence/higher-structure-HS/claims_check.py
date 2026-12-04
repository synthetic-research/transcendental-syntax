"""Combinatorial check of the coordinator's claims 1-3 (design study HS).

The model is semantic, and it implements only statements that are proved in Lean at
e4b29ddb; it does not run stellar execution.
- An arrow of the case-defined fragment is read through its guarded partition: a partition
  of the closed values of its domain into blocks, each the instance set of one typed pattern
  (pairwise disjoint, covering: SplitsWellShaped + ExhaustiveAt), and its function on closed
  values (functionOf).
- Composition by actual cut: blocks are the nonempty B_k cap f^-1(B'_j), the function is the
  composite (ContextualCuts.guardedPartitionLaw_holds).
- Class multiplicity against a split test [-i(c)] + H (H an exhaustive disjoint split at the
  codomain): 1 + sum over unmatched stars j of #{s : t_j meets h_s} + #{s : no t_k meets h_s}
  (ContextualSufficiencyFull.splitCensus_holds), where t_j meets h_s iff f(B_j) meets [[h_s]]
  (outputMeetsSemantic_holds).
- Against #564's tests with the co-point empty or epsilon, and against typed points with
  variables, the count is the number of stars (multiplicityContract_holds, varPointCensus).
- Selected pairing <f, g> (PairingContexts): blocks the nonempty B_k cap B'_j, function
  x -> (f x, g x).

Arrows modelled: every function that is constant on the blocks of a realisable partition
(closed outputs, which every function between finite types has on the discrete partition),
and the one-star identity [(z, z)] (trivial partition, identity function).
"""

from itertools import product, permutations

# ---------- finite generated types: closed values and pattern instance sets ----------

ONE = 'u'
A2, B2 = 'a', 'b'                   # 2 = 1 + 1: a = inl *, b = inr *
A3, B3, C3 = 'p', 'q', 'r'          # 3 = 1 + (1 + 1): p = inl *, q = inr(inl *), r = inr(inr *)

TYPES = {
    '1': [ONE],
    '2': [A2, B2],
    '3': [A3, B3, C3],
}
TYPES['2x2'] = [(x, y) for x in TYPES['2'] for y in TYPES['2']]

# Instance sets of typed patterns (variables, constructors, and for 2x2 the rectangles and the
# non-linear diagonal pair(y, y)).
PATTERN_SETS = {
    '1': [frozenset([ONE])],
    '2': [frozenset([A2, B2]), frozenset([A2]), frozenset([B2])],
    '3': [frozenset([A3, B3, C3]), frozenset([A3]), frozenset([B3, C3]),
          frozenset([B3]), frozenset([C3])],
}
_rect = []
for P in PATTERN_SETS['2']:
    for Q in PATTERN_SETS['2']:
        _rect.append(frozenset((x, y) for x in P for y in Q))
_rect.append(frozenset([(A2, A2), (B2, B2)]))   # pair(y, y)
PATTERN_SETS['2x2'] = sorted(set(_rect), key=lambda s: (len(s), sorted(map(str, s))))


def partitions(tname):
    """All exhaustive families of pairwise disjoint pattern instance sets (splits)."""
    vals = frozenset(TYPES[tname])
    sets = PATTERN_SETS[tname]
    out = []

    def go(remaining, chosen):
        if not remaining:
            out.append(tuple(sorted(chosen, key=lambda s: sorted(map(str, s)))))
            return
        x = min(remaining, key=str)
        for s in sets:
            if x in s and s <= remaining:
                go(remaining - s, chosen + [s])

    go(vals, [])
    return sorted(set(out), key=str)


SPLITS = {t: partitions(t) for t in TYPES}

# ---------- arrows ----------


class Arrow:
    def __init__(self, dom, cod, blocks, fun, name=''):
        self.dom, self.cod = dom, cod
        self.blocks = tuple(blocks)          # list of frozensets of closed values
        self.fun = dict(fun)                  # closed value -> closed value
        self.name = name

    def __repr__(self):
        return self.name or f'<{self.dom}->{self.cod} {len(self.blocks)} stars>'


def constant_block_arrows(dom, cod):
    res = []
    for P in SPLITS[dom]:
        for outs in product(TYPES[cod], repeat=len(P)):
            fun = {}
            for blk, o in zip(P, outs):
                for x in blk:
                    fun[x] = o
            res.append(Arrow(dom, cod, P, fun))
    return res


def one_star_identity(t):
    return Arrow(t, t, [frozenset(TYPES[t])], {x: x for x in TYPES[t]}, f'id1_{t}')


def discrete(t, cod, fun, name=''):
    return Arrow(t, cod, [frozenset([x]) for x in TYPES[t]], fun, name)


ARROWS = {}
for d in TYPES:
    for c in TYPES:
        if d == '2x2' and c == '2x2':
            continue  # not needed, keeps the search small
        lst = constant_block_arrows(d, c)
        if d == c:
            lst.append(one_star_identity(d))
        ARROWS[(d, c)] = lst


def compose(f, g):
    """g . f, by the guarded-partition law of an actual cut."""
    assert f.cod == g.dom
    blocks = []
    for Bk in f.blocks:
        for Bj in g.blocks:
            s = frozenset(x for x in Bk if f.fun[x] in Bj)
            if s:
                blocks.append(s)
    fun = {x: g.fun[f.fun[x]] for x in TYPES[f.dom]}
    return Arrow(f.dom, g.cod, blocks, fun)


def pairing(f, g):
    """<f, g> by selected pairing: common refinement of the blocks."""
    assert f.dom == g.dom
    blocks = []
    for Bk in f.blocks:
        for Bj in g.blocks:
            s = Bk & Bj
            if s:
                blocks.append(s)
    cod = f.cod + 'x' + g.cod
    fun = {x: (f.fun[x], g.fun[x]) for x in TYPES[f.dom]}
    return Arrow(f.dom, cod, blocks, fun)

# ---------- the observations ----------


def split_count(f, c, G):
    """Class multiplicity at [-i(c)] + H, by the census (SplitIndex)."""
    k0 = [k for k, B in enumerate(f.blocks) if c in B]
    assert len(k0) == 1
    k0 = k0[0]
    image = {f.fun[x] for x in TYPES[f.dom]}
    legs = 0
    for j, B in enumerate(f.blocks):
        if j == k0:
            continue
        img = {f.fun[x] for x in B}
        legs += sum(1 for h in G if img & h)
    lone = sum(1 for h in G if not (image & h))
    return 1 + legs + lone


def profile(f):
    """The counts at every split test and at the epsilon/empty and variable-point tests."""
    prof = {('stars',): len(f.blocks)}
    for c in TYPES[f.dom]:
        for G in SPLITS[f.cod]:
            prof[('split', c, G)] = split_count(f, c, G)
    return prof

# ---------- claim 1: closed outputs ----------


def claim1():
    bad = 0
    total = 0
    for (d, cod), lst in ARROWS.items():
        for f in lst:
            if f.name.startswith('id1_'):
                continue  # its output is a variable
            for c in TYPES[d]:
                for G in SPLITS[cod]:
                    image = {f.fun[x] for x in TYPES[d]}
                    lone = sum(1 for h in G if not (image & h))
                    total += 1
                    if split_count(f, c, G) != len(f.blocks) + lone:
                        bad += 1
    return total, bad

# ---------- claim 2: contexts by chains of cuts ----------


def chain_contexts(hole_t, max_holes=2):
    """Contexts C[-] = q . (-) . r_m . ... . (-) . p with 1..max_holes occurrences of the hole
    (hole : hole_t -> hole_t), p : T -> hole_t, r : hole_t -> hole_t, q : hole_t -> T'."""
    ctxs = []
    pre = [p for (d, c), l in ARROWS.items() if c == hole_t for p in l]
    post = [q for (d, c), l in ARROWS.items() if d == hole_t and c != '2x2' for q in l]
    mids = ARROWS[(hole_t, hole_t)]
    for p in pre:
        for q in post:
            ctxs.append((p, [], q))
            if max_holes >= 2:
                for r in mids:
                    ctxs.append((p, [r], q))
    return ctxs


def plug(ctx, f):
    p, mids, q = ctx
    h = compose(p, f)
    for r in mids:
        h = compose(h, r)
        h = compose(h, f)
    return compose(h, q)


def claim2_two():
    sid = discrete('2', '2', {A2: A2, B2: B2}, 'splitId2')
    swp = discrete('2', '2', {A2: B2, B2: A2}, 'swap2')
    n = 0
    diffs = []
    for ctx in chain_contexts('2', max_holes=2):
        x, y = plug(ctx, sid), plug(ctx, swp)
        n += 1
        if profile(x) != profile(y):
            diffs.append(ctx)
    return n, diffs


def claim2_three():
    vals = TYPES['3']
    idd = discrete('3', '3', {v: v for v in vals}, 'id3')
    results = {}
    for perm in permutations(vals):
        sigma = dict(zip(vals, perm))
        if all(sigma[v] == v for v in vals):
            continue
        s = discrete('3', '3', sigma, 'sigma')
        witness = None
        one_sided = None
        for ctx in chain_contexts('3', max_holes=1):
            x, y = plug(ctx, idd), plug(ctx, s)
            px, py = profile(x), profile(y)
            if px != py:
                key = next(k for k in px if px[k] != py[k])
                if witness is None:
                    witness = (ctx, key, px[key], py[key])
                p, _, q = ctx
                if (len(q.blocks) == 1 and q.dom == q.cod and q.fun == {v: v for v in vals}) \
                        and one_sided is None:
                    one_sided = (ctx, key, px[key], py[key])
        results[perm] = (witness, one_sided)
    return results


def claim2_points():
    """Global points a, b : 1 -> A (one star each), in every chain context."""
    out = {}
    for t in ['2', '3']:
        pts = [Arrow('1', t, [frozenset([ONE])], {ONE: v}, f'pt_{v}') for v in TYPES[t]]
        pre = [p for (d, c), l in ARROWS.items() if c == '1' for p in l]
        post = [q for (d, c), l in ARROWS.items() if d == t and c != '2x2' for q in l]
        same = True
        for p in pre:
            for q in post:
                profs = {str(sorted(profile(compose(compose(p, a), q)).items(), key=str))
                         for a in pts}
                if len(profs) != 1:
                    same = False
        out[t] = same
    return out


def claim2_pairing():
    """<hole, id1_2> followed by q : 2x2 -> 2, tested at 2."""
    sid = discrete('2', '2', {A2: A2, B2: B2}, 'splitId2')
    swp = discrete('2', '2', {A2: B2, B2: A2}, 'swap2')
    idg = one_star_identity('2')
    found = []
    for q in ARROWS[('2x2', '2')]:
        x = compose(pairing(sid, idg), q)
        y = compose(pairing(swp, idg), q)
        px, py = profile(x), profile(y)
        if px != py:
            key = next(k for k in px if px[k] != py[k])
            found.append((q, key, px[key], py[key]))
    return found


def fmt_arrow(f):
    blocks = ' | '.join(','.join(sorted(map(str, b))) for b in f.blocks)
    fun = ', '.join(f'{k}->{v}' for k, v in sorted(f.fun.items(), key=str))
    return f'{f.dom}->{f.cod} blocks[{blocks}] fun[{fun}]'


if __name__ == '__main__':
    print('splits per type:', {t: len(SPLITS[t]) for t in SPLITS})
    print('arrows modelled:', sum(len(l) for l in ARROWS.values()))
    t, b = claim1()
    print(f'claim 1 (closed outputs): {t} (arrow, point, split) cases, {b} counterexamples')
    n, diffs = claim2_two()
    print(f'claim 2 at 2: {n} chain contexts with one or two holes; '
          f'{len(diffs)} separate splitId2 from swap2')
    res = claim2_three()
    for perm, (w, one) in res.items():
        if w is None:
            print(f'claim 2 at 3: sigma={perm}: NOT separated by any one-hole chain context')
        else:
            ctx, key, cx, cy = w
            p, _, q = ctx
            print(f'claim 2 at 3: sigma={perm}: separated; p = {fmt_arrow(p)}; '
                  f'q = {fmt_arrow(q)}; test {key}: {cx} vs {cy}')
            if one is not None:
                ctx, key, cx, cy = one
                print(f'   also with no post-factor (one-star identity): p = {fmt_arrow(ctx[0])}; '
                      f'test {key}: {cx} vs {cy}')
    print('global points identified in every chain context:', claim2_points())
    found = claim2_pairing()
    print(f'pairing context <hole, id> then q : 2x2 -> 2: {len(found)} q separate splitId2 '
          f'from swap2')
    if found:
        q, key, cx, cy = found[0]
        print(f'   e.g. q = {fmt_arrow(q)}; test {key}: {cx} vs {cy}')


# ---------- conjecture H3: what the counting equivalence under one-hole chains sees ----------

def counting_equivalent(f, g):
    """Equal profiles in every one-hole chain context q . (-) . p."""
    pre = [p for (d, c), l in ARROWS.items() if c == f.dom for p in l]
    post = [q for (d, c), l in ARROWS.items() if d == f.cod and c != '2x2' for q in l]
    for p in pre:
        for q in post:
            if profile(compose(compose(p, f), q)) != profile(compose(compose(p, g), q)):
                return False
    return True


def kernel(f):
    fib = {}
    for x in TYPES[f.dom]:
        fib.setdefault(f.fun[x], set()).add(x)
    return frozenset(frozenset(s) for s in fib.values())


def h3_predicate(f, g):
    imf = {f.fun[x] for x in TYPES[f.dom]}
    img = {g.fun[x] for x in TYPES[g.dom]}
    if kernel(f) != kernel(g):
        return False
    if f.fun == g.fun:
        return True
    if len(imf) == 1:
        return True
    if len(imf) == 2 and imf == img:
        return True
    return False


def h3_check():
    agree = disagree = 0
    examples = []
    for d in ['2', '3']:
        for c in ['2', '3']:
            arrows = [a for a in ARROWS[(d, c)] if not a.name.startswith('id1_')]
            for i, f in enumerate(arrows):
                for g in arrows[i + 1:]:
                    if set(f.blocks) != set(g.blocks):
                        continue
                    lhs = counting_equivalent(f, g)
                    rhs = h3_predicate(f, g)
                    if lhs == rhs:
                        agree += 1
                    else:
                        disagree += 1
                        if len(examples) < 5:
                            examples.append((fmt_arrow(f), fmt_arrow(g), lhs, rhs))
    return agree, disagree, examples


if __name__ == '__main__':
    a, dis, ex = h3_check()
    print(f'H3 (same partition, closed outputs, A,B in {{2,3}}): {a} pairs agree with the '
          f'predicate, {dis} disagree')
    for e in ex:
        print('   disagreement:', e)


# ---------- the further review's item 1: codomain 2 and the corrected post-factor ----------

def two_sided_sep(X, sigma):
    """Contexts h . (-) . p with p : 2 -> X and h : X -> 2 only; return the separating ones."""
    vals = TYPES[X]
    idd = discrete(X, X, {v: v for v in vals}, 'id')
    s = discrete(X, X, sigma, 'sigma')
    pre = [p for p in ARROWS[('2', X)]]
    post = [h for h in ARROWS[(X, '2')]]
    seps = []
    for p in pre:
        for h in post:
            x = compose(compose(p, idd), h)
            y = compose(compose(p, s), h)
            if profile(x) != profile(y):
                seps.append((p, h))
    return seps


def item1():
    out = []
    for X in ['3', '2x2']:
        vals = TYPES[X]
        for perm in permutations(vals):
            sigma = dict(zip(vals, perm))
            if all(sigma[v] == v for v in vals):
                continue
            seps = two_sided_sep(X, sigma)
            out.append((X, perm, len(seps)))
    return out


def coordinator_examples():
    # 4 values: 2x2 with a=(a,a), b=(a,b), c=(b,a), d=(b,b); sigma = (a b)(c d)
    a, b, c, d = TYPES['2x2']
    sigma = {a: b, b: a, c: d, d: c}
    s = discrete('2x2', '2x2', sigma, 'sigma')
    idd = discrete('2x2', '2x2', {v: v for v in TYPES['2x2']}, 'id')
    p = discrete('2', '2x2', {A2: a, B2: c}, 'p')               # image S = {a, c}
    bad_h = discrete('2x2', '2', {a: A2, c: A2, b: B2, d: B2}, 'S->0, sigma(S)->1')
    good_h = discrete('2x2', '2', {a: A2, c: A2, b: A2, d: B2}, 'indicator of d')
    res = {}
    for name, h in [('coordinator h', bad_h), ('indicator h', good_h)]:
        x = compose(compose(p, idd), h)
        y = compose(compose(p, s), h)
        res[name] = (split_count(x, A2, SPLITS['2'][0]), split_count(y, A2, SPLITS['2'][0]),
                     profile(x) == profile(y))
    # the reviewer's 3-value example: sigma = (a b), image {a, c}, h(a)=h(c)=0, h(b)=1
    pa, pb, pc = TYPES['3']
    s3 = discrete('3', '3', {pa: pb, pb: pa, pc: pc}, '(a b)')
    i3 = discrete('3', '3', {v: v for v in TYPES['3']}, 'id')
    p3 = discrete('2', '3', {A2: pa, B2: pc}, 'p')
    h3 = discrete('3', '2', {pa: A2, pc: A2, pb: B2}, 'h')
    disc2 = [G for G in SPLITS['2'] if len(G) == 2][0]
    x = compose(compose(p3, i3), h3)
    y = compose(compose(p3, s3), h3)
    res['reviewer 3-value'] = (split_count(x, A2, disc2), split_count(y, A2, disc2))
    return res, disc2


if __name__ == '__main__':
    for X, perm, n in item1():
        print(f'item 1: X={X} sigma={perm}: {n} separating contexts h.(-).p with p:2->X, h:X->2')
    res, disc2 = coordinator_examples()
    print('item 1 examples (counts at the point inl * against the first split of 2, '
          'and equal profiles?):', res, 'discrete split used for the reviewer example:', disc2)
