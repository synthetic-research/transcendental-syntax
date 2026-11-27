# vjstellar.py -- verifier VJ's small stellar executor (independent of J's and H's code).
# Terms: ('v', name) | ('f', sym, args).  Rays: (sign, site, payload).  Stars: tuples of rays.
# Execution as in ES2022 Defs 2.14-2.27 / thesis v2 sections 49.16-49.42:
#  - duality: opposite signs, same site, unifiable payloads after renaming apart (Def 2.11);
#    on cut unions this coincides with H's typed duality D_c, since the wiring payloads are variables;
#  - a diagram: a connected multigraph of star occurrences, each ray occurrence in at most one link,
#    links between dual rays (stars may repeat);
#  - saturated: no free ray occurrence has a dual in the constellation (static saturation);
#  - correct: the equations of the links are solvable; actualisation: free rays under the mgu.
# The enumeration does not assume trees: it allows links back to existing occurrences (cycles) and
# reports diagrams that exceed the vertex bound.
import itertools

def V(n): return ('v', n)
def F(s, *a): return ('f', s, tuple(a))
def num(n, base=None):
    t = F('0') if base is None else base
    for _ in range(n):
        t = F('s', t)
    return t

def walk(t, sub):
    while t[0] == 'v' and t[1] in sub:
        t = sub[t[1]]
    return t

def occurs(x, t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t[1] == x
    return any(occurs(x, a, sub) for a in t[2])

def unify(eqs, sub=None):
    sub = dict(sub or {})
    stack = list(eqs)
    while stack:
        s, t = stack.pop()
        s = walk(s, sub); t = walk(t, sub)
        if s == t:
            continue
        if s[0] == 'v':
            if occurs(s[1], t, sub):
                return None
            sub[s[1]] = t
        elif t[0] == 'v':
            if occurs(t[1], s, sub):
                return None
            sub[t[1]] = s
        else:
            if s[1] != t[1] or len(s[2]) != len(t[2]):
                return None
            stack.extend(zip(s[2], t[2]))
    return sub

def resolve(t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, sub) for a in t[2]))

def rename(t, tag):
    if t[0] == 'v':
        return ('v', (tag, t[1]))
    return ('f', t[1], tuple(rename(a, tag) for a in t[2]))

def dual(r1, r2):
    if r1[0] == r2[0] or r1[1] != r2[1]:
        return False
    return unify([(rename(r1[2], 0), rename(r2[2], 1))]) is not None

def saturated_diagrams(cons, vmax=10):
    """All saturated diagrams with at most vmax vertices, up to isomorphism.
       Returns (diagrams, overflow) where a diagram is (verts, links): verts = list of star indices,
       links = set of frozenset({(v, i), (v', i')})."""
    duals = {}
    for s, st in enumerate(cons):
        for i, r in enumerate(st):
            duals[(s, i)] = [(s2, i2) for s2, st2 in enumerate(cons) for i2, r2 in enumerate(st2) if dual(r, r2)]
    found = {}
    overflow = [0]
    def canon(verts, links):
        partner = {}
        for l in links:
            a, b = tuple(l)
            partner[a] = b; partner[b] = a
        best = None
        for root in range(len(verts)):
            order = [root]; pos = {root: 0}; code = []
            k = 0
            while k < len(order):
                v = order[k]
                code.append(('V', verts[v]))
                for i in range(len(cons[verts[v]])):
                    if (v, i) in partner:
                        w, j = partner[(v, i)]
                        if w not in pos:
                            pos[w] = len(order); order.append(w)
                        code.append((i, pos[w], j))
                    else:
                        code.append((i, None))
                k += 1
            if len(order) != len(verts):
                return None
            code = tuple(code)
            if best is None or code < best:
                best = code
        return best
    def grow(verts, links, linked):
        # find the first ray occurrence that has a dual and is unlinked
        target = None
        for v, s in enumerate(verts):
            for i in range(len(cons[s])):
                if (v, i) not in linked and duals[(s, i)]:
                    target = (v, i); break
            if target:
                break
        if target is None:
            c = canon(verts, links)
            if c is not None and c not in found:
                found[c] = (list(verts), set(links))
            return
        v, i = target
        s = verts[v]
        for (s2, i2) in duals[(s, i)]:
            # link to an existing unlinked occurrence (a cycle or a second link)
            for w, sw in enumerate(verts):
                if sw == s2 and (w, i2) not in linked and (w, i2) != (v, i):
                    l = frozenset({(v, i), (w, i2)})
                    grow(verts, links | {l}, linked | {(v, i), (w, i2)})
            # or to a new occurrence
            if len(verts) < vmax:
                w = len(verts)
                l = frozenset({(v, i), (w, i2)})
                grow(verts + [s2], links | {l}, linked | {(v, i), (w, i2)})
            else:
                overflow[0] += 1
    for s in range(len(cons)):
        grow([s], frozenset(), frozenset())
    return list(found.values()), overflow[0]

def is_tree(verts, links):
    return len(links) == len(verts) - 1

def execute(cons, vmax=10):
    """Ex(cons): actualisations of the correct saturated diagrams, with statistics."""
    diags, overflow = saturated_diagrams(cons, vmax)
    out = []
    stats = {'saturated': len(diags), 'correct': 0, 'cyclic': 0, 'overflow': overflow}
    for verts, links in diags:
        eqs = []
        for l in links:
            (v, i), (w, j) = tuple(l)
            eqs.append((rename(cons[verts[v]][i][2], v), rename(cons[verts[w]][j][2], w)))
        sub = unify(eqs)
        if not is_tree(verts, links):
            stats['cyclic'] += 1
        if sub is None:
            continue
        stats['correct'] += 1
        linked = set()
        for l in links:
            linked |= set(l)
        free = []
        for v, s in enumerate(verts):
            for i, r in enumerate(cons[s]):
                if (v, i) not in linked:
                    free.append((r[0], r[1], resolve(rename(r[2], v), sub)))
        out.append(tuple(free))
    return out, stats

# ---------- presentation equivalence ~ps (star by star, one renaming per star; multisets) ----------
def canon_term(t, names):
    if t[0] == 'v':
        if t[1] not in names:
            names[t[1]] = len(names)
        return ('v', names[t[1]])
    return ('f', t[1], tuple(canon_term(a, names) for a in t[2]))

def canon_star(st):
    best = None
    for perm in itertools.permutations(st):
        names = {}
        c = tuple((r[0], r[1], canon_term(r[2], names)) for r in perm)
        if best is None or c < best:
            best = c
    return best

def canon_cons(cons):
    return tuple(sorted(canon_star(st) for st in cons))

# ---------- case-defined arrows ----------
# an arrow: list of stars; inputs at sites 'p%d', outputs at sites 'q%d'.
def wired_cut(h, g, mid):
    """h: Gamma -> Delta (outputs q0..), g: Delta -> Theta (inputs p0..); mid = number of leaves of Delta."""
    def ren_site(r, f):
        return (r[0], f(r[1]), r[2])
    h2 = [tuple(ren_site(r, lambda s: 'm' + s[1:] if s[0] == 'q' else s) for r in st) for st in h]
    g2 = [tuple(ren_site(r, lambda s: 'n' + s[1:] if s[0] == 'p' else ('r' + s[1:] if s[0] == 'q' else s)) for r in st) for st in g]
    w = [(('+', 'm%d' % k, V('z')), ('-', 'n%d' % k, V('z'))) for k in range(mid)]
    return h2 + w + g2

def composite(h, g, mid, vmax=10):
    res, st = execute(wired_cut(h, g, mid), vmax)
    frozen = sum(1 for star in res for r in star if r[1][0] in 'mn')
    # rename r-sites back to q
    res = [tuple((r[0], 'q' + r[1][1:] if r[1][0] == 'r' else r[1], r[2]) for r in star) for star in res]
    st['frozen'] = frozen
    return res, st

def branchwise(h, g):
    """Branchwise substitution, computed directly (no execution)."""
    out = []
    ginp = {}
    for st in g:
        ins = [r for r in st if r[0] == '+' and r[1][0] == 'p']
        assert len(ins) == 1
        ginp.setdefault(int(ins[0][1][1:]), []).append(st)
    for st in h:
        ins = [r for r in st if r[0] == '+']
        outs = [r for r in st if r[0] == '-']
        tagged = [(r, k) for k, r in enumerate(outs)]
        choices = [ginp.get(int(r[1][1:]), []) for r in outs]
        for combo in itertools.product(*choices):
            eqs = []
            for idx, (r, gst) in enumerate(zip(outs, combo)):
                gin = [x for x in gst if x[0] == '+'][0]
                eqs.append((rename(r[2], 'h'), rename(gin[2], ('g', idx))))
            sub = unify(eqs)
            if sub is None:
                continue
            star = [(ins[0][0], ins[0][1], resolve(rename(ins[0][2], 'h'), sub))]
            for idx, gst in enumerate(combo):
                for x in gst:
                    if x[0] == '-':
                        star.append(('-', x[1], resolve(rename(x[2], ('g', idx)), sub)))
            out.append(tuple(star))
    return out

def ground_function(cons, inputs):
    """For a single-input-leaf arrow (site p0): the outputs on each ground input, or None if no or
       several alternatives match."""
    res = {}
    for name, val in inputs.items():
        hits = []
        for st in cons:
            ins = [r for r in st if r[0] == '+']
            sub = unify([(rename(ins[0][2], 0), val)])
            if sub is not None:
                outs = tuple(sorted((r[1], resolve(rename(r[2], 0), sub)) for r in st if r[0] == '-'))
                hits.append(outs)
        res[name] = hits[0] if len(hits) == 1 else ('BAD', len(hits))
    return res
