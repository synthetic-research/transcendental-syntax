"""Small sanity model of the four regimes R00, R10, R01, R11 (agent R, #58 D2).

Supports hand proofs only; it never establishes a universal claim.

Simplified class semantics (stated approximations):
- A constellation is a list of stars; a star is (rays, anchor) where rays is a list of
  site rays (sign, site, payload); sign is ignored under role polarity; anchor is a bool
  (the plain ground anchor ray), padding is not modelled.
- Links: intrinsic = opposite signs, same site, unifiable payloads (variables apart);
  role = (ray of side 1, ray of side 2), same site, unifiable payloads.
- H3: every ray has at most one partner.
- Classes per connected component of the dependency multigraph:
  acyclic and jointly solvable (each star once, variables renamed per star) -> 1 class;
  acyclic and unsolvable -> 0 classes;
  cyclic and solvable -> infinitely many classes (outside the linear base);
  cyclic and unsolvable -> 0 classes (approximation: coverings assumed unsolvable).
- One-class pole: in universe and exactly one class.
- Anchored pole: in universe, exactly one class, the class contains the (unique) anchor
  star, and no site ray of the class is free.
"""
import itertools
import sys

# ---------- terms ----------
# term: ('v', name) | ('c', name) | ('f', term)

def V(n):
    return ('v', n)

def C(n):
    return ('c', n)

def F(t):
    return ('f', t)

def rename(t, tag):
    if t[0] == 'v':
        return ('v', (tag, t[1]))
    if t[0] == 'c':
        return t
    return ('f', rename(t[1], tag))

def walk(t, s):
    while t[0] == 'v' and t in s:
        t = s[t]
    return t

def occurs(v, t, s):
    t = walk(t, s)
    if t == v:
        return True
    if t[0] == 'f':
        return occurs(v, t[1], s)
    return False

def unify(a, b, s):
    a = walk(a, s)
    b = walk(b, s)
    if a == b:
        return s
    if a[0] == 'v':
        if occurs(a, b, s):
            return None
        s = dict(s)
        s[a] = b
        return s
    if b[0] == 'v':
        return unify(b, a, s)
    if a[0] == 'c' or b[0] == 'c':
        return None
    return unify(a[1], b[1], s)

def unifiable(t, u):
    return unify(rename(t, 'L'), rename(u, 'R'), {}) is not None

# ---------- execution ----------

def rays_of(const, side):
    out = []
    for si, (rays, anc) in enumerate(const):
        for ri, ray in enumerate(rays):
            out.append(((side, si), ri, ray))
    return out

def links(c1, c2, role):
    """Links of c1 (+) union c2 (-) . Returns list of ((star,ri),(star,ri))."""
    R = rays_of(c1, 1) + rays_of(c2, 2)
    L = []
    for i in range(len(R)):
        for j in range(i + 1, len(R)):
            (s1, r1, (b1, l1, t1)) = R[i]
            (s2, r2, (b2, l2, t2)) = R[j]
            if l1 != l2:
                continue
            if role:
                if s1[0] == s2[0]:
                    continue
            else:
                if b1 == b2:
                    continue
            if unifiable(t1, t2):
                L.append(((s1, r1), (s2, r2)))
    return L

def evaluate(c1, c2, role):
    """Return dict: universe(bool), classes(int or 'inf'), class_info."""
    stars = [(1, i) for i in range(len(c1))] + [(2, i) for i in range(len(c2))]
    star = {}
    for i, s in enumerate(c1):
        star[(1, i)] = s
    for i, s in enumerate(c2):
        star[(2, i)] = s
    L = links(c1, c2, role)
    # H3
    deg = {}
    for (a, b) in L:
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
    if any(d > 1 for d in deg.values()):
        return {'universe': False, 'reason': 'H3'}
    # components
    parent = {s: s for s in stars}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for ((sa, _), (sb, _)) in L:
        parent[find(sa)] = find(sb)
    comps = {}
    for s in stars:
        comps.setdefault(find(s), []).append(s)
    classes = 0
    infinite = False
    the_class = None
    for root, members in comps.items():
        mset = set(members)
        cl = [(a, b) for (a, b) in L if a[0] in mset]
        cyclic = len(cl) > len(members) - 1
        # joint solvability, each star once, variables tagged by star
        sub = {}
        ok = True
        for ((sa, ra), (sb, rb)) in cl:
            ta = rename(star[sa][0][ra][2], sa)
            tb = rename(star[sb][0][rb][2], sb)
            sub = unify(ta, tb, sub)
            if sub is None:
                ok = False
                break
        if cyclic and ok:
            infinite = True
        elif ok:
            classes += 1
            the_class = (members, cl)
    if infinite:
        return {'universe': False, 'reason': 'cycle'}
    return {'universe': True, 'classes': classes, 'cls': the_class, 'star': star,
            'links': L}

def one_class(c1, c2, role):
    e = evaluate(c1, c2, role)
    return e['universe'] and e['classes'] == 1

def anchored(c1, c2, role):
    e = evaluate(c1, c2, role)
    if not (e['universe'] and e['classes'] == 1):
        return False
    members, cl = e['cls']
    star = e['star']
    if not any(star[s][1] for s in members):
        return False
    used = set()
    for (a, b) in cl:
        used.add(a)
        used.add(b)
    for s in members:
        for ri in range(len(star[s][0])):
            if (s, ri) not in used:
                return False
    return True

def prune(G):
    return [(rays, False) for (rays, anc) in G]

def is_regular_guardian(G):
    pet = [s for s in G if s[1]]
    if len(pet) != 1:
        return False
    return len(pet[0][0]) >= 1

# ---------- enumeration helpers ----------

def stars_over(sites, payloads, signs, maxrays):
    rs = [(b, l, t) for b in signs for l in sites for t in payloads]
    out = []
    for k in range(0, maxrays + 1):
        for combo in itertools.combinations_with_replacement(range(len(rs)), k):
            out.append(tuple(rs[i] for i in combo))
    return out

def constellations(sites, payloads, signs, maxrays, maxstars, allow_empty_star=False):
    st = [s for s in stars_over(sites, payloads, signs, maxrays)
          if allow_empty_star or len(s) > 0]
    out = [[]]
    for k in range(1, maxstars + 1):
        for combo in itertools.combinations_with_replacement(range(len(st)), k):
            out.append([(list(st[i]), False) for i in combo])
    return out

def guardians(sites, payloads, signs, maxrays, maxstars):
    out = []
    st = [s for s in stars_over(sites, payloads, signs, maxrays) if len(s) > 0]
    for pet in st:
        for k in range(0, maxstars):
            for combo in itertools.combinations_with_replacement(range(len(st)), k):
                G = [(list(pet), True)] + [(list(st[i]), False) for i in combo]
                out.append(G)
    return out

def show(c):
    def ts(t):
        if t[0] == 'v':
            return str(t[1])
        if t[0] == 'c':
            return t[1]
        return 'f(' + ts(t[1]) + ')'
    parts = []
    for rays, anc in c:
        r = ['%s%s(%s)' % ('+' if b else '-', l, ts(t)) for (b, l, t) in rays]
        if anc:
            r.append('ANCHOR')
        parts.append('[' + ', '.join(r) + ']')
    return ' + '.join(parts) if parts else 'EMPTY'
