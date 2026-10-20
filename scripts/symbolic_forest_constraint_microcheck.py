"""Study 15: source-calibrated symbolic execution on variable-bearing forests.

ES2020 ray-injective connected diagrams, selected prefix colours, <=2 ports
per star; *new* guard: the full original port-matching multigraph must be a
forest and every original ray port has at most one possible partner.

No early substitutions, no dropping inconsistent connected components, and
no loss of *historical* coloured port terms. A symbolic component stores all
its equations and its still-free rays; a final observation solves the entire
component problem and filters out incorrect / closed diagrams.

Source-specialised bounded model, not a general stellar solver or Lean proof.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import product
from collections import defaultdict


@dataclass(frozen=True, order=True)
class Var:
    name: str


@dataclass(frozen=True, order=True)
class Fun:
    name: str
    args: tuple = ()


def F(n, *args): return Fun(n, args)
def V(n): return Var(n)


@dataclass(frozen=True)
class Ray:
    sign: str
    colour: str
    term: object | None = None


def plus(c, t): return Ray("+", c, t)
def minus(c, t): return Ray("-", c, t)
def neutral(n, term=None): return Ray("", n, term)


@dataclass(frozen=True)
class Src:
    sid: str
    ports: tuple[Ray, ...]
    plain: tuple[Ray, ...] = ()

    def __post_init__(self):
        assert self.ports or self.plain
        assert len(self.ports) <= 2
        assert all(r.sign in ("+", "-") and r.term is not None for r in self.ports)
        assert all(r.sign == "" for r in self.plain)


@dataclass(frozen=True)
class Port:
    sid: str
    ix: int
    ray: Ray

    @property
    def key(self): return (self.sid, self.ix)


@dataclass(frozen=True)
class Edge:
    p: Port
    q: Port

    @property
    def key(self): return (self.p.key, self.q.key)


@dataclass(frozen=True)
class Component:
    owners: frozenset[str]
    boundary: tuple[Port, ...]
    plain: tuple[Ray, ...]
    equations: tuple[Edge, ...]


@dataclass(frozen=True)
class State:
    owners: frozenset[str]
    original_ports: tuple[Port, ...]  # EVEN CONSUMED original ports
    comps: tuple[Component, ...]


@dataclass(frozen=True)
class Conflict:
    why: str = "ownership/competition/cycle"


BOTTOM = Conflict()
UNIT = State(frozenset(), (), ())


def scoped_term(t, sid):
    if isinstance(t, Var): return V(sid + ":" + t.name)
    if isinstance(t, Fun):
        return F(t.name, *(scoped_term(a, sid) for a in t.args))
    return t


def scoped_ray(r, sid):
    return Ray(
        r.sign, r.colour,
        scoped_term(r.term, sid) if r.term is not None else None,
    )


def walk(t, theta):
    if isinstance(t, Var):
        return walk(theta[t], theta) if t in theta else t
    if isinstance(t, Fun):
        return F(t.name, *(walk(a, theta) for a in t.args))
    return t


def occurs(x, t, theta):
    t = walk(t, theta)
    return t == x or (isinstance(t, Fun) and any(
        occurs(x, a, theta) for a in t.args
    ))


def mgu(eqs):
    """First-order unifier with occurs-check; None denotes inconsistency."""
    theta = {}
    todo = list(eqs)
    while todo:
        x, y = todo.pop()
        x, y = walk(x, theta), walk(y, theta)
        if x == y:
            continue
        if isinstance(x, Var):
            if occurs(x, y, theta): return None
            theta[x] = y
        elif isinstance(y, Var):
            if occurs(y, x, theta): return None
            theta[y] = x
        elif (isinstance(x, Fun) and isinstance(y, Fun)
              and x.name == y.name and len(x.args) == len(y.args)):
            todo.extend(zip(x.args, y.args))
        else:
            return None
    return theta


def match(p, q):
    a, b = p.ray, q.ray
    return (
        a.sign in ("+", "-") and a.sign != b.sign
        and a.colour == b.colour
        and mgu([(a.term, b.term)]) is not None
    )


def all_edges(ports):
    out = []
    for i, p in enumerate(ports):
        for q in ports[i+1:]:
            if match(p, q):
                x, y = sorted((p, q), key=lambda z: z.key)
                out.append(Edge(x, y))
    return tuple(sorted(out, key=lambda e: e.key))


class DSU:
    def __init__(self, items):
        self.p = {i: i for i in items}

    def root(self, i):
        while self.p[i] != i:
            i = self.p[i]
        return i

    def join(self, x, y):
        x, y = self.root(x), self.root(y)
        if x == y:
            return False
        self.p[x] = y
        return True


def guard(owners, ports):
    """New typing: ray partner uniqueness and source-template forest."""
    assert all(p.sid in owners for p in ports)
    incidence = defaultdict(int)
    dsu = DSU(owners)
    for e in all_edges(ports):
        incidence[e.p.key] += 1
        incidence[e.q.key] += 1
        if incidence[e.p.key] > 1 or incidence[e.q.key] > 1:
            return False
        if not dsu.join(e.p.sid, e.q.sid):
            return False
    return True


def sorted_ports(ps): return tuple(sorted(ps, key=lambda p: p.key))
def sorted_edges(es): return tuple(sorted(es, key=lambda e: e.key))
def sorted_components(cs):
    return tuple(sorted(cs, key=lambda c: tuple(sorted(c.owners))))


def atomic(s):
    ports = tuple(Port(s.sid, i, scoped_ray(r, s.sid))
                  for i, r in enumerate(s.ports))
    comp = Component(
        frozenset({s.sid}), ports,
        tuple(scoped_ray(r, s.sid) for r in s.plain), (),
    )
    x = State(frozenset({s.sid}), ports, (comp,))
    return x if guard(x.owners, x.original_ports) else BOTTOM


def symbolic(a, b):
    """Compose graph/constraints; NEVER apply pending MGUs or erase a failed component."""
    if isinstance(a, Conflict) or isinstance(b, Conflict):
        return BOTTOM
    if not a.owners.isdisjoint(b.owners):
        return BOTTOM
    owners = a.owners | b.owners
    original = sorted_ports(a.original_ports + b.original_ports)
    if not guard(owners, original):
        return BOTTOM

    comps = a.comps + b.comps
    boundary = sorted_ports(tuple(
        p for c in comps for p in c.boundary
    ))
    new_edges = all_edges(boundary)
    at = {owner: i for i, c in enumerate(comps) for owner in c.owners}
    dsu = DSU(range(len(comps)))
    for e in new_edges:
        assert dsu.join(at[e.p.sid], at[e.q.sid])
    groups = defaultdict(list)
    for i, c in enumerate(comps):
        groups[dsu.root(i)].append(c)

    new_by_root = defaultdict(list)
    consumed = set()
    for e in new_edges:
        new_by_root[dsu.root(at[e.p.sid])].append(e)
        consumed.add(e.p.key)
        consumed.add(e.q.key)

    result = []
    for root, grouped in groups.items():
        result.append(Component(
            frozenset().union(*(c.owners for c in grouped)),
            sorted_ports(tuple(
                p for c in grouped for p in c.boundary
                if p.key not in consumed
            )),
            tuple(sorted(
                (ray for c in grouped for ray in c.plain), key=repr
            )),
            sorted_edges(tuple(
                e for c in grouped for e in c.equations
            ) + tuple(new_by_root[root])),
        ))
    out = State(owners, original, sorted_components(result))
    assert {p.key for p in original} >= {
        p.key for c in out.comps for p in c.boundary
    }
    return out


def realize_ray(r, theta):
    t = walk(r.term, theta) if r.term is not None else None
    return (r.sign, r.colour, repr(t))


def observe(state):
    """Global component MGUs, one source-output witness per correct saturated component."""
    if isinstance(state, Conflict):
        return None
    outs = []
    for c in state.comps:
        theta = mgu([(e.p.ray.term, e.q.ray.term)
                     for e in c.equations])
        if theta is None:
            continue
        rays = tuple(sorted(
            [realize_ray(r, theta) for r in c.plain] +
            [realize_ray(p.ray, theta) for p in c.boundary]
        ))
        if rays:  # Eng-Seiller 2020 Def. 25: closed diagram NOT correct.
            outs.append(rays)
    return tuple(sorted(outs))


def direct(source):
    """INDEPENDENT FLAT SOURCE-GRAPH ORACLE, not symbolic-component reduction."""
    if len({s.sid for s in source}) != len(source):
        return None
    original = tuple(
        Port(s.sid, i, scoped_ray(r, s.sid))
        for s in source for i, r in enumerate(s.ports)
    )
    owners = frozenset(s.sid for s in source)
    if not guard(owners, original):
        return None
    edges = all_edges(original)
    dsu = DSU(owners)
    for e in edges:
        dsu.join(e.p.sid, e.q.sid)
    groups = defaultdict(list)
    for s in source:
        groups[dsu.root(s.sid)].append(s)
    by_group = defaultdict(list)
    consumed = set()
    for e in edges:
        by_group[dsu.root(e.p.sid)].append(e)
        consumed.add(e.p.key)
        consumed.add(e.q.key)
    outs = []
    for group, sources in groups.items():
        theta = mgu([(e.p.ray.term, e.q.ray.term)
                     for e in by_group[group]])
        if theta is None:
            continue
        rays = []
        for s in sources:
            rays.extend(realize_ray(scoped_ray(r, s.sid), theta)
                        for r in s.plain)
            rays.extend(realize_ray(scoped_ray(r, s.sid), theta)
                        for i, r in enumerate(s.ports)
                        if (s.sid, i) not in consumed)
        if rays:
            outs.append(tuple(sorted(rays)))
    return tuple(sorted(outs))


def fold(source):
    state = UNIT
    for s in source:
        state = symbolic(state, atomic(s))
    return state


def p(state):
    out = observe(state)
    return -1 if out is None else len(out)


def measure(x, y):
    return p(symbolic(x, y)) - p(x) - p(y)


def main():
    def L(i="0", sid="L"):
        return Src(sid, (plus("a", F(i)),), (neutral("u"),))

    def C(shared=True):
        return Src("C", (
            minus("a", V("X")),
            plus("b", V("X" if shared else "Y")),
        ))

    def R(i="1", sid="R"):
        return Src(sid, (minus("b", F(i)),), (neutral("v"),))

    l, c, r = L(), C(), R()
    lc = symbolic(atomic(l), atomic(c))
    assert observe(lc) == direct((l, c))
    assert lc.comps[0].boundary[0].ray.term == V("C:X")
    e = lc.comps[0].equations[0]
    assert {e.p.ray.term, e.q.ray.term} == {F("0"), V("C:X")}
    full = symbolic(lc, atomic(r))
    assert observe(full) == direct((l, c, r)) == ()
    assert len(full.comps[0].equations) == 2  # Retain inconsistency.
    assert observe(symbolic(atomic(l), symbolic(atomic(c), atomic(r)))) == ()
    assert observe(fold((l, c, R("0")))) == direct((l, c, R("0")))

    # Historical *consumed* +a(X) remains in the guard.
    hub = Src("H", (plus("a", V("X")),), (neutral("u"),))
    j = Src("J", (minus("a", F("0")),), (neutral("v"),))
    k = Src("K", (minus("a", F("1")),), (neutral("w"),))
    assert observe(fold((hub, j))) == direct((hub, j))
    assert symbolic(fold((hub, j)), atomic(k)) == BOTTOM
    assert direct((hub, j, k)) is None

    # A nontrivial source quotient: relocate neutral u between linked stars,
    # keeping stable ownership, terms, coloured port identities/equations.
    a = Src("A", (plus("a", F("0")),), (neutral("u"),))
    b = Src("B", (minus("a", V("X")), plus("b", V("X"))))
    a2 = Src("A", (plus("a", F("0")),))
    b2 = Src("B", (minus("a", V("X")), plus("b", V("X"))),
             (neutral("u"),))
    assert (a, b) != (a2, b2)
    assert fold((a, b)) == fold((a2, b2))
    for i in ("0", "1", "2"):
        t = R(i)
        assert symbolic(fold((a, b)), atomic(t)) == symbolic(
            fold((a2, b2)), atomic(t))
        assert direct((a, b, t)) == direct((a2, b2, t))

    checks3 = inconsistent = 0
    for x, y, shared in product(("0", "1", "2"), ("0", "1", "2"),
                                (True, False)):
        parts = (L(x), C(shared), R(y))
        x0, y0, z0 = map(atomic, parts)
        left = symbolic(symbolic(x0, y0), z0)
        right = symbolic(x0, symbolic(y0, z0))
        oracle = direct(parts)
        assert left == right and observe(left) == oracle
        checks3 += 1
        inconsistent += oracle == ()
    assert (checks3, inconsistent) == (18, 6)

    checks4 = 0
    for i, j, k, shared in product(("0", "1", "2"),
                                   ("0", "1", "2"),
                                   ("0", "1"), (True, False)):
        d = Src("D", (minus("c", F(k)),), (neutral("w"),))
        middle = Src("R", (minus("b", F(j)),
                           plus("c", V("Z"))), (neutral("v"),))
        pieces = (L(i), C(shared), middle, d)
        v0, v1, v2, v3 = map(atomic, pieces)
        left = symbolic(symbolic(symbolic(v0, v1), v2), v3)
        right = symbolic(v0, symbolic(v1, symbolic(v2, v3)))
        cross = symbolic(symbolic(v0, v1), symbolic(v2, v3))
        assert left == right == cross
        assert observe(left) == direct(pieces)
        checks4 += 1
    assert checks4 == 36

    # Test recursive constructors and the shared-variable constraint.
    nested = (
        Src("N0", (plus("a", F("f", F("0"))),), (neutral("u"),)),
        Src("N1", (minus("a", F("f", V("X"))),
                   plus("b", F("g", V("X"))))),
        Src("N2", (minus("b", F("g", F("1"))),), (neutral("v"),)),
    )
    assert direct(nested) == observe(fold(nested)) == ()
    good = (nested[0], nested[1], Src(
        "N2", (minus("b", F("g", F("0"))),), (neutral("v"),)))
    assert direct(good) == observe(fold(good))
    assert len(direct(good)) == 1

    # A competing partner is rejected under BOTH grouping orders.
    hub = Src("Hub", (plus("a", V("X")),), (neutral("h"),))
    j = Src("J", (minus("a", F("0")),), (neutral("j"),))
    k = Src("K", (minus("a", F("1")),), (neutral("k"),))
    assert symbolic(symbolic(atomic(hub), atomic(j)), atomic(k)) == BOTTOM
    assert symbolic(atomic(hub), symbolic(atomic(j), atomic(k))) == BOTTOM

    # All 32 raw-source subsets of a 5-star universe compared with flat oracle,
    # then every one of their 32^3 generated-state triples.
    universe = (L("0"), C(), R("1"), Src(
        "W", (), (neutral("w"),)), R("0", sid="R0"))
    states = []
    for mask in range(1 << len(universe)):
        source = tuple(s for i, s in enumerate(universe) if mask & (1 << i))
        state = fold(source)
        assert observe(state) == direct(source)
        states.append(state)
    triples = 0
    for x, y, z in product(states, repeat=3):
        left = symbolic(symbolic(x, y), z)
        right = symbolic(x, symbolic(y, z))
        assert left == right
        xy, yz = symbolic(x, y), symbolic(y, z)
        assert measure(x, y) + measure(xy, z) == (
            measure(y, z) + measure(x, yz))
        triples += 1
    assert triples == 32768
    print(f"Scoped 3-star controls: {checks3}, inconsistent: {inconsistent}")
    print(f"4-star exact-oracle/bracketing comparisons: {checks4}")
    print(f"Totalized associative/trefoil triples: {triples}")
    print("Historical port competition guard and nontrivial contextual quotient: PASS")
    print("PASS — finite source-calibrated symbolic check, not Lean or full stellar semantics")


if __name__ == "__main__":
    main()
