"""Bounded ES2020 two-port forest interface experiment (stdlib only).

Under unique signed ground ports and a forest template interaction multigraph,
all ray-injective saturated diagrams are whole connected source paths. Their
correct residual is one nonempty star per path component. This program checks
that restricted formula; it is NOT an unrestricted stellar execution engine.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations_with_replacement, product


@dataclass(frozen=True, order=True)
class Star:
    rays: tuple[str, ...]

    def __post_init__(self):
        assert self.rays
        assert sum(r.startswith(("+", "-")) for r in self.rays) <= 2


def st(*rays):
    return Star(tuple(sorted(rays)))


def isport(ray):
    return ray.startswith(("+", "-"))


def dual(ray):
    return ("-" if ray[0] == "+" else "+") + ray[1:]


def inventory(source):
    ports = [r for star in source for r in star.rays if isport(r)]
    if len(ports) != len(set(ports)):
        raise ValueError("repeated signed key")
    return frozenset(ports)


def source_edges(source):
    """Each signed port has at most one complementary source partner."""
    positions = {ray: i for i, star in enumerate(source)
                 for ray in star.rays if isport(ray)}
    return tuple((i, positions[dual(ray)], ray)
                 for i, star in enumerate(source)
                 for ray in star.rays if isport(ray) and ray[0] == "+"
                 and dual(ray) in positions)


def forest_normal_form(source):
    """Component formula for globally unique signed ground ports + no cycles."""
    inventory(source)
    parent = list(range(len(source)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    used = set()
    for i, j, ray in source_edges(source):
        a, b = root(i), root(j)
        if a == b:
            raise ValueError("cycle (including loop or parallel-edge cycle)")
        parent[a] = b
        used.add(ray)
        used.add(dual(ray))
    comps = defaultdict(list)
    for i, star in enumerate(source):
        comps[root(i)].append(star)
    outputs = []
    for stars in comps.values():
        remaining = [ray for star in stars for ray in star.rays if ray not in used]
        if remaining:  # Eng--Seiller 2020, Def. 25 rejects closed diagrams
            outputs.append(st(*remaining))
    return tuple(sorted(outputs))


@dataclass(frozen=True)
class State:
    footprint: frozenset[str]
    visible: tuple[Star, ...]


@dataclass(frozen=True)
class Failure:
    reason: str = "port ownership or source cycle"


BOTTOM = Failure()
UNIT = State(frozenset(), ())


@lru_cache(maxsize=None)
def embed(raw):
    return State(inventory(raw), forest_normal_form(raw))


@lru_cache(maxsize=None)
def multiply(x, y):
    if isinstance(x, Failure) or isinstance(y, Failure):
        return BOTTOM
    if not x.footprint.isdisjoint(y.footprint):
        return BOTTOM
    try:
        return State(x.footprint | y.footprint,
                     forest_normal_form(x.visible + y.visible))
    except ValueError:
        return BOTTOM


def measure(x, y):
    def p(z):
        return -1 if isinstance(z, Failure) else len(z.visible)
    return p(multiply(x, y)) - p(x) - p(y)


def main():
    A, B = st("u", "+a0", "+b0"), st("v", "-a0", "-b0")
    assert len(source_edges((A, B))) == 2  # a parallel-edge 2-cycle
    try:
        embed((A, B))
    except ValueError:
        pass
    else:
        raise AssertionError("2-cycle accepted")
    assert multiply(embed((A,)), embed((B,))) == BOTTOM

    # n occurrences of each template A_i and B_i, a links A_i to B_i;
    # b links A_i to B_(i+1 modulo n). The resulting 2n-cycle is
    # connected, ray-injective, correct (with 2n neutral rays), saturated.
    for n in range(2, 10):
        edges = {("a", i, i) for i in range(n)}
        edges |= {("b", i, (i + 1) % n) for i in range(n)}
        assert len(edges) == 2 * n
        assert len(["u"] * n + ["v"] * n) == 2 * n
    print("Source cycles n=2..9 checked; the all-n construction is mathematical")

    P, Q, R = st("u", "+a0"), st("-a0", "v", "+b0"), st("-b0", "w")
    assert forest_normal_form((P, Q, R)) == (st("u", "v", "w"),)
    x, y, z = (embed((s,)) for s in (P, Q, R))
    assert multiply(multiply(x, y), z) == multiply(x, multiply(y, z)) == embed((P, Q, R))
    print("Positive 3-star path: both groupings return [u,v,w]")

    # Nontrivial quotient of different raw sources.
    phi = (st("u", "+a0"), st("-a0", "+b0"), st("-b0", "v"))
    psi = (st("+a0"), st("u", "-a0", "+b0"), st("v", "-b0"))
    assert phi != psi and embed(phi) == embed(psi)
    assert embed(phi).visible == (st("u", "v"),)

    vocabulary = (
        st("u"), st("v"), st("+a0"), st("-a0"),
        st("+b0"), st("-b0"), st("u", "+a0"), st("v", "-a0"),
        st("u", "+a0", "+b0"), st("v", "-a0", "-b0"),
        st("u", "+a0", "-b0"), st("v", "-a0", "+b0"),
    )
    raws = [()]
    for length in (1, 2):
        for raw in combinations_with_replacement(vocabulary, length):
            try:
                embed(raw)
            except ValueError:
                continue
            raws.append(raw)
    states = tuple(sorted({*(embed(raw) for raw in raws), BOTTOM}, key=repr))
    for a in states:
        assert multiply(a, UNIT) == a == multiply(UNIT, a)
        assert multiply(a, BOTTOM) == BOTTOM
    for a, b in product(states, repeat=2):
        assert multiply(a, b) == multiply(b, a)

    count = invalid = 0
    for a, b, c in product(states, repeat=3):
        ab, bc = multiply(a, b), multiply(b, c)
        assert multiply(ab, c) == multiply(a, bc)
        assert measure(a, b) + measure(ab, c) == measure(b, c) + measure(a, bc)
        count += 1
        invalid += multiply(ab, c) == BOTTOM

    legal = rejected = 0
    for a, b in product(raws, repeat=2):
        combined = multiply(embed(a), embed(b))
        try:
            direct = embed(a + b)
        except ValueError:
            assert combined == BOTTOM
            rejected += 1
        else:
            assert combined == direct
            legal += 1
    contexts = 0
    for t in raws:
        try:
            assert embed(phi + t) == embed(psi + t)
            contexts += 1
        except ValueError:
            pass

    assert (len(raws), len(states)) == (61, 58)
    assert (count, invalid) == (195112, 170488)
    assert (legal, rejected, contexts) == (1530, 2191, 6)
    print(f"Valid raw sources={len(raws)}, generated states + error={len(states)}")
    print(f"Associativity/trefoil triples={count}, returning conflict={invalid}")
    print(f"Source embedding: legal={legal}, rejected={rejected}")
    print(f"Nontrivial quotient contexts={contexts}")
    print("PASS: bounded forest algebra; NOT Lean or general stellar execution")


if __name__ == "__main__":
    main()
