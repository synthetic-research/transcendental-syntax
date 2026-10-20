"""Bounded check of a footprint-indexed associative ES2020 one-port interface.

Only the ground <=1-polarized-port source fragment is modeled. Source
correctness excludes closed diagrams; ray injectivity forces every connected
diagram to have <=2 vertices. This is not full stellar execution or Lean.
"""
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
from typing import Final


@dataclass(frozen=True)
class Star:
    rays: tuple[str, ...]

    def __post_init__(self):
        assert self.rays
        assert sum(r.startswith(("+", "-")) for r in self.rays) <= 1

    def port(self):
        return next((r for r in self.rays if r.startswith(("+", "-"))), None)

    def neutral(self):
        return tuple(r for r in self.rays if not r.startswith(("+", "-")))


def st(*rays):
    return Star(tuple(sorted(rays)))


def canon(stars):
    return tuple(sorted(stars, key=lambda star: star.rays))


def dual(a, b):
    x, y = a.port(), b.port()
    return bool(x and y and x[0] != y[0] and x[1:] == y[1:])


def ex(source):
    """Exact connected saturated correct diagrams in this restricted fragment."""
    outputs = []
    for i, a in enumerate(source):
        if not any(dual(a, b) for j, b in enumerate(source) if i != j):
            outputs.append(a)
    for i, a in enumerate(source):
        for b in source[i + 1:]:
            if dual(a, b):
                residue = a.neutral() + b.neutral()
                if residue:
                    outputs.append(st(*residue))
    return canon(tuple(outputs))


def inventory(source):
    ports = [s.port() for s in source if s.port() is not None]
    if len(ports) != len(set(ports)):
        raise ValueError("the raw source duplicates a signed ground port")
    return frozenset(ports)


@dataclass(frozen=True)
class State:
    footprint: frozenset[str]
    visible: tuple[Star, ...]


@dataclass(frozen=True)
class Failure:
    name: str = "conflicting signed port ownership"


BOTTOM: Final = Failure()
UNIT: Final = State(frozenset(), ())


def embed(raw):
    return State(inventory(raw), ex(raw))


def mul(x, y):
    if isinstance(x, Failure) or isinstance(y, Failure):
        return BOTTOM
    if not x.footprint.isdisjoint(y.footprint):
        return BOTTOM
    out = State(x.footprint | y.footprint, ex(x.visible + y.visible))
    assert inventory(out.visible) <= out.footprint
    assert all(not dual(a, b) for i, a in enumerate(out.visible)
               for b in out.visible[i + 1:])
    return out


def p(x):
    return -1 if isinstance(x, Failure) else len(x.visible)


def measurement(x, y):
    return p(mul(x, y)) - p(x) - p(y)


def main():
    P, Q, R = (
        embed((st("u", "+a(0)"),)),
        embed((st("-a(0)"),)),
        embed((st("-a(0)"),)),
    )
    assert mul(mul(P, Q), R) == BOTTOM == mul(P, mul(Q, R))
    assert mul(P, Q) == State(frozenset({"+a(0)", "-a(0)"}), (st("u"),))
    print("Old competing-port nonassociative triple: both bracketings reject")

    A = embed((st("u", "+a(0)"),))
    B = embed((st("-a(0)"),))
    T = embed((st("v", "+b(0)"), st("-b(0)")))
    assert mul(mul(A, B), T) == mul(A, mul(B, T))
    print("Compatible legal triple: pair execution really consumes two polarized rays")

    # Footprints distinguish different future legal-context inventories.
    plain = embed((st("u"),))
    consumed = embed((st("u", "+a(0)"), st("-a(0)")))
    assert plain.visible == consumed.visible == (st("u"),)
    assert plain.footprint != consumed.footprint
    context = embed((st("+a(0)"),))
    assert mul(plain, context) != BOTTOM
    assert mul(consumed, context) == BOTTOM

    # A nontrivial source quotient with identical normal form AND footprint.
    swap_left = (st("u", "+a(0)"), st("-a(0)"))
    swap_right = (st("+a(0)"), st("u", "-a(0)"))
    assert swap_left != swap_right
    assert embed(swap_left) == embed(swap_right)
    print("Distinct raw sources share the exact same typed interface")

    vocabulary = (
        st("u"), st("v"), st("+a(0)"), st("-a(0)"),
        st("u", "+a(0)"), st("u", "-a(0)"),
        st("v", "+a(0)"), st("v", "-a(0)"),
        st("u", "+b(0)"), st("v", "-b(0)"),
        st("u", "+a(1)"), st("v", "-a(1)"),
    )
    raw_sources = [()]
    for length in (1, 2):
        for raw in combinations_with_replacement(vocabulary, length):
            try:
                inventory(raw)
            except ValueError:
                continue
            raw_sources.append(raw)

    states = set(embed(raw) for raw in raw_sources)
    states.add(BOTTOM)
    assert UNIT in states
    states = tuple(states)

    for x in states:
        assert mul(x, UNIT) == x == mul(UNIT, x)
        assert mul(x, BOTTOM) == BOTTOM == mul(BOTTOM, x)

    pairs = 0
    for x, y in product(states, repeat=2):
        assert mul(x, y) == mul(y, x)
        pairs += 1

    triples = 0
    for x, y, z in product(states, repeat=3):
        xy, yz = mul(x, y), mul(y, z)
        assert mul(xy, z) == mul(x, yz), (x, y, z)
        assert measurement(x, y) + measurement(xy, z) == (
            measurement(y, z) + measurement(x, yz))
        triples += 1

    legal = rejected = 0
    for lhs, rhs in product(raw_sources, repeat=2):
        try:
            inventory(lhs + rhs)
        except ValueError:
            assert mul(embed(lhs), embed(rhs)) == BOTTOM
            rejected += 1
            continue
        assert mul(embed(lhs), embed(rhs)) == embed(lhs + rhs)
        legal += 1

    context_checks = 0
    for t in raw_sources:
        if inventory(t).isdisjoint(inventory(swap_left)):
            assert ex(swap_left + t) == ex(swap_right + t)
            assert mul(embed(swap_left), embed(t)) == mul(embed(swap_right), embed(t))
            context_checks += 1

    assert len(raw_sources) == 75
    assert len(states) == 73
    assert (pairs, triples) == (5329, 389017)
    assert (legal, rejected) == (3408, 2217)
    assert context_checks == 24
    print(f"Sources: {len(raw_sources)}; generated states + bottom: {len(states)}")
    print(f"Monoid pairs: {pairs}; associativity and trefoil triples: {triples}")
    print(f"Direct-execution embedding: {legal} legal; {rejected} rejected")
    print(f"Nontrivial quotient contexts: {context_checks}")
    print("PASS — typed, fragment-specific computation; NOT a Lean verification")


if __name__ == "__main__":
    main()
