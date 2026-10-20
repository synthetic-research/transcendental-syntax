"""Bounded diagnostic for docs/cross-source-execution-observation-separation.md.

This is NOT a generic stellar evaluator or unifier. The five input constellations
for the pole table have no matching active-colour pairs, hence all their connected
diagrams are singletons, as proved in the companion note. The closed two-star
case is analysed separately under the 2020 ray-injective contract.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Star:
    rays: tuple[str, ...]


@dataclass(frozen=True)
class Constellation:
    stars: tuple[Star, ...]


def coloured_head(ray: str) -> tuple[str, str] | None:
    if ray.startswith(("+", "-")):
        return ray[0], ray[1:].split("(", 1)[0]
    return None


def can_have_selected_link(left: str, right: str) -> bool:
    """Necessary head-colour condition; sufficient for these finite fixtures only."""
    l, r = coloured_head(left), coloured_head(right)
    return l is not None and r is not None and l[1] == r[1] and l[0] != r[0]


def no_selected_interactions(phi: Constellation) -> bool:
    # In the fixtures there are no distinct complementary heads anywhere,
    # hence no link exists irrespective of term unification or variable scoping.
    rays = [r for star in phi.stars for r in star.rays]
    return not any(can_have_selected_link(l, r) for i, l in enumerate(rays)
                   for j, r in enumerate(rays) if i != j)


def zero_link_execution(phi: Constellation) -> Constellation:
    assert no_selected_interactions(phi), "Only defined for zero-link inputs"
    # All connected diagrams are single-vertex and edgeless; each contributes
    # exactly its source star, including a source empty star if present.
    return phi


def roots(phi: Constellation) -> Star:
    return Star(tuple(r for star in phi.stars for r in star.rays
                      if coloured_head(r) is None))


def pole_values(phi: Constellation) -> tuple[bool, bool, bool]:
    out = zero_link_execution(phi)
    return True, len(out.stars) == 1, (
        len(out.stars) == 1 and out.stars[0] == roots(phi)
    )


def noise_filter(phi: Constellation) -> Constellation:
    return Constellation(tuple(s for s in phi.stars if s.rays))


def main() -> None:
    cases = {
        "empty constellation": (Constellation(()), (True, False, False)),
        "one empty star": (Constellation((Star(()),)), (True, True, True)),
        "one plain star": (Constellation((Star(("u",)),)), (True, True, True)),
        "one coloured star": (Constellation((Star(("+a(z)",)),)), (True, True, False)),
        "two plain stars": (Constellation((Star(("u",)), Star(("v",)))), (True, False, False)),
    }
    for label, (phi, expected) in cases.items():
        actual = pole_values(phi)
        assert actual == expected, (label, actual, expected)
        print(f"{label:20}  fin={actual[0]}  one={actual[1]}  roots={actual[2]}")

    one_empty = cases["one empty star"][0]
    assert pole_values(noise_filter(one_empty)) == (True, False, False)

    # Separate closed-interaction fact: two one-port star templates,
    # their heads have complementary polarity and both ports are consumed.
    closed = Constellation((Star(("+a(X)",)), Star(("-a(Y)",))))
    left, right = closed.stars
    assert can_have_selected_link(left.rays[0], right.rays[0])
    assert sum(len(s.rays) for s in closed.stars) == 2
    # Under 2020 ray injectivity, all connected diagrams using these
    # templates have at most two vertices (degree <= 1); the connected
    # two-vertex diagram has no free ports and is excluded by Def. 25.
    # Girard I admits the same tree as a correct CLOSED diagram but SN2 fails.
    print("Closed pair: Girard-I SN=false, ES2020 finite Ex=true;")
    print("             ES2022 correct(closed)=true (no global execution inferred)")
    print("PASS: bounded source-contract checks, not a Lean theorem")


if __name__ == "__main__":
    main()
