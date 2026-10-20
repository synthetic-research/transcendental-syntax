"""Bounded ES2020 ground/one-polarized-port source execution diagnostic.

Source: Eng--Seiller 2020, Defs. 8, 10, 13, 15, 18--19, 22--25, 27.
Every connected ray-injective diagram over a source where each nonempty
ground star has at most one polarized ray has one or two vertices. The
algorithm below enumerates exactly the saturated correct diagrams in
that *restricted* fragment; it is NOT a general stellar unifier/solver.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Star:
    rays: tuple[str, ...]

    def __post_init__(self):
        assert self.rays, "ES2020 Definition 10 excludes the empty star"
        assert sum(r.startswith(("+", "-")) for r in self.rays) <= 1

    def port(self):
        return next((r for r in self.rays if r.startswith(("+", "-"))), None)

    def neutral(self):
        return tuple(r for r in self.rays if not r.startswith(("+", "-")))


def st(*rays: str) -> Star:
    return Star(tuple(sorted(rays)))


def dual(a: Star, b: Star) -> bool:
    x, y = a.port(), b.port()
    # Ground unary polarities: equality of selected colour/ground argument.
    return bool(x and y and x[0] != y[0] and x[1:] == y[1:])


def normalize(stars: tuple[Star, ...]) -> tuple[tuple[str, ...], ...]:
    """Preserve indexed duplicate residuals, compare modulo output ordering."""
    return tuple(sorted(tuple(sorted(s.rays)) for s in stars))


def ex(source: tuple[Star, ...]) -> tuple[Star, ...]:
    """Exact connected-diagram enumeration for ground one-port source stars.

    A source singleton is saturated iff NO dual port can be added.
    Every compatible two-occurrence diagram is saturated (all ports used).
    A pair is correct only if its free unpolarized residual is nonempty.
    """
    outputs = []
    for i, s in enumerate(source):
        if not any(dual(s, t) for j, t in enumerate(source) if j != i):
            outputs.append(s)
    for i, s in enumerate(source):
        for j in range(i + 1, len(source)):
            t = source[j]
            if dual(s, t):
                residue = s.neutral() + t.neutral()
                if residue:  # ES2020 Definition 25: no correct closed diagram.
                    outputs.append(st(*residue))
    return tuple(outputs)


def operation(p: tuple[Star, ...], q: tuple[Star, ...]) -> tuple[Star, ...]:
    return ex(p + q)


def no_competing_ports(*blocks: tuple[Star, ...]) -> bool:
    # A sufficient *global triple* hypothesis, NOT a total subalgebra.
    ports = [s.port() for block in blocks for s in block if s.port()]
    return all(n <= 1 for n in Counter(ports).values())


def main() -> None:
    p = (st("u", "+a(0)"),)
    q = (st("-a(0)"),)
    r = (st("-a(0)"),)
    left = operation(operation(p, q), r)
    right = operation(p, operation(q, r))
    assert normalize(operation(p, q)) == (("u",),)
    assert normalize(operation(q, r)) == (("-a(0)",), ("-a(0)",))
    assert normalize(left) == (("-a(0)",), ("u",))
    assert normalize(right) == (("u",), ("u",))
    assert normalize(left) != normalize(right)
    print("Nonassociativity in closed/finite ground one-port fragment:")
    print("  (P*Q)*R:", normalize(left), " P*(Q*R):", normalize(right))

    # Full executed normal form, not just a hash/pole, fails congruence.
    phi = (st("u"),)
    psi = (st("u", "+a(0)"), st("-a(0)"))
    assert normalize(ex(phi)) == normalize(ex(psi)) == (("u",),)
    negative_context = (st("-a(0)"),)
    minus_l = normalize(ex(phi + negative_context))
    minus_r = normalize(ex(psi + negative_context))
    assert minus_l == (("-a(0)",), ("u",))
    assert minus_r == (("u",), ("u",))
    positive_context = (st("+a(0)"),)
    plus_l = normalize(ex(phi + positive_context))
    plus_r = normalize(ex(psi + positive_context))
    assert plus_l == (("+a(0)",), ("u",))
    assert plus_r == (("u",),)
    assert len(plus_l) == 2 and len(plus_r) == 1
    print("Ex(Phi)=Ex(Psi):", normalize(ex(phi)))
    print("Negative context output mismatch:", minus_l, "!=", minus_r)
    print("Positive context changes one-output pole:", len(plus_l), "!=", len(plus_r))

    vocabulary = (
        st("u"), st("v"), st("+a(0)"), st("-a(0)"),
        st("u", "+a(0)"), st("u", "-a(0)"),
        st("v", "+a(0)"), st("v", "-a(0)"),
        st("u", "+b(0)"), st("v", "-b(0)"),
        st("u", "+a(1)"), st("v", "-a(1)"),
    )
    total = failures = compatible = compatible_failures = 0
    for a, b, c in product(vocabulary, repeat=3):
        blocks = ((a,), (b,), (c,))
        lhs = normalize(operation(operation(blocks[0], blocks[1]), blocks[2]))
        rhs = normalize(operation(blocks[0], operation(blocks[1], blocks[2])))
        total += 1
        if lhs != rhs:
            failures += 1
        if no_competing_ports(*blocks):
            compatible += 1
            if lhs != rhs:
                compatible_failures += 1
    assert total == 1728 and failures == 152
    assert compatible == 1052 and compatible_failures == 0
    print(f"Triple enumeration: {failures}/{total} nonassociative")
    print(f"Noncompeting triples: {compatible}; counterexamples {compatible_failures}")
    print("PASS — source-specific finite diagram enumeration; not a Lean theorem")


if __name__ == "__main__":
    main()
