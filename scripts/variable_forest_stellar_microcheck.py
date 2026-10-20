"""Study 14: first-order unification obstruction to forest-guarded stellar execution.

Scoped first-order unifier + exact forest-component evaluator for the specified
three-star/path fixtures. Not a general ES2020 or ES2022 stellar solver, nor
a Lean proof. Mathematical completeness follows from the path exhaustion
lemma in docs/variable-forest-unification-counterexample.md.
"""
from collections import defaultdict
from dataclasses import dataclass


@dataclass(frozen=True)
class Var:
    name: str

    def __str__(self):
        return self.name


@dataclass(frozen=True)
class Fun:
    name: str
    args: tuple = ()

    def __str__(self):
        return self.name + ("(" + ",".join(map(str, self.args)) + ")" if self.args else "")


def F(name, *args):
    return Fun(name, args)


def V(name):
    return Var(name)


@dataclass(frozen=True)
class Ray:
    sign: str
    head: str
    arg: object | None = None

    def __str__(self):
        return f"{self.sign}{self.head}({self.arg})" if self.sign else self.head


def pos(c, t):
    return Ray("+", c, t)


def neg(c, t):
    return Ray("-", c, t)


def neutral(c):
    return Ray("", c)


def rename(t, i):
    if isinstance(t, Var):
        return Var(f"{i}:{t.name}")
    if isinstance(t, Fun):
        return Fun(t.name, tuple(rename(a, i) for a in t.args))
    return t


def walk(t, subs):
    if isinstance(t, Var) and t in subs:
        return walk(subs[t], subs)
    if isinstance(t, Fun):
        return Fun(t.name, tuple(walk(a, subs) for a in t.args))
    return t


def contains(v, t, subs):
    t = walk(t, subs)
    return v == t or (isinstance(t, Fun) and any(
        contains(v, a, subs) for a in t.args
    ))


def mgu(equations):
    substitutions = {}
    for a, b in equations:
        todo = [(a, b)]
        while todo:
            x, y = todo.pop()
            x, y = walk(x, substitutions), walk(y, substitutions)
            if x == y:
                continue
            if isinstance(x, Var):
                if contains(x, y, substitutions):
                    return None
                substitutions[x] = y
            elif isinstance(y, Var):
                if contains(y, x, substitutions):
                    return None
                substitutions[y] = x
            elif (
                isinstance(x, Fun) and isinstance(y, Fun)
                and x.name == y.name and len(x.args) == len(y.args)
            ):
                todo.extend(zip(x.args, y.args))
            else:
                return None
    return substitutions


def scoped(source):
    return tuple(tuple(
        Ray(r.sign, r.head, rename(r.arg, i) if r.arg is not None else None)
        for r in star
    ) for i, star in enumerate(source))


def potential_edges(source):
    stars = scoped(source)
    edges = []
    for i in range(len(stars)):
        for j in range(i + 1, len(stars)):
            for ri, a in enumerate(stars[i]):
                for rj, b in enumerate(stars[j]):
                    if (
                        a.sign and b.sign and a.sign != b.sign
                        and a.head == b.head
                        and mgu(((a.arg, b.arg),)) is not None
                    ):
                        edges.append((i, ri, j, rj))
    return edges


def execute_forest(source):
    """Exact for the checked forests with <=1 potential partner per ray.

    Components are maximally saturated source paths. A component whose
    full scoped equation system is inconsistent contributes no output.
    """
    stars = scoped(source)
    edges = potential_edges(source)
    parent = list(range(len(stars)))
    port_counts = defaultdict(int)

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for i, ri, j, rj in edges:
        port_counts[i, ri] += 1
        port_counts[j, rj] += 1
        assert port_counts[i, ri] <= 1 and port_counts[j, rj] <= 1
        a, b = root(i), root(j)
        assert a != b, "This evaluator only covers source forests"
        parent[a] = b

    members = defaultdict(list)
    component_edges = defaultdict(list)
    for i in range(len(stars)):
        members[root(i)].append(i)
    for edge in edges:
        component_edges[root(edge[0])].append(edge)

    outputs, evidence = [], []
    for component in sorted(members):
        selected = component_edges[component]
        equations = [
            (stars[i][ri].arg, stars[j][rj].arg)
            for i, ri, j, rj in selected
        ]
        theta = mgu(equations)
        evidence.append((
            tuple(members[component]),
            tuple((str(a), str(b)) for a, b in equations),
            theta is not None,
        ))
        if theta is None:
            continue
        used = (
            {(i, ri) for i, ri, j, rj in selected}
            | {(j, rj) for i, ri, j, rj in selected}
        )
        residual = tuple(sorted(
            str(Ray(
                ray.sign, ray.head,
                walk(ray.arg, theta) if ray.arg is not None else None,
            ))
            for i in members[component]
            for ri, ray in enumerate(stars[i])
            if (i, ri) not in used
        ))
        if residual:  # ES2020 Def. 25 excludes closed diagrams.
            outputs.append(residual)
    return tuple(sorted(outputs)), evidence


def ground_from_text(outputs):
    """Test-only adapter; all *staged* intermediate rays here are ground."""
    converted = []
    for star in outputs:
        rays = []
        for text in star:
            if text[:1] in ("+", "-"):
                assert text[-1] == ")" and "(" in text
                head, arg = text[1:-1].split("(", 1)
                assert arg in ("0", "1")
                rays.append(Ray(text[0], head, F(arg)))
            else:
                rays.append(neutral(text))
        converted.append(tuple(rays))
    return tuple(converted)


def base_case(endpoint):
    left = (neutral("u"), pos("a", F("0")))
    center = (neg("a", V("X")), pos("b", V("X")))
    right = (neg("b", F(endpoint)), neutral("v"))

    simultaneous, trace = execute_forest((left, center, right))
    lc, _ = execute_forest((left, center))
    cr, _ = execute_forest((center, right))
    staged_left, _ = execute_forest(ground_from_text(lc) + (right,))
    staged_right, _ = execute_forest((left,) + ground_from_text(cr))

    if endpoint == "1":
        assert simultaneous == ()
        assert lc == (("+b(0)", "u"),)
        assert cr == (("-a(1)", "v"),)
        assert staged_left == (("+b(0)", "u"), ("-b(1)", "v"))
        assert staged_right == (("+a(0)", "u"), ("-a(1)", "v"))
        assert staged_left != staged_right
    else:
        assert endpoint == "0"
        assert simultaneous == staged_left == staged_right == (("u", "v"),)
    return simultaneous, trace


def deferred_demo(right_symbol):
    x = V("central:X")
    after_first = [(F("0"), x)]
    pending = pos("b", x)
    after_second = after_first + [(pending.arg, F(right_symbol))]
    return mgu(after_first) is not None, mgu(after_second) is not None


def main():
    bad, bt = base_case("1")
    good, gt = base_case("0")
    assert bt == [(
        (0, 1, 2), (("0", "1:X"), ("1:X", "1")), False
    )]
    assert gt == [(
        (0, 1, 2), (("0", "1:X"), ("1:X", "0")), True
    )]
    assert deferred_demo("1") == (True, False)
    assert deferred_demo("0") == (True, True)

    shared_failures = independent_failures = 0
    for left_value in ("0", "1", "2"):
        for right_value in ("0", "1", "2"):
            left = (neutral("u"), pos("a", F(left_value)))
            right = (neg("b", F(right_value)), neutral("v"))
            shared = (neg("a", V("X")), pos("b", V("X")))
            split = (neg("a", V("X")), pos("b", V("Y")))
            out_shared, _ = execute_forest((left, shared, right))
            out_split, _ = execute_forest((left, split, right))
            assert (out_shared != ()) == (left_value == right_value)
            assert out_split == (("u", "v"),)
            shared_failures += out_shared == ()
            independent_failures += out_split == ()
    assert (shared_failures, independent_failures) == (6, 0)

    # Independent exactly-one-output contrast (2020 output count, not an
    # assertion that ES2022's different pole definition directly applies).
    left = (neutral("u"), pos("a", F("0")))
    center = (neg("a", V("X")), pos("b", V("X")))
    right = (neg("b", F("1")), neutral("v"))
    detached = (neutral("w"),)
    direct, _ = execute_forest((left, center, right, detached))
    first, _ = execute_forest((left, center))
    staged, _ = execute_forest(ground_from_text(first) + (right, detached))
    assert direct == (("w",),)
    assert staged == (("+b(0)", "u"), ("-b(1)", "v"), ("w",))
    assert len(direct) == 1 and len(staged) == 3

    print("Variable-sharing path: direct Ex is empty", bad)
    print("Compatible endpoint path: direct/staged Ex =", good)
    print("Unification matrix: shared-X conflicts 6/9, split-X/Y conflicts 0/9")
    print("Detached neutral control: direct output count 1, staged count 3")
    print("Symbolic pending equation X=0; adding X=1 fails, adding X=0 succeeds")
    print("PASS: scoped unification/forest fixture, NOT Lean or general stellar execution")


if __name__ == "__main__":
    main()
