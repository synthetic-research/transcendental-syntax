"""Study 18: two-hub, two-port bridge and competing-partner diagrams.

Two independent structural enumerations on a finite template-interaction forest:
1. exhaustive edge-subset enumeration with connectedness, port injectivity and
   saturation among all diagrams;
2. connected vertex-subset enumeration followed by the unique induced tree
   and an independently coded port/saturation check.
Each maximal diagram is evaluated by a scoped first-order unifier.
A separate factored three-branch join computes witness counts and values.
Source-qualified Eng--Seiller 2020; not a general solver or Lean theorem.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations, product
from collections import Counter, defaultdict
import random


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Fun:
    name: str
    args: tuple = ()


def V(x): return Var(x)
def F(x, *args): return Fun(x, tuple(args))


@dataclass(frozen=True)
class Ray:
    sign: str
    name: str
    term: object = None


def plus(c, t): return Ray("+", c, t)
def minus(c, t): return Ray("-", c, t)
def neutral(c, t=None): return Ray("", c, t)


@dataclass(frozen=True)
class Star:
    sid: str
    rays: tuple[Ray, ...]


@dataclass(frozen=True)
class Edge:
    a: str
    ia: int
    b: str
    ib: int

    def key(self): return (self.a, self.ia, self.b, self.ib)


def scoped(t, sid):
    if isinstance(t, Var): return V(sid + ":" + t.name)
    if isinstance(t, Fun): return F(t.name, *(scoped(u, sid) for u in t.args))
    return t


def walk(t, subst):
    if isinstance(t, Var): return walk(subst[t], subst) if t in subst else t
    if isinstance(t, Fun): return F(t.name, *(walk(u, subst) for u in t.args))
    return t


def occurs(x, t, subst):
    t = walk(t, subst)
    return x == t or (
        isinstance(t, Fun) and any(occurs(x, u, subst) for u in t.args)
    )


def mgu(equations):
    sub = {}
    todo = list(equations)
    while todo:
        a, b = todo.pop()
        a, b = walk(a, sub), walk(b, sub)
        if a == b: continue
        if isinstance(a, Var):
            if occurs(a, b, sub): return None
            sub[a] = b
        elif isinstance(b, Var):
            if occurs(b, a, sub): return None
            sub[b] = a
        elif (isinstance(a, Fun) and isinstance(b, Fun)
              and a.name == b.name and len(a.args) == len(b.args)):
            todo.extend(zip(a.args, b.args))
        else:
            return None
    return sub


def possible_edges(stars):
    """All raw individually matchable opposite ray-position pairs."""
    keys = sorted(stars)
    out = []
    for i, s in enumerate(keys):
        for t in keys[i + 1:]:
            for ia, ra in enumerate(stars[s].rays):
                for ib, rb in enumerate(stars[t].rays):
                    if ra.sign and rb.sign and ra.sign != rb.sign and ra.name == rb.name:
                        if mgu(((scoped(ra.term, s), scoped(rb.term, t)),)) is not None:
                            out.append(Edge(s, ia, t, ib))
    return tuple(out)


def portkeys(edge): return ((edge.a, edge.ia), (edge.b, edge.ib))


def is_connected(nodes, edges):
    if not nodes: return False
    frontier = {next(iter(nodes))}
    reached = set(frontier)
    while frontier:
        y = frontier.pop()
        for e in edges:
            if e.a == y and e.b not in reached:
                reached.add(e.b)
                frontier.add(e.b)
            if e.b == y and e.a not in reached:
                reached.add(e.a)
                frontier.add(e.a)
    return reached == nodes


def direct_edge_subsets(stars):
    """Independent exhaustive subsets-of-edges witness enumeration."""
    available = possible_edges(stars)
    candidates = []
    for mask in range(1 << len(available)):
        chosen = tuple(e for i, e in enumerate(available) if mask & (1 << i))
        nodes = {e.a for e in chosen} | {e.b for e in chosen}
        if not chosen:
            for singleton in stars:
                if not any(singleton in (e.a, e.b) for e in available):
                    candidates.append((frozenset({singleton}), ()))
            continue
        if len({p for e in chosen for p in portkeys(e)}) != 2 * len(chosen):
            continue
        if not is_connected(nodes, chosen):
            continue
        occupied = {p for e in chosen for p in portkeys(e)}
        extendible = any(
            ((e.a in nodes) != (e.b in nodes))
            and ((e.a, e.ia) not in occupied)
            and ((e.b, e.ib) not in occupied)
            for e in available
        )
        if not extendible:
            candidates.append((frozenset(nodes), chosen))
    return {(ns, tuple(e.key() for e in es)) for ns, es in candidates}


def induced_vertex_subsets(stars):
    """Independent connected induced-vertex-subtree enumeration."""
    available = possible_edges(stars)
    names = tuple(sorted(stars))
    out = set()
    for count in range(1, len(names) + 1):
        for group in combinations(names, count):
            inside = set(group)
            internal = [e for e in available if e.a in inside and e.b in inside]
            if len(internal) != len(inside) - 1: continue
            if not is_connected(inside, internal): continue
            incidence = (
                Counter((e.a, e.ia) for e in internal)
                + Counter((e.b, e.ib) for e in internal)
            )
            if any(n > 1 for n in incidence.values()):
                continue
            blocked = False
            for e in available:
                p1, p2 = (e.a, e.ia), (e.b, e.ib)
                if (e.a in inside) != (e.b in inside):
                    if incidence[p1] == 0 and incidence[p2] == 0:
                        blocked = True
                        break
            if not blocked:
                out.add((
                    frozenset(inside),
                    tuple(sorted(e.key() for e in internal))
                ))
    return out


def realize(stars, diagram):
    nodes, identities = diagram
    eq, used = [], set()
    for a, ia, b, ib in identities:
        ra, rb = stars[a].rays[ia], stars[b].rays[ib]
        eq.append((scoped(ra.term, a), scoped(rb.term, b)))
        used.add((a, ia))
        used.add((b, ib))
    theta = mgu(eq)
    if theta is None:
        return None
    free = []
    for sid in sorted(nodes):
        for ix, ray in enumerate(stars[sid].rays):
            if (sid, ix) not in used:
                free.append((
                    ray.sign, ray.name, repr(walk(scoped(ray.term, sid), theta))
                ))
    if not free:
        return None
    return tuple(sorted(free))


def ground_example(d_value="1", more_leaf=False):
    S = {
        "H1": Star("H1", (
            neutral("u", V("X")), plus("a", V("X")), plus("b", V("X"))
        )),
        "J": Star("J", (
            neutral("t", V("Z")), minus("a", V("Z")), minus("c", V("Z"))
        )),
        "H2": Star("H2", (
            neutral("v", V("Y")), plus("c", V("Y")), plus("d", V("Y"))
        )),
        "A": Star("A", (minus("a", F("0")), neutral("p"))),
        "B": Star("B", (minus("b", F("0")), neutral("q"))),
        "C": Star("C", (minus("c", F("1")), neutral("r"))),
        "D": Star("D", (minus("d", F(d_value)), neutral("s"))),
    }
    if more_leaf:
        S["D0"] = Star("D0", (minus("d", F("0")), neutral("s0")))
    return S


def run_case(stars):
    # The two enumerators differ in representation/search strategy.
    by_edges = direct_edge_subsets(stars)
    by_vertices = induced_vertex_subsets(stars)
    assert by_edges == by_vertices, (by_edges - by_vertices, by_vertices - by_edges)
    out, correct = Counter(), 0
    for diagram in by_edges:
        value = realize(stars, diagram)
        if value is not None:
            correct += 1
            out[value] += 1
    return by_edges, correct, out


def make_family(A, B, C, D):
    """One H1, bridge J, H2, plus four finite groups of ground leaves."""
    initial = ground_example()
    for k in ("A", "B", "C", "D"):
        initial.pop(k)
    for prefix, side, rows, payload in (
        ("A", "a", A, "p"),
        ("B", "b", B, "q"),
        ("C", "c", C, "r"),
        ("D", "d", D, "s"),
    ):
        for i, value in enumerate(rows):
            sid = f"{prefix}{i}"
            initial[sid] = Star(
                sid, (minus(side, F(value)), neutral(payload))
            )
    return initial


def factored_two_hub(A, B, C, D):
    """Independent counted three-relational-join result; no graph search."""
    out = Counter()
    maximal = len(A) * len(B) + len(C) * len(D) + len(B) * len(D)
    correct = 0

    def ray(name, t=None):
        return ("", name, repr(F(t) if t is not None else None))

    for a, b in product(A, B):
        if a == b:
            correct += 1
            out[tuple(sorted((ray("u", a), ray("p"), ray("q"))))] += 1
    for c, d in product(C, D):
        if c == d:
            correct += 1
            out[tuple(sorted((ray("v", c), ray("r"), ray("s"))))] += 1
    for b, d in product(B, D):
        if b == d:
            correct += 1
            out[tuple(sorted((
                ray("u", b), ray("t", b), ray("v", b),
                ray("q"), ray("s")
            )))] += 1
    return maximal, correct, out


def main():
    S = ground_example()
    allw, n_ok, outputs = run_case(S)
    assert len(allw) == 3 and n_ok == 2
    assert {frozenset(d[0]) for d in allw} == {
        frozenset(("H1", "A", "B")),
        frozenset(("H2", "C", "D")),
        frozenset(("B", "H1", "J", "H2", "D")),
    }
    print("Base tree: 3 maximal diagrams, 2 correct, 1 globally inconsistent")
    for nodes, edges in sorted(allw, key=repr):
        print(" ", sorted(nodes), "correct", realize(S, (nodes, edges)) is not None)

    S2 = ground_example(more_leaf=True)
    all2, good2, out2 = run_case(S2)
    assert len(all2) == 5 and good2 == 3
    print("Adding alternate D0: 5 maximal diagrams, 3 correct, 2 inconsistent")
    assert any(
        ("t", repr(F("0"))) in ((ray[1], ray[2]) for ray in val)
        for val in out2
    )
    print("Context supplies a NEW globally consistent bridge witness")

    assert sum(
        any(sid == "H1" and S[sid].rays[ix].name == "a"
            for sid, ix in portkeys(e))
        for e in possible_edges(S)
    ) == 2

    checked = 0
    for b, d, c in product(("0", "1", "2"), repeat=3):
        T = ground_example(d_value=d)
        T["B"] = Star("B", (minus("b", F(b)), neutral("q")))
        T["C"] = Star("C", (minus("c", F(c)), neutral("r")))
        W, n, obs = run_case(T)
        assert len(W) == 3
        assert n == int(b == "0") + int(c == d) + int(b == d)
        checked += 1
    assert checked == 27
    print("27 parameter triples: structural witness families and global MGUs agree")

    # Two equal-valued source occurrences of -d(0) yield two bridge
    # diagrams with the *same* output value. Distinguish indexed witnesses
    # from source Definition 27's ambiguous final output multiset.
    U = ground_example(more_leaf=True)
    U.pop("D")
    U["D0b"] = Star("D0b", U["D0"].rays)
    w, n, out = run_case(U)
    assert len(w) == 5 and n == 3
    assert any(cnt == 2 for cnt in out.values())
    print("Equal-value witness test: two bridge diagrams, one residual value")

    rng = random.Random(18)
    verified = 0
    for _ in range(80):
        As = tuple(rng.choice(("0", "1", "2"))
                   for _ in range(rng.randint(1, 2)))
        Bs = tuple(rng.choice(("0", "1", "2"))
                   for _ in range(rng.randint(1, 2)))
        Cs = tuple(rng.choice(("0", "1", "2"))
                   for _ in range(rng.randint(1, 2)))
        Ds = tuple(rng.choice(("0", "1", "2"))
                   for _ in range(rng.randint(1, 2)))
        source = make_family(As, Bs, Cs, Ds)
        candidates, correct, outputs = run_case(source)
        nmax, ncorrect, counted = factored_two_hub(As, Bs, Cs, Ds)
        assert len(candidates) == nmax
        assert correct == ncorrect
        assert outputs == counted
        verified += 1
    print(f"Three-branch join vs TWO diagram enumerators: {verified} cases")
    print("PASS — source-qualified finite witness test, NOT Lean")


if __name__ == "__main__":
    main()
