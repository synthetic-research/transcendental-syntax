"""Study 16: one-port competing partners and producing-witness counts.

Eng--Seiller 2020, Defs. 15, 18, 23, 25, 27, source-qualified
first-order one-active-port fragment. Two *independent* evaluators:
indexed producing-diagram enumeration vs alpha-template histogram join.
The latter is just a counted restatement of the original source carrier.
Not Lean; no resolution of source Def. 27's set/multiset ambiguity.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product
import random


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Fun:
    name: str
    args: tuple = ()


def V(name): return Var(name)
def F(name, *args): return Fun(name, tuple(args))


@dataclass(frozen=True)
class Ray:
    sign: str
    name: str
    term: object | None = None


def pos(a, t): return Ray("+", a, t)
def neg(a, t): return Ray("-", a, t)
def plain(a, t=None): return Ray("", a, t)


def star(*rays):
    assert rays
    assert sum(bool(r.sign) for r in rays) <= 1
    assert all(r.sign in ("", "+", "-") for r in rays)
    return tuple(rays)


def scope_term(t, label):
    if isinstance(t, Var): return Var(f"{label}:{t.name}")
    if isinstance(t, Fun):
        return F(t.name, *(scope_term(x, label) for x in t.args))
    return t


def scope_star(s, label):
    return tuple(Ray(r.sign, r.name, scope_term(r.term, label)) for r in s)


def walk(t, subs):
    if isinstance(t, Var):
        return walk(subs[t], subs) if t in subs else t
    if isinstance(t, Fun):
        return F(t.name, *(walk(a, subs) for a in t.args))
    return t


def occurs(v, t, subs):
    t = walk(t, subs)
    return v == t or (isinstance(t, Fun) and any(
        occurs(v, x, subs) for x in t.args))


def unify(equations):
    pending = list(equations)
    subs = {}
    while pending:
        x, y = pending.pop()
        x, y = walk(x, subs), walk(y, subs)
        if x == y: continue
        if isinstance(x, Var):
            if occurs(x, y, subs): return None
            subs[x] = y
        elif isinstance(y, Var):
            if occurs(y, x, subs): return None
            subs[y] = x
        elif (isinstance(x, Fun) and isinstance(y, Fun)
              and x.name == y.name and len(x.args) == len(y.args)):
            pending.extend(zip(x.args, y.args))
        else:
            return None
    return subs


def polar(s):
    return next((r for r in s if r.sign), None)


def neutral(s):
    return tuple(r for r in s if not r.sign)


def compatible(s, t):
    a, b = polar(s), polar(t)
    return bool(
        a and b and a.sign != b.sign and a.name == b.name
        and unify(((a.term, b.term),)) is not None
    )


def canon(rays):
    """Alpha-normalize short finite ray multisets, modulo ray permutations."""
    if not rays: return ()
    best = None
    for perm in set(permutations(rays)):
        names = {}
        def term(t):
            if t is None: return ("nil",)
            if isinstance(t, Var):
                if t not in names: names[t] = f"v{len(names)}"
                return ("var", names[t])
            assert isinstance(t, Fun)
            return ("fun", t.name, tuple(term(x) for x in t.args))
        val = tuple((r.sign, r.name, term(r.term)) for r in perm)
        if best is None or val < best: best = val
    return best


def output_for_pair(s, t):
    assert compatible(s, t)
    subs = unify(((polar(s).term, polar(t).term),))
    return canon(tuple(Ray(r.sign, r.name, walk(r.term, subs))
                       for r in neutral(s) + neutral(t)))


def occurrence_oracle(sources):
    """Index-based enumerator of ALL correct saturated one-port diagrams."""
    scoped = [scope_star(s, f"src{i}") for i, s in enumerate(sources)]
    out, witness = Counter(), []
    for i, s in enumerate(scoped):
        if not any(compatible(s, t) for j, t in enumerate(scoped) if i != j):
            key = canon(s)
            out[key] += 1
            witness.append((("singleton", i), key))
    for i, s in enumerate(scoped):
        for j in range(i + 1, len(scoped)):
            t = scoped[j]
            if compatible(s, t):
                key = output_for_pair(s, t)
                if key:  # ES2020 rejects correct CLOSED diagrams.
                    out[key] += 1
                    witness.append((("edge", i, j), key))
    return out, tuple(witness)


def source_histogram(sources):
    h = Counter()
    for s in sources: h[canon(s)] += 1
    return h


def uncanon(key):
    def term(t):
        if t == ("nil",): return None
        if t[0] == "var": return Var(t[1])
        assert t[0] == "fun"
        return Fun(t[1], tuple(term(x) for x in t[2]))
    return tuple(Ray(sign, name, term(t)) for sign, name, t in key)


def histogram_observe(h):
    """Independent template-pair join: each matched pair counts m*n."""
    templates = [(uncanon(k), k, m) for k, m in h.items() if m]
    out = Counter()
    for t, k, m in templates:
        if not any(compatible(scope_star(t, "L"), scope_star(u, "R"))
                   for u, j, n in templates if polar(u) is not None):
            out[k] += m
    for i, (s, ks, ms) in enumerate(templates):
        for t, kt, mt in templates[i + 1:]:
            ss, tt = scope_star(s, "L"), scope_star(t, "R")
            if compatible(ss, tt):
                key = output_for_pair(ss, tt)
                if key: out[key] += ms * mt
    return out


def main():
    u = lambda x: plain("u", x)
    a = star(u(V("X")), pos("a", V("X")))
    b = star(neg("a", F("0")), plain("v"))
    c = star(neg("a", F("1")), plain("w"))
    out, ws = occurrence_oracle((a, b, c))
    assert sum(out.values()) == 2 and len(ws) == 2
    assert [w[0] for w in ws] == [("edge", 0, 1), ("edge", 0, 2)]
    assert out == histogram_observe(source_histogram((a, b, c)))
    print("Two competing witnesses: X=0 and X=1; two distinct residuals")

    # Relocate neutral u across source stars: old results same,
    # but new competing context distinguishes where u originated.
    a1, a2 = star(plain("u"), pos("a", V("X"))), star(pos("a", V("X")))
    b1, b2 = star(neg("a", F("0"))), star(plain("u"), neg("a", F("0")))
    context = star(neg("a", F("1")), plain("w"))
    old1, _ = occurrence_oracle((a1, b1))
    old2, _ = occurrence_oracle((a2, b2))
    assert old1 == old2 and sum(old1.values()) == 1
    new1, _ = occurrence_oracle((a1, b1, context))
    new2, _ = occurrence_oracle((a2, b2, context))
    assert sum(new1.values()) == sum(new2.values()) == 2 and new1 != new2
    print("Identical pre-context normal forms; different after competing context")

    positive = star(pos("a", V("X")), plain("u", V("X")))
    negative = star(neg("a", F("0")), plain("v"))
    counted, ws = occurrence_oracle((positive, negative, negative))
    assert len(counted) == 1 and next(iter(counted.values())) == 2
    assert len([w for w in ws if w[0][0] == "edge"]) == 2
    assert counted == histogram_observe(source_histogram(
        (positive, negative, negative)))
    print("Two indexed diagrams; one residual value (multiplicity=2)")

    catalog = (
        star(pos("a", V("X")), plain("u", V("X"))),
        star(pos("a", F("0")), plain("u")),
        star(neg("a", F("0")), plain("v")),
        star(neg("a", F("1")), plain("w")),
        star(neg("a", V("Y")), plain("v", V("Y"))),
        star(pos("b", F("f", V("X"))), plain("p", V("X"))),
        star(neg("b", F("f", F("0"))), plain("q")),
        star(plain("z")),
        star(plain("u", V("T"))),
        star(pos("a", F("1"))),
        star(neg("a", F("2"))),
    )
    rng = random.Random(16)
    tested = 0
    for size in range(6):
        for _ in range(250):
            items = tuple(rng.choice(catalog) for _ in range(size))
            oracle, _ = occurrence_oracle(items)
            assert oracle == histogram_observe(source_histogram(items))
            tested += 1
    print(f"Indexed oracle vs histogram: {tested} finite source inputs")

    groups = [source_histogram(tuple(
        rng.choice(catalog) for _ in range(rng.randrange(4))))
        for _ in range(32)]
    triples = 0
    for i in range(len(groups)):
        for j in range(len(groups)):
            for k in range(0, len(groups), 4):
                x, y, z = groups[i], groups[j], groups[k]
                lhs, rhs = (x + y) + z, x + (y + z)
                assert lhs == rhs
                assert histogram_observe(lhs) == histogram_observe(rhs)
                triples += 1
    assert (tested, triples) == (1500, 8192)
    print(f"Associative + observation-preserving histogram triples: {triples}")
    print("PASS: bounded ES2020 one-port witnesses (not Lean or full source)")


if __name__ == "__main__":
    main()
