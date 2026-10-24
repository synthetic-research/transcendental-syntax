"""Study 17: two-port fork with competing partners (ES2020 ray-injective fragment).

Two independent evaluators:
  * enumerate saturated connected occurrence diagrams (one/two-edge subsets);
  * factor a set of possible diagram witnesses into counted leaf tables, then
    join on the shared hub variable at *observation* rather than on insertion.

A restricted hub/leaf grammar, not general stellar resolution or Lean.
ES2020 Definition 27's output set/multiset ambiguity is kept explicit:
we compute producing-witness counts AND distinct residual support separately.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
import random


@dataclass(frozen=True)
class Leaf:
    sid: str               # provenance of a source occurrence
    side: str              # 'a' or 'b'; negative unary selected ray
    value: int             # ground argument (selected source MGU: X := value)
    neutral: str           # attached neutral payload


@dataclass(frozen=True)
class Source:
    hub: bool
    leaves: tuple[Leaf, ...] = ()

    def __post_init__(self):
        assert all(t.side in ('a', 'b') for t in self.leaves)
        assert len({t.sid for t in self.leaves}) == len(self.leaves)


@dataclass(frozen=True)
class Witness:
    selected: tuple[str, ...]
    correct: bool
    residual: tuple[str, ...] | None


def rayset(*rays: str) -> tuple[str, ...]:
    return tuple(sorted(rays))


def saturated_diagram_enumerator(src: Source) -> tuple[Witness, ...]:
    """Explicit occurrence-level diagram search, including INCORRECT maxima.

    Every leaf has only one port. The hub has exactly two distinct ports;
    hence a connected ray-injective diagram has <=3 vertices/<=2 edges,
    with at most one edge per hub port. A repeated template cannot occur
    on a connected walk: a leaf could not be traversed twice.
    """
    if not src.hub:
        return tuple(Witness((t.sid,), True,
                             rayset(f'-{t.side}({t.value})', t.neutral))
                     for t in src.leaves)

    out = []
    a_leaves = [t for t in src.leaves if t.side == 'a']
    b_leaves = [t for t in src.leaves if t.side == 'b']

    # Enumerate all source-graph connected diagrams of length 0, 1 or 2.
    candidates = [()]
    candidates += [(t,) for t in src.leaves]
    candidates += list(combinations(src.leaves, 2))
    for selected in candidates:
        if len({t.side for t in selected}) != len(selected):
            # two connections to the SAME hub ray are not ray-injective.
            continue
        used = {t.side for t in selected}
        # Structural saturation: an UNUSED hub port can extend to any
        # fresh occurrence of a partner template of that colour.
        if ('a' not in used and a_leaves) or ('b' not in used and b_leaves):
            continue
        constraints = [t.value for t in selected]
        correct = len(set(constraints)) <= 1
        if not correct:
            residual = None
        else:
            val = constraints[0] if constraints else None
            u = f'u({val})' if val is not None else 'u(X)'
            rays = [u]
            rays.append(f'+a({val})' if val is not None else '+a(X)') if 'a' not in used else None
            rays.append(f'+b({val})' if val is not None else '+b(X)') if 'b' not in used else None
            rays.extend(t.neutral for t in selected)
            residual = rayset(*rays)
        out.append(Witness(('H',) + tuple(sorted(t.sid for t in selected)),
                           correct, residual))
    return tuple(sorted(out, key=lambda x: x.selected))


def direct_observation(src: Source):
    witnesses = saturated_diagram_enumerator(src)
    value_counts = Counter(w.residual for w in witnesses if w.correct)
    assert all(k is not None for k in value_counts)
    return witnesses, value_counts


@dataclass(frozen=True)
class Kernel:
    hub: bool
    a: tuple[tuple[int, str, int], ...]
    b: tuple[tuple[int, str, int], ...]


@dataclass(frozen=True)
class Conflict:
    reason: str = 'multiple source hubs'


BOTTOM = Conflict()
UNIT = Kernel(False, (), ())


def count_table(rows):
    ct = Counter((value, neutral) for value, neutral, count in rows for _ in range(count))
    return tuple(sorted((v, neutral, ct[v, neutral]) for v, neutral in ct))


def from_source(src):
    a = Counter((t.value, t.neutral) for t in src.leaves if t.side == 'a')
    b = Counter((t.value, t.neutral) for t in src.leaves if t.side == 'b')
    return Kernel(src.hub,
                  tuple(sorted((v, n, m) for (v, n), m in a.items())),
                  tuple(sorted((v, n, m) for (v, n), m in b.items())))


def add_rows(x, y):
    ct = Counter()
    for val, neutral, count in x + y:
        ct[val, neutral] += count
    return tuple(sorted((v, n, m) for (v, n), m in ct.items()))


def combine(x, y):
    if isinstance(x, Conflict) or isinstance(y, Conflict):
        return BOTTOM
    if x.hub and y.hub:
        return BOTTOM
    return Kernel(x.hub or y.hub, add_rows(x.a, y.a), add_rows(x.b, y.b))


def factored_observation(kernel: Kernel):
    """DOES NOT enumerate individual diagrams: grouped table join."""
    if isinstance(kernel, Conflict):
        return None
    outputs = Counter()
    a, b = kernel.a, kernel.b
    if not kernel.hub:
        for (side, rows) in (('a', a), ('b', b)):
            for val, neutral, count in rows:
                outputs[rayset(f'-{side}({val})', neutral)] += count
        return outputs, sum(m for _, _, m in a) + sum(m for _, _, m in b), 0

    if not a and not b:
        outputs[rayset('u(X)', '+a(X)', '+b(X)')] += 1
        return outputs, 1, 0
    if not a:
        for val, neutral, count in b:
            outputs[rayset(f'u({val})', f'+a({val})', neutral)] += count
        return outputs, sum(m for _, _, m in b), 0
    if not b:
        for val, neutral, count in a:
            outputs[rayset(f'u({val})', f'+b({val})', neutral)] += count
        return outputs, sum(m for _, _, m in a), 0

    maximum = 0
    incorrect = 0
    for va, na, ma in a:
        for vb, nb, mb in b:
            m = ma * mb
            maximum += m
            if va == vb:
                outputs[rayset(f'u({va})', na, nb)] += m
            else:
                incorrect += m
    return outputs, maximum, incorrect


def compare(source):
    witnesses, observed = direct_observation(source)
    counted, nmax, nbad = factored_observation(from_source(source))
    assert observed == counted, (source, observed, counted)
    assert len(witnesses) == nmax, (source, len(witnesses), nmax)
    assert sum(not w.correct for w in witnesses) == nbad
    return len(witnesses), sum(w.correct for w in witnesses)


def make(hub, a_values=(), b_values=(), a_neutrals=None, b_neutrals=None):
    a_neutrals = a_neutrals or tuple('v' for _ in a_values)
    b_neutrals = b_neutrals or tuple('w' for _ in b_values)
    leaves = tuple(Leaf(f'A{i}', 'a', val, a_neutrals[i]) for i, val in enumerate(a_values))
    leaves += tuple(Leaf(f'B{i}', 'b', val, b_neutrals[i]) for i, val in enumerate(b_values))
    return Source(hub, leaves)


def main():
    fork = make(True, (0, 1), (0, 1), ('v0','v1'), ('w0','w1'))
    witnesses, obs = direct_observation(fork)
    assert (len(witnesses), sum(w.correct for w in witnesses)) == (4, 2)
    assert obs == Counter({rayset('u(0)','v0','w0'):1,
                           rayset('u(1)','v1','w1'):1})
    assert compare(fork) == (4, 2)
    print('2x2 fork: four saturated diagrams, two correct, two inconsistent')

    # Prior final evaluation is empty; adding alternatives revives TWO
    # correct choices, because saturation depends on all allowed partner rays.
    initially = make(True, (0,), (1,))
    assert direct_observation(initially)[1] == Counter()
    assert compare(initially) == (1, 0)
    extended = make(True, (0, 1), (0, 1))
    assert compare(extended) == (4, 2)
    assert sum(direct_observation(extended)[1].values()) == 2
    print('Alternative context revives correct diagrams from empty initial Ex')

    duplicates = make(True, (0,0), (0,0,0))
    assert compare(duplicates) == (6,6)
    wc = direct_observation(duplicates)[1]
    assert len(wc) == 1 and next(iter(wc.values())) == 6
    print('2x3 duplicates: six producing diagrams, one residual value')

    rng = random.Random(17)
    ntest = 0
    for _ in range(900):
        n_a = rng.randrange(5)
        n_b = rng.randrange(5)
        aa = tuple(rng.randrange(3) for _ in range(n_a))
        bb = tuple(rng.randrange(3) for _ in range(n_b))
        av = tuple(rng.choice(('v','v0','v1')) for _ in aa)
        bv = tuple(rng.choice(('w','w0','w1')) for _ in bb)
        for hub in (False, True):
            compare(make(hub, aa, bb, av, bv))
            ntest += 1
    assert ntest == 1800
    print(f'Independent source-graph enumeration vs counted joins: {ntest} cases')

    states = [UNIT, from_source(make(True)), BOTTOM]
    states += [from_source(make(False,(k,),())) for k in (0,1,2)]
    states += [from_source(make(False,(),(k,))) for k in (0,1,2)]
    states += [from_source(make(False,(0,k),(1,))) for k in (0,1,2)]
    states += [from_source(make(False,(k,),(0,1))) for k in (0,1,2)]
    states = tuple(dict.fromkeys(states))
    triples=0
    for a,b,c in product(states,repeat=3):
        left=combine(combine(a,b),c)
        right=combine(a,combine(b,c))
        assert left==right
        assert factored_observation(left)==factored_observation(right)
        triples+=1
    print(f'Assoc and observation: {triples} triples over {len(states)} states')
    print('PASS: source-qualified two-port fork witness microcheck, not Lean')


if __name__ == '__main__':
    main()
