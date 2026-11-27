"""Enumerate every cut-elimination path of small RST nets (arXiv 2411.17486v1, Fig 3-4, p. 6).

Links:
  ('D', outs)        daimon, outs a tuple of positions (order kept, but compared up to order)
  ('T', a, b, out)   tensor  <a, b |>tensor out>
  ('P', a, b, out)   par     <a, b |>par out>
  ('C', x, y)        cut     <x, y |>cut>
Rules:
  gluing     D(p..x..) + C(x,y) + D'(q..y..), D != D'  ->  D(p minus x, q minus y)
  par/tensor P(p1,p2,p) + C(p,q) + T(q1,q2,q)        ->  C(p1,q1) + C(p2,q2)
  par/daimon P(q1,q2,q) + C(q,p) + D(a,p,b)          ->  C(q1,p1) + C(q2,p2) + D(S1,p1) + D(S2,p2)
             for every split (S1,S2) of the context a,b (Fig 4 allows any partition and permutation)
  tens/daimon T(p1,p2,p) + C(p,q) + D(..q..)         ->  C(p1,q1) + C(p2,q2) + D(.., q1, q2, ..)
Clash cuts (T/T, P/P) and cyclic cuts (both ends on one daimon) are irreducible (Rem 26, Rem 27).
Daimon outputs are compared up to order (the repository's Lemma O, rst-theorem-z.md section 1).

Usage: python3 -I rst_reduce.py   (runs the built-in cases and prints a report)
"""
import itertools
import sys

_counter = [0]


def fresh(base):
    _counter[0] += 1
    return f"{base}_{_counter[0]}"


def canon(net):
    """Canonical form up to output order of daimons and cut orientation, not up to renaming."""
    out = []
    for l in net:
        if l[0] == 'D':
            out.append(('D', tuple(sorted(l[1]))))
        elif l[0] == 'C':
            out.append(('C',) + tuple(sorted(l[1:])))
        else:
            out.append(l)
    return tuple(sorted(out))


def producer(net, pos):
    for i, l in enumerate(net):
        if l[0] == 'D' and pos in l[1]:
            return i
        if l[0] in ('T', 'P') and l[3] == pos:
            return i
    return None


def steps(net):
    """Yield (rule name, reduct) for every one-step reduct."""
    for ci, c in enumerate(net):
        if c[0] != 'C':
            continue
        x, y = c[1], c[2]
        ix, iy = producer(net, x), producer(net, y)
        if ix is None or iy is None:
            raise ValueError(f"cut input without producer: {c}")
        lx, ly = net[ix], net[iy]
        rest = [l for k, l in enumerate(net) if k not in (ci, ix, iy)]
        kinds = (lx[0], ly[0])
        if kinds == ('D', 'D'):
            if ix == iy:
                continue  # cyclic cut, irreducible
            outs = tuple(p for p in lx[1] if p != x) + tuple(q for q in ly[1] if q != y)
            yield ('glue', rest + [('D', outs)])
        elif set(kinds) == {'P', 'T'}:
            lp, lt = (lx, ly) if lx[0] == 'P' else (ly, lx)
            yield ('par/tensor', rest + [('C', lp[1], lt[1]), ('C', lp[2], lt[2])])
        elif set(kinds) == {'P', 'D'}:
            (lp, pp), (ld, pd) = ((lx, x), (ly, y)) if lx[0] == 'P' else ((ly, y), (lx, x))
            ctx = [p for p in ld[1] if p != pd]
            p1, p2 = pd + '/L', pd + '/R'  # deterministic: pd is consumed once
            for mask in range(2 ** len(ctx)):
                s1 = tuple(p for k, p in enumerate(ctx) if mask >> k & 1)
                s2 = tuple(p for k, p in enumerate(ctx) if not mask >> k & 1)
                yield ('par/daimon', rest + [('C', lp[1], p1), ('C', lp[2], p2),
                                             ('D', s1 + (p1,)), ('D', s2 + (p2,))])
        elif set(kinds) == {'T', 'D'}:
            (lt, pt), (ld, pd) = ((lx, x), (ly, y)) if lx[0] == 'T' else ((ly, y), (lx, x))
            q1, q2 = pd + '/a', pd + '/b'  # deterministic: pd is consumed once
            outs = []
            for p in ld[1]:
                outs.extend([q1, q2] if p == pd else [p])
            yield ('tens/daimon', rest + [('C', lt[1], q1), ('C', lt[2], q2), ('D', tuple(outs))])
        else:
            continue  # clash cut


def explore(net):
    """Return (reaches_closed_daimon, number of distinct terminal forms, terminal forms that are not ✠0,
    whether every maximal path ends in ✠0)."""
    seen = {}
    terminals = {}

    def go(n):
        key = canon(n)
        if key in seen:
            return seen[key]
        succ = list(steps(n))
        if not succ:
            terminals[key] = n
            ok = (key == (('D', ()),))
            seen[key] = (ok, ok)
            return seen[key]
        seen[key] = (False, True)  # provisional, nets are strongly normalising (Prop 30)
        some, every = False, True
        for _, m in succ:
            s, e = go(m)
            some = some or s
            every = every and e
        seen[key] = (some, every)
        return seen[key]

    some, every = go(net)
    bad = [t for k, t in terminals.items() if k != (('D', ()),)]
    return some, every, len(terminals), bad


def interact(S, Ts, Sconcl, Tconcls):
    """S :: (T1 || ... || Tk): cut S's i-th conclusion against Ti's single conclusion."""
    net = list(S)
    for T in Ts:
        net += T
    for sc, tc in zip(Sconcl, Tconcls):
        net.append(('C', sc, tc))
    return net


def daimon(*outs):
    return [('D', tuple(outs))]


def d_par(tag):
    """✠⅋ = <✠ a> + <✠ b> + <a, b ⅋ c> (Rem 86), conclusion c."""
    a, b, c = tag + 'a', tag + 'b', tag + 'c'
    return [('D', (a,)), ('D', (b,)), ('P', a, b, c)], c


def d_tens(tag):
    """✠⊗′ = <✠ u1, u2> + <u1, u2 ⊗ q>, conclusion q (orthogonal to ✠⅋)."""
    u1, u2, q = tag + 'u1', tag + 'u2', tag + 'q'
    return [('D', (u1, u2)), ('T', u1, u2, q)], q


def d_one(tag):
    p = tag + 'p'
    return [('D', (p,))], p


def report(name, net):
    some, every, nterm, bad = explore(net)
    print(f"{name}: some path to ✠0 = {some}; every maximal path ends in ✠0 = {every}; "
          f"distinct terminal forms = {nterm}")
    for t in bad[:3]:
        print("   a stuck terminal form:", canon(t))
    sys.stdout.flush()


def main():
    # Sanity: (A1) ✠1 ⊥ ✠1, (A2) ✠⊗′ ⊥ ✠⅋, and ✠1 not ⊥ ✠⅋ (Fig 11's phenomenon in one conclusion).
    t, c = d_one('t')
    report("✠1 :: ✠1", interact(daimon('s'), [t], ['s'], [c]))
    a, ca = d_par('A')
    b, cb = d_tens('B')
    report("✠⊗′ :: ✠⅋", a + b + [('C', ca, cb)])
    a, ca = d_par('A')
    report("✠1 :: ✠⅋", daimon('s') + a + [('C', 's', ca)])
    # The binary daimon against an orientation basis: u = ✠⅋ in [[X]]^⊥, v = ✠⊗′ in [[X⊥]]^⊥.
    u, cu = d_par('U')
    v, cv = d_tens('V')
    report("✠2 :: (✠⅋ || ✠⊗′)", interact(daimon('p1', 'p2'), [u, v], ['p1', 'p2'], [cu, cv]))
    # The same with basis-1 tests: ✠2 :: (✠1 || ✠1).
    u, cu = d_one('U')
    v, cv = d_one('V')
    report("✠2 :: (✠1 || ✠1)", interact(daimon('p1', 'p2'), [u, v], ['p1', 'p2'], [cu, cv]))
    # The fused daimon ✠4 on X, X⊥, Y, Y⊥ against orientation-basis tests (Prop Z′ instance).
    parts = [d_par('U1'), d_tens('U2'), d_par('U3'), d_tens('U4')]
    report("✠4 :: (✠⅋ || ✠⊗′ || ✠⅋ || ✠⊗′)",
           interact(daimon('p1', 'p2', 'p3', 'p4'), [p for p, _ in parts], ['p1', 'p2', 'p3', 'p4'],
                    [c for _, c in parts]))
    # Fig 11: ✠2 against ✠⅋ || ✠⅋ (positive variables X, X under B<⅋>): Rem 86 (1) says no.
    parts = [d_par('U1'), d_par('U2')]
    report("✠2 :: (✠⅋ || ✠⅋)", interact(daimon('p1', 'p2'), [p for p, _ in parts], ['p1', 'p2'],
                                         [c for _, c in parts]))
    # Lone leaf: ✠3 on X, X⊥, X against (✠⅋ || ✠⊗′ || ✠⅋).
    parts = [d_par('U1'), d_tens('U2'), d_par('U3')]
    report("✠3 :: (✠⅋ || ✠⊗′ || ✠⅋)",
           interact(daimon('p1', 'p2', 'p3'), [p for p, _ in parts], ['p1', 'p2', 'p3'],
                    [c for _, c in parts]))
    parts = [d_par('U1'), d_tens('U2'), d_tens('U3')]
    report("✠3 :: (✠⅋ || ✠⊗′ || ✠⊗′)",
           interact(daimon('p1', 'p2', 'p3'), [p for p, _ in parts], ['p1', 'p2', 'p3'],
                    [c for _, c in parts]))


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    main()
