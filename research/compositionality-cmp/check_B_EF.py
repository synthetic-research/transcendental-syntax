"""Question B: Girard's explicit forms (TS I section 2.4) under ES2022 saturation, against
the stub and labelled encodings, on #582's triples A, A', B, PSR's A*, and #290's triple.

Encodings of the inner stage Psi (executed first, all colours, as in binary execution):
  plain     Ex(Psi)                                   (ES2022)
  stubs     Ex(Psi) + [r, +z, +z, -z] for every coloured template r of Psi
  labelled  Ex(Psi) with template labels on its free rays, + the stubs
  EF        Ex(Psi), then catch-alls CA added at the outer execution and marked entries
            deleted (Girard's projection); computed as closed residuals, see check (0)
For each triple (F1, F2, F3): union Ex(F1+F2+F3); right Ex(F1 + E(F2+F3)); left
Ex(E(F1+F2) + F3), where E is the encoding.  EF's union is the closed residuals of F1+F2+F3.
Check (0): deleting marked entries from Ex(X + CA) gives the closed residuals of X, on
the triples where Ex(X + CA) is finite within the bound.
Check (1): colour-staged explicit forms on #180's constellation.
Bound: 6 vertices (8 for check (1)); every execution here is finite except where noted.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa

NMAX = 6
X, Y = V('X'), V('Y')
a_, b_ = Fn('a'), Fn('b')
STUB = lambda r: (r, ray(+1, 'z'), ray(+1, 'z'), ray(-1, 'z'))  # noqa


def colours(stars):
    out = set()
    for s in stars:
        for (_, l) in s:
            if l[0] == 'c':
                out.add((l[2], len(l[3])))
    return sorted(out)


def catch_alls(stars, sel=None):
    """Girard's catch-alls, one per colour, polarity and arity: [+c(xs), mk-c(xs)] caps -c rays."""
    out = []
    for (c, n) in colours(stars):
        if sel is not None and c not in sel:
            continue
        xs = tuple(V('ca%d' % i) for i in range(n))
        for pol in (+1, -1):
            mark = Fn('mk%s%s' % ('-' if pol > 0 else '+', c), *xs)
            out.append((ray(pol, c, *xs), neutral(mark)))
    return out


def marked(entry):
    def has(t):
        if t[0] == 'v':
            return False
        return t[1].startswith('mk') or any(has(a) for a in t[2])
    return any(r[0] == 'n' and has(r[1]) for r in entry)


def templates(stars):
    seen, out = set(), []
    for s in stars:
        for (_, l) in s:
            if l[0] == 'c':
                k = canon_star([l])
                if k not in seen:
                    seen.add(k)
                    out.append((l, l))
    return out


def enc(name, psi):
    ex = Execution(psi, NMAX)
    if name in ('plain', 'EF'):
        return ex.as_constellation()
    if name == 'stubs':
        return ex.as_constellation() + [STUB(r) for r in templates(psi)]
    if name == 'labelled':
        return ex.as_constellation(labelled=True) + [STUB(r) for r in templates(psi)]
    raise ValueError(name)


def outer(name, stars):
    if name == 'EF':
        return Execution(stars, NMAX, closed=True).entries()
    return Execution(stars, NMAX).entries()


def triple(name, f1, f2, f3):
    print('==', name)
    for e in ('plain', 'stubs', 'labelled', 'EF'):
        u = outer(e, f1 + f2 + f3)
        r = outer(e, f1 + enc(e, f2 + f3))
        l = outer(e, enc(e, f1 + f2) + f3)
        print('   %-8s union %-30s right %-30s left %-30s %s'
              % (e, entries_str(u), entries_str(r), entries_str(l),
                 'counts agree' if u == r == l else
                 ('sets agree' if set(u) == set(r) == set(l) else 'DIFFER')))


def check0(name, stars, nmax=NMAX):
    ca = catch_alls(stars)
    full = Execution(stars + ca, nmax, max_ports=16)
    proj = {e: m for e, m in full.entries().items() if not marked(e)}
    cl = Execution(stars, nmax, closed=True).entries()
    print('   (0) %-10s Ex(X+CA): %d classes (finite within bound %d: %s); '
          'unmarked part = closed residuals: %s'
          % (name, sum(full.entries().values()), nmax, full.probably_finite(), proj == cl))


if __name__ == '__main__':
    pc, mc = ray(+1, 'c'), ray(-1, 'c')
    G = [(ray(+1, 'b'), ray(+1, "b'"))]
    K = [(mc, pc, pc, ray(+1, 'e'))]
    d = neutral(Fn('d'))
    triple('A    = [-c] | [+c]+[-c] | G', [(mc,)], [(pc,), (mc,)], G)
    triple("A'   = [-c]+[+c] | [+c]+[-c] | -", [(mc,), (pc,)], [(pc,), (mc,)], [])
    triple('A*   = [-c,d] | [+c]+[-c] | G', [(mc, d)], [(pc,), (mc,)], G)
    triple('B    = [-e] | K | G', [(ray(-1, 'e'),)], K, G)
    triple('#290 = [-c(X),+e(X)] | [+c(a)] | [-e(b)]+[d]',
           [(ray(-1, 'c', X), ray(+1, 'e', X))], [(ray(+1, 'c', a_),)],
           [(ray(-1, 'e', b_),), (d,)])
    print('== check (0): explicit forms after deleting marks = closed residuals')
    check0('A union', [(mc,), (pc,), (mc,)] + G)
    check0('A right', [(mc,)] + enc('plain', [(pc,), (mc,)] + G))
    check0('A* union', [(mc, d), (pc,), (mc,)] + G)
    check0('#290 union', [(ray(-1, 'c', X), ray(+1, 'e', X)), (ray(+1, 'c', a_),),
                          (ray(-1, 'e', b_),), (d,)])
    check0('#290 left', enc('plain', [(ray(-1, 'c', X), ray(+1, 'e', X)), (ray(+1, 'c', a_),)])
           + [(ray(-1, 'e', b_),), (d,)])
    check0('K alone', K, nmax=5)
    print('== check (1): colour-staged explicit forms on #180 (A = {a}, B = {b, c})')
    phi = [(ray(+1, 'a', X), ray(+1, 'b', X)), (ray(-1, 'b', ZERO),),
           (ray(-1, 'a', Y), ray(+1, 'c', Y)), (ray(-1, 'c', ONE),)]
    one = Execution(phi + catch_alls(phi), 8, max_ports=16)
    st1 = Execution(phi + catch_alls(phi, {'b', 'c'}), 8, sel={'b', 'c'}, max_ports=16)
    mid = st1.as_constellation()
    st2 = Execution(mid + catch_alls(phi, {'a'}), 8, sel={'a'}, max_ports=16)
    print('   one step  :', sum(one.entries().values()), 'classes, finite:', one.probably_finite())
    print('   two steps :', sum(st2.entries().values()), 'classes, finite:',
          st1.probably_finite() and st2.probably_finite())
    print('   explicit forms agree counting classes:', one.entries() == st2.entries())
    print('   unmarked part, one step:', entries_str({e: m for e, m in one.entries().items()
                                                     if not marked(e)}),
          ' two steps:', entries_str({e: m for e, m in st2.entries().items() if not marked(e)}))
    plain1 = Execution(phi, 8, sel={'b', 'c'}).as_constellation()
    print('   ES2022 for comparison: one step', entries_str(Execution(phi, 8).entries()),
          ' two steps', entries_str(Execution(plain1, 8, sel={'a'}).entries()))
