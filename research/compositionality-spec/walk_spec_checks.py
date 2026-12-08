"""WALK: the computed claims of walkthrough.md's Part 5 (and the (R, Sigma) form in Part 4),
checked with spec_lib.py, agent SPEC's enriched calculus on top of stellar.py. Both files are
in this folder and are used unchanged.

Run as: python3 -I walk_spec_checks.py   (from the notes folder)

"Bound n" means diagrams with at most n vertices, at each stage. Each check states its bounds
and why they capture every class it reports on.
"""
import collections
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spec_lib import *  # noqa: F401,F403  (re-exports stellar.py's names)


def nm(s):
    return neutral(Fn(s))


# ---------------------------------------------------------------- display

def _pt(t, names):
    if t[0] == 'v':
        if t[1] not in names:
            names[t[1]] = '%s%d' % (names['_prefix'], len(names) - 1)
        return names[t[1]]
    if not t[2]:
        return str(t[1])
    return '%s(%s)' % (t[1], ','.join(_pt(a, names) for a in t[2]))


def _pr(r, names):
    if r[0] == 'c':
        sgn = '+' if r[1] > 0 else '-'
        if r[3]:
            return '%s%s(%s)' % (sgn, r[2], ','.join(_pt(a, names) for a in r[3]))
        return sgn + r[2]
    return _pt(r[1], names)


def show_l(s):
    """A labelled star: values with one joint scope (X0, X1, ...), each label with its own
    scope (Y0, ...); the label is shown in braces only when it differs from the value."""
    vnames = {'_prefix': 'X'}
    out = []
    for (v, l) in s:
        vs = _pr(v, vnames)
        ls = _pr(l, {'_prefix': 'Y'})
        out.append(vs if vs == ls or (v[0] == 'n') else '%s{%s}' % (vs, ls))
    return '[' + ', '.join(out) + ']'


def show_L(L):
    return ' + '.join(show_l(s) for s in L) if L else '(none)'


def show_support(S):
    seen = []
    for t in S:
        k = _pr(t, {'_prefix': 'Y'})
        if k not in seen:
            seen.append(k)
    return '{' + ', '.join(seen) + '}'


def show_multiset(L, maxlen=None):
    """Labelled residuals up to isomorphism of labelled stars, with multiplicities."""
    c = collections.Counter()
    rep = {}
    for s in L:
        if maxlen is not None and len(s) > maxlen:
            continue
        k = canon_lstar(s)
        c[k] += 1
        rep.setdefault(k, s)
    items = sorted(c.items(), key=lambda kv: (len(kv[0]), show_l(rep[kv[0]])))
    return '{' + ', '.join('%s x%d' % (show_l(rep[k]), m) for k, m in items) + '}'


def restricted(L, maxlen):
    return collections.Counter(canon_lstar(s) for s in L if len(s) <= maxlen)


def count_star(L, s):
    k = canon_lstar(s)
    return sum(1 for t in L if canon_lstar(t) == k)


# ---------------------------------------------------------------- S1: the support in hiding

def s1():
    print('== S1. Drop-out inside a hiding: Psi = [-a, +a, +a, +c] + [-c, n], a private, '
          'then c hidden. Bound 6 at every stage (each class involved has at most 2 vertices; '
          'the first star is in no class at any size, by its a-count).')
    psi = [(ray(-1, 'a'), ray(+1, 'a'), ray(+1, 'a'), ray(+1, 'c')), (ray(-1, 'c'), nm('n'))]
    ex = Execution(psi, 6)
    print('Ex(Psi), all colours:', entries_str(ex.entries()))
    _, R, Sig = enrich(psi, {'a'}, 6)
    print('Ex^_a(Psi) = (R, Sigma): R =', show_L(R), '; Sigma =', show_support(Sig))
    _, Lc, Sc = hide(R, Sig, {'c'}, 6)
    print('hide_c(Ex^_a(Psi)), with the support: residuals', show_L(Lc),
          '; new support', show_support(Sc))
    _, Lc0, Sc0 = hide(R, [], {'c'}, 6)
    print('hide_c(R, no support): residuals', show_L(Lc0), '; new support', show_support(Sc0))
    _, Rac, Sac = enrich(psi, {'a', 'c'}, 6)
    print('Ex^_{a,c}(Psi) directly: residuals', show_L(Rac))
    print('-- final executions (all colours) against contexts admissible after hiding c')
    for name, T in [('{}', []), ('[m]', [(nm('m'),)])]:
        u = Execution(psi + T, 6).entries()
        h = SExec(T + Lc, 6, support=Sc).entries()
        h0 = SExec(T + Lc0, 6, support=Sc0).entries()
        print('  T = %-4s union %s | hidden with support %s | hidden without support %s'
              % (name, entries_str(u), entries_str(h), entries_str(h0)))
    print('-- the first stage alone (c still public), against contexts admissible for P = {a}')
    for name, T in [('{}', []), ('[+c, m]', [(ray(+1, 'c'), nm('m'))])]:
        u = Execution(psi + T, 6).entries()
        h = SExec(T + R, 6, support=Sig).entries()
        h0 = SExec(T + R, 6, support=[]).entries()
        print('  T = %-8s union %s | (R, Sigma) %s | (R, no support) %s'
              % (name, entries_str(u), entries_str(h), entries_str(h0)))


# ---------------------------------------------------------------- S2: witness symmetry

def s2():
    print('== S2. Witness symmetry under hiding: X = iota([+b, -b, +e] + [-e, a] + [-e, d]).')
    Y = [(ray(+1, 'b'), ray(-1, 'b'), ray(+1, 'e')), (ray(-1, 'e'), nm('a')),
         (ray(-1, 'e'), nm('d'))]
    AD = (nm('a'), nm('d'))
    exb, Lb, Sb = hide(Y, [], {'b'}, 4)
    print('hide_b(X), bound 4 (the b-cycles C_1..C_4 and the two leaves):', show_multiset(Lb))
    print('  support after hide_b:', show_support(Sb))
    _, Lbe, Sbe = hide(Lb, Sb, {'e'}, 5)
    print('hide_e(hide_b(X)), bound 5 (a centre with up to 4 leaves):', show_multiset(Lbe))
    _, Lboth, Sboth = hide(Y, [], {'b', 'e'}, 6)
    print('hide_{b,e}(X), bound 6 (cycles with up to 3 leaves):', show_multiset(Lboth))
    exe, Le, Se = hide(Y, [], {'e'}, 4)
    print('hide_e(X), bound 4:', show_multiset(Le))
    _, Leb, Seb = hide(Le, Se, {'b'}, 4)
    print('hide_b(hide_e(X)), bound 4 (cycles of up to 4 stars):', show_multiset(Leb))
    print('-- the labelled residual [a, d]:')
    print('  hide_e(hide_b(X)): %d | hide_{b,e}(X): %d | hide_b(hide_e(X)): %d'
          % (count_star(Lbe, AD), count_star(Lboth, AD), count_star(Leb, AD)))
    m1, m2, m3 = restricted(Lbe, 3), restricted(Lboth, 3), restricted(Leb, 3)
    print('-- residuals with at most 3 rays (complete at these bounds on all three sides):')
    print('  same sets: %s, %s | same multisets: e.b vs b,e %s; b.e vs b,e %s'
          % (set(m1) == set(m2), set(m3) == set(m2), m1 == m2, m3 == m2))
    print('  supports: hide_e.hide_b %s | hide_{b,e} %s | hide_b.hide_e %s'
          % (show_support(Sbe), show_support(Sboth), show_support(Seb)))
    print('  same obligations (as sets of templates):',
          set(map(lambda t: _pr(t, {'_prefix': 'Y'}), Sbe)) ==
          set(map(lambda t: _pr(t, {'_prefix': 'Y'}), Sboth)) ==
          set(map(lambda t: _pr(t, {'_prefix': 'Y'}), Seb)))
    print('-- HA at A = {b}, B = all colours, W = empty: the final executions')
    u = Execution(Y, 6).entries()
    h = SExec(Lb, 5, support=Sb).entries()
    key_ad = canon_star([nm('a')[0], nm('d')[0]])
    key_aad = canon_star([nm('a')[0], nm('a')[0], nm('d')[0]])
    print('  entry [a, d]: union Ex(X) %d (bound 6) | hidden Ex(hide_b(X)) %d (bound 5)'
          % (u.get(key_ad, 0), h.get(key_ad, 0)))
    print('  entry [a, a, d]: union %d | hidden %d' % (u.get(key_aad, 0), h.get(key_aad, 0)))
    print('  same entry sets, entries with at most 3 rays:',
          {e for e in u if len(e) <= 3} == {e for e in h if len(e) <= 3})
    print('-- idempotence: hide_b(hide_b(X)) = hide_b(X)')
    _, Lbb, Sbb = hide(Lb, Sb, {'b'}, 4)
    print('  same labelled stars (multiset): %s | same support (set): %s'
          % (lmultiset(Lbb) == lmultiset(Lb),
             set(map(lambda t: _pr(t, {'_prefix': 'Y'}), Sbb)) ==
             set(map(lambda t: _pr(t, {'_prefix': 'Y'}), Sb))))


# ---------------------------------------------------------------- S3: #290's pair as (R, Sigma)

def s3():
    print("== S3. #290's pair as a module, c private, in the form (R, Sigma) (no stubs). Bound 6.")
    X = V('X')
    Z = V('Z')
    a, b = Fn('a'), Fn('b')
    psi = [(ray(-1, 'c', X), ray(+1, 'e', X)), (ray(+1, 'c', a),)]
    _, R, Sig = enrich(psi, {'c'}, 6)
    print('Ex^_c(Psi) = (R, Sigma): R =', show_L(R), '; Sigma =', show_support(Sig))
    ctxs = [('{}', []),
            ('[-e(b)] + [d]', [(ray(-1, 'e', b),), (nm('d'),)]),
            ('[-e(b)]', [(ray(-1, 'e', b),)]),
            ('[-e(a)]', [(ray(-1, 'e', a),)]),
            ('[-e(Z)]', [(ray(-1, 'e', Z),)]),
            ('[+e(a)]', [(ray(+1, 'e', a),)])]
    for name, T in ctxs:
        u = Execution(psi + T, 6).entries()
        h = SExec(T + R, 6, support=Sig).entries()
        print('  T = %-14s union %s | (R, Sigma) %s | equal counts: %s'
              % (name, entries_str(u), entries_str(h), u == h))


if __name__ == '__main__':
    s1()
    s2()
    s3()
