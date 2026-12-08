"""Agent VHA: small exact computations behind the support verdicts and the ES2022 comparison.
Run: python3 -I vha_small.py

Readings of the note's definitions:
  literal  Sigma_Psi = templates of Psi with a public colour (neutral rays have no colour);
           t inert in X for P' iff t's colour is in P' and no label of L is Dual to t.
  R1       as literal, but every neutral template is also inert.
  R2       Sigma_Psi also contains Psi's neutral templates; inertness as literal.

(a) Ex^_P o Ex^_P = Ex^_P "literally" (5(f), Task 3, Thm B(vi)), Ex^_P on enriched objects = hide_P:
    Psi = [+a(0), +c], P = {a}.
(b) Lemma 1.4 for a general X with (WF1), (WF2): X = ([+c, n], {+c}), P = {a}, then hide_c.
(c) Prop 1.3 on the coordinator's example Psi = [+c, -c, +c, n], P = {c}.
(d) Cor 5.5 / Thm B(iv) on the note's own drop-out witness Psi = [-a,+a,+a,+c] + [-c, n], P = {a}.
(e) ES2022 Lemma 3.17 as printed (premise: no shared variables, vacuous on ground
    constellations) on the competition example Phi = [+b] + [-b], Phi' = [-b, d], A = {}, B = {b}.
Every class here has at most 3 vertices, and no star with two + and one - of a colour is ever
saturated (n copies: 2n + ports, n - ports); the vertex bounds 4 and 6 give the same output.
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vha_lib import *  # noqa


def ex(stars, support, sel, nv):
    return WExec(stars, 99, support=support, sel=sel, max_vertices=nv, allow_weightless=True)


def residuals(e):
    return sorted(show_lstar(residual_star(c, ('x', i))) for i, c in enumerate(e.classes))


def tset(ts):
    return set(show_ray(canon_label(t)) for t in ts)


def tmap(ts):
    out = {}
    for t in ts:
        out.setdefault(show_ray(canon_label(t)), t)
    return out


def inert(t, L, Pp, reading):
    if reading == 'R1' and t[0] == 'n':
        return True
    col = colour(t)
    return col is not None and col in Pp and not any(dual(l, t, None) for s in L for (_, l) in s)


def enrich(psi, P, nv, reading):
    e = ex(psi, labels_of(psi), set(P), nv)
    R = [residual_star(c, ('R', i)) for i, c in enumerate(e.classes)]
    Sig = [r[1] for s in psi for r in s
           if (colour(r[1]) is not None and colour(r[1]) not in P) or (reading == 'R2' and r[1][0] == 'n')]
    return R, Sig


def obligations(L, Sig):
    return list(Sig) + labels_of(L)


def compare(name, L1, O1, L2, O2, Pp, reading):
    """Same set of labelled stars, and obligations equal up to inert templates (in either object)."""
    same = set(canon_lstar(s) for s in L1) == set(canon_lstar(s) for s in L2)
    m1, m2 = tmap(O1), tmap(O2)
    diff = sorted(set(m1) ^ set(m2))
    bad = [d for d in diff if not inert((m1.get(d) or m2.get(d)), L1 if d in m1 else L2, Pp, reading)]
    print('    %-7s %s: same set of labelled stars %s; obligations differ by %s; not inert: %s -> %s'
          % (reading, name, same, diff, bad, 'holds' if same and not bad else 'FAILS'))


def part_a(nv):
    psi = [(ray(+1, 'a', ZERO), ray(+1, 'c'))]
    P = {'a'}
    print('(a) Psi = [+a(0), +c], P = {a}')
    for reading in ('literal', 'R2'):
        R, Sig = enrich(psi, P, nv, reading)
        e2, R2, Sig2 = hide(R, Sig, P, 99, max_vertices=nv, allow_weightless=True)
        same_list = sorted(canon_lstar(s) for s in R2) == sorted(canon_lstar(s) for s in R)
        print('    %-7s Ex^_a(Psi) = (%s, %s); hide_a of it = (%s, %s); same list %s; supports '
              'literally equal: %s' % (reading, sorted(show_lstar(s) for s in R), sorted(tset(Sig)),
                                       sorted(show_lstar(s) for s in R2), sorted(tset(Sig2)), same_list,
                                       tset(Sig) == tset(Sig2)))
        for rd in ([reading, 'R1'] if reading == 'literal' else [reading]):
            compare('Ex^_a o Ex^_a vs Ex^_a', R2, Sig2, R, Sig, P, rd)


def part_b(nv):
    X = [(ray(+1, 'c'), neutral(Fn('n')))]
    Sig = [ray(+1, 'c')[1]]
    print('(b) Lemma 1.4: X = ([+c, n], {+c}), P = {a}: (WF1) and (WF2) hold; hide_c(X)')
    e2, R2, Sig2 = hide(X, Sig, {'c'}, 99, max_vertices=nv, allow_weightless=True)
    pruned = [t for t in Sig if colour(t) != 'c']
    print('    hide_c(X) = (%s, %s); Sigma minus its c-templates = %s'
          % (sorted(show_lstar(s) for s in R2), sorted(tset(Sig2)), sorted(tset(pruned))))
    for rd in ('literal', 'R1'):
        compare('Sigma\' vs Sigma minus c-templates', R2, Sig2, R2, pruned, {'a', 'c'}, rd)


def part_c(nv):
    psi = [(ray(+1, 'c'), ray(-1, 'c'), ray(+1, 'c'), neutral(Fn('n')))]
    P = {'c'}
    print('(c) Prop 1.3: Psi = [+c, -c, +c, n], P = {c}')
    hR, hSig = enrich(psi, P, nv, 'literal')
    e2, L2, Sig2 = hide([tuple((v, v) for (v, l) in s) for s in psi], [], P, 99, max_vertices=nv,
                        allow_weightless=True)
    print('    hide_c(iota(Psi)) = (%s, %s)' % (sorted(show_lstar(s) for s in L2), sorted(tset(Sig2))))
    for reading in ('literal', 'R1', 'R2'):
        R, Sig = enrich(psi, P, nv, 'R2' if reading == 'R2' else 'literal')
        print('    %-7s Ex^_c(Psi) = (%s, %s)' % (reading, sorted(show_lstar(s) for s in R), sorted(tset(Sig))))
        compare('Ex^_c(Psi) vs hide_c(iota(Psi))', R, Sig, L2, Sig2, P, reading)


def part_d(nv):
    psi = [(ray(-1, 'a'), ray(+1, 'a'), ray(+1, 'a'), ray(+1, 'c')), (ray(-1, 'c'), neutral(Fn('n')))]
    print('(d) Cor 5.5: Psi = [-a, +a, +a, +c] + [-c, n], P = {a}, c public: '
          'hide_c(Ex^_a(Psi)) vs Ex^_{a,c}(Psi)')
    for reading in ('literal', 'R1', 'R2'):
        rd_enrich = 'R2' if reading == 'R2' else 'literal'
        R, Sig = enrich(psi, {'a'}, nv, rd_enrich)
        e2, L2, Sig2 = hide(R, Sig, {'c'}, 99, max_vertices=nv, allow_weightless=True)
        R3, Sig3 = enrich(psi, {'a', 'c'}, nv, rd_enrich)
        print('    %-7s Ex^_a(Psi) = (%s, %s); hide_c of it = (%s, %s); Ex^_{a,c}(Psi) = (%s, %s)'
              % (reading, sorted(show_lstar(s) for s in R), sorted(tset(Sig)),
                 sorted(show_lstar(s) for s in L2), sorted(tset(Sig2)),
                 sorted(show_lstar(s) for s in R3), sorted(tset(Sig3))))
        compare('hide_c(Ex^_a) vs Ex^_{a,c}', L2, obligations(L2, Sig2), R3, obligations(R3, Sig3),
                {'a', 'c'}, reading)


def part_e(nv):
    phi = [(ray(+1, 'b'),), (ray(-1, 'b'),)]
    phi2 = [(ray(-1, 'b'), neutral(Fn('d')))]
    B = {'b'}
    eB = ex(phi, labels_of(phi), B, nv)
    exB = [tuple((v, v) for (v, l) in residual_star(cl, ('B', i))) for i, cl in enumerate(eB.classes)]
    lhs = ex(exB + phi2, labels_of(exB + phi2), B, nv)
    rhs = ex(phi + phi2, labels_of(phi + phi2), B, nv)
    print('(e) ES2022 Lemma 3.17 as printed: Phi = [+b] + [-b], Phi\' = [-b, d], A = {}, B = {b}, ground')
    print('    Ex_B(Phi) = %s; Ex_{AuB}(Ex_B(Phi) + Phi\') = %s; Ex_{AuB}(Phi + Phi\') = %s; equal: %s'
          % (residuals(eB), residuals(lhs), residuals(rhs), residuals(lhs) == residuals(rhs)))
    # the enriched staged side of Prop H / 9.2 (outside its hypothesis: Phi' has a B-ray)
    hx, L2, Sig2 = hide(phi, [], B, 99, max_vertices=nv, allow_weightless=True)
    enr = ex(L2 + phi2, Sig2 + labels_of(L2 + phi2), B, nv)
    print('    enriched: Ex_{AuB}(hide_B(iota(Phi)) + iota(Phi\')) = %s (note 9.2: {[]}, competition)'
          % residuals(enr))


if __name__ == '__main__':
    for nv in (4, 6):
        print('--- vertex bound %d' % nv)
        part_a(nv)
        part_b(nv)
        part_c(nv)
        part_d(nv)
        part_e(nv)
