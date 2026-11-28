"""e1 (gates E6 and E9): relaxed admissibility RA, membership by R00's sequent convention, the
hom-sets of M0 (RA members up to closed-point graphs, i.e. up to =c by DT's D1-b), id_0, and strictness.

Executors: vta.py (via et.py) for every verdict; gcx0.py (over gcx.py) re-runs every membership
verdict.  Bounds: candidates are R_c-shaped constellations with at most MAXK stars, guards from T_A
(pairwise non-unifiable), outputs from T_B with each variable either a guard variable of its sort or
fresh; co-points of B: the empty test, the total single consumers, the full ground split, and (B
uninhabited) k blank stars, k <= 2; points of A: all of T_A.  VB = 10.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
from et import ONE, ZERO, TWO, THREE, Sum, Prod, ray, values, terms, Vr, tvars, subst  # noqa: E402

MAXK = 3


def copoints(B):
    if not et.inhabited(B):
        return [et.blank(k) for k in range(3)]
    out = [[]]
    for t in terms(B):
        if et.vta.instances(t) == frozenset(values(B)):
            out.append([[ray(+1, 'q', t)]])
    out.append([[ray(+1, 'q', c)] for c in values(B)])
    return out


def sequent_tests(A, B):
    return [et.point(a) + C for a in terms(A) for C in copoints(B)]


def outputs_for(g, B):
    """output terms for guard g: every term of T_B, each variable renamed to a guard variable of the
    same sort or kept fresh."""
    gv = {}
    tvars(g, gv)
    out = {}
    for t in terms(B):
        tv = list(tvars(t).items())
        opts = []
        for k, s in tv:
            opts.append([('F', k)] + [('G', gk) for gk, gs in gv.items() if gs == s])
        for choice in itertools.product(*opts):
            m = {}
            for (k, s), (kind, nk) in zip(tv, choice):
                m[k] = Vr(nk, s) if kind == 'G' else Vr(('fresh', k), s)
            u = subst(t, m)
            out[repr(u)] = u
    return list(out.values())


def candidates(A, B, maxk=MAXK):
    """R_c-shaped candidates (partial and empty included, determinacy not required)."""
    G = []
    for t in terms(A):
        G.append(et.vta.rename(t, 'g'))
    res = [[]]
    for k in range(1, maxk + 1):
        for gs in itertools.combinations(range(len(G)), k):
            guards = [G[i] for i in gs]
            if any(et.unifiable(a, b) for a, b in itertools.combinations(guards, 2)):
                continue
            # rename apart per star
            guards = [et.vta.rename(g, ('s', j)) for j, g in enumerate(guards)]
            opts = [outputs_for(g, B) for g in guards]
            for outs in itertools.product(*opts):
                res.append(et.arrow(list(zip(guards, outs))))
    return res


def member(f, A, B, f_pass=et.p_vta):
    TY = {'p': A, 'q': B}
    return all(f_pass(f, T, TY) for T in sequent_tests(A, B))


def main():
    TYPES = [ZERO, ONE, TWO, Sum(ONE, ZERO), Sum(ZERO, ONE), Prod(ZERO, TWO), THREE, Sum(TWO, ZERO)]
    print('== (A) RA arrows, membership, hom-sets; candidates with at most %d stars ==' % MAXK)
    tot = dict(cands=0, ra=0, members_vta=0, gcx_disagree=0, ra_member_not_exh=0, exh_ra_not_member=0)
    for A in TYPES:
        for B in TYPES:
            if len(values(A)) > 3 or len(terms(A)) > 6:
                continue
            if len(terms(B)) > 6:
                continue
            cs = candidates(A, B, MAXK if len(terms(A)) <= 5 else 2)
            ra = [f for f in cs if et.is_RA(f, A, B)]
            mem = []
            dis = 0
            for f in ra:
                m1 = member(f, A, B)
                m2 = member(f, A, B, f_pass=et.p_gcx)
                dis += (m1 != m2)
                if m1:
                    mem.append(f)
                ex = et.exhaustive(f, A)
                if m1 and not ex:
                    tot['ra_member_not_exh'] += 1
                if ex and not m1:
                    tot['exh_ra_not_member'] += 1
            classes = {et.graph(f) for f in mem}
            expect = len(values(B)) ** len(values(A))
            empty_ra = sum(1 for f in ra if not f)
            print('  %-7s -> %-7s: %4d candidates, %4d RA (%d empty), %4d RA members, %3d graph classes '
                  '(|V_B|^|V_A| = %d)%s; empty RA arrow member: %s; gcx0 disagreements %d'
                  % (et.sname(A), et.sname(B), len(cs), len(ra), empty_ra, len(mem), len(classes), expect,
                     '' if len(classes) == expect else '  MISMATCH',
                     member([], A, B), dis))
            tot['cands'] += len(cs)
            tot['ra'] += len(ra)
            tot['members_vta'] += len(mem)
            tot['gcx_disagree'] += dis
            if not et.inhabited(A):
                assert ra == [[]], 'RA arrows out of an uninhabited type must be the empty one'
            if et.inhabited(A) and not et.inhabited(B):
                assert ra == [[]], 'RA arrows into an uninhabited type must be the empty one'
    print('  totals: %s' % tot)

    print('== (B) id_0 = empty, on the nose ==')
    for B in [ZERO, ONE, TWO, Sum(ONE, ZERO)]:
        for mode in ('conceal', 'freeze'):
            for wire in (True, False):
                R1, _ = et.compose([], [], ZERO, ZERO, B, mode=mode, wire_on_empty=wire)   # f o id_0, f = empty
                print('  B=%-6s %-8s wire on 0 %-5s: (0->B) o id_0 = %s'
                      % (et.sname(B), mode, wire, et.vta.cstr(et.unlabel(R1))))
    print('  id_B o (empty 0 -> B), the left identity law at B, for comparison:')
    for B in [ONE, TWO, Sum(ONE, ZERO), THREE]:
        for mode in ('conceal', 'freeze'):
            R, _ = et.compose(et.ident(B), [], ZERO, B, B, mode=mode)
            print('  B=%-6s %-8s: id_B o empty = %s' % (et.sname(B), mode, et.vta.cstr(et.unlabel(R))))

    print('== (C) strictness: no member of |- A^bot, B with A inhabited and B uninhabited ==')
    print('  (every typed located constellation from the pool, at most 2 stars of at most 2 rays; Z2 and Z1)')
    for A in [ONE, TWO, Sum(ONE, ZERO), THREE]:
        for B in [ZERO, Prod(ONE, ZERO)]:
            for z2 in (True, False):
                TY = {'p': A, 'q': B}
                pool = [ray(s, 'p', t) for s in (+1, -1) for t in terms(A, z2)[:6]]
                pool += [ray(s, 'q', t) for s in (+1, -1) for t in terms(B, z2)[:3]]
                pool += [et.pad(et.LCON)]
                starsets = [[]] + [[r] for r in pool] + [[r1, r2] for r1, r2 in itertools.combinations(pool, 2)]
                n = typed = members = 0
                a = values(A)[0]
                T0 = et.point(a)
                T1 = et.point(a) + [[]]
                for k in (0, 1, 2):
                    for combo in itertools.combinations_with_replacement(range(len(starsets)), k):
                        Phi = [list(starsets[i]) for i in combo]
                        n += 1
                        if not et.vta.typed(Phi, TY, z2):
                            continue
                        typed += 1
                        v0 = et.vta.verdict(Phi, T0, TY, 10, z2=z2) == 'pass'
                        v1 = et.vta.verdict(Phi, T1, TY, 10, z2=z2) == 'pass'
                        if v0 and v1:
                            members += 1
                print('  A=%-6s B=%-6s %s: %5d constellations, %5d typed, passing both [-p(a)] and '
                      '[-p(a)] + []: %d' % (et.sname(A), et.sname(B), 'Z2' if z2 else 'Z1', n, typed, members))


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
