"""D1 at the par-codomain {i:A, o0:B0, o1:B1} (evidence for the hand theorem).
(a) members of |- A^perp, B0 par B1 (tests: points of A x pairs C0 + C1 of co-points): a mutation
    search; every member found should be, up to pads, an exhaustive split of stars
    [+i(pi), -o0(t), -o1(u)];
(b) ~=_c on such candidates is equality of the JOINT relation R_h(c) = [[(t rho, u rho)]] (a subset
    of V_B0 x V_B1, correlations included): the joint relation read by tree tests
    [-i(c)] + [+o0(d0)] + [+o1(d1)] equals the syntactic one; R-equal variants are not separated by
    random batteries; the marginals alone do not determine ~=_c (shared versus independent)."""
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from d3_discard import copoints  # noqa: E402
from d1_members import mutate  # noqa: E402
from dt import V, ray, pair, ONE, TWO, THREE, Prod  # noqa: E402

NCAND = int(os.environ.get('DT_NCAND', '30'))
NTEST = int(os.environ.get('DT_NTEST', '150'))
NMUT = int(os.environ.get('DT_NMUT', '1500'))


def par_tests(A, B0, B1, rng):
    out = []
    c0 = copoints(B0, rng)
    c1 = copoints(B1, rng)
    for a in dt.vta.terms(A):
        for C0 in c0:
            for C1 in c1:
                T = [[ray(-1, 'i', a)]] + dt.relabel(C0, {'o': 'o0'}) + dt.relabel(C1, {'o': 'o1'})
                out.append(T)
    return out


def par_shape(X, A):
    S = dt.strip_pads(X)
    if not S:
        return False
    for st in S:
        if sorted((r[1], r[2]) for r in st) != [(-1, 'o0'), (-1, 'o1'), (1, 'i')]:
            return False
    gs = [dt.guard(st) for st in S]
    if not dt.guards_ok(gs):
        return False
    cov = set()
    for g in gs:
        cov |= dt.instances(g)
    return cov == set(dt.values(A))


def mutate_par(X, A, B0, B1, rng):
    """the single-site mutations, applied with o read as o0 or o1"""
    o = rng.choice(['o0', 'o1'])
    Y = dt.relabel(X, {o: 'o'})
    Bo = B0 if o == 'o0' else B1
    Y = mutate(Y, A, Bo, rng)
    return dt.relabel(Y, {'o': o})


def main():
    rng = random.Random(4242)
    t0 = time.time()
    # (a) members
    for A, B0, B1 in [(TWO, TWO, TWO), (ONE, TWO, TWO), (TWO, TWO, ONE)]:
        TY = {'i': A, 'o0': B0, 'o1': B1}
        tests = par_tests(A, B0, B1, rng)
        st = dict(cands=0, typed=0, members=0, member_not_shape=0, shape_not_member=0, undecided=0)
        for _ in range(NMUT):
            X = G.rand_cand_par(A, B0, B1, rng, partial=0.0)
            for _ in range(rng.randint(1, 3)):
                X = mutate_par(X, A, B0, B1, rng)
            st['cands'] += 1
            if not dt.vta.typed(dt.to_vta(X), dict(TY)):
                continue
            st['typed'] += 1
            mem = True
            for T in tests:
                v = dt.judge(X, T, TY)
                if v is None:
                    st['undecided'] += 1
                    mem = None
                    break
                if v != 'pass':
                    mem = False
                    break
            if mem is None:
                continue
            shp = par_shape(X, A)
            st['members'] += bool(mem)
            if mem and not shp:
                st['member_not_shape'] += 1
                print('   MEMBER NOT PAR-SHAPED', dt.cstr(X))
            if shp and not mem:
                st['shape_not_member'] += 1
                print('   PAR-SHAPED NOT MEMBER', dt.cstr(X))
        print('(a) %s -> %s par %s, %d tests: %s' % (dt.tname(A), dt.tname(B0), dt.tname(B1), len(tests), st), flush=True)
    # (b) joint relations
    for A, B0, B1 in [(ONE, TWO, TWO), (TWO, TWO, TWO), (TWO, TWO, THREE), (THREE, TWO, ONE)]:
        TY = {'i': A, 'o0': B0, 'o1': B1}
        sites = {'i': (+1, A), 'o0': (-1, B0), 'o1': (-1, B1)}
        st = dict(cands=0, tree_tests=0, tree_mismatch=0, undecided=0, pairs=0, bat=0, bat_undecided=0,
                  bat_informative=0, bat_separations=0, marginal_equal_joint_differ=0, mj_separated=0)
        cands = []
        for _ in range(NCAND):
            h = G.rand_cand_par(A, B0, B1, rng, partial=0.3, p_fresh=0.45)
            cands.append(h)
            st['cands'] += 1
            R = dt.R_of(h, A, ('o0', 'o1'))
            for c in dt.values(A):
                for d0 in dt.values(B0):
                    for d1 in dt.values(B1):
                        T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d0)], [ray(+1, 'o1', d1)]]
                        v = dt.judge(h, T, TY)
                        st['tree_tests'] += 1
                        if v is None:
                            st['undecided'] += 1
                            continue
                        want = ('F', 'tuple', (d0, d1)) in R[c]
                        if (v == 'pass') != want:
                            st['tree_mismatch'] += 1
                            print('   TREE MISMATCH', dt.cstr(h), dt.tstr(c), dt.tstr(d0), dt.tstr(d1), v, want)
            # R-equal variant: the ground form
            g = []
            for s in h:
                gd = dt.guard(s)
                o0, o1 = dt.outs(s, ['o0', 'o1'])
                for c in dt.values(A):
                    m = dt.match(gd, c)
                    if m is not None:
                        g.append(dt.fresh_star([ray(+1, 'i', c), ray(-1, 'o0', dt.subst(o0, m)),
                                                ray(-1, 'o1', dt.subst(o1, m))], 'q'))
            if dt.canon_ps(g) != dt.canon_ps(h):
                st['pairs'] += 1
                for _ in range(NTEST):
                    T = G.rand_test(sites, rng)
                    v1, v2 = dt.judge(h, T, TY), dt.judge(g, T, TY)
                    st['bat'] += 1
                    if v1 is None or v2 is None:
                        st['bat_undecided'] += 1
                        continue
                    if 'pass' in (v1, v2):
                        st['bat_informative'] += 1
                    if v1 != v2:
                        st['bat_separations'] += 1
                        print('   SEPARATION', dt.cstr(h), '|', dt.cstr(g), '|', dt.cstr(T))
        # same marginals, different joint relation: separated by a tree test
        for h in cands:
            for k in cands:
                Rh, Rk = dt.R_of(h, A, ('o0', 'o1')), dt.R_of(k, A, ('o0', 'o1'))
                if Rh == Rk:
                    continue
                mh = {c: ({t[2][0] for t in Rh[c]}, {t[2][1] for t in Rh[c]}) for c in Rh}
                mk = {c: ({t[2][0] for t in Rk[c]}, {t[2][1] for t in Rk[c]}) for c in Rk}
                if mh == mk:
                    st['marginal_equal_joint_differ'] += 1
                    c = next(c for c in Rh if Rh[c] != Rk[c])
                    t = next(iter(Rh[c] ^ Rk[c]))
                    T = [[ray(-1, 'i', c)], [ray(+1, 'o0', t[2][0])], [ray(+1, 'o1', t[2][1])]]
                    if dt.judge(h, T, TY) != dt.judge(k, T, TY):
                        st['mj_separated'] += 1
        print('(b) %s -> %s par %s: %s' % (dt.tname(A), dt.tname(B0), dt.tname(B1), st), flush=True)
    print('engines (VTa, VTb):', dt.JSTATS)
    print('time %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
