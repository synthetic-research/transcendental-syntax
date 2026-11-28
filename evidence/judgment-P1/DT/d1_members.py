"""D1, the members (evidence for the hand classification): every typed constellation located at
{i:A, o:B} that passes all sequent tests (points of A x co-points of B) is, up to pads, an
exhaustive R_c-shaped split [+i(pi_k), -o(t_k)] with pairwise non-unifiable guards.
  (E) exhaustive: all constellations of <= 2 stars, each star a multiset of <= 2 rays from a
      pool (both signs at both sites, closed values, a guard variable x, a fresh y, a pad), plus
      every single star of 3 rays;
  (M) mutations: random exhaustive R_c splits with 1-3 random mutations (add/delete a ray or a
      star, flip a sign, duplicate a star or a ray, add a blank star or a pad, add a bystander).
Membership is decided on VTa's engine with early exit; every member found is re-checked on VTb's
engine against all tests, and the first failing test of a sample of non-members likewise."""
import itertools
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from d3_discard import sequent_tests  # noqa: E402
from dt import V, ray, ONE, TWO, THREE  # noqa: E402

NMUT = int(os.environ.get('DT_NMUT', '3000'))


def rc_shape(X, A):
    """exhaustive R_c-shaped up to pads"""
    S = dt.strip_pads(X)
    if not S:
        return False
    for st in S:
        kinds = sorted((r[1], r[2]) for r in st)
        if kinds != [(-1, 'o'), (1, 'i')]:
            return False
    gs = [dt.guard(st) for st in S]
    if not dt.guards_ok(gs):
        return False
    cov = set()
    for g in gs:
        cov |= dt.instances(g)
    return cov == set(dt.values(A))


def is_member(X, TY, tests, stats):
    for T in tests:
        v = dt.verdict_vta(X, T, TY)
        if v == 'overflow':
            stats['overflow'] += 1
            return None, T
        if v != 'pass':
            return False, T
    return True, None


def recheck_vtb(X, TY, tests, want_all_pass, first_fail=None):
    if want_all_pass:
        for T in tests:
            b, info = dt.verdict_vtb(X, T, TY)
            if not b:
                return False
        return True
    b, info = dt.verdict_vtb(X, first_fail, TY)
    return not b


def pool(A, B):
    x, y = V('x', A), V('y', B)
    Pi = list(dt.values(A)) + [x]
    Po = list(dt.values(B)) + [y] + ([x] if A == B else [])
    rays = [ray(s, 'i', p) for s in (+1, -1) for p in Pi] + [ray(s, 'o', q) for s in (+1, -1) for q in Po]
    rays.append(dt.padr(('F', 'l', ())))
    return rays


def typed_ok(X, TY):
    return dt.vta.typed(dt.to_vta(X), dict(TY))


def exhaustive_family(A, B):
    R = pool(A, B)
    stars = [[]] + [[r] for r in R] + [list(c) for c in itertools.combinations_with_replacement(R, 2)]
    for X in ([s] for s in stars):
        yield X
    for c in itertools.combinations_with_replacement(R, 3):
        yield [list(c)]
    for a, b in itertools.combinations_with_replacement(range(len(stars)), 2):
        yield [stars[a], stars[b]]


def mutate(X, A, B, rng):
    X = [list(st) for st in X]
    R = pool(A, B)
    k = rng.randrange(8)
    if k == 0 and X:            # add a ray to a star
        X[rng.randrange(len(X))].append(rng.choice(R))
    elif k == 1 and X:          # delete a ray
        j = rng.randrange(len(X))
        if X[j]:
            X[j].pop(rng.randrange(len(X[j])))
    elif k == 2 and X:          # flip a sign
        j = rng.randrange(len(X))
        if X[j]:
            p = rng.randrange(len(X[j]))
            r = X[j][p]
            if r[0] == 'S':
                X[j][p] = ray(-r[1], r[2], r[3])
    elif k == 3 and X:          # duplicate a star
        X.append(list(rng.choice(X)))
    elif k == 4 and X:          # duplicate a ray inside a star
        j = rng.randrange(len(X))
        if X[j]:
            X[j].append(rng.choice(X[j]))
    elif k == 5:                # blank star
        X.append([])
    elif k == 6 and X:          # pad
        X[rng.randrange(len(X))].append(dt.padr(('F', 'l', ())))
    else:                       # bystander star
        X.append([rng.choice(R)] + ([rng.choice(R)] if rng.random() < 0.5 else []))
    return X


def main():
    rng = random.Random(7)
    t0 = time.time()
    for A, B in [(ONE, TWO), (TWO, ONE), (TWO, TWO)]:
        TY = {'i': A, 'o': B}
        tests = sequent_tests(A, B, rng)
        stats = dict(cands=0, typed=0, members=0, overflow=0, member_not_rc=0, rc_not_member=0,
                     vtb_member_disagree=0, vtb_nonmember_checked=0, vtb_nonmember_disagree=0)
        for X in exhaustive_family(A, B):
            stats['cands'] += 1
            if not typed_ok(X, TY):
                continue
            stats['typed'] += 1
            m, T = is_member(X, TY, tests, stats)
            if m is None:
                continue
            rc = rc_shape(X, A)
            if m:
                stats['members'] += 1
                if not recheck_vtb(X, TY, tests, True):
                    stats['vtb_member_disagree'] += 1
                if not rc:
                    stats['member_not_rc'] += 1
                    print('   MEMBER NOT R_c-SHAPED', dt.cstr(X))
            else:
                if rc:
                    stats['rc_not_member'] += 1
                    print('   EXHAUSTIVE R_c NOT A MEMBER', dt.cstr(X), dt.cstr(T))
                if stats['cands'] % 37 == 0:
                    stats['vtb_nonmember_checked'] += 1
                    if not recheck_vtb(X, TY, tests, False, T):
                        stats['vtb_nonmember_disagree'] += 1
        print('(E) %s -> %s, %d sequent tests: %s' % (dt.tname(A), dt.tname(B), len(tests), stats), flush=True)
    for A, B in [(TWO, TWO), (THREE, TWO), (TWO, THREE)]:
        TY = {'i': A, 'o': B}
        tests = sequent_tests(A, B, rng)
        stats = dict(cands=0, typed=0, members=0, overflow=0, member_not_rc=0, rc_not_member=0,
                     vtb_member_disagree=0, vtb_nonmember_checked=0, vtb_nonmember_disagree=0,
                     member_shapes=0)
        shapes = set()
        for n in range(NMUT):
            f = G.rand_cand(A, B, rng, partial=0.0, p_fresh=0.4)
            X = f
            for _ in range(rng.randint(1, 3)):
                X = mutate(X, A, B, rng)
            stats['cands'] += 1
            if not typed_ok(X, TY):
                continue
            stats['typed'] += 1
            m, T = is_member(X, TY, tests, stats)
            if m is None:
                continue
            rc = rc_shape(X, A)
            if m:
                stats['members'] += 1
                shapes.add(dt.canon_ps(dt.strip_pads(X)))
                if not recheck_vtb(X, TY, tests, True):
                    stats['vtb_member_disagree'] += 1
                if not rc:
                    stats['member_not_rc'] += 1
                    print('   MEMBER NOT R_c-SHAPED', dt.cstr(X))
            else:
                if rc:
                    stats['rc_not_member'] += 1
                    print('   EXHAUSTIVE R_c NOT A MEMBER', dt.cstr(X), dt.cstr(T))
                if n % 11 == 0:
                    stats['vtb_nonmember_checked'] += 1
                    if not recheck_vtb(X, TY, tests, False, T):
                        stats['vtb_nonmember_disagree'] += 1
        stats['member_shapes'] = len(shapes)
        print('(M) %s -> %s, %d sequent tests: %s' % (dt.tname(A), dt.tname(B), len(tests), stats), flush=True)
    print('time %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
