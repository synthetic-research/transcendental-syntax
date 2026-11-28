"""VDT, claim 2 (D1-a): members of |- A^perp, B at {i, o}.
Part 1: every typed constellation of at most 2 stars of at most 2 rays, and every single 3-ray star, from
a pool of rays of both signs at i and o (closed values, partial patterns, shared and fresh variables, an
R00 pad). Membership is decided in two steps: the necessity battery [-i(c)] (+) 0 and [-i(c)] (+) eps
for every closed c (the only tests DT's proof of (=>) uses), then the whole finite family S_fin
(every typed point of A up to renaming, (x) every co-point of B with splits of size <= 3).
Part 2: mutations of random exhaustive R_c splits, aimed at the shapes the brief lists.
Claim checked: member  <=>  up to pads, an exhaustive R_c-shaped split. Overflow counted apart."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, F, ray, pad, ONE, TWO, THREE, Prod, Sum, UNIT, inl, inr, pair  # noqa: E402

VB = 10


def shape_ok(Phi, A, TY):
    if not vx.typed(Phi, TY):
        return False
    S = [[r for r in st if r[0] == 'S'] for st in Phi]
    if not S:
        return False
    gs = []
    for st in S:
        if len(st) != 2:
            return False
        ins = [r for r in st if r[2] == 'i' and r[1] > 0]
        outs = [r for r in st if r[2] == 'o' and r[1] < 0]
        if len(ins) != 1 or len(outs) != 1:
            return False
        gs.append(ins[0][3])
    for g, h in itertools.combinations(gs, 2):
        if vx.unifiable(g, h):
            return False
    cov = set()
    for g in gs:
        cov |= vx.instances(g)
    return cov == set(vx.values(A))


def member(Phi, A, B, TY, S_fin, st):
    """returns True/False/None (None: undecided by overflow)."""
    nec = []
    for c in vx.values(A):
        nec.append([[ray(-1, 'i', c)]])
        nec.append([[ray(-1, 'i', c)], [ray(+1, 'o', V('w', B))]])
    und = False
    for T in nec:
        v = vx.verdict(Phi, T, TY, VB=VB)
        if v == 'fail':
            return False
        if v == 'overflow':
            und = True
    st['nec_survivors'] += 1
    for T in S_fin:
        v = vx.verdict(Phi, T, TY, VB=VB)
        if v == 'fail':
            return False
        if v == 'overflow':
            und = True
    return None if und else True


def pool(A, B):
    ip = list(vx.values(A)) + [t for t in TM.terms(A, 'u') if t[0] == 'F' and any(True for _ in vx.tvars(t))]
    ip = ip[:6] + [V('x', A)]
    names_B = sorted({n for t in ip for n, ss in vx.tvars(t).items() if next(iter(ss)) == B})
    op = list(vx.values(B)) + [V(n, B) for n in names_B] + [V('z', B)]
    rays = [ray(s, 'i', t) for s in (+1, -1) for t in ip] + [ray(s, 'o', t) for s in (+1, -1) for t in op]
    rays.append(pad(vx.LJ))
    return rays


def part1(A, B, st):
    TY = {'i': A, 'o': B}
    S_fin = TM.sequent_tests(A, B, 3)
    rays = pool(A, B)
    stars = [[r] for r in rays] + [list(c) for c in itertools.combinations_with_replacement(rays, 2)]
    consts = [[s] for s in stars] + [[s, t] for s, t in itertools.combinations_with_replacement(stars, 2)]
    consts += [[list(c)] for c in itertools.combinations_with_replacement(rays, 3)]
    for Phi in consts:
        if not vx.typed(Phi, TY):
            continue
        st['typed'] += 1
        m = member(Phi, A, B, TY, S_fin, st)
        sh = shape_ok(Phi, A, TY)
        if m is None:
            st['overflow'] += 1
            continue
        if m:
            st['members'] += 1
        if m and not sh:
            st['member_not_shape'] += 1
            print('   MEMBER OF ANOTHER SHAPE:', vx.cstr(Phi))
        if sh and not m:
            st['shape_not_member'] += 1
            print('   SHAPE BUT NOT MEMBER:', vx.cstr(Phi))
    return len(consts), len(S_fin)


def mutate(f, A, B, rng):
    f = [list(s) for s in f]
    kind = rng.randrange(14)
    k = rng.randrange(len(f))
    if kind == 0:
        f[k].append(pad(vx.LJ if rng.random() < 0.5 else F('h', V('r', 'R'))))
        tag = 'R00 pad'
    elif kind == 1:
        f[k].append(pad(V('q', A)))
        tag = 'ill-sorted pad'
    elif kind == 2:
        f[k].append(ray(-1, 'o', rng.choice(vx.values(B))))
        tag = 'second -o in one star'
    elif kind == 3:
        for s in f:
            s.append(ray(-1, 'o', rng.choice(vx.values(B))))
        tag = 'second -o in every alternative'
    elif kind == 4:
        f[k].append(ray(+1, 'i', rng.choice(vx.values(A))))
        tag = 'second +i'
    elif kind == 5:
        f.append(rng.choice([[ray(-1, 'o', rng.choice(vx.values(B)))], [ray(+1, 'i', V('y', A))], [],
                             [pad(vx.LJ)], [ray(+1, 'o', V('w', B))], [ray(-1, 'i', rng.choice(vx.values(A)))]]))
        tag = 'bystander'
    elif kind == 6:
        extra = rng.choice([ray(-1, 'i', rng.choice(vx.values(A))), ray(+1, 'o', V('w', B)),
                            ray(-1, 'i', V('y', A))])
        for s in f:
            s.append(extra)
        tag = 'extra ray in every alternative'
    elif kind == 7:
        f[k] = [ray(+1, 'i', V('x', A))] + [r for r in f[k] if not (r[0] == 'S' and r[2] == 'i')]
        tag = 'overlapping guard'
    elif kind == 8:
        f[k] = [r for r in f[k] if not (r[0] == 'S' and r[2] == 'o')]
        tag = 'no output in one star'
    elif kind == 9:
        f.append(list(f[k]))
        tag = 'duplicated star'
    elif kind == 10:
        if len(f) > 1:
            f.pop(k)
        tag = 'partial'
    elif kind == 11:
        f[k].append(ray(+1, 'o', V('w', B)))
        tag = '+o in one star'
    elif kind == 12:
        # merge two alternatives' outputs into one star (two -o rays) and drop the other
        if len(f) > 1:
            j = (k + 1) % len(f)
            f[k] = f[k] + [r for r in f[j] if r[0] == 'S' and r[2] == 'o']
            f.pop(j)
        tag = 'merged outputs'
    else:
        tag = 'unchanged'
    return f, tag


def part2(st, n_each):
    rng = random.Random(777)
    for A, B in [(TWO, TWO), (THREE, TWO), (TWO, THREE), (Prod(TWO, TWO), TWO), (ONE, Prod(TWO, TWO))]:
        TY = {'i': A, 'o': B}
        S_fin = TM.sequent_tests(A, B, 3)
        if len(S_fin) > 400:
            S_fin = rng.sample(S_fin, 400)
        bytag = {}
        for _ in range(n_each):
            f = nf.rcand(A, [B], rng, partial=0.0, p_pad=0.0)
            m0, tag = mutate(f, A, B, rng)
            if rng.random() < 0.3:
                m0, tag2 = mutate(m0, A, B, rng)
                tag = tag + ' + ' + tag2
            m = member(m0, A, B, TY, S_fin, st)
            sh = shape_ok(m0, A, TY)
            b = bytag.setdefault(tag, [0, 0, 0])
            b[0] += 1
            if m is None:
                st['overflow'] += 1
                continue
            if m:
                b[1] += 1
                st['members'] += 1
            if sh:
                b[2] += 1
            if m != sh:
                st['member_not_shape' if m else 'shape_not_member'] += 1
                print('   DISAGREEMENT member=%s shape=%s: %s' % (m, sh, vx.cstr(m0)))
        print('  part 2, %s -> %s (|S_fin| = %d):' % (vx.sname(A), vx.sname(B), len(S_fin)))
        for tag in sorted(bytag):
            print('     %-55s n=%4d members=%4d shape=%4d' % (tag, *bytag[tag]))


def main():
    t0 = time.time()
    for A, B in [(ONE, TWO), (TWO, ONE), (TWO, TWO)]:
        st = dict(typed=0, nec_survivors=0, members=0, overflow=0, member_not_shape=0, shape_not_member=0)
        n, ns = part1(A, B, st)
        print('part 1, %s -> %s: %d constellations, |S_fin| = %d: %s (%.0fs)' % (vx.sname(A), vx.sname(B), n, ns, st, time.time() - t0), flush=True)
    st = dict(typed=0, nec_survivors=0, members=0, overflow=0, member_not_shape=0, shape_not_member=0)
    part2(st, int(os.environ.get('VDT_NMUT', '600')))
    print('part 2 totals:', st, '(%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
