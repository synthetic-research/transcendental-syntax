"""Agent VHA: sanity checks of vha_lib against stellar.py / spec_lib.py, and the F witness with
neutral markers.  Run: python3 -I vha_sanity.py [seed] [trials]"""
import collections
import random
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vha_lib as V_
import stellar as ST
import spec_lib as SL


def f_witness():
    n = ST.neutral(ST.Fn('n'))
    psi = [(ST.ray(+1, 'b'), ST.ray(-1, 'b'), ST.ray(+1, 'e'), n)]
    T = [(ST.ray(-1, 'e'), ST.neutral(ST.Fn('a'))), (ST.ray(-1, 'e'), ST.neutral(ST.Fn('d')))]
    K = 4
    hex_, Lp, Sigp = V_.hide(psi, [], {'b'}, K)
    U = V_.WExec(psi + T, K, support=[])
    Sx = V_.WExec(Lp + T, K, support=Sigp)
    key = V_.canon_star2([n[0], n[0], ST.neutral(ST.Fn('a'))[0], ST.neutral(ST.Fn('d'))[0]])
    print('F witness with a neutral n per module star, K = %d: b-classes %d; entry [n,n,a,d]: union %d, '
          'hidden %d' % (K, len(hex_.classes), U.entries().get(key, 0), Sx.entries().get(key, 0)))
    for c in hex_.classes:
        ok, na = V_.rig_pub(c, {'b'}, None)
        print('   b-class with %d vertices, %d automorphisms, Rig_pub: %s' % (c['size'], na, ok))


def cross_check(seed, trials):
    """WExec (weight bound) against stellar.Execution (vertex bound) on plain constellations whose
    stars carry exactly one neutral ray: classes of <= K vertices = classes of weight <= K."""
    rng = random.Random(seed)
    agree = 0
    tot = 0
    for t in range(trials):
        stars = []
        for i in range(rng.randint(2, 3)):
            rays = []
            for j in range(rng.randint(1, 3)):
                pol = rng.choice([1, -1])
                col = rng.choice(['b', 'e'])
                if rng.random() < 0.5:
                    rays.append(ST.ray(pol, col))
                else:
                    rays.append(ST.ray(pol, col, rng.choice([ST.ZERO, ST.V('X'), ST.V('Y'), ST.S(ST.V('X'))])))
            rays.append(ST.neutral(ST.Fn('n', ST.V('X'))) if rng.random() < 0.5 else ST.neutral(ST.Fn('n')))
            stars.append(tuple(rays))
        K = 4
        a = ST.Execution(stars, K, max_ports=40)
        if a.truncated:
            continue
        b = V_.WExec(stars, K)
        tot += 1
        # stellar's entries re-canonicalised with vha_lib's canonical form; and the two canonical
        # forms must induce the same partition of stellar's classes
        a2 = collections.Counter(V_.canon_star2([f[1] for f in c['free']]) for c in a.classes)
        part_a = sorted(collections.Counter(c['entry'] for c in a.classes).values())
        part_a2 = sorted(a2.values())
        if a2 == b.entries() and part_a == part_a2 and len(a.classes) == len(b.classes):
            agree += 1
        else:
            print('DISAGREE', [ST.show_star([r[0] for r in s]) for s in stars], len(a.classes), len(b.classes))
    print('cross-check WExec vs stellar.Execution (entry multisets, two canonical forms), seed %d: '
          '%d/%d agree' % (seed, agree, tot))


def canon_check(seed, trials):
    rng = random.Random(seed)
    ok = 0
    tot = 0
    for t in range(trials):
        n = rng.randint(1, 5)
        star = []
        for i in range(n):
            pol = rng.choice([1, -1])
            col = rng.choice(['b', 'e'])
            v = ('c', pol, col, (rng.choice([ST.V('X'), ST.V('Y'), ST.ZERO]),))
            l = v if rng.random() < 0.5 else ('c', pol, col, (ST.V(('g', i)),))
            star.append((v, l))
        perm = list(star)
        rng.shuffle(perm)
        ren = {('X'): 'P', ('Y'): 'Q'}
        perm = [(ST.r_rename(v, lambda x: ren.get(x, x)), ST.r_rename(l, lambda x: ('h', x))) for (v, l) in perm]
        tot += 1
        a1, a2 = V_.canon_lstar(star), V_.canon_lstar(perm)
        b1, b2 = SL.canon_lstar(star), SL.canon_lstar(perm)
        if a1 == a2 and b1 == b2:
            ok += 1
        else:
            print('CANON MISMATCH', star, perm)
    print('canonical labelled stars invariant under renaming and permutation: %d/%d' % (ok, tot))
    # discrimination: vha_lib's canonical form and spec_lib's brute force (exact for <= 7 items)
    # induce the same equivalence on random pairs drawn from a small pool
    pool = []
    for t in range(400):
        n = rng.randint(2, 6)
        star = []
        for i in range(n):
            pol = rng.choice([1, -1])
            col = rng.choice(['b', 'e'])
            v = ('c', pol, col, (rng.choice([ST.V('X'), ST.V('Y'), ST.V('Z'), ST.S(ST.V('X')), ST.ZERO]),))
            l = v if rng.random() < 0.6 else ('c', pol, col, (ST.V(('g', i)),))
            star.append((v, l))
        pool.append(star)
    agree = 0
    pairs = 0
    eqs = 0
    A = [V_.canon_lstar(s) for s in pool]
    B = [SL.canon_lstar(s) for s in pool]
    for i in range(len(pool)):
        for j in range(i + 1, len(pool)):
            pairs += 1
            same_a, same_b = A[i] == A[j], B[i] == B[j]
            eqs += same_b
            agree += (same_a == same_b)
    print('equivalence of random labelled stars: vha_lib agrees with spec_lib brute force on %d/%d pairs '
          '(%d equivalent pairs)' % (agree, pairs, eqs))


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    f_witness()
    cross_check(seed, trials)
    canon_check(seed, 300)
