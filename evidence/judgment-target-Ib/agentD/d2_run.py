"""Agent D, I(b1) task D2: evidence for pass/fail separation on admissible-shaped constellations.

For random pairs X1, X2 of admissible-shaped constellations over a common set of leaves (one site
ray per leaf, of the member sign; stars nonempty; payloads from a small pool; plain padding added
at random), not ~E, check with agent M's evaluator that
  (1) the report's forward test T (dlib.forward_test) lies in the universe at the leaves and is
      orthogonal to exactly the predicted one of X1, X2;
  (2) the reverse construction (dlib.reverse_test) gives a universe test orthogonal to X2 and not
      to X1 (the T1 property);
and for ~E pairs (renamed, re-ordered, padded copies) that random universe tests never separate.
Then the named examples of the reusable layer. Evidence only: a finite check cannot establish the
theorem, which is proved by hand in the report.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M
import dlib as D
from dlib import V, L_, R_, dot, i_

rng = random.Random(20261127)


def rand_term(depth, vars_):
    c = rng.random()
    if depth == 0 or c < 0.45:
        return V(rng.choice(vars_)) if rng.random() < 0.75 else rng.choice([L_, R_])
    if c < 0.85:
        return dot(rand_term(depth - 1, vars_), rand_term(depth - 1, vars_))
    return ('f', 'h', (rand_term(depth - 1, vars_),))


def rand_partition(leaves, m):
    leaves = list(leaves)
    rng.shuffle(leaves)
    blocks = [[leaves[k]] for k in range(m)]
    for l in leaves[m:]:
        rng.choice(blocks).append(l)
    return blocks


def rand_constellation(blocks, signs, nvars=2, depth=2, pad=0.2):
    X = []
    for b in blocks:
        vs = ['x%d' % k for k in range(nvars)]
        st = [('s', signs[l], l, rand_term(depth, vs)) for l in b]
        if rng.random() < pad:
            st.append(('p', ('f', 'pad', (V(rng.choice(vs)),))))
        rng.shuffle(st)
        X.append(st)
    rng.shuffle(X)
    return X


def mutate(X, signs):
    """A nearby constellation: change one payload, or move one leaf to another star."""
    Y = [list(st) for st in X]
    if rng.random() < 0.5 and len(Y) > 1:
        k = rng.randrange(len(Y))
        cand = [p for p, r in enumerate(Y[k]) if r[0] == 's']
        if len(cand) > 1:
            p = rng.choice(cand)
            r = Y[k].pop(p)
            k2 = rng.choice([j for j in range(len(Y)) if j != k])
            Y[k2].append(r)
            return Y
    k = rng.randrange(len(Y))
    cand = [p for p, r in enumerate(Y[k]) if r[0] == 's']
    p = rng.choice(cand)
    r = Y[k][p]
    vs = ['x0', 'x1', 'x2']
    Y[k][p] = ('s', r[1], r[2], rand_term(2, vs))
    return Y


def specialise(X):
    """A strict-or-not instance on one star: identify two variables, or send one to a term."""
    Y = [list(st) for st in X]
    k = rng.randrange(len(Y))
    vs = []
    for r in Y[k]:
        if r[0] == 's':
            D.tvars(r[3], vs)
    if not vs:
        return mutate(X, None)
    x = rng.choice(vs)
    if len(vs) > 1 and rng.random() < 0.6:
        s = {x: V(rng.choice([v for v in vs if v != x]))}
    else:
        s = {x: rng.choice([L_, dot(V('z9'), L_), ('f', 'h', (V('z8'),))])}
    Y[k] = [('s', r[1], r[2], D.subst(r[3], s)) if r[0] == 's' else r for r in Y[k]]
    return Y


def erased_copy(X):
    """A ~E copy: rename variables per star, reorder rays and stars, change the padding."""
    Y = []
    for st in X:
        ren = {}
        def rn(t):
            if t[0] == 'v':
                ren.setdefault(t[1], 'y%d_%d' % (len(Y), len(ren)))
                return V(ren[t[1]])
            return ('f', t[1], tuple(rn(a) for a in t[2]))
        nst = [('s', r[1], r[2], rn(r[3])) for r in st if r[0] == 's']
        if rng.random() < 0.5:
            nst.append(('p', ('f', 'pad2', ())))
        rng.shuffle(nst)
        Y.append(nst)
    rng.shuffle(Y)
    return Y


def rand_universe_test(signs, nstars=3):
    """A random constellation at the leaves (not necessarily in the universe)."""
    leaves = list(signs)
    T = []
    for _ in range(rng.randint(1, nstars)):
        st = []
        for _ in range(rng.randint(1, 3)):
            l = rng.choice(leaves)
            sg = -signs[l] if rng.random() < 0.8 else signs[l]
            st.append(('s', sg, l, rand_term(2, ['u', 'v'])))
        T.append(st)
    if rng.random() < 0.3:
        T.append([('p', V('blank'))])
    return T


def run_random(trials):
    stats = dict(pairs=0, forward_ok=0, reverse_ok=0, tests_in_universe=0, part=0, joint=0,
                 single=0, h3=0, cyc=0, eqE_pairs=0, eqE_agree=0, failures=0)
    for _ in range(trials):
        n = rng.randint(1, 6)
        leaves = ['L%d' % j for j in range(n)]
        signs = {l: rng.choice([1, -1]) for l in leaves}
        m = rng.randint(1, n)
        X1 = rand_constellation(rand_partition(leaves, m), signs)
        c = rng.random()
        if c < 0.4:
            X2 = mutate(X1, signs)
        elif c < 0.8:
            X2 = specialise(X1)
        else:
            X2 = rand_constellation(rand_partition(leaves, m), signs)
        D.check_shape(X1, signs)
        D.check_shape(X2, signs)
        Ls = set(leaves)
        if D.eqE(X1, X2):
            continue
        stats['pairs'] += 1
        T, passer = D.forward_test(X1, X2, signs)
        inU = M.in_universe(T, Ls)
        o1 = D.verdict(T, X1, Ls)[0]
        o2 = D.verdict(T, X2, Ls)[0]
        good = inU and (o1, o2) == ((True, False) if passer == 1 else (False, True))
        stats['forward_ok'] += good
        stats['tests_in_universe'] += inU
        if D.partition(X1) != D.partition(X2):
            stats['part'] += 1
        else:
            nground = sum(1 for st in T for r in st if r[0] == 's' and M.is_ground(r[3]))
            stats['single' if nground == 1 else 'joint'] += 1
        # both directions (the T1 property): reverse_test(A, B) is passed by B and failed by A
        rgood = True
        for (A_, B_) in ((X1, X2), (X2, X1)):
            T2, tag = D.reverse_test(A_, B_, signs)
            stats[tag] = stats.get(tag, 0) + 1
            inU2 = M.in_universe(T2, Ls)
            r1 = D.verdict(T2, A_, Ls)[0]
            r2 = D.verdict(T2, B_, Ls)[0]
            rgood &= inU2 and (r1, r2) == (False, True)
        stats['reverse_ok'] += rgood
        if not (good and rgood):
            stats['failures'] += 1
            if stats['failures'] <= 3:
                print('FAILURE', X1, X2, T, passer, (inU, o1, o2))
        # ~E copies never separated by random universe tests
        Y1 = D.erased_copy(X1) if hasattr(D, 'erased_copy') else erased_copy(X1)
        assert D.eqE(X1, Y1)
        stats['eqE_pairs'] += 1
        agree = True
        for _ in range(5):
            Tr = rand_universe_test(signs)
            if D.verdict(Tr, X1, Ls)[0] != D.verdict(Tr, Y1, Ls)[0]:
                agree = False
        stats['eqE_agree'] += agree
    return stats


def named_examples():
    """The reusable layer: arrows between par-powers of Y = X0^perp, with the report's tests."""
    out = []
    S = lambda sg, l, t: ('s', sg, l, t)
    # |- X, X^perp : Y -> Y (in: +, o: -)
    sg1 = {'in': 1, 'o': -1}
    idY = [[S(1, 'in', V('x')), S(-1, 'o', V('x'))]]
    f1 = [[S(1, 'in', V('x')), S(-1, 'o', i_(V('x')))]]
    f2 = [[S(1, 'in', V('x')), S(-1, 'o', i_(i_(V('x'))))]]
    k1 = [[S(1, 'in', V('x')), S(-1, 'o', i_(V('y')))]]
    # |- X, X^perp, X^perp : Y -> Y par Y
    sg2 = {'in': 1, 'a': -1, 'b': -1}
    dl = [[S(1, 'in', V('x')), S(-1, 'a', V('x')), S(-1, 'b', V('x'))]]
    dl2 = [[S(1, 'in', V('x')), S(-1, 'a', V('x')), S(-1, 'b', i_(V('x')))]]
    dl3 = [[S(1, 'in', V('x')), S(-1, 'a', V('x')), S(-1, 'b', V('y'))]]
    # |- X (x) X, X^perp : Y par Y -> Y (projections and a term map)
    sg3 = {'q1': 1, 'q2': 1, 'o': -1}
    p1 = [[S(1, 'q1', V('u')), S(-1, 'o', V('u'))], [S(1, 'q2', V('v'))]]
    p2 = [[S(1, 'q2', V('u')), S(-1, 'o', V('u'))], [S(1, 'q1', V('v'))]]
    p1f = [[S(1, 'q1', V('u')), S(-1, 'o', i_(V('u')))], [S(1, 'q2', V('v'))]]
    p1g = [[S(1, 'q1', V('u')), S(-1, 'o', V('u'))], [S(1, 'q2', i_(V('v')))]]
    # |- X : Y -> [] (counits)
    sg4 = {'e': 1}
    eps = [[S(1, 'e', V('u'))]]
    eps_typed = [[S(1, 'e', i_(V('Y')))]]
    eps_dot = [[S(1, 'e', dot(V('Z'), V('W')))]]
    cases = [('id vs f=[+in(x),-o(i.x)]', sg1, idY, f1), ('f vs f.f', sg1, f1, f2),
             ('id vs constant map', sg1, idY, k1), ('f vs constant map', sg1, f1, k1),
             ("delta' vs [+in(x),-a(x),-b(i.x)]", sg2, dl, dl2),
             ("delta' vs [+in(x),-a(x),-b(y)]", sg2, dl, dl3),
             ('p1 vs p2', sg3, p1, p2), ('p1 vs f o p1', sg3, p1, p1f),
             ('p1 vs p1 with typed discard', sg3, p1, p1g),
             ('eps vs typed generator', sg4, eps, eps_typed),
             ('eps vs [+e(Z.W)]', sg4, eps, eps_dot), ('typed vs [+e(Z.W)]', sg4, eps_typed, eps_dot)]
    for name, sg, X1, X2 in cases:
        Ls = set(sg)
        T, tag = D.reverse_test(X2, X1, sg)          # passed by X1, failed by X2
        o1, o2 = D.verdict(T, X1, Ls)[0], D.verdict(T, X2, Ls)[0]
        T2, tag2 = D.reverse_test(X1, X2, sg)        # passed by X2, failed by X1
        r1, r2 = D.verdict(T2, X1, Ls)[0], D.verdict(T2, X2, Ls)[0]
        out.append((name, '(%s)' % tag, T, 'X1 passes' if o1 else 'X1 fails',
                    'X2 passes' if o2 else 'X2 fails', '(%s)' % tag2, T2,
                    'X1 passes' if r1 else 'X1 fails', 'X2 passes' if r2 else 'X2 fails',
                    'universe' if M.in_universe(T, Ls) and M.in_universe(T2, Ls) else 'NOT UNIVERSE'))
    return out


if __name__ == '__main__':
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    st = run_random(trials)
    print('random pairs (leaves 1..6, payload depth <= 2, padding):', st)
    for row in named_examples():
        print(' ', row[0])
        print("     test 1", row[1], row[2], row[3], row[4])
        print("     test 2", row[5], row[6], row[7], row[8], row[9])
