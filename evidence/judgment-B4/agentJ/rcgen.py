"""Agent J (B4): random case-defined arrows in several presentations (evidence only)."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402

JUNK = [('f', 'l', ()), ('f', '.', (L.V('w1'), L.V('w2')))]   # never a closed point of B, E, N


def rand_point(rng, A, vmax=4):
    return rng.choice(L.FIN[A]) if L.is_finite(A) else rng.randint(0, vmax)


def rand_nmap(rng, A, kmax=3, vmax=4, jmax=2):
    K = rng.randint(0, kmax)
    head = [rand_point(rng, A, vmax) for _ in range(K)]
    if A == 'N' and rng.random() < 0.5:
        tail = ('s', rng.randint(0, jmax))
    else:
        tail = ('c', rand_point(rng, A, vmax))
    return K, head, tail


def refine(K, head, tail, r):
    head = list(head)
    for i in range(r):
        head.append(tail[1] if tail[0] == 'c' else tail[1] + i)
    tail = tail if tail[0] == 'c' else ('s', tail[1] + r)
    return K + r, head, tail


def present_fin(rng, F, A, f, style=None):
    style = style or rng.choice(['split', 'split', 'single', 'junk'])
    vals = set(f.values())
    if style == 'single':
        if len(vals) == 1:
            return L.single(F, A, L.encode_point(A, next(iter(vals))))
        if F == A and all(f[c] == c for c in L.FIN[F]):
            return L.identity(F)
        style = 'split'
    h = L.from_function(F, A, f)
    if style == 'junk':
        for jp in JUNK[:rng.randint(1, 2)]:
            h.alts[0].append((jp, {0: L.encode_point(A, rand_point(rng, A))}))
    return h


def present_n(rng, A, K, head, tail, style=None):
    style = style or rng.choice(['min', 'deep', 'single', 'junk'])
    if style == 'deep':
        K, head, tail = refine(K, head, tail, rng.randint(1, 2))
    if style == 'junk' and K == 0:
        # a variable pattern overlaps every junk pattern: split first, so that the alternatives
        # stay pairwise non-unifiable
        K, head, tail = refine(K, head, tail, 1)
    if style == 'single' and K == 0:
        t = L.encode_point(A, tail[1]) if tail[0] == 'c' else L.num(tail[1], L.V('x'))
        return L.single('N', A, t)
    h = L.from_nmap(A, K, head, tail)
    if style == 'junk':
        h.alts[0].append((JUNK[0], {0: L.encode_point(A, rand_point(rng, A))}))
    return h


def rand_unary(rng, T, A):
    if L.is_finite(T):
        f = {c: rand_point(rng, A) for c in L.FIN[T]}
        return present_fin(rng, T, A, f)
    K, head, tail = rand_nmap(rng, A)
    return present_n(rng, A, K, head, tail)


def disjoint(h):
    for al in h.alts:
        for a in range(len(al)):
            for b in range(a + 1, len(al)):
                if L.unifiable(al[a][0], al[b][0]):
                    return False
    return True


def rand_arrow(rng, dom, cod):
    phi = [rng.randrange(len(dom)) for _ in cod]
    unary = [rand_unary(rng, dom[phi[k]], cod[k]) for k in range(len(cod))]
    h = L.tuple_arrow(dom, cod, phi, unary)
    assert disjoint(h), h
    return h


TYPES = ['U', 'B', 'E', 'N']


def rand_obj(rng, maxlen=2):
    return [rng.choice(TYPES) for _ in range(rng.randint(1, maxlen))]
