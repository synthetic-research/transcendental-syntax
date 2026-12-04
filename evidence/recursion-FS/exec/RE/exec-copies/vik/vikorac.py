"""VIK: exact semantic oracle for cyclic interface tests T = X + k blank stars at {i: N, o: N},
X = [-i(p), +o(q)] a single two-ray star, against a determinate exhaustive f : N -> N.
f passes T iff k == 1 and there is no closed walk c1 -> f(c1) ~X c2 -> ... -> c1, where
d ~X c iff (d, c) = (q mu, p mu) for some ground mu (DT's D1-b cyclic clause)."""
from vikx import NAT, num, nat_of, tvars, match, fun, S, ZERO


def nat_term(t):
    """t in T_N -> ('c', n) for s^n(0), ('v', name, n) for s^n(x)."""
    k = 0
    while t[0] == 'C' and t[1] == 's':
        k, t = k + 1, t[2][0]
    if t == ZERO:
        return ('c', k)
    return ('v', t[1], k)


def tail_of(f):
    """f : N -> N presentation; returns (k, kind, val): for n >= k f(n) = n - k + val ('tr') or
    val ('const'); plus the head dict."""
    head = {}
    tail = None
    for g, t in f:
        G = nat_term(g)
        if G[0] == 'c':
            head[G[1]] = nat_of(t)
        else:
            k = G[2]
            O = nat_term(t)
            if O[0] == 'c':
                tail = (k, 'const', O[1])
            else:
                assert O[1] == G[1]
                tail = (k, 'tr', O[2])
    return head, tail


def fval(head, tail, n):
    if n in head:
        return head[n]
    k, kind, v = tail
    assert n >= k
    return n - k + v if kind == 'tr' else v


def closed_walk_exists(f, p, q):
    head, tail = tail_of(f)
    k, kind, v = tail
    P, Q = nat_term(p), nat_term(q)
    shared = P[0] == 'v' and Q[0] == 'v' and P[1] == Q[1]
    if not shared:
        # R(c) = [[p]] when f(c) in [[q]]: a walk closes iff some c in [[p]] has f(c) in [[q]]
        def in_set(T, n):
            return n == T[1] if T[0] == 'c' else n >= T[2]
        a = P[1] if P[0] == 'c' else P[2]
        bnd = a + k + (Q[1] if Q[0] == 'c' else Q[2]) + v + 10
        cs = [P[1]] if P[0] == 'c' else range(P[2], bnd)
        return any(in_set(Q, fval(head, tail, c)) for c in cs)
    a, b = P[2], Q[2]          # p = s^a(x), q = s^b(x): c' = f(c) - b + a when f(c) >= b

    def r(c):
        d = fval(head, tail, c)
        return d - b + a if d >= b else None
    # tail of r: for c >= K, r(c) = c + e (translation) or constant m
    K = max([k] + [c + 1 for c in head])
    if kind == 'tr':
        e = v - k - b + a
        K = max(K, k + b - v)
        if e == 0:
            return True        # every tail point is a fixed point
    else:
        e = None
    region = K + abs(e or 0) + v + a + b + 10
    starts = list(range(region))
    for c0 in starts:
        seen = set()
        c = c0
        for _ in range(4 * region + 10):
            if c in seen:
                return True
            seen.add(c)
            c = r(c)
            if c is None:
                break
            if e is not None and e > 0 and c >= K:
                break          # escapes upward forever
    return False


def oracle_verdict(f, p, q, k_blank):
    if k_blank != 1:
        return 'fail'
    return 'fail' if closed_walk_exists(f, p, q) else 'pass'
