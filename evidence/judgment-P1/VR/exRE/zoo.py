"""RE: the constellations used in the report (is-even, folds, eventually periodic maps, doubling,
halving, triangular root, PM arrows).  Sites: input 'i', output 'o', internal sites named."""
from rec_engine import *

y, x, z = V('y', NAT), V('x', NAT), V('z', NAT)

# ---- H's is-even, literally (H's p renamed i): sites i: N, k: N, o: 2 -----------------------
ISEVEN = [((+1, 'i', ZERO), (-1, 'o', A_)),
          ((+1, 'i', num(1)), (-1, 'o', B_)),
          ((+1, 'i', S(y, 2)), (-1, 'k', y)),
          ((+1, 'k', ZERO), (-1, 'o', A_)),
          ((+1, 'k', num(1)), (-1, 'o', B_)),
          ((+1, 'k', S(y, 2)), (-1, 'k', y))]
TY_ISEVEN = {'i': NAT, 'k': NAT, 'o': TWO}

# ---- is-even unrolled four steps (same function, different presentation) ---------------------
ISEVEN4 = [((+1, 'i', y), (-1, 'k', y))] + \
          [((+1, 'k', num(r)), (-1, 'o', A_ if r % 2 == 0 else B_)) for r in range(4)] + \
          [((+1, 'k', S(y, 4)), (-1, 'k', y))]
TY_ISEVEN4 = {'i': NAT, 'k': NAT, 'o': TWO}

# ---- PM presentations -------------------------------------------------------------------------
w2 = V('w', TWO)
NOT = [(A_, B_), (B_, A_)]                       # 2 -> 2
ID2 = [(w2, w2)]
ID_N = [(x, x)]
SUCC = [(x, S(x))]
PRED = [(ZERO, ZERO), (S(x), x)]
PLUS2 = [(x, S(x, 2))]
CONST0 = [(x, ZERO)]


def fold_parity():
    return fold(TWO, A_, NOT)

# ---- eventually periodic maps N -> B (finite carrier) -----------------------------------------


def eventually_periodic(table, mu, lam, B):
    """g(n) = table[n] for n < mu + lam, g(n + lam) = g(n) for n >= mu.  One internal site k: N.
       [+i(y), -k(y)], [+k(n), -o(table[n])] (n < mu+lam), [+k(s^{mu+lam} y), -k(s^mu y)]."""
    Phi = [((+1, 'i', y), (-1, 'k', y))]
    for n in range(mu + lam):
        Phi.append(((+1, 'k', num(n)), (-1, 'o', table[n])))
    Phi.append(((+1, 'k', S(y, mu + lam)), (-1, 'k', S(y, mu))))
    return Phi, {'i': NAT, 'k': NAT, 'o': B}


def ep_function(table, mu, lam):
    def g(n):
        while n >= mu + lam:
            n -= lam
        return table[n]
    return g

# ---- folds with N components -------------------------------------------------------------------


def doubling():
    return fold(NAT, ZERO, [(x, S(x, 2))])          # (N, 0, s s)


NAT2 = Prod(NAT, TWO)
q = V('q', NAT)
HALF_STEP = [(PAIR(q, A_), PAIR(q, B_)), (PAIR(q, B_), PAIR(S(q), A_))]   # N x 2 -> N x 2


def halving_fold():
    return fold(NAT2, PAIR(ZERO, A_), HALF_STEP)


NN = Prod(NAT, NAT)
r_, d_ = V('r', NAT), V('d', NAT)
TRI_STEP = [(PAIR(r_, ZERO), PAIR(S(r_), S(r_))), (PAIR(r_, S(d_)), PAIR(r_, d_))]


def troot_fold():
    return fold(NN, PAIR(ZERO, ZERO), TRI_STEP)


m_, n_ = V('m', NAT), V('n', NAT)
CANTOR_STEP = [(PAIR(S(m_), n_), PAIR(m_, S(n_))), (PAIR(ZERO, n_), PAIR(S(n_), ZERO))]


def cantor_dec():
    """N -> N x N, the diagonal enumeration (0,0),(1,0),(0,1),(2,0),(1,1),(0,2),..."""
    return fold(NN, PAIR(ZERO, ZERO), CANTOR_STEP)

# ---- PM projections, as presentations ----------------------------------------------------------


def proj1(A, B):
    return [(PAIR(V('p1', A), V('p2', B)), V('p1', A))]


def proj2(A, B):
    return [(PAIR(V('p1', A), V('p2', B)), V('p2', B))]


# ---- reference functions -----------------------------------------------------------------------
def parity(n):
    return A_ if n % 2 == 0 else B_


def troot(n):
    r = 0
    while (r + 1) * (r + 2) // 2 <= n:
        r += 1
    return r
