"""Small independently checkable tests of arXiv:2602.06576 and 2606.03369.

Only verifies explicitly enumerated 4-element monoid, source profile equations,
project-weight sign isomorphism, and a separate non-coboundary 2-cocycle.
Not a general proof of either paper, nor a model of stellar execution.
"""
from itertools import product
from math import inf

C = ("e", "a", "c", "d")
ROWS = (("e", "a", "c", "d"),
        ("a", "e", "c", "d"),
        ("c", "d", "c", "d"),
        ("d", "c", "c", "d"))
MUL = {(x, y): ROWS[i][j] for i, x in enumerate(C) for j, y in enumerate(C)}
P = dict(zip(C, (0, -3, 1, 4)))
MEAS = {(x, y): P[MUL[x, y]] - P[x] - P[y] for x in C for y in C}

assert all(MUL[MUL[x, y], z] == MUL[x, MUL[y, z]]
           for x, y, z in product(C, repeat=3))
assert all(MEAS[x, y] + MEAS[MUL[x, y], z] ==
           MEAS[y, z] + MEAS[x, MUL[y, z]]
           for x, y, z in product(C, repeat=3))
assert [[MEAS[x, y] for y in C] for x in C] == [
    [0, 0, 0, 0], [0, 6, 3, 3], [0, 6, -1, -1], [0, 0, -4, -4]
]


def isbell_right(f):
    return {b: min(MEAS[a, b] - f[a] for a in C) for b in C}


def isbell_left(g):
    return {a: min(MEAS[a, b] - g[b] for b in C) for a in C}


def cl_left(f):
    return isbell_left(isbell_right(f))


def raw_profile(f, g):
    return {c: max((f[a] + g[b] - MEAS[a, b]
                    for a in C for b in C if MUL[a, b] == c), default=-inf)
            for c in C}


def left_product(f, g):
    return cl_left(raw_profile(f, g))


def vec(f):
    return tuple(f[a] for a in C)


def seed(x):
    return {a: 0 if x == a else -inf for a in C}


fc, fa = cl_left(seed("c")), cl_left(seed("a"))
assert vec(fc) == (-6, 0, 0, -6)
assert vec(fa) == (-6, 0, -4, -7)
assert vec(left_product(fc, fa)) == (-6, -3, -3, -6)
assert vec(left_product(fa, fc)) == (-6, -3, -3, -6)
lhs = vec(left_product(left_product(fc, fa), fc))
rhs = vec(left_product(fc, left_product(fa, fc)))
assert lhs == (-8, -2, -2, -8), lhs
assert rhs == (-5, -2, -2, -5), rhs
assert lhs != rhs

# Definition 11 of 2602: projects are (weight, program) with +M twist.
# Section 3 of 2606: weighted points are (program, weight) with -M twist.
# Phi(program, weight) = (-weight, program) exactly intertwines products.
def nuclei_product(x, y):
    a, alpha = x
    b, beta = y
    return (MUL[a, b], alpha + beta - MEAS[a, b])


def project_product(x, y):
    alpha, a = x
    beta, b = y
    return (alpha + beta + MEAS[a, b], MUL[a, b])


def phi(x):
    a, alpha = x
    return (-alpha, a)


weights = (-1, 0, 2)
checks_bridge = 0
for a, b in product(C, repeat=2):
    for alpha, beta in product(weights, repeat=2):
        x, y = (a, alpha), (b, beta)
        assert phi(nuclei_product(x, y)) == project_product(phi(x), phi(y))
        # nuclei orthogonality alpha+beta <= M ;
        # 2602 project pole [0,+inf) means -alpha-beta+M >=0.
        assert (alpha + beta <= MEAS[a, b]) == (
            -alpha - beta + MEAS[a, b] >= 0)
        checks_bridge += 1

# 2602 Def. 10 allows 2-cocycles that need NOT arise from a one-body p.
# On additive Z^2, omega(x,y)=x_1*y_2 is bilinear, therefore a cocycle.
# It is nonsymmetric: omega((1,0),(0,1))=1 != 0 in reverse order.
# Any coboundary p(x+y)-p(x)-p(y) is symmetric on a commutative monoid.
def add2(x, y):
    return x[0] + y[0], x[1] + y[1]


def omega(x, y):
    return x[0] * y[1]


vectors = tuple(product((-2, -1, 0, 1, 2), repeat=2))
assert all(omega(x, y) + omega(add2(x, y), z) ==
           omega(y, z) + omega(x, add2(y, z))
           for x, y, z in product(vectors, repeat=3))
assert omega((1, 0), (0, 1)) == 1
assert omega((0, 1), (1, 0)) == 0

print("Isbell Example 27: 64/64 associative monoid triples; 64/64 trefoil triples")
print("Measurements and profiles exactly reproduce source Example 27")
print(f"Left grouping: {lhs}; right grouping: {rhs} (distinct)")
print(f"Weight-sign bridge: {checks_bridge} products and orthogonality comparisons")
print(f"Independent 2-cocycle: {len(vectors)**3} triples on Z^2 sampled; non-coboundary by asymmetry")
print("PASS — bounded algebra, not a stellar execution implementation")
