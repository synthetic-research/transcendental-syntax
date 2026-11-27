"""Verbatim copy of agent M phase2.py fuse() (static fusion), lines 92-126, for validation."""
from gnets import UF


def fuse(nA, s1, net1, s2, net2):
    """Static fusion of net1 on (A, Gamma) and net2 on (A^perp, Delta) along the cut wires.
    Returns (P, C, vanished block components, closed class components)."""
    n1, n2 = s1.n, s2.n
    P1, C1 = net1
    P2, C2 = net2
    b1 = {j: k for k, B in enumerate(P1) for j in B}
    b2 = {j: len(P1) + k for k, B in enumerate(P2) for j in B}
    c1 = {j: k for k, D in enumerate(C1) for j in D}
    c2 = {j: len(C1) + k for k, D in enumerate(C2) for j in D}
    ub = UF(len(P1) + len(P2))
    uc = UF(len(C1) + len(C2))
    cyc_blocks = 0
    for i in range(nA):
        if not ub.u(b1[i], b2[i]):
            cyc_blocks += 1
        uc.u(c1[i], c2[i])
    newidx = {}
    for j in range(nA, n1):
        newidx[(1, j)] = j - nA
    for j in range(nA, n2):
        newidx[(2, j)] = (n1 - nA) + (j - nA)
    Pg, Cg = {}, {}
    for (side, j), nj in newidx.items():
        bb = b1[j] if side == 1 else b2[j]
        cc = c1[j] if side == 1 else c2[j]
        Pg.setdefault(ub.f(bb), set()).add(nj)
        Cg.setdefault(uc.f(cc), set()).add(nj)
    broots = {ub.f(x) for x in range(len(P1) + len(P2))}
    croots = {uc.f(x) for x in range(len(C1) + len(C2))}
    vanished_b = len(broots) - len(Pg)
    closed_c = len(croots) - len(Cg)
    P = frozenset(frozenset(v) for v in Pg.values())
    C = frozenset(frozenset(v) for v in Cg.values())
    return P, C, vanished_b, closed_c, cyc_blocks
