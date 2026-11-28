"""v4: T_fix and cyclic verdicts.
(a) T_fix = [-i(u), +o(u)] + [] at {i:N, o:N}: exact oracle (periodic orbit) for named and random
    PM endomaps, against the cover counter.
(b) Finite types: T_fix fails every endomap of 1, 2, 3, 2x2 (cover counter, exact: K = |F|).
(c) VIK's reduction: for a 2-counter machine M, an arrow f_M of M_c^N at
    tau = Q x (N x (N x N)) (state, c1, c2, time) and an interface test T_M = X_M + [] such that
    f_M passes T_M iff M does not halt from (q0, 0, 0).  Demonstrated on three machines."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from vikx import *
from vikgen import *
from vikorac import oracle_verdict

t0 = time.time()
TY = {'i': NAT, 'o': NAT}
x, y = V('x', NAT), V('y', NAT)
u = V('u', NAT)
Tfix = [((-1, 'i', u), (+1, 'o', u)), tuple()]
print('== (a) T_fix at {i:N, o:N}')
named = [('id', [(x, x)]), ('eta_N', [(ZERO, ZERO), (S(y), S(y))]), ('succ', [(x, S(x))]),
         ('n+2', [(x, S(x, 2))]), ('pred', [(ZERO, ZERO), (S(y), y)]), ('const 3', [(x, num(3))]),
         ('swap01', [(ZERO, num(1)), (num(1), ZERO), (S(y, 2), S(y, 2))]),
         ('0->5, n+1->n+2', [(ZERO, num(5)), (S(y), S(y, 2))]),
         ('0->1,1->2,2->0, tail n+1', [(ZERO, num(1)), (num(1), num(2)), (num(2), ZERO), (S(y, 3), S(y, 4))]),
         ('pred2 (n-2)', [(ZERO, ZERO), (num(1), ZERO), (S(y, 2), y)])]
for name, f in named:
    o = oracle_verdict(f, u, u, 1)
    v = verdict_cover(arrow(f), Tfix, TY, K=4)
    print('  %-26s oracle=%-5s cover(K=4)=%s' % (name, o, v))
rng = random.Random(11)
cnt = {}
for _ in range(300):
    f = random_arrow(NAT, NAT, rng, steps=rng.randint(0, 3), nat_depth=3, out_depth=3)
    o = oracle_verdict(f, u, u, 1)
    v = verdict_cover(arrow(f), Tfix, TY, K=3)
    cnt[(o, v)] = cnt.get((o, v), 0) + 1
print('  300 random endomaps of N: (oracle, cover K=3) ->', dict(sorted(cnt.items())))

print('== (b) finite types: every endomap fails T_fix')
for F in [ONE, TWO, THREE, Prod(TWO, TWO)]:
    vals = values(F, 0)
    n = len(vals)
    uF = V('uF', F)
    T = [((-1, 'i', uF), (+1, 'o', uF)), tuple()]
    res = {}
    for img in itertools.product(range(n), repeat=n):
        f = [(vals[k], vals[img[k]]) for k in range(n)]
        v = verdict_cover(arrow(f), T, {'i': F, 'o': F}, K=n)
        res[v] = res.get(v, 0) + 1
    print('  %-6s %d endomaps: %s' % (sstr(F), n ** n, res))

print('== (c) counter machines: f_M passes T_M iff M does not halt from (q0,0,0)')


def state_sort(n):
    s = ONE
    for _ in range(n - 1):
        s = Sum(ONE, s)
    return s


def state_val(k, n):
    """k-th value of state_sort(n): inl *, inr inl *, ..., inr^(n-1) *."""
    t = STAR if k == n - 1 else INL(STAR)
    for _ in range(k):
        t = INR(t)
    return t


def machine_arrow(prog, nstates, h):
    """prog: dict state -> ('inc', c, q') | ('jz', c, q_zero, q_dec).  Halting state h steps to
    itself.  Every step increments the time counter t."""
    Q = state_sort(nstates)
    tau = Prod(Q, Prod(NAT, Prod(NAT, NAT)))
    X1, X2, T_ = V('x1', NAT), V('x2', NAT), V('t', NAT)

    def cfg(q, a, b, t):
        return PAIR(state_val(q, nstates), PAIR(a, PAIR(b, t)))
    f = []
    for q in range(nstates):
        if q == h or q not in prog:
            f.append((cfg(q, X1, X2, T_), cfg(q, X1, X2, S(T_))))
            continue
        ins = prog[q]
        if ins[0] == 'inc':
            _, c, q2 = ins
            f.append((cfg(q, X1, X2, T_), cfg(q2, S(X1) if c == 1 else X1, S(X2) if c == 2 else X2, S(T_))))
        else:
            _, c, qz, qd = ins
            if c == 1:
                f.append((cfg(q, ZERO, X2, T_), cfg(qz, ZERO, X2, S(T_))))
                f.append((cfg(q, S(X1), X2, T_), cfg(qd, X1, X2, S(T_))))
            else:
                f.append((cfg(q, X1, ZERO, T_), cfg(qz, X1, ZERO, S(T_))))
                f.append((cfg(q, X1, S(X2), T_), cfg(qd, X1, X2, S(T_))))
    return f, tau, cfg


def machine_test(nstates, h, tau, cfg):
    W = V('w', Prod(NAT, Prod(NAT, NAT)))
    W2 = V('w2', Prod(NAT, Prod(NAT, NAT)))
    T = []
    for q in range(nstates):
        if q == h:
            T.append(((+1, 'o', PAIR(state_val(q, nstates), W2)), (-1, 'i', cfg(0, ZERO, ZERO, ZERO))))
        else:
            T.append(((+1, 'o', PAIR(state_val(q, nstates), W)), (-1, 'i', PAIR(state_val(q, nstates), W))))
    return T + [tuple()]


def run_machine(prog, h, steps):
    q, a, b = 0, 0, 0
    for n in range(steps):
        if q == h:
            return n
        ins = prog[q]
        if ins[0] == 'inc':
            a, b, q = (a + 1, b, ins[2]) if ins[1] == 1 else (a, b + 1, ins[2])
        else:
            c = a if ins[1] == 1 else b
            if c == 0:
                q = ins[2]
            else:
                a, b = (a - 1, b) if ins[1] == 1 else (a, b - 1)
                q = ins[3]
    return None


machines = [
    ('halts in 3 steps', {0: ('inc', 1, 1), 1: ('jz', 1, 2, 1)}, 3, 2),
    ('runs forever (c1 grows)', {0: ('inc', 1, 0)}, 2, 1),
    ('periodic configuration, never halts', {0: ('inc', 1, 1), 1: ('jz', 1, 0, 0)}, 3, 2),
    ('halts in 5 steps (c2)', {0: ('inc', 2, 1), 1: ('inc', 2, 2), 2: ('jz', 2, 3, 2)}, 4, 3),
]
for name, prog, nst, h in machines:
    f, tau, cfg = machine_arrow(prog, nst, h)
    T = machine_test(nst, h, tau, cfg)
    TYm = {'i': tau, 'o': tau}
    adm = exhaustive(f, tau) and disjoint(f) and determinate(f)
    ok, why, sk = analyse(arrow(f), T, TYm)
    halt = run_machine(prog, h, 50)
    K = (halt + 1) if halt is not None else 4
    K = min(K, 5)
    v = verdict_cover(arrow(f), T, TYm, K=K)
    print('  %-38s f_M admissible+exhaustive=%s  f_M+T_M in U_c=%s (%s)  halts after %s steps  '
          'cover(K=%d)=%s  (predicted: %s)'
          % (name, adm, ok, why, halt, K, v, 'fail' if halt is not None else 'pass'))
    # the same test without the time counter would see M's periodic configurations
print('time %.1fs' % (time.time() - t0))
