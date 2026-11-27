"""Agent J (B4), J3 supplement: pullbacks of p along maps N -> B with total space N, with the
mediators computed by formula instead of searched in a bounded pool.

For a candidate (N; a, b): (i) k |-> (a(k), b(k)) is injective on a window, and onto the window
of the pullback set; (ii) for every cone (tau, u) from a single-leaf stage S in a bounded pool, the
function m = (a, b)^{-1} o (tau, u) is finitely patterned (fitted on a window of 60 values and
then checked exactly by composition: a o m = tau and b o m = u).  Uniqueness follows from (i)
and the faithfulness of the semantic model.  Evidence only.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import msem as M  # noqa: E402

P = M.U('E', 'B', ('a', 'a', 'b'))
W = 60


def fit_n(cod, vals):
    """The minimal finitely patterned map N -> cod agreeing with vals (a long window), or None."""
    n = len(vals)
    for K in range(0, n - 8):
        v0, v1 = vals[K], vals[K + 1]
        if v0 == v1 and all(vals[k] == v0 for k in range(K, n)):
            return M.U('N', cod, (K, tuple(vals[:K]), ('c', v0)))
        if cod == 'N' and isinstance(v0, int) and v1 == v0 + 1 and all(vals[k] == v0 + (k - K) for k in range(K, n)):
            return M.U('N', cod, (K, tuple(vals[:K]), ('s', v0)))
    return None


def run(name, sigma, a, b, stages):
    win = {}
    for k in range(3 * W):
        win.setdefault((a(k), b(k)), []).append(k)
    inj = all(len(v) == 1 for v in win.values())
    target = [(n, e) for n in range(W) for e in L.FIN['E'] if sigma(n) == P(e)]
    onto = all(t in win for t in target)
    st = dict(cones=0, finitely_patterned=0, failed=0)
    for S, kw in stages:
        for tau in M.homs(S, 'N', **kw):
            for u in M.homs(S, 'E', **({k: v for k, v in kw.items() if k == 'kmax'})):
                if M.ucomp(tau, sigma) != M.ucomp(u, P):
                    continue
                st['cones'] += 1
                if S == 'N':
                    vals = [win[(tau(s), u(s))][0] for s in range(W)]
                    m = fit_n('N', vals)
                else:
                    m = M.U(S, 'N', tuple(win[(tau(s), u(s))][0] for s in L.FIN[S]))
                if m is not None and M.ucomp(m, a) == tau and M.ucomp(m, b) == u:
                    st['finitely_patterned'] += 1
                else:
                    st['failed'] += 1
    print('%s: legs injective on the window %s, onto the window of the pullback set %s; %s'
          % (name, inj, onto, st))


def main():
    stages = [('U', dict(vmax=6)), ('B', dict(vmax=5)), ('E', dict(vmax=3)), ('N', dict(kmax=3, vmax=5, jmax=3))]
    cases = {
        'iz': (M.U('N', 'B', (1, ('a',), ('c', 'b'))),
               M.U('N', 'N', (2, (0, 0), ('s', 1))), M.U('N', 'E', (2, ('x', 'y'), ('c', 'z')))),
        'const b': (M.U('N', 'B', (0, (), ('c', 'b'))), M.uid('N'), M.U('N', 'E', (0, (), ('c', 'z')))),
        '0->a,1->b,2->a,s^3(x)->b': (M.U('N', 'B', (3, ('a', 'b', 'a'), ('c', 'b'))),
                                     M.U('N', 'N', (5, (0, 0, 1, 2, 2), ('s', 3))),
                                     M.U('N', 'E', (5, ('x', 'y', 'z', 'x', 'y'), ('c', 'z')))),
        '0->b,1->a,s^2(x)->b': (M.U('N', 'B', (2, ('b', 'a'), ('c', 'b'))),
                                M.U('N', 'N', (3, (0, 1, 1), ('s', 2))),
                                M.U('N', 'E', (3, ('z', 'x', 'y'), ('c', 'z')))),
    }
    for name, (s, a, b) in cases.items():
        run('sigma = %s' % name, s, a, b, stages)


if __name__ == '__main__':
    main()
