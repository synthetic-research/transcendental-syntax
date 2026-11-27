"""Agent J (B4): the semantic model of C_c under (J-H1)-(J-H6), as Fam_x(M_c) on nonempty families.

Evidence only.  M_c has the base types as objects: finite types (constants as strings) and N
(values as ints).  Its arrows are the eta-normal forms of case-defined maps:
  finite domain F : a tuple of values, one per constant of F (in FIN order);
  domain N        : a minimal triple (K, head, tail), tail ('c', v) (eventually constant v) or
                    ('s', j) (S^K(x) |-> S^j(x)), the latter only into N.
Fam_x(M_c): an arrow G -> D is (phi, (u_k)_k), u_k in M_c(G_phi(k), D_k).  Equality of arrows is
equality of these data: it is the observational equality under (J-H2) and (J-H3) (attachments
observable, values separated), see the report.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402


def pts(T, vmax=None):
    if L.is_finite(T):
        return list(L.FIN[T])
    return list(range(vmax + 1))


class U:
    """A unary arrow of M_c."""
    __slots__ = ('dom', 'cod', 'data')

    def __init__(self, dom, cod, data):
        self.dom, self.cod = dom, cod
        if dom == 'N':
            K, head, tail = data
            data = minimise(K, tuple(head), tail)
        else:
            data = tuple(data)
        self.data = data

    def key(self):
        return (self.dom, self.cod, self.data)

    def __eq__(self, o):
        return self.key() == o.key()

    def __hash__(self):
        return hash(self.key())

    def __call__(self, v):
        if self.dom == 'N':
            K, head, tail = self.data
            if v < K:
                return head[v]
            return tail[1] if tail[0] == 'c' else tail[1] + (v - K)
        return self.data[L.FIN[self.dom].index(v)]

    def __repr__(self):
        if self.dom == 'N':
            K, head, tail = self.data
            t = ('%s' % (tail[1],)) if tail[0] == 'c' else ('s^%d(x)' % tail[1])
            return '[N->%s: %s%sS^%d(x)->%s]' % (self.cod, ''.join('%d->%s, ' % (i, h) for i, h in enumerate(head)),
                                                 '', K, t)
        return '[%s->%s: %s]' % (self.dom, self.cod, ', '.join('%s->%s' % (c, v) for c, v in
                                                            zip(L.FIN[self.dom], self.data)))


def minimise(K, head, tail):
    head = list(head)
    while K > 0:
        pv = head[K - 1]
        if tail[0] == 'c' and pv == tail[1]:
            K -= 1
            head.pop()
        elif tail[0] == 's' and tail[1] >= 1 and pv == tail[1] - 1:
            K -= 1
            head.pop()
            tail = ('s', tail[1] - 1)
        else:
            break
    return (K, tuple(head), tail)


def ucomp(f, g):
    """g o f in M_c."""
    assert f.cod == g.dom, (f, g)
    if f.dom != 'N':
        return U(f.dom, g.cod, tuple(g(v) for v in f.data))
    K, head, tail = f.data
    if tail[0] == 'c':
        return U('N', g.cod, (K, tuple(g(v) for v in head), ('c', g(tail[1]))))
    # f's tail is a shift: f(S^n 0) = tail[1] + n - K for n >= K, into N
    assert g.dom == 'N'
    K2, head2, tail2 = g.data
    N0 = K + K2 + 1
    hd = tuple(g(f(n)) for n in range(N0))
    m = tail[1] + N0 - K
    assert m >= K2
    if tail2[0] == 'c':
        tl = ('c', tail2[1])
    else:
        tl = ('s', tail2[1] + m - K2)
    return U('N', g.cod, (N0, hd, tl))


def uid(T):
    if T == 'N':
        return U('N', 'N', (0, (), ('s', 0)))
    return U(T, T, tuple(L.FIN[T]))


def uconst(T, A, v):
    if T == 'N':
        return U('N', A, (0, (), ('c', v)))
    return U(T, A, tuple(v for _ in L.FIN[T]))


def homs(T, A, kmax=2, vmax=3, jmax=2):
    """M_c(T, A): all of it for finite T and finite A; bounded otherwise."""
    if T != 'N':
        vals = pts(A, vmax)
        return [U(T, A, v) for v in itertools.product(vals, repeat=len(L.FIN[T]))]
    vals = pts(A, vmax)
    out = set()
    for K in range(kmax + 1):
        for head in itertools.product(vals, repeat=K):
            tails = [('c', v) for v in vals]
            if A == 'N':
                tails += [('s', j) for j in range(jmax + 1)]
            for tl in tails:
                out.add(U('N', A, (K, head, tl)))
    return sorted(out, key=lambda u: repr(u.key()))


class Arr:
    """An arrow of Fam_x(M_c) between nonempty lists of base types."""
    __slots__ = ('dom', 'cod', 'phi', 'us')

    def __init__(self, dom, cod, phi, us):
        self.dom, self.cod, self.phi, self.us = tuple(dom), tuple(cod), tuple(phi), tuple(us)
        for k, u in enumerate(self.us):
            assert u.dom == self.dom[self.phi[k]] and u.cod == self.cod[k], (k, u, dom, cod, phi)

    def key(self):
        return (self.dom, self.cod, self.phi, tuple(u.key() for u in self.us))

    def __eq__(self, o):
        return self.key() == o.key()

    def __hash__(self):
        return hash(self.key())

    def __repr__(self):
        return '<%s>' % ', '.join('%s@%d' % (u, j) for u, j in zip(self.us, self.phi))


def comp(h, g):
    """g o h."""
    assert h.cod == g.dom, (h.cod, g.dom)
    phi = [h.phi[g.phi[l]] for l in range(len(g.cod))]
    us = [ucomp(h.us[g.phi[l]], g.us[l]) for l in range(len(g.cod))]
    return Arr(h.dom, g.cod, phi, us)


def ident(dom):
    return Arr(dom, dom, list(range(len(dom))), [uid(T) for T in dom])


def unary(u):
    return Arr([u.dom], [u.cod], [0], [u])


def all_arrows(dom, cod, **kw):
    """C_c(dom, cod) = prod_k sum_j M_c(dom_j, cod_k) (bounded at N)."""
    per = []
    for k, A in enumerate(cod):
        opts = []
        for j, T in enumerate(dom):
            for u in homs(T, A, **kw):
                opts.append((j, u))
        per.append(opts)
    out = []
    for choice in itertools.product(*per):
        out.append(Arr(dom, cod, [c[0] for c in choice], [c[1] for c in choice]))
    return out


def to_rc(h):
    """The canonical case-defined presentation (an rclib.Arrow) of a semantic arrow."""
    unarys = []
    for k, u in enumerate(h.us):
        if u.dom == 'N':
            K, head, tail = u.data
            unarys.append(L.from_nmap(u.cod, K, head, tail))
        else:
            unarys.append(L.from_function(u.dom, u.cod, dict(zip(L.FIN[u.dom], u.data))))
    return L.tuple_arrow(list(h.dom), list(h.cod), list(h.phi), unarys)


def from_rc(a):
    """The semantic arrow of a case-defined arrow (via rclib.sem)."""
    us = [None] * len(a.cod)
    for j in range(len(a.dom)):
        s = L.unary_sem(a, j)
        if s[0] == 'fin':
            _, ks, rows = s
            for i, k in enumerate(ks):
                us[k] = U(a.dom[j], a.cod[k], tuple(r[i] for r in rows))
        else:
            _, ks, K, head, tail = s
            for i, k in enumerate(ks):
                us[k] = U('N', a.cod[k], (K, tuple(hh[i] for hh in head), tail[i]))
    return Arr(a.dom, a.cod, a.phi, us)
