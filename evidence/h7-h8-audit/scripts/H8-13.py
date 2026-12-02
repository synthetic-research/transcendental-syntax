"""Blind reproduction of the computations reported in H8-13 (issue #58, comment 7341828593),
section "Actual computations in this turn".

My reading of the note's definitions.

Conventions: `kh` is k after h; a 2-cocycle c(k, h) takes the later arrow first; the central
extension G_c has lifted arrows (h, z) with (k, w)(h, z) = (kh, w + z + c(k, h)) (H8-13a).

A FIXTURE is: a base strict 2-groupoid V with one object, a group G1 of 1-cells and, at every
1-cell, a cyclic group of 2-automorphisms (vertical composition = addition, horizontal
composition (w, s) * (u, t) = (wu, s + act(w, t))); a strict E : V -> FinGpd with the one-object
fibre BC_k, a 1-action E1(u, h) and a 2-action E2(u, t) in C_k (the component of E(theta));
coefficients M = C_p; and a list of normalised cocycles on C_k (the "objects").

U (H8-13a): objects = the listed cocycles.  A 1-cell over u from c to d = a normalised cochain b
with b(k) + b(h) - b(kh) = c(k, h) - d(E(u)k, E(u)h), i.e. the M-equivariant functor
F(h, z) = (E(u)h, z + b(h)).  A 2-cell over theta = (u, t) from F to F' = a label z in M such
that tau = (alpha, z), alpha = E2(u, t), is natural: F'(f, y) tau = tau F(f, y) for every
lifted arrow (f, y).  I test naturality on the lifted arrows themselves, not by the note's
displayed formula.  Vertical composition = product of components in the target extension;
horizontal composition (sigma * tau) = sigma . L(tau) (the note: "naturality of second
transformation and horizontal composition of tau").

S = the total 2-groupoid of E pi over U (H8-13b): objects = objects of U (the fibre has one
object); arrows (F, h); a 2-cell (theta, tau) : (F, h) => (F', h') iff h = h' alpha.
Evaluation e: C_e(g, f) = b_L(h) + c_s(k, E(w)h) with c_s the cocycle of the final object;
e(theta_tot) = -z - c_r(h', alpha) with c_r the cocycle of F's target.

"Closure checks" = a composite of two enumerated 2-cells of U is again an enumerated 2-cell,
over the composite base 2-cell.  "Evaluation checks" = e is additive on vertical composites;
C_e(target pair) + e(theta2) + e(theta1) = e(theta2 * theta1) + C_e(source pair); and
C_e(g, f) + C_e(m, gf) = C_e(m, g) + C_e(mg, f).

Fixtures: the cyclic ones of H8-13d ((n, eps): V = B^2 C_n, fibre BC_n, E(theta) = eps*theta,
M = C_n, objects the carry cocycles c_a(k, h) = a*floor((k + h)/n)), and the "twisted" one
(G1 = C2 acting by inversion on the 2-cell group C3, fibre BC3 with 1-action inversion and
2-action the identity label, M = C2, objects all normalised cocycles).

Second computation: on the total T of the cyclic fixture (arrows h in C_n; a 2-cell over theta
from h to h - eps*theta), every normalised 2-action table L (L(h, 0) = 0) is tested against the
vertical law L(h, t + t') = L(h, t) + L(h - eps*t, t') and the horizontal law
C(g', f') + L(g, t2) + L(f, t1) = L(gf, t2 + t1) + C(g, f), with C = c_a; each valid table is
rebuilt from its lift labels z(t) = -L(eps*t, t) by L(h, t) = -z(t) - c_a(h - eps*t, eps*t).

Third: H8-12e's mixed fixture, G = C2 x C2 written (g, x) = (base, fibre), coefficients C2:
all 2-cochains with c(p, 0) = c(0, p) = 0; cocycles; N(c) = c + delta b, b(g,x) = c((0,x),(g,0)).

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-13.py
"""
import itertools
import platform


class Fixture:
    def __init__(self, name, G1, mul1, m2, act, k, E1, E2, p, objects):
        self.name, self.G1, self.mul1, self.m2, self.act = name, G1, mul1, m2, act
        self.k, self.E1, self.E2, self.p, self.objects = k, E1, E2, p, objects

    # the central extension of C_k by C_p with cocycle d
    def ext_mul(self, d, x, y):
        return ((x[0] + y[0]) % self.k, (x[1] + y[1] + d[x[0]][y[0]]) % self.p)

    def build(self):
        k, p = self.k, self.p
        fibre = range(k)
        # sanity: every listed object is a normalised cocycle
        for d in self.objects:
            assert all(d[0][h] == 0 and d[h][0] == 0 for h in fibre)
            assert all((d[b][a] + d[c][(b + a) % k] - d[c][b] - d[(c + b) % k][a]) % p == 0
                       for a in fibre for b in fibre for c in fibre)
        # sanity: E is a strict 2-functor on the supplied tables
        for u in self.G1:
            for w in self.G1:
                for h in fibre:
                    assert self.E1(self.mul1(w, u), h) == self.E1(w, self.E1(u, h))
                for t in range(self.m2):
                    for s in range(self.m2):
                        assert self.E2(u, (t + s) % self.m2) == (self.E2(u, t) + self.E2(u, s)) % k
                        hc = (s + self.act(w, t)) % self.m2
                        assert self.E2(self.mul1(w, u), hc) == (self.E2(w, s) + self.E1(w, self.E2(u, t))) % k
        # 1-cells of U
        arrows = []
        for ci, c in enumerate(self.objects):
            for di, d in enumerate(self.objects):
                for u in self.G1:
                    for tail in itertools.product(range(p), repeat=k - 1):
                        b = (0,) + tail
                        if all((b[x] + b[h] - b[(x + h) % k] - c[x][h]
                                + d[self.E1(u, x)][self.E1(u, h)]) % p == 0 for x in fibre for h in fibre):
                            arrows.append((ci, di, u, b))
        self.arrows = arrows
        self.arrow_set = set(arrows)
        out_of = {}
        for F in arrows:
            out_of.setdefault(F[0], []).append(F)
        self.out_of = out_of
        # 2-cells of U: tau = (alpha, z) natural F => F' (tested on every lifted arrow)
        cells = []
        for F in arrows:
            ci, di, u, b = F
            d = self.objects[di]
            for F2 in arrows:
                if F2[:3] != F[:3]:
                    continue
                b2 = F2[3]
                for t in range(self.m2):
                    alpha = self.E2(u, t)
                    for z in range(p):
                        tau = (alpha, z)
                        ok = True
                        for f in fibre:
                            for y in range(p):
                                lhs = self.ext_mul(d, (self.E1(u, f), (y + b2[f]) % p), tau)
                                rhs = self.ext_mul(d, tau, (self.E1(u, f), (y + b[f]) % p))
                                if lhs != rhs:
                                    ok = False
                        if ok:
                            cells.append((F, F2, t, z))
        self.cells = cells
        self.cell_set = set(cells)
        from_arrow = {}
        for c in cells:
            from_arrow.setdefault(c[0], []).append(c)
        self.cells_from = from_arrow

    def comp1(self, L, F):
        """(w, L)(u, F) = (wu, LF), b_LF(h) = b_F(h) + b_L(E(u)h)."""
        assert L[0] == F[1]
        u, w = F[2], L[2]
        b = tuple((F[3][h] + L[3][self.E1(u, h)]) % self.p for h in range(self.k))
        return (F[0], L[1], self.mul1(w, u), b)

    def vcomp(self, tau2, tau):
        """tau : F => F', tau2 : F' => F''; component product in the target extension."""
        F, F1, t, z = tau
        _, F2, t2, z2 = tau2
        assert tau2[0] == F1
        d = self.objects[F[1]]
        u = F[2]
        a, lab = self.ext_mul(d, (self.E2(u, t2), z2), (self.E2(u, t), z))
        tt = (t + t2) % self.m2
        assert a == self.E2(u, tt)
        return (F, F2, tt, lab)

    def hcomp(self, sigma, tau):
        """sigma : L => L' after tau : F => F'; (sigma * tau) = sigma . L(tau)."""
        F, F1, t, z = tau
        L, L1, s, y = sigma
        assert L[0] == F[1]
        u, w = F[2], L[2]
        e = self.objects[L[1]]
        alpha, beta = self.E2(u, t), self.E2(w, s)
        Ltau = (self.E1(w, alpha), (z + L[3][alpha]) % self.p)
        comp = self.ext_mul(e, (beta, y), Ltau)
        # the other expression L'(tau) . sigma must agree (naturality of sigma at tau)
        L1tau = (self.E1(w, alpha), (z + L1[3][alpha]) % self.p)
        assert comp == self.ext_mul(e, L1tau, (beta, y)), 'interchange of whiskerings'
        tt = (s + self.act(w, t)) % self.m2
        assert comp[0] == self.E2(self.mul1(w, u), tt)
        return (self.comp1(L, F), self.comp1(L1, F1), tt, comp[1])

    # ---- evaluation on S ----
    def Ce(self, g, f):
        (F, h), (L, x) = f, g
        w = L[2]
        return (L[3][h] + self.objects[L[1]][x][self.E1(w, h)]) % self.p

    def s_comp(self, g, f):
        (F, h), (L, x) = f, g
        return (self.comp1(L, F), (x + self.E1(L[2], h)) % self.k)

    def s_target(self, f, tau):
        F, h = f
        assert tau[0] == F
        alpha = self.E2(F[2], tau[2])
        return (tau[1], (h - alpha) % self.k)

    def e_cell(self, f, tau):
        F, h = f
        alpha = self.E2(F[2], tau[2])
        h2 = (h - alpha) % self.k
        return (-tau[3] - self.objects[F[1]][h2][alpha]) % self.p

    def run(self, out):
        self.build()
        p = self.p
        out.append(f"## {self.name}")
        out.append(f"U: objects {len(self.objects)}; 1-cells {len(self.arrows)}; 2-cells {len(self.cells)}")
        # isomorphism classes of objects of U
        cls = list(range(len(self.objects)))
        for F in self.arrows:
            a, b = cls[F[0]], cls[F[1]]
            if a != b:
                cls = [a if x == b else x for x in cls]
        out.append(f"   isomorphism classes of objects of U: {len(set(cls))}; "
                   f"1-cells composable-closed: {all(self.comp1(L, F) in self.arrow_set for F in self.arrows for L in self.out_of.get(F[1], []))}")
        # closure
        nv = nh = 0
        vfail = hfail = 0
        for tau in self.cells:
            for tau2 in self.cells_from.get(tau[1], []):
                nv += 1
                if self.vcomp(tau2, tau) not in self.cell_set:
                    vfail += 1
            for L in self.out_of.get(tau[0][1], []):
                for sigma in self.cells_from.get(L, []):
                    nh += 1
                    if self.hcomp(sigma, tau) not in self.cell_set:
                        hfail += 1
        out.append(f"vertical closure checks {nv} (failures {vfail}); horizontal closure checks {nh} (failures {hfail})")
        # evaluation
        S = [(F, h) for F in self.arrows for h in range(self.k)]
        ev = eh = ea = 0
        evf = ehf = eaf = 0
        for f in S:
            F, h = f
            for tau in self.cells_from.get(F, []):
                f1 = self.s_target(f, tau)
                for tau2 in self.cells_from.get(tau[1], []):
                    ev += 1
                    comp = self.vcomp(tau2, tau)
                    assert self.s_target(f, comp) == self.s_target(f1, tau2)
                    if self.e_cell(f, comp) != (self.e_cell(f, tau) + self.e_cell(f1, tau2)) % p:
                        evf += 1
            for L in self.out_of.get(F[1], []):
                for x in range(self.k):
                    g = (L, x)
                    gf = self.s_comp(g, f)
                    for tau in self.cells_from.get(F, []):
                        f1 = self.s_target(f, tau)
                        for sigma in self.cells_from.get(L, []):
                            g1 = self.s_target(g, sigma)
                            eh += 1
                            comp = self.hcomp(sigma, tau)
                            assert self.s_target(gf, comp) == self.s_comp(g1, f1), 'target of the composite cell'
                            lhs = (self.Ce(g1, f1) + self.e_cell(g, sigma) + self.e_cell(f, tau)) % p
                            rhs = (self.e_cell(gf, comp) + self.Ce(g, f)) % p
                            if lhs != rhs:
                                ehf += 1
                    for L2 in self.out_of.get(L[1], []):
                        for x2 in range(self.k):
                            m = (L2, x2)
                            ea += 1
                            lhs = (self.Ce(g, f) + self.Ce(m, gf)) % p
                            rhs = (self.Ce(m, g) + self.Ce(self.s_comp(m, g), f)) % p
                            if lhs != rhs:
                                eaf += 1
        out.append(f"S: objects {len(self.objects)}; 1-cells {len(S)}; "
                   f"2-cells {sum(len(self.cells_from.get(F, [])) for F, _ in S)}")
        out.append(f"evaluation checks: vertical {ev} (failures {evf}); horizontal {eh} (failures {ehf}); "
                   f"associativity {ea} (failures {eaf})")
        # normal units of e
        units = all(self.Ce(g, f) == 0 for f in S for g in [(L, x) for L in self.out_of.get(f[0][1], []) for x in range(self.k)]
                    if (f[0][3] == (0,) * self.k and f[0][2] == self.G1[0] and f[0][0] == f[0][1] and f[1] == 0)
                    or (g[0][3] == (0,) * self.k and g[0][2] == self.G1[0] and g[0][0] == g[0][1] and g[1] == 0))
        out.append(f"C_e vanishes when either arrow is an identity: {units}")
        out.append("")
        return dict(objects=len(self.objects), arrows=len(self.arrows), cells=len(self.cells),
                    vclos=nv, hclos=nh, ev=ev, eh=eh, ea=ea,
                    failures=vfail + hfail + evf + ehf + eaf)


def carry(n, a):
    return [[(a * ((x + h) // n)) % n for h in range(n)] for x in range(n)]


def cyclic_fixture(n, eps):
    return Fixture(f"cyclic fixture (n, eps) = ({n}, {eps}): V = B^2 C_{n}, fibre BC_{n}, E(theta) = {eps}*theta, M = C_{n}, carry cocycles",
                   ['e'], lambda w, u: 'e', n, lambda w, t: t, n,
                   lambda u, h: h, lambda u, t: (eps * t) % n, n, [carry(n, a) for a in range(n)])


def normalised_cocycles(k, p):
    out = []
    cells = [(x, h) for x in range(1, k) for h in range(1, k)]
    for vals in itertools.product(range(p), repeat=len(cells)):
        d = [[0] * k for _ in range(k)]
        for (x, h), v in zip(cells, vals):
            d[x][h] = v
        if all((d[b][a] + d[c][(b + a) % k] - d[c][b] - d[(c + b) % k][a]) % p == 0
               for a in range(k) for b in range(k) for c in range(k)):
            out.append(d)
    return out, p ** len(cells)


def twisted_fixture():
    objs, ncand = normalised_cocycles(3, 2)
    sign = {'e': 1, 's': -1}
    F = Fixture("twisted fixture: 1-cells C2 acting by inversion on the 2-cells C3 (horizontal law gamma + (-1)^w alpha), "
                "fibre BC3 with 1-action inversion and 2-action the identity label, M = C2, all normalised cocycles",
                ['e', 's'], lambda w, u: 'e' if w == u else 's', 3, lambda w, t: (sign[w] * t) % 3, 3,
                lambda u, h: (sign[u] * h) % 3, lambda u, t: t % 3, 2, objs)
    return F, ncand


def two_action_tables(n, eps, out):
    """Second computation: all normalised 2-action tables on the total T, for each carry cocycle."""
    counts, cand, recon_ok, hom_ok, classes = [], None, True, True, []
    for a in range(n):
        C = carry(n, a)
        keys = [(h, t) for h in range(n) for t in range(1, n)]
        cand = n ** len(keys)
        valid = []
        for vals in itertools.product(range(n), repeat=len(keys)):
            L = {(h, 0): 0 for h in range(n)}
            L.update(zip(keys, vals))
            ok = all(L[(h, (t + t2) % n)] == (L[(h, t)] + L[((h - eps * t) % n, t2)]) % n
                     for h in range(n) for t in range(n) for t2 in range(n))
            if ok:
                for f in range(n):
                    for g in range(n):
                        for t1 in range(n):
                            for t2 in range(n):
                                f1, g1 = (f - eps * t1) % n, (g - eps * t2) % n
                                lhs = (C[g1][f1] + L[(g, t2)] + L[(f, t1)]) % n
                                rhs = (L[((g + f) % n, (t2 + t1) % n)] + C[g][f]) % n
                                if lhs != rhs:
                                    ok = False
            if ok:
                valid.append(L)
        counts.append(len(valid))
        # reconstruction from lift labels, and comparison with homomorphisms C_n -> E_a over eps
        def mul(x, y):
            return ((x[0] + y[0]) % n, (x[1] + y[1] + C[x[0]][y[0]]) % n)
        homs = set()
        for z in itertools.product(range(n), repeat=n):
            f = lambda t: ((eps * t) % n, z[t])
            if all(mul(f(s), f(t)) == f((s + t) % n) for s in range(n) for t in range(n)):
                homs.add(z)
        zs = set()
        for L in valid:
            z = tuple((-L[((eps * t) % n, t)]) % n for t in range(n))
            zs.add(z)
            for h in range(n):
                for t in range(n):
                    if L[(h, t)] != (-z[t] - C[(h - eps * t) % n][(eps * t) % n]) % n:
                        recon_ok = False
        if zs != homs or len(zs) != len(valid):
            hom_ok = False
        # classes under icons that fix the compositor: phi a homomorphism C_n -> C_n,
        # L'(h, t) = L(h, t) + phi(h - eps*t) - phi(h)
        seen, ncls = set(), 0
        for L in valid:
            key = tuple(sorted(L.items()))
            if key in seen:
                continue
            ncls += 1
            for r in range(n):
                L2 = {(h, t): (L[(h, t)] + r * ((h - eps * t) % n) - r * h) % n for (h, t) in L}
                seen.add(tuple(sorted(L2.items())))
        classes.append(ncls)
    out.append(f"(n, eps) = ({n}, {eps}): candidates per cocycle {cand}; valid 2-action tables per a = 0..{n - 1}: {counts}; "
               f"each rebuilt from its lift labels: {recon_ok}; lift-label tables = homomorphisms C_{n} -> E_a over eps: {hom_ok}; "
               f"classes under compositor-fixing icons per a: {classes}")
    return cand, counts, recon_ok and hom_ok


def mixed_fixture(out):
    """H8-12e: normalised 2-cochains on C2 x C2 with values in C2."""
    G = [(g, x) for g in range(2) for x in range(2)]
    add = lambda p, q: ((p[0] + q[0]) % 2, (p[1] + q[1]) % 2)
    nz = [p for p in G if p != (0, 0)]
    keys = [(p, q) for p in nz for q in nz]
    cocycles = []
    for vals in itertools.product(range(2), repeat=len(keys)):
        c = {(p, q): 0 for p in G for q in G}
        c.update(zip(keys, vals))
        if all((c[(k, h)] + c[(l, add(k, h))] - c[(l, k)] - c[(add(l, k), h)]) % 2 == 0
               for h in G for k in G for l in G):
            cocycles.append(c)

    def normalise(c):
        b = {(g, x): c[((0, x), (g, 0))] for (g, x) in G}
        return {(p, q): (c[(p, q)] + b[p] + b[q] + b[add(p, q)]) % 2 for p in G for q in G}

    forms = {}
    idem = True
    shape = True
    for c in cocycles:
        cn = normalise(c)
        if normalise(cn) != cn:
            idem = False
        a, m, t = cn[((0, 1), (0, 1))], cn[((1, 0), (0, 1))], cn[((1, 0), (1, 0))]
        if any(cn[((g, x), (h, y))] != (a * x * y + m * g * y + t * g * h) % 2 for (g, x) in G for (h, y) in G):
            shape = False
        forms.setdefault(tuple(sorted(cn.items())), []).append(c)
    sizes = sorted(len(v) for v in forms.values())
    out.append(f"H8-12 mixed fixture: normalised-unit cochain candidates {2 ** len(keys)}; cocycles {len(cocycles)}; "
               f"factorization-normal forms {len(forms)}; cocycles per normal form {sizes}; N idempotent: {idem}; "
               f"every normal form is a*x*y + m*g*y + t*g*h: {shape}")
    return 2 ** len(keys), len(cocycles), len(forms)


def main():
    out = [f"Python {platform.python_version()}", ""]
    res = {}
    for n, eps in ((2, 0), (2, 1), (3, 0), (3, 1)):
        res[(n, eps)] = cyclic_fixture(n, eps).run(out)
    out.append("## The carry cocycles as a frame (H8-13d: \"one per cohomology class\")")
    frame_ok = True
    for n in (2, 3):
        Z, ncand = normalised_cocycles(n, n)
        cobs = set()
        for tail in itertools.product(range(n), repeat=n - 1):
            b = (0,) + tail
            cobs.add(tuple(tuple((b[x] + b[h] - b[(x + h) % n]) % n for h in range(n)) for x in range(n)))
        key = lambda d: tuple(tuple(r) for r in d)
        classes = {}
        for d in Z:
            rep = min(tuple(tuple((d[x][h] + c[x][h]) % n for h in range(n)) for x in range(n)) for c in cobs)
            classes.setdefault(rep, []).append(key(d))
        carries = [key(carry(n, a)) for a in range(n)]
        one_each = all(sum(1 for c in carries if c in members) == 1 for members in classes.values())
        frame_ok = frame_ok and one_each and len(classes) == n
        out.append(f"n = {n}: normalised 2-cochains {ncand}; cocycles {len(Z)}; coboundaries {len(cobs)}; classes {len(classes)}; "
                   f"each class contains exactly one carry cocycle: {one_each}")
    out.append("")
    out.append("## Second computation: normalised 2-action tables on the total T")
    tables = {}
    for n, eps in ((2, 0), (2, 1), (3, 0), (3, 1)):
        tables[(n, eps)] = two_action_tables(n, eps, out)
    out.append("")
    out.append("## Third computation")
    mixed = mixed_fixture(out)
    out.append("")
    tw, ncand = twisted_fixture()
    out.append(f"twisted fixture: normalised 2-cochain candidates on C3 with values in C2: {ncand}; cocycles {len(tw.objects)}")
    res['tw'] = tw.run(out)

    out.append("## Comparison with H8-13 as posted")
    rep = []
    for n, eps in ((2, 0), (2, 1), (3, 0), (3, 1)):
        r = res[(n, eps)]
        rep.append((f"({n},{eps}) U objects/arrows/cells", [n, n ** 2, n ** 4], [r['objects'], r['arrows'], r['cells']]))
    c2 = dict(vclos=64, hclos=128, ev=128, eh=512, ea=128)
    c3 = dict(vclos=729, hclos=2187, ev=2187, eh=19683, ea=2187)
    for n, eps in ((2, 0), (2, 1), (3, 0), (3, 1)):
        want = c2 if n == 2 else c3
        r = res[(n, eps)]
        rep.append((f"({n},{eps}) closure v/h, evaluation v/h, associativity",
                    [want[x] for x in ('vclos', 'hclos', 'ev', 'eh', 'ea')],
                    [r[x] for x in ('vclos', 'hclos', 'ev', 'eh', 'ea')]))
        rep.append((f"({n},{eps}) all assertions passed", 0, r['failures']))
    rep.append(("carry cocycles: one per cohomology class (n = 2, 3)", True, frame_ok))
    rep.append(("2-action candidates per C2 cocycle", 4, tables[(2, 0)][0]))
    rep.append(("2-action candidates per C3 cocycle", 729, tables[(3, 0)][0]))
    rep.append(("valid 2-action counts (2,0)", [2, 2], tables[(2, 0)][1]))
    rep.append(("valid 2-action counts (2,1)", [2, 0], tables[(2, 1)][1]))
    rep.append(("valid 2-action counts (3,0)", [3, 3, 3], tables[(3, 0)][1]))
    rep.append(("valid 2-action counts (3,1)", [3, 0, 0], tables[(3, 1)][1]))
    rep.append(("each valid table reconstructed from lift labels", True, all(tables[k][2] for k in tables)))
    rep.append(("H8-12 mixed fixture candidates/valid/normal forms", [512, 16, 8], list(mixed)))
    r = res['tw']
    rep.append(("twisted: cocycles, U arrows, U cells", [4, 32, 192], [r['objects'], r['arrows'], r['cells']]))
    rep.append(("twisted: closure v/h", [1152, 9216], [r['vclos'], r['hclos']]))
    rep.append(("twisted: evaluation v/h", [3456, 82944], [r['ev'], r['eh']]))
    rep.append(("twisted: evaluation associativity", 55296, r['ea']))
    rep.append(("twisted: all assertions passed", 0, r['failures']))
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
