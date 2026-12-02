"""Blind reproduction of H8-15's finite computations (issue #58, comment 7342327667).

Every count is derived afresh, by brute force, from two independent systems on the fixtures
that H8-15d describes:
- the local system: H8-15b's seven stated laws, over all well-typed indices;
- the total system: H8-13b's generic evaluation, composed with the name's compositor, checked
  against the laws of a normal pseudofunctor on the total 2-groupoid.
The script never reads H8-15d's reported numbers. They appear only in the final comparison
table, as quoted text.

Usage: python3 -I reproduce.py
"""
import itertools
import platform

P = 3  # M = C3, written additively mod 3


class Lin:
    """An affine form over Z/3: {coordinate: coefficient} plus a constant."""
    __slots__ = ("c", "k")

    def __init__(self, c=None, k=0):
        self.c = {} if c is None else {n: v % P for n, v in c.items() if v % P}
        self.k = k % P

    @staticmethod
    def var(name):
        return Lin({name: 1})

    def __add__(self, o):
        c = dict(self.c)
        for n, v in o.c.items():
            c[n] = c.get(n, 0) + v
        return Lin(c, self.k + o.k)

    def __neg__(self):
        return Lin({n: -v for n, v in self.c.items()}, -self.k)

    def __sub__(self, o):
        return self + (-o)

    def zero(self):
        return not self.c and self.k == 0

    def key(self):
        return (tuple(sorted(self.c.items())), self.k)


ZERO = Lin()


class Groupoid:
    def __init__(self, objects, arrows, src, tgt, ident, comp, inv):
        self.objects, self.arrows = objects, arrows
        self.src, self.tgt, self.ident, self.comp, self.inv = src, tgt, ident, comp, inv

    def is_id(self, h):
        return self.src(h) == self.tgt(h) and h == self.ident(self.src(h))

    def composable(self, k, h):  # k after h
        return self.src(k) == self.tgt(h)


def pair_groupoid(objs):
    return Groupoid(list(objs), [(x, y) for x in objs for y in objs],
                    lambda h: h[0], lambda h: h[1], lambda x: (x, x),
                    lambda k, h: (h[0], k[1]), lambda h: (h[1], h[0]))


def cyclic_groupoid(n):
    return Groupoid(['*'], list(range(n)), lambda h: '*', lambda h: '*', lambda x: 0,
                    lambda k, h: (k + h) % n, lambda h: (-h) % n)


class Setup:
    """A one-object strict 2-groupoid Γ: 1-cells `cells1` with composition `comp1(w, u)` = w
    after u, and C3 of 2-automorphisms (u, θ) at each 1-cell, both compositions by addition
    ("horizontal additive"); a strict E : Γ → FinGpd with fibre A, functors E_obj / E_arr and
    2-cell components E_alpha((u, θ), a) : E(u)a → E(u)a. `z_thetas`: the θ whose z_θ are
    record coordinates; θ = 2, when not a coordinate, is derived by the vertical law from
    (u, 1) after (u, 1), as H8-15d says ("other z determined by vertical additive law")."""

    def __init__(self, name, A, cells1, comp1, unit1, E_obj, E_arr, E_alpha, z_thetas):
        self.name, self.A, self.cells1, self.comp1, self.unit1 = name, A, cells1, comp1, unit1
        self.E_obj, self.E_arr, self.E_alpha, self.z_thetas = E_obj, E_arr, E_alpha, z_thetas

    def cells2(self):
        return [(u, th) for u in self.cells1 for th in range(P)]

    # record accessors (H8-15b's normalisation: c(id,h)=c(k,id)=0, b_id=0, b_u(id)=0, z_id=0,
    # t(id,u)=t(w,id)=0)
    def c(self, k, h):
        assert self.A.composable(k, h), (k, h)
        if self.A.is_id(k) or self.A.is_id(h):
            return ZERO
        return Lin.var(('c', k, h))

    def b(self, u, h):
        if u == self.unit1 or self.A.is_id(h):
            return ZERO
        return Lin.var(('b', u, h))

    def t(self, w, u, a):
        if w == self.unit1 or u == self.unit1:
            return ZERO
        return Lin.var(('t', w, u, a))

    def z(self, cell, a):
        u, th = cell
        if th == 0:
            return ZERO
        if th in self.z_thetas:
            return Lin.var(('z', u, th, a))
        assert th == 2 and 1 in self.z_thetas
        one = (u, 1)
        return self.z(one, a) + self.z(one, a) + self.c(self.E_alpha(one, a), self.E_alpha(one, a))

    def coordinates(self):
        A, out = self.A, []
        for k in A.arrows:
            for h in A.arrows:
                if A.composable(k, h) and not A.is_id(k) and not A.is_id(h):
                    out.append(('c', k, h))
        for u in self.cells1:
            if u != self.unit1:
                out += [('b', u, h) for h in A.arrows if not A.is_id(h)]
        for w in self.cells1:
            for u in self.cells1:
                if w != self.unit1 and u != self.unit1:
                    out += [('t', w, u, a) for a in A.objects]
        for u in self.cells1:
            for th in sorted(self.z_thetas):
                out += [('z', u, th, a) for a in A.objects]
        return out

    # ---- the local system: H8-15b's laws, every well-typed index ----
    def local_laws(self):
        A, E_obj, E_arr, al = self.A, self.E_obj, self.E_arr, self.E_alpha
        laws = []
        for h in A.arrows:  # c(k,h)+c(l,kh)=c(l,k)+c(lk,h)
            for k in A.arrows:
                for l in A.arrows:
                    if A.composable(k, h) and A.composable(l, k):
                        kh, lk = A.comp(k, h), A.comp(l, k)
                        laws.append(('cocycle', self.c(k, h) + self.c(l, kh)
                                     - self.c(l, k) - self.c(lk, h)))
        for u in self.cells1:  # b_u(k)+b_u(h)−b_u(kh)=c_x(k,h)−c_y(Au k,Au h)
            for h in A.arrows:
                for k in A.arrows:
                    if A.composable(k, h):
                        laws.append(('functor', self.b(u, k) + self.b(u, h) - self.b(u, A.comp(k, h))
                                     - (self.c(k, h) - self.c(E_arr(u, k), E_arr(u, h)))))
        for th in self.cells2():  # θ:u⇒u'; b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c(α_b,Au h)−c(Au' h,α_a)
            u = u2 = th[0]
            for h in A.arrows:
                a, bb = A.src(h), A.tgt(h)
                rhs = (self.z(th, bb) - self.z(th, a) + self.c(al(th, bb), E_arr(u, h))
                       - self.c(E_arr(u2, h), al(th, a)))
                laws.append(('naturality', self.b(u2, h) - self.b(u, h) - rhs))
        for th in self.cells2():  # z_(η∘θ)(a)=zθ(a)+zη(a)+c((Aη)_a,α_a), η:u'⇒u''
            for eta in self.cells2():
                if eta[0] != th[0]:
                    continue
                comp = (th[0], (eta[1] + th[1]) % P)
                for a in A.objects:
                    laws.append(('vertical', self.z(comp, a) - (self.z(th, a) + self.z(eta, a)
                                 + self.c(al(eta, a), al(th, a)))))
        for w in self.cells1:  # b_wu(h)−b_u(h)−b_w(Au h)=t(w,u,a)−t(w,u,b), h:a→b
            for u in self.cells1:
                for h in A.arrows:
                    a, bb = A.src(h), A.tgt(h)
                    laws.append(('compositor', self.b(self.comp1(w, u), h) - self.b(u, h)
                                 - self.b(w, E_arr(u, h)) - (self.t(w, u, a) - self.t(w, u, bb))))
        for v in self.cells1:  # t(w,u,a)+t(v,wu,a)=t(v,w,Au a)+t(vw,u,a)
            for w in self.cells1:
                for u in self.cells1:
                    for a in A.objects:
                        laws.append(('associativity', self.t(w, u, a) + self.t(v, self.comp1(w, u), a)
                                     - self.t(v, w, E_obj(u, a)) - self.t(self.comp1(v, w), u, a)))
        for eta in self.cells2():  # horizontal: H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)
            for th in self.cells2():
                w, u = eta[0], th[0]
                w2, u2 = w, u
                hc = (self.comp1(w, u), (eta[1] + th[1]) % P)
                for a in A.objects:
                    alpha_a = al(th, a)                       # E(u)a → E(u')a
                    beta = al(eta, E_obj(u2, a))              # E(w)E(u')a → E(w')E(u')a
                    H = (self.z(eta, E_obj(u2, a)) + self.z(th, a) + self.b(w, alpha_a)
                         + self.c(beta, E_arr(w, alpha_a)))
                    laws.append(('horizontal', H - self.t(w2, u2, a) - (self.z(hc, a) - self.t(w, u, a))))
        return laws

    # ---- the total system: H8-13b's generic evaluation, composed with the name ----
    def total_arrows(self):
        A = self.A
        return [(x, u, h) for x in A.objects for u in self.cells1 for h in A.arrows
                if A.src(h) == self.E_obj(u, x)]

    def t_comp(self, g, f):
        (x, u, h), (y, w, k) = f, g
        assert y == self.A.tgt(h)
        return (x, self.comp1(w, u), self.A.comp(k, self.E_arr(w, h)))

    def t_cell_target(self, f, th):
        """The 2-cell over θ = (u, θv) out of f = (x, u, h): its target (x, u, h') with h = h'α_x."""
        x, u, h = f
        assert th[0] == u
        return (x, u, self.A.comp(h, self.A.inv(self.E_alpha(th, x))))

    def C(self, g, f):
        """C_e(g,f) = b_w(h) + c(k, E(w)h) (H8-13b), plus e of the name's compositor cell
        κ = (id, −t) at the source x: e = −(−t(w,u,x)) − c(·, id) = t(w,u,x)."""
        (x, u, h), (y, w, k) = f, g
        return self.b(w, h) + self.c(k, self.E_arr(w, h)) + self.t(w, u, x)

    def L(self, f, th):
        """e(θtot) = −z_a − c(k, α_a) (H8-13b), τ_a = (α_a, zθ(a)), k the target's fibre arrow."""
        x = f[0]
        tgt = self.t_cell_target(f, th)
        return -self.z(th, x) - self.c(tgt[2], self.E_alpha(th, x))

    def total_laws(self):
        A, arrows, laws = self.A, self.total_arrows(), []
        out = {}
        for f in arrows:
            out.setdefault(f[0], []).append(f)
        tgt_obj = lambda f: A.tgt(f[2])
        for f in arrows:  # P1: C(g,f)+C(m,gf)=C(m,g)+C(mg,f)
            for g in out[tgt_obj(f)]:
                for m in out[tgt_obj(g)]:
                    laws.append(('P1 compositor cocycle', self.C(g, f) + self.C(m, self.t_comp(g, f))
                                 - self.C(m, g) - self.C(self.t_comp(m, g), f)))
        for f in arrows:  # P2: L(η∘θ at f) = L(θ at f) + L(η at f')
            for th in [c for c in self.cells2() if c[0] == f[1]]:
                f2 = self.t_cell_target(f, th)
                for eta in [c for c in self.cells2() if c[0] == f2[1]]:
                    comp = (th[0], (eta[1] + th[1]) % P)
                    assert self.t_cell_target(f2, eta) == self.t_cell_target(f, comp)
                    laws.append(('P2 vertical', self.L(f, comp) - self.L(f, th) - self.L(f2, eta)))
        for f in arrows:  # P3: C(g',f')+L(η at g)+L(θ at f) = L(η*θ at gf)+C(g,f)
            for g in out[tgt_obj(f)]:
                for th in [c for c in self.cells2() if c[0] == f[1]]:
                    for eta in [c for c in self.cells2() if c[0] == g[1]]:
                        f2, g2 = self.t_cell_target(f, th), self.t_cell_target(g, eta)
                        gf = self.t_comp(g, f)
                        hc = (self.comp1(g[1], f[1]), (eta[1] + th[1]) % P)
                        assert self.t_cell_target(gf, hc) == self.t_comp(g2, f2), 'interchange'
                        laws.append(('P3 horizontal', self.C(g2, f2) + self.L(g, eta) + self.L(f, th)
                                     - self.L(gf, hc) - self.C(g, f)))
        return laws


def family_counts(laws):
    counts = {}
    for fam, _ in laws:
        counts[fam] = counts.get(fam, 0) + 1
    return counts


def compile_forms(laws, coords):
    """Distinct nontrivial forms, as (index tuple, coefficient tuple, constant)."""
    idx = {n: i for i, n in enumerate(coords)}
    seen, forms = set(), []
    for _, form in laws:
        if form.zero():
            continue
        for n in form.c:
            assert n in idx, ('unknown coordinate', n)
        key = form.key()
        if key in seen:
            continue
        seen.add(key)
        items = sorted(form.c.items(), key=lambda kv: idx[kv[0]])
        forms.append((tuple(idx[n] for n, _ in items), tuple(v for _, v in items), form.k))
    return forms


def holds(forms, r):
    for ix, cf, k in forms:
        s = k
        for i, v in zip(ix, cf):
            s += v * r[i]
        if s % P:
            return False
    return True


def admitted(forms, n, domain=P):
    return {r for r in itertools.product(range(domain), repeat=n) if holds(forms, r)}


def cylinders(forms):
    """One forbidden cylinder per violating assignment of each form's scope (H8-15a (ii))."""
    cyl = set()
    for ix, cf, k in forms:
        for vals in itertools.product(range(P), repeat=len(ix)):
            if (k + sum(v * x for v, x in zip(cf, vals))) % P:
                cyl.add(tuple(sorted(zip(ix, vals))))
    return cyl


def rejected(cyls, r):
    return any(all(r[i] == v for i, v in cyl) for cyl in cyls)


def report_system(S, out):
    coords = S.coordinates()
    loc, tot = S.local_laws(), S.total_laws()
    out.append(f"## {S.name}")
    out.append(f"record coordinates: {len(coords)}; candidates {P}^{len(coords)} = {P ** len(coords):,}")
    out.append(f"local laws (H8-15b), instances by family: {family_counts(loc)}; total {len(loc)}")
    out.append(f"total laws (H8-13b), instances by family: {family_counts(tot)}; total {len(tot)}")
    lf, tf = compile_forms(loc, coords), compile_forms(tot, coords)
    out.append(f"distinct nontrivial forms: local {len(lf)}, total {len(tf)}; "
               f"largest local scope {max((len(f[0]) for f in lf), default=0)}")
    la, ta = admitted(lf, len(coords)), admitted(tf, len(coords))
    out.append(f"admitted: local {len(la)}, total {len(ta)}; same set: {la == ta}")
    if la != ta:
        out.append(f"  local only: {len(la - ta)}, total only: {len(ta - la)}")
    return coords, lf, la


def fixture1(z_thetas=(1,)):
    A = pair_groupoid(['a', 'b'])
    swap = {'a': 'b', 'b': 'a'}
    E_obj = lambda u, x: x if u == 'e' else swap[x]
    E_arr = lambda u, h: h if u == 'e' else (swap[h[0]], swap[h[1]])
    E_alpha = lambda cell, x: A.ident(E_obj(cell[0], x))      # trivial 2-action
    comp1 = lambda w, u: 'e' if w == u else 's'                # C2
    name = ("Fixture 1: base 1-group C2 with C3 2-automorphisms at each 1-cell, fibre the pair "
            "groupoid on {a,b}, the swap acting, trivial 2-action, M = C3")
    if z_thetas != (1,):
        name += f" [variant: z_θ coordinates for θ in {list(z_thetas)}]"
    return Setup(name, A, ['e', 's'], comp1, 'e', E_obj, E_arr, E_alpha, set(z_thetas))


def fixture2():
    A = cyclic_groupoid(3)
    name = "Fixture 2: Γ = B²C3, A = BC3, E(θ) = θ, M = C3"
    return Setup(name, A, ['e'], lambda w, u: 'e', 'e', lambda u, x: x, lambda u, h: h,
                 lambda cell, x: cell[1], {1, 2})


def fixture1_restricted():
    S = fixture1()
    return Setup("Fixture 1 restricted along the trivial base 1-group (Δ: the 1-cell e, its C3 "
                 "2-cells)", S.A, ['e'], lambda w, u: 'e', 'e', S.E_obj, S.E_arr, S.E_alpha, {1})


def variable_endpoints(S, coords, valid, out):
    """q = b_u(h : a → d) with selectors u, a, d and output q (H8-15c, as H8-15d describes)."""
    A = S.A
    pos = {n: i for i, n in enumerate(coords)}
    cyl, n_reserve = set(), 4
    for u in S.cells1:
        for a in A.objects:
            for d in A.objects:
                h = (a, d)
                val = S.b(u, h)
                sel = (('u', u), ('a', a), ('d', d))
                if val.zero():
                    cyl |= {sel + (('q', q),) for q in range(P) if q != 0}
                else:
                    (name, coef), = val.c.items()
                    assert coef == 1
                    cyl |= {sel + (('q', q), (name, r)) for q in range(P) for r in range(P) if q != r}
    cands = ok = exact = 0
    for r in valid:
        for u in S.cells1:
            for a in A.objects:
                for d in A.objects:
                    val = S.b(u, (a, d))
                    want = 0 if val.zero() else r[pos[next(iter(val.c))]]
                    for q in range(P):
                        cands += 1
                        good = q == want
                        ok += good
                        env = {'u': u, 'a': a, 'd': d, 'q': q}
                        hit = any(all((env[k] if k in env else r[pos[k]]) == v for k, v in c) for c in cyl)
                        exact += (good == hit)  # a disagreement: a good case rejected, or a bad one not
    out.append("## Variable endpoints on Fixture 1 (selectors u, a, d; output q = b_u(h : a → d))")
    out.append(f"forbidden cylinders {len(cyl)} + reserve guards {n_reserve} (u, a, d, q)")
    out.append(f"candidates (admitted records × selectors × q): {cands:,}; admitted {ok:,}; "
               f"records where the cylinders disagree with the constraint: {exact}")


def restriction(S, coords, valid, out):
    D = fixture1_restricted()
    dcoords = D.coordinates()
    dforms = compile_forms(D.local_laws(), dcoords)
    dvalid = admitted(dforms, len(dcoords))
    pos = {n: i for i, n in enumerate(coords)}
    assert all(n in pos for n in dcoords)
    images = {}
    for r in valid:
        img = tuple(r[pos[n]] for n in dcoords)
        images.setdefault(img, 0)
        images[img] += 1
    out.append("## Restriction of Fixture 1 along the trivial base 1-group")
    out.append(f"Δ-coordinates {len(dcoords)}; valid Δ-records {len(dvalid)}; "
               f"images of valid Γ-records all valid: {set(images) <= dvalid}; "
               f"Δ-records hit {len(images)}; lifts per hit record {sorted(set(images.values()))}")


def rigidity(out):
    """H8-15a's rigidity: at a right-comb sum, a nonsingleton instance set contains the reserved
    (last) leaf; at a product of such sorts, a nonsingleton instance set has an instance with a
    reserved leaf in some coordinate. Checked by enumerating sorted patterns, variables shared."""
    def comb(n):  # n+1 unit leaves: ('sum', 'unit', comb(n-1)) ... ('unit',)
        return ('unit',) if n == 0 else ('sum', ('unit',), comb(n - 1))

    def values(s):
        if s == ('unit',):
            return ['*']
        if s[0] == 'sum':
            return [('inl', v) for v in values(s[1])] + [('inr', v) for v in values(s[2])]
        return [(x, y) for x in values(s[1]) for y in values(s[2])]

    def patterns(s, depth):
        out = [('var', s, 'x'), ('var', s, 'y')]
        if s == ('unit',):
            return out + ['*']
        if depth == 0:
            return out
        if s[0] == 'sum':
            out += [('inl', p) for p in patterns(s[1], depth - 1)]
            out += [('inr', p) for p in patterns(s[2], depth - 1)]
        else:
            out += [('pair', p, q) for p in patterns(s[1], depth - 1) for q in patterns(s[2], depth - 1)]
        return out

    def variables(p, acc):
        if p == '*':
            return acc
        if p[0] == 'var':
            acc.add((p[1], p[2]))
        elif p[0] in ('inl', 'inr'):
            variables(p[1], acc)
        else:
            variables(p[1], acc)
            variables(p[2], acc)
        return acc

    def inst(p, env):
        if p == '*':
            return '*'
        if p[0] == 'var':
            return env[(p[1], p[2])]
        if p[0] in ('inl', 'inr'):
            return (p[0], inst(p[1], env))
        return (inst(p[1], env), inst(p[2], env))

    def instances(p):
        vs = sorted(variables(p, set()), key=repr)
        return {inst(p, dict(zip(vs, choice))) for choice in itertools.product(*[values(s) for s, _ in vs])}

    def reserved_leaf(v, n):  # the last leaf of comb(n): inr^n(*)
        for _ in range(n):
            if not (isinstance(v, tuple) and v[0] == 'inr'):
                return False
            v = v[1]
        return v == '*'

    checked = failures = 0
    for n in (1, 2, 3):
        s = comb(n)
        for p in patterns(s, n + 1):
            I = instances(p)
            checked += 1
            if len(I) > 1 and not any(reserved_leaf(v, n) for v in I):
                failures += 1
    for n, m in ((1, 2), (2, 2), (2, 3)):
        s = ('prod', comb(n), comb(m))
        for p in patterns(s, max(n, m) + 2):
            I = instances(p)
            checked += 1
            if len(I) > 1 and not any(reserved_leaf(v[0], n) or reserved_leaf(v[1], m) for v in I):
                failures += 1
    out.append("## Rigidity (H8-15a), by enumerating sorted patterns with shared variables")
    out.append(f"patterns checked {checked:,}; nonsingleton instance sets with no reserved leaf: {failures}")


def main():
    out = [f"Python {platform.python_version()}", ""]
    S1 = fixture1()
    coords1, forms1, valid1 = report_system(S1, out)
    cyl = cylinders(forms1)
    disagree = sum(1 for r in itertools.product(range(P), repeat=len(coords1))
                   if (r in valid1) == rejected(cyl, r))
    out.append(f"compiled guards: {len(cyl)} distinct forbidden cylinders + {len(coords1)} reserve guards; "
               f"records where the cylinders disagree with the laws: {disagree}")
    out.append("")
    report_system(fixture1(z_thetas=(1, 2)), out)
    out.append("")
    variable_endpoints(S1, coords1, valid1, out)
    out.append("")
    restriction(S1, coords1, valid1, out)
    out.append("")
    report_system(fixture2(), out)
    out.append("")
    rigidity(out)
    print("\n".join(out))


if __name__ == "__main__":
    main()
