"""ET: an extension layer over GC's executor gcx.py (copied unchanged into ex/, sha256 bdc16fa2449f).

It overrides, by assignment into gcx's namespace (as TS did over vh.py), only what the sort 0 needs:
  * values('0') = [] (no closed value), and Z2: no variable of an uninhabited sort is typed;
  * in_T: a non-variable term is never in T_0; a variable is in T_s only if s is inhabited (Z2);
  * tname('0').
and it adds ex_sl0, a copy of gcx.ex_sl with one parameter `dangling`, the treatment of a ray left
at a cut site by a correct saturated diagram:
  * 'raise'   : GC's behaviour (refuse);
  * 'conceal' : ET's Ex0: the diagram is discarded (thesis v2 par. 56.6 / 49.44, at the cut sites);
  * 'freeze'  : R00's freezing with pads EXEMPT from sorting (a pad never links and is not at a
                site, so it is dropped from the star; a star made only of pads becomes the blank
                star, which counts like a pad-only star);
  * 'dead'    : R00's freezing with VH's pad sorting: a frozen case-typed payload is untyped, so the
                whole composite is untyped; returned as the marker DEAD.
gcx counts classes by ground relations (GC's Lemma I), exactly for Betti number <= 1.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ex'))
import gcx  # noqa: E402

ZERO = '0'
DEAD = 'DEAD'
_orig_values = gcx.values


def values(ty):
    if ty == ZERO:
        return []
    if ty == gcx.ONE:
        return _orig_values(ty)
    if ty in gcx._VALS:
        return gcx._VALS[ty]
    if ty[0] == '+':
        out = [gcx.inl(v) for v in values(ty[1])] + [gcx.inr(v) for v in values(ty[2])]
    else:
        out = [gcx.pair(u, v) for u in values(ty[1]) for v in values(ty[2])]
    gcx._VALS[ty] = out
    return out


def inhabited(ty):
    return len(values(ty)) > 0


def in_T(t, ty):
    if t[0] == 'v':
        return t[2] == ty and inhabited(ty)
    if ty == ZERO:
        return False
    if ty == gcx.ONE:
        return t == gcx.STAR
    if ty[0] == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], ty[1])
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], ty[2])
        return False
    if t[1] == 'pair' and len(t[2]) == 2:
        return in_T(t[2][0], ty[1]) and in_T(t[2][1], ty[2])
    return False


_orig_tname = gcx.tname


def tname(ty):
    if ty == ZERO:
        return '0'
    if ty == gcx.ONE:
        return '1'
    if ty == gcx.TWO:
        return '2'
    return '(%s%s%s)' % (tname(ty[1]), '+' if ty[0] == '+' else 'x', tname(ty[2]))


gcx.values = values
gcx.in_T = in_T
gcx.tname = tname

verdict = gcx.verdict
Union = gcx.Union
V = gcx.V
STAR = gcx.STAR
inl, inr, pair = gcx.inl, gcx.inr, gcx.pair
ONE, TWO, SUM, PRD = gcx.ONE, gcx.TWO, gcx.SUM, gcx.PRD
canon_ps = gcx.canon_ps
cstr = gcx.cstr
_fresh = itertools.count(10 ** 6)


def ex_sl0(parts, TY, cut_sites=(), keep_labels=True, dangling='raise'):
    """gcx.ex_sl with a treatment of dangling cut rays (see the module docstring).  Returns
    (sliced constellation or DEAD, info).  The skeleton of the cut union must be in U_c^nd with
    tree components, as in gcx.ex_sl."""
    U = gcx.Union(parts, TY)
    if not U.build():
        raise ValueError('cut union not in U_c^nd: ' + U.why)
    out = []
    info = {'components': 0, 'diagrams': 0, 'concealed': 0, 'frozen': 0}
    dead = False
    for vs, es in U.components():
        if len(es) - len(vs) + 1 != 0:
            raise ValueError('cyclic cut component: Ex_sl not computed here')
        info['components'] += 1
        alts = [U.vertices[v][0] for v in vs]
        results = []
        for choice in itertools.product(*alts):
            ch = dict(zip(vs, choice))
            eqs = []
            linked = set()
            for (v, p), (w, q) in es:
                tp = gcx._ray_at(U.stars[ch[v]][0], p)
                tq = gcx._ray_at(U.stars[ch[w]][0], q)
                eqs.append((gcx.rename(tp[2], v), gcx.rename(tq[2], w)))
                linked.add((v, p))
                linked.add((w, q))
            s = gcx.unify(eqs)
            if s is None:
                continue
            info['diagrams'] += 1
            st = []
            conceal = False
            for v in vs:
                rs, ports = gcx.canon_rays(U.stars[ch[v]][0])
                for r, p in zip(rs, ports):
                    if (v, p) in linked:
                        continue
                    if r[1] in cut_sites:
                        if dangling == 'raise':
                            raise ValueError('unlinked ray at a cut site (would be frozen)')
                        if dangling == 'conceal':
                            conceal = True
                            continue
                        info['frozen'] += 1
                        if dangling == 'dead':
                            dead = True
                        continue          # 'freeze': a pad exempt from sorting is inert; drop it
                    st.append((r[0], r[1], gcx.subst_full(gcx.rename(r[2], v), s)))
            if conceal:
                info['concealed'] += 1
                continue
            results.append(gcx.freshen(st))
        if not results:
            continue
        if keep_labels and len(results) >= 2:
            lab = 'y%d' % next(_fresh)
            out.extend((st, lab) for st in results)
        else:
            out.extend((st, None) for st in results)
    if dead:
        return DEAD, info
    return out, info


def compose0(g, f, A, B, C, slice_=True, dangling='conceal', wire_on_empty=True):
    """g o f for single-leaf f: A -> B and g: B -> C, both at sites {p, q}.  Wiring
    K = [+c(z), -d(z)] with z : B.  If B is uninhabited, Z2 forbids z; with wire_on_empty the wire
    is kept with z exempt from sorting (it is never typed-checked here: the union's typing check
    would reject it, so it is added after the check), otherwise the wiring is empty (S4)."""
    fr = gcx.relabel_sites(f, {'q': 'c'})
    gr = gcx.relabel_sites(g, {'p': 'd'})
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    if inhabited(B):
        z = V('z%d' % next(_fresh), B)
        K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    else:
        K = []
        if wire_on_empty:
            return _compose_empty_wire(fr, gr, TY, slice_, dangling)
    return ex_sl0([(fr, 'f'), (K, 'K'), (gr, 'g')], TY, cut_sites=('c', 'd'),
                  keep_labels=slice_, dangling=dangling)


def _compose_empty_wire(fr, gr, TY, slice_, dangling):
    """Cut on an uninhabited type with a wire whose variable is exempt from Z2: the wire has no
    partner (no typed ray exists at c or d), so it is its own component, with both rays dangling."""
    res, info = ex_sl0([(fr, 'f'), (gr, 'g')], TY, cut_sites=('c', 'd'), keep_labels=slice_,
                       dangling=dangling)
    if res == DEAD:
        return res, info
    if dangling == 'conceal':
        info['concealed'] += 1
        return res, info
    if dangling == 'dead':
        return DEAD, info
    return res + [((), None)], info     # 'freeze': [pad(z), pad(z)] is a pad-only star


def arrow_rel(f):
    out = set()
    for st, lab in f:
        rs, ports = gcx.canon_rays(st)
        assert ports == (('p', 1, 0), ('q', -1, 0)), ports
        out |= gcx.ground_instances(st)
    return frozenset(out)
