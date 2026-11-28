"""e4 (gate E8, GC's obstruction (Q)): associativity for partial candidates without a dead object.

GC (R13, C5 (Q)): without a dead object, associativity breaks for non-exhaustive candidates.  Claim:
the break comes only from an empty intermediate composite, which R00's freezing turns into frozen
stars; under Ex0 the empty constellation absorbs and composition is associative on the nose.

(A) the minimal example f = [a |-> a], g = [b |-> b] : 2 -> 2, h = id_2, on both executors;
(B) random triples of R_c-shaped candidates (partial, non-determinate, empty) at 2 and 3, composed in
    GC's sliced execution (labelled bundles) on gcx0, with dangling cut rays concealed (Ex0_sl),
    frozen with pads exempt, or frozen under VH's pad sorting (DEAD, which then absorbs);
    for Ex0_sl the relation of each composite is checked against relational composition.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
import gcx0  # noqa: E402
from et import TWO, THREE, ONE, A_, B_, Vr  # noqa: E402
from e1_ra import candidates  # noqa: E402


def comp(g, f, A, B, C, mode):
    if f == gcx0.DEAD or g == gcx0.DEAD:
        return gcx0.DEAD
    R, _ = gcx0.compose0(g, f, et.g_sort(A), et.g_sort(B), et.g_sort(C), slice_=True,
                         dangling=mode, wire_on_empty=False)
    return R


def canon(R):
    return 'DEAD' if R == gcx0.DEAD else gcx0.canon_ps(R)


def rel(R):
    return gcx0.arrow_rel(R)


def relcomp(R1, R2):
    return frozenset((c, e) for (c, d) in R1 for (d2, e) in R2 if d == d2)


def main():
    print('== (A) the minimal example ==')
    f = et.arrow([(A_, A_)])
    g = et.arrow([(B_, B_)])
    h = et.ident(TWO)
    for mode in ('conceal', 'freeze'):
        gf, _ = et.compose(g, f, TWO, TWO, TWO, mode=mode)
        hgf, _ = et.compose(h, et.unlabel(gf), TWO, TWO, TWO, mode=mode)
        hg, _ = et.compose(h, g, TWO, TWO, TWO, mode=mode)
        hg_f, _ = et.compose(et.unlabel(hg), f, TWO, TWO, TWO, mode=mode)
        TY = {'p': TWO, 'q': TWO}
        sep = [T for T, _ in et.observers(TWO, TWO)
               if et.p_vta(et.unlabel(hgf), T, TY, pads_r00=False) != et.p_vta(et.unlabel(hg_f), T, TY, pads_r00=False)]
        print('  [mine, %s] g o f = %s; h o (g o f) = %s; (h o g) o f = %s; ~ps equal: %s; separating tests '
              '(pads exempt): %d' % (mode, et.vta.cstr(et.unlabel(gf)), et.vta.cstr(et.unlabel(hgf)),
                                     et.vta.cstr(et.unlabel(hg_f)), et.canon_ps(hgf) == et.canon_ps(hg_f), len(sep)))
    fg_, gg_, hg_ = et.to_gcx(f), et.to_gcx(g), et.to_gcx(h)
    for mode in ('conceal', 'freeze', 'dead'):
        l_ = comp(hg_, comp(gg_, fg_, TWO, TWO, TWO, mode), TWO, TWO, TWO, mode)
        r_ = comp(comp(hg_, gg_, TWO, TWO, TWO, mode), fg_, TWO, TWO, TWO, mode)
        print('  [gcx0, %s] h o (g o f) = %s; (h o g) o f = %s; ~ps equal: %s'
              % (mode, l_ if l_ == gcx0.DEAD else gcx0.cstr(l_), r_ if r_ == gcx0.DEAD else gcx0.cstr(r_),
                 canon(l_) == canon(r_)))

    print('== (B) random triples in the sliced regime ==')
    rng = et.rng(7)
    for A, B, C, D in [(TWO, TWO, TWO, TWO), (TWO, THREE, TWO, TWO), (ONE, TWO, TWO, ONE), (THREE, TWO, THREE, TWO)]:
        pools = {}
        for X, Y in [(A, B), (B, C), (C, D)]:
            pools[(X, Y)] = [et.to_gcx(c) for c in candidates(X, Y, 2)]
        stats = {m: dict(triples=0, assoc_fail=0, fail_with_empty_mid=0, fail_without_empty_mid=0, rel_fail=0,
                         empty_mid=0) for m in ('conceal', 'freeze', 'dead')}
        for _ in range(300):
            f = rng.choice(pools[(A, B)])
            g = rng.choice(pools[(B, C)])
            h = rng.choice(pools[(C, D)])
            for mode in ('conceal', 'freeze', 'dead'):
                s = stats[mode]
                gf = comp(g, f, A, B, C, mode)
                hg = comp(h, g, B, C, D, mode)
                l_ = comp(h, gf, A, C, D, mode)
                r_ = comp(hg, f, A, B, D, mode)
                s['triples'] += 1
                empty_mid = (gf == [] or hg == [])
                s['empty_mid'] += empty_mid
                if canon(l_) != canon(r_):
                    s['assoc_fail'] += 1
                    s['fail_with_empty_mid' if empty_mid else 'fail_without_empty_mid'] += 1
                if mode == 'conceal':
                    want = relcomp(relcomp(rel(f), rel(g)), rel(h))
                    if rel(l_) != want or rel(r_) != want:
                        s['rel_fail'] += 1
        print('  %s -> %s -> %s -> %s:' % tuple(et.sname(t) for t in (A, B, C, D)))
        for mode in ('conceal', 'freeze', 'dead'):
            print('    %-8s %s' % (mode, stats[mode]))


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
