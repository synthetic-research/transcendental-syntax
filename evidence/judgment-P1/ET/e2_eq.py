"""e2 (gate E7): the equality.  =in (observers that present a closed input point) against =c (all
typed interface observers, approximated by a battery) and against closed-point graphs.

(A) R_c-shaped candidates (partial, empty and non-determinate ones included) at inhabited A:
    graph classes, =in classes (anchored sub-battery) and battery classes coincide.
(B) Members of |- 0^bot, B: every typed located constellation is a member (no sequent test); the
    battery separates many of them; =in identifies all.
(C) =in is strictly coarser than =c off the candidates: one blank star against two.
(D) Seiller's conduct-relative equivalence, transported literally (verdicts against the sequent's own
    tests), identifies all members of |- 2^bot, 2.
Executors: vta.py for every verdict; gcx0.py re-runs (A) and (C).  Battery: et.observers (points of A,
closed and not, with consumer families at q of at most 3 guards and 0-1 blank stars; consumer
families alone; output points; pads).  VB = 10.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
from et import ONE, ZERO, TWO, Sum, Prod, ray, values, terms, Vr, A_, B_  # noqa: E402
from e1_ra import candidates, sequent_tests  # noqa: E402


def partition(items, key):
    cl = {}
    for i, x in enumerate(items):
        cl.setdefault(key(x), []).append(i)
    return sorted(sorted(v) for v in cl.values())


def main():
    print('== (A) candidates at inhabited domains: graph = =in = battery ==')
    for A, B, mk in [(ONE, TWO, 3), (TWO, ONE, 3), (TWO, TWO, 2), (Sum(ONE, ZERO), TWO, 3),
                     (TWO, Sum(ONE, ZERO), 2), (Sum(TWO, ZERO), ONE, 2)]:
        TY = {'p': A, 'q': B}
        cs = candidates(A, B, mk)
        obs = et.observers(A, B)
        anch = [T for T, a in obs if a]
        for exe, fp in (('vta', et.p_vta), ('gcx0', et.p_gcx)):
            vec_all = [tuple(fp(f, T, TY) for T, _ in obs) for f in cs]
            vec_anc = [tuple(fp(f, T, TY) for T in anch) for f in cs]
            pg = partition(range(len(cs)), lambda i: et.graph(cs[i]))
            pa = partition(range(len(cs)), lambda i: vec_anc[i])
            pb = partition(range(len(cs)), lambda i: vec_all[i])
            print('  %-6s -> %-6s [%s]: %3d candidates (%d observers, %d anchored): classes graph %d, =in %d, '
                  'battery %d; graph==in %s, in==battery %s'
                  % (et.sname(A), et.sname(B), exe, len(cs), len(obs), len(anch), len(pg), len(pa), len(pb),
                     pg == pa, pa == pb))

    print('== (B) members of |- A^bot, B with A uninhabited (no sequent test: members = the universe) ==')
    import members0
    for A, B in [(ZERO, TWO), (ZERO, ONE), (ZERO, Sum(ONE, ZERO)), (Prod(ZERO, ONE), TWO)]:
        TY = {'p': A, 'q': B}
        fam = members0.family(B, A)
        mem, excl = members0.members0(B, A)
        seq = sequent_tests(A, B)
        obs = et.observers(A, B)
        anch = [T for T, a in obs if a]
        vec = [tuple(et.p_vta(f, T, TY) for T, _ in obs) for f in mem]
        nb = len(set(vec))
        ni = len({tuple(et.p_vta(f, T, TY) for T in anch) for f in mem})
        print('  A=%-6s B=%-6s: %2d typed located constellations sampled, %d sequent tests, %2d members '
              '(excluded: %s); battery classes among the members %2d; =in classes %d (%d anchored observers)'
              % (et.sname(A), et.sname(B), len(fam), len(seq), len(mem),
                 ', '.join('%s [%s]' % (et.vta.cstr(f), why) for f, why in excl) or 'none', nb, ni, len(anch)))

    print('== (C) =in strictly coarser than =c off the candidates ==')
    for A, B in [(TWO, TWO), (ONE, ONE), (Sum(ONE, ZERO), TWO)]:
        TY = {'p': A, 'q': B}
        f1, f2 = et.blank(1), et.blank(2)
        obs = et.observers(A, B)
        for exe, fp in (('vta', et.p_vta), ('gcx0', et.p_gcx)):
            anch_sep = [T for T, a in obs if a and fp(f1, T, TY) != fp(f2, T, TY)]
            any_pass = [T for T, a in obs if a and (fp(f1, T, TY) or fp(f2, T, TY))]
            sep_empty = fp(f1, [], TY) != fp(f2, [], TY)
            print('  %s -> %s [%s]: [] vs [] + []: anchored observers separating %d, anchored observers '
                  'passed by either %d; the empty test separates: %s'
                  % (et.sname(A), et.sname(B), exe, len(anch_sep), len(any_pass), sep_empty))

    print('== (D) Seiller\'s equivalence transported literally collapses |- 2^bot, 2 ==')
    A = B = TWO
    TY = {'p': A, 'q': B}
    funcs = [et.full_split(A, f) for f in et.all_functions(A, B)]
    seq = sequent_tests(A, B)
    vecs = [tuple(et.p_vta(f, T, TY) for T in seq) for f in funcs]
    obs = et.observers(A, B)
    vecs_b = [tuple(et.p_vta(f, T, TY) for T, _ in obs) for f in funcs]
    print('  4 functions 2 -> 2 (full ground splits), %d sequent tests: classes under the sequent tests %d; '
          'under the battery %d' % (len(seq), len(set(vecs)), len(set(vecs_b))))


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
