"""v56: gate 5 (adequacy, the differences from FinSet) and gate 6 (Lemma U) with my executor."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403

t0 = time.time()
p = p_family()


def V(M, T, TY, VB=8):
    return verdict(M, T, TY, VB)[0]


def output_terms(s, avail):
    """All terms of T_s whose variables are among avail (finite: sorts are finite)."""
    out = [v for v in avail if v[2] == s]
    if s == ONE:
        out.append(STAR)
    elif s[0] == '+':
        out += [inl(t) for t in output_terms(s[1], avail)] + [inr(t) for t in output_terms(s[2], avail)]
    else:
        out += [pair(x, y) for x in output_terms(s[1], avail) for y in output_terms(s[2], avail)]
    return out


def presentations(dom, cod):
    """All admissible exhaustive presentations dom -> cod whose guard family is linear (from
    refinement) or the trivial {x}; outputs: all terms over the guard's variables."""
    famsl = [[var(dom, 'z')]] + exhaustive_splits(dom, 200)
    for fam in famsl:
        choices = [output_terms(cod, tvars(g)) for g in fam]
        for outs in itertools.product(*choices):
            A = arrow(dom, cod, list(zip(fam, outs)))
            if admissible(A)[0] and exhaustive(A):
                yield A


print('GATE 5: presentations per class of B -> B (linear guard families)')
cls = {}
for A in presentations(B, B):
    cls.setdefault(fn(A), set()).add(canon_ps(stars_of(A)))
for f, ps in sorted(cls.items(), key=lambda kv: str(kv[0])):
    print('   class %-6s: %d ~ps-classes of presentations' % (''.join(tstr(v) for v in f), len(ps)))
print('   comparison functor: faithful/full on B -> B: %d classes = |B|^|B| = %d' % (len(cls), 2 ** 2))
cls2 = {}
for A in presentations(E, B):
    cls2.setdefault(fn(A), set()).add(canon_ps(stars_of(A)))
print('   E -> B: %d classes (FinSet 8); presentations per class: %s' % (len(cls2), sorted(len(v) for v in cls2.values())))
print('   the absolute-point difference at {o : BxB}:')
v = var(B, 'v')
w = var(B, 'w')
T = [[(+1, 'o', pair(a, b))], [(+1, 'o', pair(b, a))], []]
for t in (pair(v, v), pair(v, var(B, 'w'))):
    r = verdict([[(-1, 'o', t)]], T, {'o': BB})
    print('     [-o(%s)] against [+o(pair(a,b))] + [+o(pair(b,a))] + []: pass %s, %d classes' % (tstr(t), r[0], r[1]['n_classes']))

print()
print('GATE 6: Lemma U')
print('   (U4) every one-rule presentation E -> B (exhaustive single guard):')
ones = [A for A in presentations(E, B) if len(A[2]) == 1]
print('     ', sorted(set(''.join(tstr(x) for x in fn(A)) for A in ones)), '(p is aab)')


def is_prop_times_const(A):
    """X -> B : inhabited fibres over closed points all of one size."""
    sizes = [sum(1 for c in closed(A[0]) if ev(A, c) == d) for d in closed(A[1])]
    inh = [s for s in sizes if s > 0]
    return len(set(inh)) == 1, sizes


TYPES = [ONE, B, E, BB, SUM(ONE, B), PRD(B, ONE), SUM(B, B), PRD(B, E), SUM(BB, ONE), PRD(ONE, B),
         SUM(E, ONE), PRD(E, B), SUM(SUM(B, ONE), B)]
n1 = bad = 0
for X in TYPES:
    for A in presentations(X, B):
        if len(A[2]) != 1:
            continue
        n1 += 1
        ok, sizes = is_prop_times_const(A)
        if not ok:
            bad += 1
            print('     NOT prop x const:', astr(A), sizes)
print('   %d single-rule display maps X -> B over %d types (linear guards): not prop x const: %d' % (n1, len(TYPES), bad))
# non-linear single guards: pair(x, x) is exhaustive only at singleton sorts
for X in [PRD(ONE, ONE), PRD(PRD(ONE, ONE), B)]:
    y = var(ONE, 'y')
    g = pair(y, y) if X == PRD(ONE, ONE) else pair(pair(y, y), var(B, 'k'))
    for o in output_terms(B, tvars(g)):
        A = arrow(X, B, [(g, o)])
        if admissible(A)[0] and exhaustive(A):
            n1 += 1
            bad += not is_prop_times_const(A)[0]
print('   with non-linear exhaustive single guards at singleton sorts: total %d, not prop x const %d' % (n1, bad))
print('   the iff in M_c^gen: equal inhabited fibres  <=>  iso over B to B x K or const K (FinSet side)')
cnt_eq = cnt_ne = 0
for X in [B, E, BB, SUM(ONE, B), SUM(B, B)]:
    for A in all_functions(X, B):
        ok, sizes = is_prop_times_const(A)
        cnt_eq += ok
        cnt_ne += not ok
print('   functions X -> B over 5 types: %d with equal inhabited fibres, %d with unequal' % (cnt_eq, cnt_ne))
print('v56 done in %.1fs' % (time.time() - t0))
