"""ET: members of a sequent |- A^bot, B with A uninhabited.

The sequent has no test (tests(A^bot, p) = Bas_A^bot-bot = empty, and the pre-tensor with the empty
set is empty), so its members are R00's neg L (empty) = the constellations of the universe located
at L = {p, q}: typed, H3_c, and finitely many classes -- for the constellation alone (H's
par. 1.1-1.2: the universe is the linear base, bounded support, at most one partner per ray in its
H3_c form, finitely many classes, together with locatedness).

in_universe uses vta.verdict against the empty test: 'pass' or 'fail' with no overflow means the
constellation alone is in U_c with finitely many classes; 'inf' (P1), 'h3c' and 'untyped' mean it
is not; an overflow is undecided and is reported apart.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
from et import ZERO, ray, values, terms, Vr  # noqa: E402


def in_universe(Phi, TY, VB=10):
    v, info = et.vta.verdict(Phi, [], TY, VB, detail=True)
    if v in ('inf', 'h3c', 'untyped'):
        return False, v          # exact: 'inf' is a correct saturated cyclic diagram (P1)
    if v in ('pass', 'fail') and not info.get('overflow'):
        return True, v
    return None, 'overflow'


def family(B, A=ZERO):
    """typed constellations located at {p: A, q: B} (A uninhabited: no ray at p), a fixed sample."""
    TY = {'p': A, 'q': B}
    fam = [[], et.blank(1), et.blank(2), [[et.pad(et.LCON)]]]
    for t in terms(B):
        fam.append([[ray(-1, 'q', t)]])
        fam.append([[ray(+1, 'q', t)]])
        fam.append([[ray(-1, 'q', t)], []])
    vs = values(B)
    if len(vs) >= 2:
        fam.append([[ray(-1, 'q', vs[0])], [ray(-1, 'q', vs[1])]])
        fam.append([[ray(-1, 'q', vs[0]), ray(-1, 'q', vs[1])]])
    fam.append([[ray(+1, 'q', Vr('x', B)), ray(-1, 'q', Vr('y', B))]])
    return [f for f in fam if et.vta.typed(f, TY)]


def members0(B, A=ZERO):
    """the members in the sample, and the excluded ones with the reason"""
    TY = {'p': A, 'q': B}
    mem, excl = [], []
    for f in family(B, A):
        ok, why = in_universe(f, TY)
        (mem if ok else excl).append((f, why))
    return [f for f, _ in mem], excl
