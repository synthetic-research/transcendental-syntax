"""e9 (gates E6, E7): incarnation, after Locus Solum Def 21 and Thm 8 (p. 31): the incarnation of a
member is the intersection of its sub-constellations (subsets of stars) that are members.

(A) At inhabited domains every member found among the R_c-shaped candidates (non-determinate ones
    included) is material: no proper sub-constellation is a member.
(B) At uninhabited domains the empty constellation is a sub-constellation of every member and is a
    member, so every member's incarnation is the empty arrow, the RA arrow.
Executors: vta.py, with gcx0 re-running (A).  Members by R00's sequent tests (e1_ra.sequent_tests).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
from et import ONE, ZERO, TWO, Sum  # noqa: E402
from e1_ra import candidates, member  # noqa: E402
import members0  # noqa: E402


def main():
    print('== (A) members at inhabited domains are material ==')
    tot = dict(members=0, proper_subs_checked=0, member_subs_vta=0, member_subs_gcx=0)
    for A, B in [(ONE, TWO), (TWO, ONE), (TWO, TWO), (Sum(ONE, ZERO), TWO), (TWO, Sum(TWO, ZERO))]:
        for f in candidates(A, B, 3 if A != TWO or B != TWO else 2):
            if not member(f, A, B):
                continue
            tot['members'] += 1
            for k in range(len(f)):
                for sub in itertools.combinations(range(len(f)), k):
                    g = [f[i] for i in sub]
                    tot['proper_subs_checked'] += 1
                    tot['member_subs_vta'] += member(g, A, B)
                    tot['member_subs_gcx'] += member(g, A, B, f_pass=et.p_gcx)
    print('  %s' % tot)
    print('== (B) at uninhabited domains the incarnation of every member is the empty arrow ==')
    totb = dict(members=0, excluded=0, empty_is_member=0)
    for B in [ONE, TWO, Sum(ONE, ZERO)]:
        mem, excl = members0.members0(B)
        totb['members'] += len(mem)
        totb['excluded'] += len(excl)
        totb['empty_is_member'] += bool(members0.in_universe([], {'p': ZERO, 'q': B})[0])
    print('  %s (members = the sampled constellations in the universe, the sequent having no test; the empty '
          'constellation is a sub-constellation of every member and a member, so it is the intersection)' % totb)


if __name__ == '__main__':
    main()
    print("  " + et.stats_line())
