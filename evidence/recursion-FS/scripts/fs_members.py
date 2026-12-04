"""FS task 2: the two members, star by star, against E-rec's clauses, with SCT certificates.

For each member: its stars and sites; RE's shape_check (S1, S2, S6, S7), determinacy (S3),
disjointness (S4), exhaustiveness per site, and RE's SCT with its call arcs and size-change graphs;
which clauses of R_c+'s H3_c fail at the extended location (E1, vh.h3c_ok; RJ's 'noeven' census);
and E-rec's universe in two readings on the closed sequent tests: RE's U_c^rec (member as one
vertex) and FS's two-waiver form.  Also the hashes of every executor file used.
"""
import hashlib
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403
import fslib

print('== executor files (sha256 prefixes)')
for rel in ('exec/RE/rec_engine.py', 'exec/RE/rec_pole.py', 'exec/RE/zoo.py', 'exec/RJ/rjlib.py',
            'exec/RJ/iklib.py', 'exec/RJ/ex/vh.py', 'exec/RJ/ex/tfsorts.py', 'exec/RJ/ex/vtb.py',
            'exec/VR/vr_exec.py', 'exec/ref/vh.py', 'exec/ref/tfsorts.py'):
    with open(os.path.join(fslib.ROOT, rel), 'rb') as fh:
        print('   %s  %s' % (hashlib.sha256(fh.read()).hexdigest()[:12], rel))

MEMBERS = [('PAR = fold(2, a, not)', PAR, TY_PAR, TWO),
           ('DBL = fold(N, 0, ss)', DBL, TY_DBL, NAT),
           ('is-even (H)', ISEVEN_H, TY_H, TWO),
           ('is-even_E (RJ, entry star)', ISEVEN_E, TY_E, TWO),
           ('D3 (VR, doubling)', D3, TY_D3, NAT)]


def sortstr(s):
    if s in ('1', 'N'):
        return s
    if s == TWO:
        return '2'
    return '(%s%s%s)' % (sortstr(s[1]), 'x' if s[0] == '*' else '+', sortstr(s[2]))


for name, M, TY, Bsort in MEMBERS:
    print()
    print('== %s' % name)
    print('   sites: %s' % ', '.join('%s : %s' % (k, sortstr(s)) for k, s in sorted(TY.items())))
    for j, st in enumerate(M):
        print('   star %d: %s' % (j + 1, RE.cstr([st])))
    print('   (S1),(S2),(S6),(S7) violations (RE shape_check): %s' % (RE.shape_check(M, TY) or 'none'))
    print('   (S3) determinate: %s;  (S4) disjoint guards per site: %s' % (RE.determinate(M), RE.disjoint(M)))
    print('   exhaustive per site: %s' % RE.exhaustive_sites(M, TY))
    ok, info = RE.sct(M)
    print('   SCT: %s (closure size %s)' % (ok, info))
    for (a, b, G) in RE.call_arcs(M):
        arcs = ', '.join('%s->%s%s' % (u, v, ' strict' if s else ' =') for (u, v, s) in sorted(G)) or 'no arc'
        print('     call arc star %d -> star %d: {%s}' % (a + 1, b + 1, arcs))
    # the H3_c census at the extended location, against [-i(2)] + eps
    T = point(num(2)) + [((+1, 'o', V('w', Bsort)),)]
    print('   R_c+ H3_c at the extended location vs [-i(2)] + eps (vh): %s' % (h3c_base(M, TY, T),))
    r = RJL.vh_count([star_vh(s) for s in M], [star_vh(s) for s in T], ty_vh(TY), 8, 'noeven',
                     roots=[len(M)])
    print('   RJ noeven census (even-split clause removed): %s' % (r['why'] or 'in universe'))
    # universes on the closed sequent tests
    bad_re, bad_fs, n = 0, 0, 0
    for c in range(7):
        for cn, C in copoints(Bsort):
            T = point(num(c)) + C
            n += 1
            bad_re += not RP.universe_rec(M, T, TY)[0]
            bad_fs += not h3c_two_waivers(M, TY, T, set(internal_sites(M)))[0]
    print('   closed sequent tests (c <= 6, all co-points): %d; outside U_c^rec (RE): %d; outside the'
          ' two-waiver universe (FS): %d' % (n, bad_re, bad_fs))
    if bad_fs:
        T = point(num(2)) + copoints(Bsort)[1][1]
        print('     two-waiver reason at [-i(2)] + eps: %s' % (h3c_two_waivers(M, TY, T, set(internal_sites(M)))[1],))
