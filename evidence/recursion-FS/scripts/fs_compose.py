"""FS task 5: cuts of the two members with case-defined arrows, on both sides.

Composites are RE's cut-union g._K f (rec_engine.cut_union: f's o renamed c, g's i renamed d, the
wire [+c(z), -d(z)], internal sites renamed apart): the wiring is kept and nothing is executed in
advance.  For each composite: E-rec's clauses (shape, determinacy, disjointness, exhaustiveness,
SCT); both universes on the closed sequent tests; E1's executions at every closed input n <= 6 and
every co-point (diagrams, classes, the observed output); the closed probes; and the agreement of
the observed outputs with the composite of the factors' observed outputs (each factor executed on
its own).  Then RE's partial execution g<>f of each two-factor composite: orphans (S6), VR's
pruning, and agreement with the cut-union on the closed sequent tests.
"""
import os
import sys
import time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403

t0 = time.time()


def observed_out(M, TY, c, VB):
    """Ex(M + [-i(c)]) by E1: the actualised output payload, or None."""
    r = e1(M, TY, point(c), VB)
    outs = [rr[3] for d in r['diagrams'] for rr in d['act'] if rr[0] == 'ray' and rr[2] == 'o']
    if r['n'] == 1 and len(outs) == 1 and not r['ovf']:
        return outs[0], r
    return None, r


def vh_to_re(t):
    if t[0] == 'v':
        raise ValueError('open output')
    return ('C', t[1], tuple(vh_to_re(a) for a in t[2]))


def prune(Phi):
    """VR's repair: remove, until stable, every star whose head sits at an internal site with no
    caller (VR record 7240128805, section 2, item 2)."""
    Phi = list(Phi)
    while True:
        K = {r[1] for st in Phi for r in st} - {'i', 'o'}
        callers = {st[1][1] for st in Phi}
        keep = [st for st in Phi if not (st[0][1] in K and st[0][1] not in callers)]
        if len(keep) == len(Phi):
            return keep
        Phi = keep


def compose(f, TYf, g, TYg, mid):
    return RE.cut_union(f, g, TYf, TYg, mid)


def report(name, Phi, TY, Bsort, factors):
    """factors: list of (stars, TY) applied in order; the composite should compute their composite."""
    print('-' * 100)
    print('%s   (%d stars, internal sites %s)' % (name, len(Phi), internal_sites(Phi)))
    print('   %s' % RE.cstr(Phi))
    ex = RE.exhaustive_sites(Phi, TY)
    print('   shape %s, det %s, disj %s, exh %s, SCT %s' % (RE.shape_check(Phi, TY) or 'B_rec',
          RE.determinate(Phi), RE.disjoint(Phi), all(v is True for v in ex.values()), RE.sct(Phi)[0]))
    nU_re = nU_fs = ntests = 0
    bad = 0
    lines = []
    for n in range(7):
        # the factors, each executed on its own, chained
        v, ok = num(n), True
        for (Fm, FT) in factors:
            out, _ = observed_out(Fm, FT, v, VB=20)
            if out is None:
                ok = False
                break
            v = vh_to_re(out)
        chained = RE.tstr(v) if ok else '?'
        row = []
        for cname, C in copoints(Bsort):
            T = point(num(n)) + C
            ntests += 1
            nU_re += not RP.universe_rec(Phi, T, TY)[0]
            nU_fs += not h3c_two_waivers(Phi, TY, T, set(internal_sites(Phi)))[0]
            r = e1(Phi, TY, T, VB=2 * n + 14)
            good = r['n'] == 1 and r['classes'] == 1 and not r['ovf']
            bad += not good
            if cname == '0':
                acts = [vh_tstr(rr[3]) for d in r['diagrams'] for rr in d['act'] if rr[0] == 'ray']
                row.append('Ex=[-o(%s)]' % ','.join(acts))
                comp_out = acts[0] if acts else None
        passing = []
        for d in probes(Bsort, 2 * n + 8):
            vv, _ = fs_verdict(Phi, TY, point(num(n)) + [((+1, 'o', d),)], VB=2 * n + 14)
            if vv.startswith('pass'):
                passing.append(RE.tstr(d))
        lines.append('   n=%d  %s  probes {%s}  factors chained: %s  %s'
                     % (n, ' '.join(row), ','.join(passing), chained,
                        'agree' if comp_out == chained and passing == [chained] else 'DISAGREE'))
    for ln in lines:
        print(ln)
    print('   closed sequent tests: %d; not exactly one diagram/class/exact: %d; outside U_c^rec: %d;'
          ' outside the two-waiver universe: %d' % (ntests, bad, nU_re, nU_fs))


def partial(name, f, TYf, g, TYg, Bsort, cut_union_stars, TYcu):
    pe, TYpe = RE.partial_exec(f, g, TYf, TYg)
    TYpe = dict(TYpe, i=TYf['i'], o=TYg['o'])
    pr = prune(pe)
    viol = RE.shape_check(pe, TYpe)
    dis = 0
    for n in range(7):
        for cname, C in copoints(Bsort):
            T = point(num(n)) + C
            v1, _ = fs_verdict(cut_union_stars, TYcu, T, VB=2 * n + 14)
            v2, _ = fs_verdict(pe, TYpe, T, VB=2 * n + 14)
            dis += (v1 != v2)
    print('   partial execution of %s: %d stars, shape %s, pruning removes %d star(s); verdicts against'
          ' the cut-union on the closed sequent tests (n <= 6): %d disagreement(s)'
          % (name, len(pe), viol or 'B_rec', len(pe) - len(pr), dis))
    print('     %s' % RE.cstr(pe))


MEMBERS = {'PAR': (PAR, TY_PAR, TWO), 'DBL': (DBL, TY_DBL, NAT)}
print('Part 1: into N before (M o h, h case-defined N -> N)')
for mname in ('PAR', 'DBL'):
    M, TYM, Bm = MEMBERS[mname]
    for h in ('succ', 'pred', 'plus2', 'const0', 'swap01'):
        H, TYH = case_arrow(h)
        Phi, TY = compose(H, TYH, M, TYM, NAT)
        report('%s o %s' % (mname, h), Phi, TY, Bm, [(H, TYH), (M, TYM)])
        partial('%s o %s' % (mname, h), H, TYH, M, TYM, Bm, Phi, TY)

print()
print('Part 2: out of N or 2 after (g o M, g case-defined)')
AFTER = {'DBL': ['pred', 'succ', 'iszero', 'constA_N'], 'PAR': ['not', 'constA', 'toN']}
for mname in ('PAR', 'DBL'):
    M, TYM, Bm = MEMBERS[mname]
    for gname in AFTER[mname]:
        G, TYG = case_arrow(gname)
        Phi, TY = compose(M, TYM, G, TYG, Bm)
        report('%s o %s' % (gname, mname), Phi, TY, TYG['o'], [(M, TYM), (G, TYG)])
        partial('%s o %s' % (gname, mname), M, TYM, G, TYG, TYG['o'], Phi, TY)

print()
print('Part 3: both sides (g o M o h)')
for (gname, mname, hname) in (('not', 'PAR', 'succ'), ('toN', 'PAR', 'pred'),
                              ('pred', 'DBL', 'swap01'), ('iszero', 'DBL', 'pred')):
    M, TYM, Bm = MEMBERS[mname]
    H, TYH = case_arrow(hname)
    G, TYG = case_arrow(gname)
    P1, TY1 = compose(H, TYH, M, TYM, NAT)
    TY1 = dict(TY1)
    P2, TY2 = compose(P1, TY1, G, TYG, Bm)
    report('%s o %s o %s' % (gname, mname, hname), P2, TY2, TYG['o'], [(H, TYH), (M, TYM), (G, TYG)])

print()
print('Part 4 (beyond the brief): two members composed, PAR o DBL (parity of 2n)')
Phi, TY = compose(DBL, TY_DBL, PAR, TY_PAR, NAT)
report('PAR o DBL', Phi, TY, TWO, [(DBL, TY_DBL), (PAR, TY_PAR)])
print('time %.1fs' % (time.time() - t0))
