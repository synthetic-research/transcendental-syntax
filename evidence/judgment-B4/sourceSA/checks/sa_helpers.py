"""Helpers shared by SA's checks (copied from sa1_onelief.py so that importing them does not
re-run check 1). Evidence only."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


def point(t, site='l'):
    return rc.Mem([[R(-1, site, t)]])


def split(pats, site='l'):
    return [[R(+1, site, p)] for p in pats]


def pole_noshape(X, TYPES, VB=8):
    """pole_sh with the split SHAPE condition switched off (guards still pairwise disjoint,
    each star in at most one split, H3_c on the skeleton otherwise unchanged)."""
    owners = getattr(X, 'owners', None)
    Xn = rc.norm(X)
    saved = rc.splits

    def splits_noshape(Y, TYPES, owners=None):
        holders = {}
        for i, st in enumerate(Y):
            for p, r in enumerate(st):
                if r[0] == 's' and r[2] in TYPES and r[1] == +1:
                    holders.setdefault((owners[i] if owners else 0, r[2]), []).append((i, p))
        alt, ok = {}, True
        for d, hs in holders.items():
            if len(hs) < 2:
                continue
            for (i, p) in hs:
                if i in alt:
                    ok = False
                alt[i] = d
            for (i, p), (j, q) in itertools.combinations(hs, 2):
                if i == j or rc.unifiable(Y[i][p][3], Y[j][q][3]):
                    ok = False
        return alt, ok
    rc.splits = splits_noshape
    try:
        if not rc.h3c(Xn, TYPES, owners=owners):
            return False, 'h3c'
        keys, ds, ov = rc.classes_up_to_alternatives(Xn, TYPES, VB, owners)
        return (not ov) and len(keys) == 1, '%d classes%s' % (len(keys), ', overflow' if ov else '')
    finally:
        rc.splits = saved


def nclasses(X, TYPES, VB=8):
    owners = getattr(X, 'owners', None)
    Xn = rc.norm(X)
    keys, ds, ov = rc.classes_up_to_alternatives(Xn, TYPES, VB, owners)
    return '%d classes%s (h3c %s)' % (len(keys), ', overflow' if ov else '',
                                      rc.h3c(Xn, TYPES, owners=owners))
