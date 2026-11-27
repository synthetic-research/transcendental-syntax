"""Agent J (B4): a bounded check of the pullback property in the semantic model (evidence only)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import msem as M  # noqa: E402


def check(disp, sigma, P_obj, a, b, stages, cone_kw, med_kw, require_commute=True):
    """disp : X -> A and sigma : D -> A (arrows of Fam_x(M_c)); candidate pullback (P_obj; a, b)
    with a : P -> D and b : P -> X.  For every cone (tau, u) from each stage, count the mediators
    in the pool C_c(stage, P_obj) (bounded by med_kw)."""
    commutes = M.comp(a, sigma) == M.comp(b, disp)
    if require_commute and not commutes:
        return dict(commutes=False)
    st = dict(commutes=commutes, cones=0, unique=0, none=0, many=0)
    for S in stages:
        taus = M.all_arrows(S, list(sigma.dom), **cone_kw)
        us = M.all_arrows(S, list(disp.dom), **cone_kw)
        meds = M.all_arrows(S, list(P_obj), **med_kw)
        legs = {}
        for m in meds:
            legs.setdefault((M.comp(m, a), M.comp(m, b)), []).append(m)
        for tau in taus:
            ts = M.comp(tau, sigma)
            for u in us:
                if M.comp(u, disp) != ts:
                    continue
                st['cones'] += 1
                n = len(legs.get((tau, u), []))
                st['unique' if n == 1 else ('none' if n == 0 else 'many')] += 1
    return st


def nmap_from_values(cod, vals, K, tail):
    """A finitely patterned map N -> cod with head vals[:K] and the given tail; checked against
    vals beyond K by the caller."""
    return M.U('N', cod, (K, tuple(vals[:K]), tail))
