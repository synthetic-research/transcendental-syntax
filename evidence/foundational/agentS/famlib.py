"""Shared helpers for the review-22 checks (agent S, #58 D2). Evidence only.

Uses verifier V's model (vlib/, copied from ../agentV). Two readings of the anchored pole:
  succ_any  : exactly one class, its residual contains the anchor and no site ray (V's model);
  succ_once : the same, with exactly one anchor occurrence in the class (review 22, sec. 3).
Verdicts: True, False, or None (undecided: the search bound was hit).
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, classes, anchored_report, anchored_success, at_most_one_partner, V, C, dot, ANC
from vformulas import (seq_leaves, inst, seq_structs, build_test, payload_generic, payload_typed,
                       payload_odd, relocate, all_v, atoms_of)
from vcheck import designs, is_mll_net, fmt, CASES

def succ_any(K, bound):
    return anchored_success(K, bound)[0]

def succ_once(K, bound):
    found, hit = classes(K, bound)
    rep = anchored_report(K, found)
    n = len(found)
    if n >= 2:
        return False
    if n == 1:
        labels, adj, s = list(found.values())[0]
        k = sum(1 for l in labels for r in K.stars[l] if r == ANC)
        if not (rep[0][1] and k == 1):
            return False
        return None if hit else True
    return None if hit else False

READINGS = (('contains', succ_any), ('exactly-one', succ_once))

def payloads(G, typed):
    if typed:
        return [payload_generic(G), payload_typed(G), payload_odd(G, 1), payload_odd(G, 2)]
    return [payload_generic(G)]

def in_des(G, phi, typed, succ, extra=2):
    """Des(Gamma) with H3 required in every union (as in V's in_des)."""
    for blocks, root in seq_structs(G):
        for pl in payloads(G, typed):
            K = Const(phi + build_test(G, blocks, root, pl))
            if not at_most_one_partner(K):
                return False
            if succ(K, len(phi) + len(K.stars) - len(phi) + extra) is not True:
                return False
    return True

def pass_v(G, phi, v, typed, succ, extra=2):
    """Pass at one all-compound v: every generated test of Gamma[v], relocated, no H3."""
    Gv = [inst(f, v) for f in G]
    und = False
    for blocks, root in seq_structs(Gv):
        for pl in payloads(Gv, typed):
            T = build_test(Gv, blocks, root, pl)
            r = succ(Const(phi + relocate(T)), 2 * len(phi) + len(T) + extra)
            if r is False:
                return False
            if r is None:
                und = True
    return None if und else True

def one_variable(phi):
    return all(len({r[3] for r in st if r[0] == 's'}) == 1 for st in phi)

def tensor_count(G, st, v):
    info = {lf: (i, pos) for lf, i, pos in seq_leaves(G)}
    return sum(1 for r in st if r[0] == 's' and ((v[info[r[2]][0]] == 't') == info[r[2]][1]))

def predicted_v(G, phi, v):
    """Proposition F at one v: one-variable stars, each with exactly one tensor leaf in Gamma[v]."""
    return one_variable(phi) and all(tensor_count(G, st, v) == 1 for st in phi)

def vname(v):
    return ''.join('⊗' if v[a] == 't' else '⅋' for a in sorted(v))
