"""VTa: adapters that run my constellations through copies of TFa's executor (xrun/tfa: tfsorts.py
over VH's vh.py) and TFb's executor (xrun/tfb: gvh.py), and through an unmodified copy of VH's
vh.py (xrun/vh, loaded as 'vh_orig'). The copies are unchanged. Evidence only."""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'xrun', 'tfa'))
sys.path.insert(0, os.path.join(HERE, 'xrun', 'tfb'))
import tfsorts  # noqa: E402  (imports xrun/tfa/vh.py as 'vh' and patches it)
import gvh  # noqa: E402

_spec = importlib.util.spec_from_file_location('vh_orig', os.path.join(HERE, 'xrun', 'vh', 'vh.py'))
vh_orig = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(vh_orig)


def sort_tfa(s):
    if s is None or isinstance(s, str):
        return s
    if s == ('1',):
        return '1'
    if s == ('0',):
        return '0'
    op = '+' if s[0] == '+' else '*'
    return '(%s%s%s)' % (sort_tfa(s[1]), op, sort_tfa(s[2]))


def sort_tfb(s):
    if s == ('0',):
        raise ValueError('TFb has no 0')
    return s


def term(t, sortf):
    if t[0] == 'V':
        k = t[1]
        name = k if isinstance(k, str) else repr(k)
        return ('v', name, sortf(t[2]))
    h = '*' if t[1] == 'unit' else t[1]
    return ('f', h, tuple(term(a, sortf) for a in t[2]))


def const(X, sortf):
    out = []
    for st in X:
        s2 = []
        for r in st:
            if r[0] == 'S':
                s2.append(('ray', r[1], r[2], term(r[3], sortf)))
            else:
                s2.append(('pad', term(r[1], sortf)))
        out.append(s2)
    return out


def ty_map(TY, sortf):
    return {k: sortf(v) for k, v in TY.items()}


def tfa_verdict(M, T, TY, VB=10):
    """TFa's verdict (tfsorts over vh): 'pass' / 'fail' / 'overflow' / 'crash'"""
    try:
        r, info = tfsorts.run(const(M, sort_tfa), const(T, sort_tfa), ty_map(TY, sort_tfa), VB)
    except Exception as e:  # noqa: BLE001
        return 'crash:' + type(e).__name__
    if r:
        return 'pass'
    return 'overflow' if info.get('overflow') else 'fail'


def tfb_verdict(M, T, TY, VB=10):
    try:
        r, info = gvh.verdict(const(M, sort_tfb), const(T, sort_tfb), ty_map(TY, sort_tfb), VB=VB,
                              detail=True)
    except Exception as e:  # noqa: BLE001
        return 'crash:' + type(e).__name__
    if r:
        return 'pass'
    return 'overflow' if info.get('overflow') else 'fail'


def vh_orig_verdict(M, T, TY, VB=10):
    """VH's original vh.py with TFa's nested-sort typing layer NOT applied: only usable on
    unions whose typing VH's in_T can decide; here it is used only to compare skel behaviour,
    with the typing check switched off (typing='none') on both sides."""
    try:
        r, info = vh_orig.verdict(const(M, sort_tfa), const(T, sort_tfa), ty_map(TY, sort_tfa), VB=VB,
                                  typing='none', detail=True)
    except Exception as e:  # noqa: BLE001
        return 'crash:' + type(e).__name__
    if r:
        return 'pass'
    return 'overflow' if info.get('overflow') else 'fail'


def tfa_patched_untyped_verdict(M, T, TY, VB=10):
    """TFa's patched vh (skel patch active), typing switched off, for the skel comparison."""
    vhm = sys.modules['vh']
    try:
        r, info = vhm.verdict(const(M, sort_tfa), const(T, sort_tfa), ty_map(TY, sort_tfa), VB=VB,
                              typing='none', detail=True)
    except Exception as e:  # noqa: BLE001
        return 'crash:' + type(e).__name__
    if r:
        return 'pass'
    return 'overflow' if info.get('overflow') else 'fail'


def mine_simple(v):
    """collapse my verdicts to pass / fail / overflow"""
    if v == 'pass':
        return 'pass'
    if v == 'overflow':
        return 'overflow'
    return 'fail'
