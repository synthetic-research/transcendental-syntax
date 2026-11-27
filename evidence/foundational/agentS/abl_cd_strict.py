"""Re-run ablations (c), (d), (e) of abl_c.py / abl_cde.py under the strict pole (exactly one anchor
occurrence in the unique class). Agent S, #58 D2, review 23 task 1. Evidence only."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'vlib'))
STRICT = '''
from vmodel import Const, V, C, dot, ANC, classes, anchored_report, at_most_one_partner
def anchored_success(K, bound, require_h3=False):
    if require_h3 and not at_most_one_partner(K):
        return (False, None, False, 'H3 fails')
    found, hit = classes(K, bound)
    rep = anchored_report(K, found)
    n = len(found)
    if n >= 2:
        return (False, n, hit, rep)
    if n == 1:
        labels, adj, s = list(found.values())[0]
        k = sum(1 for l in labels for r in K.stars[l] if r == ANC)
        if not (rep[0][1] and k == 1):
            return (False, n, hit, rep)
        return (None if hit else True, n, hit, rep)
    return (None if hit else False, n, hit, rep)
'''
for fn, old in (('abl_c.py', 'from vmodel import Const, anchored_success, V, C, dot, ANC'),
                ('abl_cde.py', 'from vmodel import Const, anchored_success, V, C, dot, ANC')):
    src = open(os.path.join(HERE, fn)).read()
    assert old in src
    src = src.replace(old, STRICT)
    print('######## %s under the strict pole' % fn)
    exec(compile(src, fn, 'exec'), {'__file__': os.path.join(HERE, fn), '__name__': '__main__'})
