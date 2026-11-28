"""VDT: the <= 2-ray non-members at 1 -> 1 that satisfy the discard law: how does the copy law fail for
each (explicit separating test, or an infinite/unfinished execution)?"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import d6_beyond as D6  # noqa: E402
from vx import V, ray, pad, ONE, UNIT, LJ  # noqa: E402

x, y = V('x', ONE), V('y', ONE)
rays = [ray(s, site, t) for s in (+1, -1) for site in ('i', 'o') for t in (UNIT, x)] + [ray(+1, 'o', y), ray(-1, 'o', y), pad(LJ)]
stars = [[]] + [[r] for r in rays] + [list(c) for c in itertools.combinations_with_replacement(rays, 2)]
seen = set()
TY = {'i': ONE, 'o': ONE}
sc = {'i': (+1, ONE), 'o0': (-1, ONE), 'o1': (-1, ONE)}
cnt = dict(nonmembers=0, discard_ok=0, copy_undefined=0, copy_fails_by_test=0, copy_holds=0)
for n in range(0, 3):
    for combo in itertools.combinations_with_replacement(range(len(stars)), n):
        C = [stars[k] for k in combo]
        if sum(len(s) for s in C) > 2:
            continue
        key = vx.canon_ps(C)
        if key in seen:
            continue
        seen.add(key)
        if D6.is_member(C, ONE, ONE):
            continue
        cnt['nonmembers'] += 1
        E = vx.discard(C, ONE)
        dl = D6.law(D6.stars_or_none(E), vx.eps(ONE), {'i': (+1, ONE)}, {'i': ONE}, n=20)
        if dl == 'undefined':
            cnt['discard_undefined'] = cnt.get('discard_undefined', 0) + 1
            print('  discard undefined (infinite or unfinished eps o C):', vx.cstr(C))
        elif dl.startswith('fails'):
            cnt['discard_fails_by_test'] = cnt.get('discard_fails_by_test', 0) + 1
        if not dl.startswith('holds'):
            continue
        cnt['discard_ok'] += 1
        L, R = D6.copy_sides(C, ONE, ONE)
        cl = D6.law(L, R, sc, {'i': ONE, 'o0': ONE, 'o1': ONE}, n=20)
        if cl == 'undefined':
            cnt['copy_undefined'] += 1
        elif cl.startswith('fails'):
            cnt['copy_fails_by_test'] += 1
        else:
            cnt['copy_holds'] += 1
        print('  %s | discard %s | copy %s' % (vx.cstr(C), dl, cl))
print(cnt)
