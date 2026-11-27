"""Structural self-check of girard_sigma_calibration.py: builds the unions and checks the shape of
every ray and term. It computes no duality, no partner count and no class count (no experiment)."""
import importlib.util
import os
import sys

PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'girard_sigma_calibration.py')
spec = importlib.util.spec_from_file_location('girard_case', PATH)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def term_ok(t):
    if t[0] == 'v':
        return len(t) == 2 and isinstance(t[1], str)
    return (t[0] == 'f' and len(t) == 3 and isinstance(t[1], str) and isinstance(t[2], tuple)
            and all(term_ok(a) for a in t[2]))


def ray_ok(ry):
    if ry[0] == 's':
        return len(ry) == 4 and ry[1] in (1, -1) and isinstance(ry[2], str) and term_ok(ry[3])
    return ry[0] == 'p' and len(ry) == 2 and term_ok(ry[1])


bad = 0
allcases = dict(mod.cases())
allcases.update(mod.MICRO)
for name, X in allcases.items():
    for star in X:
        if not star or not all(ray_ok(ry) for ry in star):
            bad += 1
            print('malformed star in', name, star)
print('cases:', len(allcases), '| malformed stars:', bad)
for name in list(allcases)[:9] + list(mod.MICRO):
    print('%-55s stars=%3d sites=%2d' % (name, len(allcases[name]), len(mod.sites(allcases[name]))))
sys.exit(1 if bad else 0)
