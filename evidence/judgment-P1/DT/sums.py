"""sum the per-type-pair dictionaries printed by the DT scripts (bookkeeping only)."""
import ast
import os
import re
import sys
HERE = os.path.dirname(os.path.abspath(__file__))


def dicts(path, prefix_re):
    out = []
    for line in open(os.path.join(HERE, path)):
        m = re.match(prefix_re, line)
        if m:
            d = ast.literal_eval(line[line.index('{'):].strip())
            out.append(d)
    return out


def total(ds):
    t = {}
    for d in ds:
        for k, v in d.items():
            if isinstance(v, int):
                t[k] = t.get(k, 0) + v
    return t


for name, path, rx in [('d1_members (E)', 'd1_members.out', r'\(E\)'), ('d1_members (M)', 'd1_members.out', r'\(M\)'),
                       ('d1_par (a)', 'd1_par.out', r'\(a\)'), ('d1_par (b)', 'd1_par.out', r'\(b\)'),
                       ('d2 curated', 'd2_copy.out', r'curated:'), ('d2 TOTAL random', 'd2_copy.out', r'TOTAL random:'),
                       ('d3 curated', 'd3_discard.out', r'curated:'), ('d3 TOTAL random', 'd3_discard.out', r'TOTAL random:'),
                       ('d5', 'd5_exhaustive.out', r'^[0-9(]')]:
    ds = dicts(path, rx)
    print(name, len(ds), total(ds))
