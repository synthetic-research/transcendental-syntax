"""Debug helper for check_C: is the live-link detector right on [+c] + [-c]?"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_C import live_c_link  # noqa

psi = [(ray(+1, 'c'),), (ray(-1, 'c'),)]
ex = Execution(psi, 6)
print(entries_str(ex.entries()), ex.probably_finite(), live_c_link(ex))
for cl in ex.classes:
    print(cl['labels'], cl['matching'])
