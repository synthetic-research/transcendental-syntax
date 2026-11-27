"""Robustness probe (evidence only): the pass set when every atomic superego is just the generic
wire (no payload typing), for Des(Gamma) and for the tests of Gamma[v]."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vcheck
from vformulas import payload_generic
vcheck.test_payloads = lambda G, odd_seeds=(): [('generic', payload_generic(G))]
if __name__ == '__main__':
    for c in sys.argv[1:]:
        vcheck.run(vcheck.CASES[c], c, 2, True)
