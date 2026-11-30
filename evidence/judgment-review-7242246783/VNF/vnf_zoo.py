"""Verifier VNF: constellations, written from the records (RE s1.4, VR s1.7, RJ s1.4, NF)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C

TS = {'i', 'o', 'k', 'k1', 'k2', 'm', 'c', 'd', 'kg', 'kf'}   # every site case-typed

Z = {}
# name: (constellation, internal sites)
Z['is-even'] = (C('[+i(0), -o(a)]', '[+i(1), -o(b)]', '[+i(ss(y)), -k(y)]',
                  '[+k(0), -o(a)]', '[+k(1), -o(b)]', '[+k(ss(y)), -k(y)]'), ['k'])
Z['is-even_E'] = (C('[+i(x), -k(x)]', '[+k(0), -o(a)]', '[+k(1), -o(b)]', '[+k(ss(y)), -k(y)]'), ['k'])
Z['rec-const-a'] = (C('[+i(0), -o(a)]', '[+i(s(y)), -k(y)]', '[+k(0), -o(a)]', '[+k(s(y)), -k(y)]'), ['k'])
Z['const-a'] = (C('[+i(x), -o(a)]'), [])
Z["Phi'"] = (C('[+i(0), -o(a)]', '[+i(1), -k(0)]', '[+i(ss(y)), -o(b)]', '[+k(0), -o(b)]'), ['k'])
Z['Psi'] = (C('[+i(0), -o(a)]', '[+i(1), -o(b)]', '[+i(ss(y)), -o(b)]'), [])
Z['id_N'] = (C('[+i(x), -o(x)]'), [])
Z['Fold(N,0,s)'] = (C('[+i(y), -k(pair(y,0))]', '[+k(pair(0,x)), -o(x)]',
                      '[+k(pair(s(y),x)), -k(pair(y,s(x)))]'), ['k'])
Z['D1'] = (C('[+i(y), -k(pair(y,0))]', '[+k(pair(0,x)), -o(x)]',
             '[+k(pair(s(y),x)), -k(pair(y,ss(x)))]'), ['k'])
Z['D3'] = (C('[+i(0), -o(0)]', '[+i(1), -o(2)]', '[+i(ss(y)), -k(pair(y,4))]',
             '[+k(pair(0,x)), -o(x)]', '[+k(pair(s(y),x)), -k(pair(y,ss(x)))]'), ['k'])
Z['cyc'] = (C('[+i(x), -o(x)]', '[+k(y), -k(y)]'), ['k'])                    # X1
Z['dom0'] = (C('[+i(x), -k(s(x))]', '[+k(0), -o(a)]'), ['k'])                # X2
Z['div'] = (C('[+i(0), -o(a)]', '[+i(s(x)), -k(x)]', '[+k(y), -k(s(y))]'), ['k'])
Z['stuck'] = (C('[+i(0), -o(a)]', '[+i(s(x)), -k(s(x))]', '[+k(0), -o(b)]'), ['k'])
Z['partial'] = (C('[+i(0), -o(a)]'), [])
Z['deadend'] = (C('[+i(x), -k2(x)]', '[+k2(y), -k1(s(y))]', '[+k1(0), -o(a)]'), ['k1', 'k2'])
Z['g1'] = (C('[+i(0), -o(a)]', '[+i(s(y)), -k(y)]', '[+k(x), -o(b)]'), ['k'])   # VR's g1
Z['const0'] = (C('[+i(x), -o(0)]'), [])
# NEW (VNF): no head at i; the o-side is reachable only backwards through k
Z['nohead'] = (C('[+k(s(x)), -k(x)]', '[+k(0), -o(a)]'), ['k'])
Z['nohead_b'] = (C('[+k(s(x)), -k(x)]', '[+k(0), -o(b)]'), ['k'])
Z['notail'] = (C('[+i(x), -k(x)]', '[+k(y), -k(s(y))]'), ['k'])
Z['noports'] = (C('[+k(s(x)), -k(x)]'), ['k'])
