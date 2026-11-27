"""Sanity checks of verifier V's model against known results.
1. Verifier E's unbalanced R00 test T' at |- X, X^perp, v' = par: the identity gets 0 classes
   (static saturation counts the port linkable only through an incorrect extension);
   split(I) + T' gets 1 class.
2. The two-variable object U = [+a(x), -b(y)] against a generic anchored test of Gamma[v], v = tensor.
3. A (+,+)/(-,-) object at |- X(x)X^perp, X, X^perp against a generic test of Gamma[v], v = tensor:
   the instantiation forces a cycle."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmodel import Const, classes, anchored_report, V, C, dot, ANC
from vformulas import ML, MR, relocate, split

a, b = (0, ()), (1, ())
I = [[('s', +1, a, V('x')), ('s', -1, b, V('x'))]]
Tp = [[('s', -1, (0, ('r',)), V('Y'))], [('s', +1, (1, ('l',)), V('Z0')), ('s', +1, (1, ('r',)), V('Z1'))]]
for name, K in [('I + pi(T\')', Const(I + relocate(Tp))), ('split(I) + T\'', Const(split(I) + Tp))]:
    f, hit = classes(K, 10)
    print('1.', name, 'classes', len(f), 'hit', hit, anchored_report(K, f))

U = [[('s', +1, a, V('x')), ('s', -1, b, V('y'))]]
G = [[('s', -1, (0, ('l',)), V('Y0')), ('s', -1, (0, ('r',)), V('Y1')), ANC],
     [('s', +1, (1, ('l',)), V('Z0'))], [('s', +1, (1, ('r',)), V('Z1'))]]
K = Const(U + relocate(G)); f, hit = classes(K, 10)
print('2. U + pi(G) classes', len(f), 'hit', hit, anchored_report(K, f))
K = Const(split(U) + G); f, hit = classes(K, 10)
print('2. split(U) + G classes', len(f), 'hit', hit, anchored_report(K, f))

# |- X(x)X^perp, X, X^perp ; Phi = [+0l(x), +1(x)] [-0r(y), -2(y)] ; v = tensor
p0l, p0r, p1, p2 = (0, ('l',)), (0, ('r',)), (1, ()), (2, ())
Phi = [[('s', +1, p0l, V('x')), ('s', +1, p1, V('x'))], [('s', -1, p0r, V('y')), ('s', -1, p2, V('y'))]]
# Gamma[v] = |- (X(x)X) (x) (X^perp par X^perp), X(x)X, X^perp par X^perp. Generic test, root at formula 0,
# par switches to the left.
def L(k, path): return (k, path)
Gt = [[('s', -1, (0, ('l', 'l')), V('A1')), ('s', -1, (0, ('l', 'r')), V('A2')), ('s', +1, (0, ('r', 'l')), V('A3')), ANC],
      [('s', +1, (0, ('r', 'r')), V('A4'))],
      [('s', -1, (1, ('l',)), V('A5')), ('s', -1, (1, ('r',)), V('A6'))],
      [('s', +1, (2, ('l',)), V('A7'))], [('s', +1, (2, ('r',)), V('A8'))]]
K = Const(Phi + relocate(Gt)); f, hit = classes(K, 12)
print('3. (+,+)(-,-) + pi(G), v = tensor: classes', len(f), 'hit', hit, sorted(anchored_report(K, f))[:6])
K = Const(split(Phi) + Gt); f, hit = classes(K, 12)
print('3. split + G: classes', len(f), 'hit', hit, sorted(anchored_report(K, f))[:6])
