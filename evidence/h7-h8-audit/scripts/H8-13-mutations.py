"""Are H8-13's evaluation checks vacuous?  A mutation test of scripts/H8-13.py.

The checks of scripts/H8-13.py all pass.  This script reruns them with H8-13b's formulas
deliberately damaged, one damage at a time, and counts the checks that then fail.  A check that
never fails under any damage would be evidence of nothing.

Mutations:
  A. e(theta_tot) = -z            (the cocycle term c_r(k, alpha) dropped)
  B. e(theta_tot) = +z - c_r(...) (the sign of the label flipped)
  C. C_e(g, f) = c_s(k, E(w)h)    (the cochain term b_L(h) dropped)
  D. C_e(g, f) = b_L(h)           (the cocycle term dropped)

Usage: python3 -I scripts/H8-13-mutations.py
"""
import importlib.util
import pathlib
import platform

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("h813", HERE / "H8-13.py")
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)


def mut_A(self, f, tau):
    return (-tau[3]) % self.p


def mut_B(self, f, tau):
    F, h = f
    alpha = self.E2(F[2], tau[2])
    return (tau[3] - self.objects[F[1]][(h - alpha) % self.k][alpha]) % self.p


def mut_C(self, g, f):
    (F, h), (L, x) = f, g
    return self.objects[L[1]][x][self.E1(L[2], h)] % self.p


def mut_D(self, g, f):
    (F, h), (L, x) = f, g
    return L[3][h] % self.p


def failures(make, attr, fn):
    fx = make()
    setattr(type(fx), attr, fn)
    try:
        r = fx.run([])
    finally:
        setattr(type(fx), attr, ORIG[attr])
    return r['failures']


ORIG = {'e_cell': M.Fixture.e_cell, 'Ce': M.Fixture.Ce}
fixtures = [("(2,0)", lambda: M.cyclic_fixture(2, 0)), ("(2,1)", lambda: M.cyclic_fixture(2, 1)),
            ("(3,0)", lambda: M.cyclic_fixture(3, 0)), ("(3,1)", lambda: M.cyclic_fixture(3, 1)),
            ("twisted", lambda: M.twisted_fixture()[0])]
muts = [("A: cocycle term dropped from e", 'e_cell', mut_A), ("B: sign of the label flipped in e", 'e_cell', mut_B),
        ("C: cochain term dropped from C_e", 'Ce', mut_C), ("D: cocycle term dropped from C_e", 'Ce', mut_D)]
print(f"Python {platform.python_version()}")
print("failed checks per fixture (unmutated: 0 everywhere)")
for name, attr, fn in muts:
    row = [f"{fname}: {failures(make, attr, fn)}" for fname, make in fixtures]
    print(f"  {name}: " + "; ".join(row))
