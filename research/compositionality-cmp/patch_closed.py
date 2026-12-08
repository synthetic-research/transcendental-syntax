"""One-off patch: add a `closed` mode to stellar.Execution (all selected coloured ports must be linked)."""
import os
p = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stellar.py')
src = open(p).read()
old1 = "    def __init__(self, stars, nmax, max_matchings=2_000_000, max_ports=14, sel=None):\n        self.stars = [tuple(s) for s in stars]\n        self.nmax = nmax\n        self.max_matchings = max_matchings\n        self.max_ports = max_ports\n        self.sel = sel\n"
new1 = "    def __init__(self, stars, nmax, max_matchings=2_000_000, max_ports=14, sel=None,\n                 closed=False):\n        self.stars = [tuple(s) for s in stars]\n        self.nmax = nmax\n        self.max_matchings = max_matchings\n        self.max_ports = max_ports\n        self.sel = sel\n        # closed=True: Girard's closed residuals (every selected coloured port linked),\n        # i.e. execution with universal stubs, i.e. explicit forms after deleting marks\n        self.closed = closed\n"
old2 = "        self.linkable = {p: bool(self.part[p]) for p in self.ports}\n"
new2 = ("        self.linkable = {p: bool(self.part[p]) for p in self.ports}\n"
        "        if self.closed:\n"
        "            for (i, k) in self.ports:\n"
        "                r = st[i][k][1]\n"
        "                if r[0] == 'c' and (self.sel is None or r[2] in self.sel):\n"
        "                    self.linkable[(i, k)] = True\n")
assert src.count(old1) == 1 and src.count(old2) == 1
src = src.replace(old1, new1).replace(old2, new2)
with open(p, 'w') as f:
    f.write(src)
print('patched')
