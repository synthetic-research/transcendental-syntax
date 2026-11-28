"""Reference graph of the R00 probe declarations, read from Lean's .ilean files.

Standard library only. Run as: python3 -I graph.py <command> [args]

Commands:
  decls                 one line per probe declaration: module, name, first and last line (1-based), kind
  closure NAME...       the probe declarations NAME... need, transitively, and the main modules they use
  groups FILE           FILE has lines "group<TAB>name"; prints each group's closure (cumulative order)
  mainrefs NAME...      main-library constants referenced by the closure, per main module

The graph: an edge D -> C for every usage of constant C inside declaration D (the usage's
parent declaration, as the .ilean records it). A usage with no parent declaration (a `variable`
line) is attributed to every later declaration of its module; usages on `open` lines are skipped.
A referenced name that is not itself a recorded declaration (a projection, a constructor, an
equation lemma, `foo.match_1`) is mapped to its longest recorded prefix.
"""
import json
import os
import sys
from collections import defaultdict

ROOT = "/root/research-worktrees/transcendental-syntax"
TREES = {"products": ROOT + "/c3-r00-products", "obstructions": ROOT + "/c3-r00-obstructions"}
MAIN_BUILD = ROOT + "/c3-r00-products/.lake/build/lib/lean"


def probe_modules():
    """(tree, module, source path, ilean path) for every Probe/*.lean of each tree."""
    found = []
    for tree, path in TREES.items():
        src = os.path.join(path, "Probe")
        for fn in sorted(os.listdir(src)):
            if fn.endswith(".lean"):
                stem = fn[:-5]
                found.append((tree, "Probe." + stem, os.path.join(src, fn),
                              os.path.join(path, ".lake/build/lib/lean/Probe", stem + ".ilean")))
    return found


def load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


class Graph:
    def __init__(self):
        self.decl_module = {}          # probe decl -> module
        self.decl_range = {}           # probe decl -> (first line, last line), 1-based
        self.decl_tree = {}            # probe decl -> tree
        self.module_decls = defaultdict(list)
        self.module_source = {}
        self.edges = defaultdict(set)  # probe decl -> set of (module, name) referenced
        self.orphans = []              # (module, line, (m, n)) usages with no parent declaration
        self.kind = {}
        mods = probe_modules()
        self.probe_mods = {m for _, m, _, _ in mods}
        self.ileans = {}
        for tree, module, src, il in mods:
            data = load(il)
            self.ileans[module] = data
            self.module_source[module] = src
            with open(src, encoding="utf-8") as f:
                lines = f.read().split("\n")
            for name, rng in data["decls"].items():
                self.decl_module[name] = module
                self.decl_range[name] = (rng[0] + 1, rng[2] + 1)
                self.decl_tree[name] = tree
                self.module_decls[module].append(name)
                sel = rng[4]
                self.kind[name] = self.decl_kind(lines, rng[0], sel)
            self.lines = None
            for key, info in data["references"].items():
                k = json.loads(key)
                if "c" not in k:
                    continue
                target = (k["c"]["m"], k["c"]["n"])
                for use in info.get("usages", []):
                    if len(use) >= 5:
                        self.edges[use[4]].add(target)
                    else:
                        self.orphans.append((module, use[0], target, lines))
        # attribute orphan usages
        for module, line0, target, lines in self.orphans:
            cmd = self.command_at(lines, line0)
            if cmd == "open":
                continue
            for d in self.module_decls[module]:
                if self.decl_range[d][0] - 1 > line0:
                    self.edges[d].add(target)

    @staticmethod
    def command_at(lines, line0):
        for i in range(line0, -1, -1):
            s = lines[i]
            if s and not s[0].isspace():
                word = s.split()[0]
                return word
        return ""

    @staticmethod
    def decl_kind(lines, first0, sel0):
        """The declaration keyword on the line that holds the declaration's name."""
        s = lines[sel0] if sel0 < len(lines) else ""
        toks = s.replace("@[", " @[").split()
        for t in toks:
            if t in ("theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance",
                     "class", "opaque", "axiom"):
                return t
        return "field/ctor?"

    def owner(self, module, name):
        """The recorded probe declaration that `name` of `module` belongs to, or None."""
        n = name
        while n:
            if n in self.decl_module and self.decl_module[n] == module:
                return n
            if "." not in n:
                break
            n = n.rsplit(".", 1)[0]
        return None

    def deps(self, decl):
        """Probe declarations and main (module, name) pairs that `decl` uses directly."""
        probe, main = set(), set()
        for (m, n) in self.edges.get(decl, ()):
            if m in self.probe_mods:
                o = self.owner(m, n)
                if o is not None and o != decl:
                    probe.add(o)
            elif m.startswith(("TranscendentalSyntax", "Experiments", "Calibration")):
                main.add((m, n))
        return probe, main

    def closure(self, names):
        seen, stack = set(), list(names)
        main = set()
        while stack:
            d = stack.pop()
            if d in seen:
                continue
            seen.add(d)
            p, m = self.deps(d)
            main |= m
            stack.extend(p - seen)
        return seen, main

    def resolve(self, short):
        """Full names of probe declarations ending with `short`, component-wise."""
        out = [d for d in self.decl_module if d == short or d.endswith("." + short)]
        return out


def fmt_lines(g, decls):
    by_mod = defaultdict(list)
    for d in decls:
        by_mod[g.decl_module[d]].append(d)
    out = []
    for m in sorted(by_mod):
        ds = sorted(by_mod[m], key=lambda d: g.decl_range[d][0])
        lines = sum(g.decl_range[d][1] - g.decl_range[d][0] + 1 for d in ds)
        out.append((m, len(ds), lines, ds))
    return out


def main(argv):
    g = Graph()
    cmd = argv[1] if len(argv) > 1 else "decls"
    if cmd == "decls":
        for m in sorted(g.module_decls):
            for d in sorted(g.module_decls[m], key=lambda d: g.decl_range[d][0]):
                a, b = g.decl_range[d]
                print(f"{g.decl_tree[d]}\t{m}\t{d}\t{a}\t{b}\t{g.kind[d]}")
        return 0
    if cmd in ("closure", "mainrefs"):
        names = []
        for s in argv[2:]:
            r = g.resolve(s)
            if not r:
                print(f"UNRESOLVED {s}", file=sys.stderr)
            elif len(r) > 1:
                print(f"AMBIGUOUS {s}: {r}", file=sys.stderr)
            names.extend(r)
        seen, main = g.closure(names)
        if cmd == "closure":
            total = 0
            for m, n, lines, ds in fmt_lines(g, seen):
                total += lines
                print(f"{m}\t{n} decls\t{lines} lines")
            print(f"TOTAL\t{len(seen)} decls\t{total} lines")
            mods = sorted({m for m, _ in main})
            print("MAIN MODULES USED:", " ".join(mods))
        else:
            by = defaultdict(set)
            for m, n in main:
                by[m].add(n)
            for m in sorted(by):
                print(m, " ".join(sorted(by[m])))
        return 0
    if cmd == "groups":
        groups, order = defaultdict(list), []
        with open(argv[2], encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#"):
                    continue
                grp, name = line.split("\t")
                if grp not in groups:
                    order.append(grp)
                r = g.resolve(name)
                if len(r) != 1:
                    print(f"RESOLVE {grp} {name}: {r}", file=sys.stderr)
                groups[grp].extend(r)
        done = set()
        alldecls = set(g.decl_module)
        for grp in order:
            seen, main = g.closure(groups[grp])
            new = seen - done
            print(f"### {grp}: closure {len(seen)} decls, new {len(new)}")
            for m, n, lines, ds in fmt_lines(g, new):
                print(f"  {m}\t{n} decls\t{lines} lines")
            mods = sorted({m for m, _ in main})
            print("  main modules:", " ".join(mods))
            done |= seen
        rest = alldecls - done
        print(f"### NOT NEEDED: {len(rest)} decls")
        for m, n, lines, ds in fmt_lines(g, rest):
            print(f"  {m}\t{n} decls\t{lines} lines")
            for d in ds:
                print(f"    {d}\t{g.kind[d]}\t{g.decl_range[d][0]}-{g.decl_range[d][1]}")
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
