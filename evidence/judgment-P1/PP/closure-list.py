"""List the closure of the given probe declarations, one per line with module and kind.

Run as: python3 -I closure-list.py NAME...
"""
import sys
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph

g = graph.Graph()
names = []
for s in sys.argv[1:]:
    r = g.resolve(s)
    if len(r) != 1:
        print("RESOLVE", s, r, file=sys.stderr)
    names.extend(r)
seen, main = g.closure(names)
for d in sorted(seen, key=lambda d: (g.decl_module[d], g.decl_range[d][0])):
    print(f"{g.decl_module[d]}\t{d}\t{g.kind[d]}\t{g.decl_range[d][0]}-{g.decl_range[d][1]}")
