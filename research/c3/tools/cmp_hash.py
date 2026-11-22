import sys
def load(p):
    d = {}
    for line in open(p):
        parts = line.rstrip("\n").split("\t")
        if len(parts) == 2: d[parts[0]] = parts[1]
    return d
a, b = load(sys.argv[1]), load(sys.argv[2])
missing = [n for n in a if n not in b]; changed = [n for n in a if n in b and a[n] != b[n]]
added = [n for n in b if n not in a]
print("baseline", len(a), "now", len(b), "missing", len(missing), "changed", len(changed), "added", len(added))
for n in missing: print("MISSING", n)
for n in changed: print("CHANGED", n)
if len(sys.argv) > 3:
    for n in added: print("ADDED", n)
