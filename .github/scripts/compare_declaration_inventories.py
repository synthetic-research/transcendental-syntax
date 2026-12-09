#!/usr/bin/env python3
"""Compare two declaration inventories, for the migration invariant.

`DeclarationInventory.lean` prints one line per project constant: name,
modules, kind, type hash, value hash, axioms, reducibility and attributes. The
modules column holds the declaring module, or several, separated by commas, for
a constant that Lean generated in each of them, such as an equation lemma.

This script compares an inventory from before a change with one from after it.
Declarations are matched by their exact names, and every difference is reported:
- declarations added and removed;
- declarations whose modules, kind, type, value, axioms, reducibility or
  attributes changed.

For a move, the inventory before it is taken under the move's module map
(`DeclarationInventory.lean --map`), which rewrites the private and auxiliary
names that embed a moved module, and the modules column, as the move does. A
pure move then changes nothing at all, so any reported difference fails, a
module change included: a declaration may move only with its file.

Every reported difference fails the comparison, unless the allow-file, if
given, lists it. Each line of the allow-file is a difference as the report
prints it, `<change><TAB><name>`, where the change is `added`, `removed` or the
column that changed; lines starting with `#` are comments. An allowed difference
that does not occur also fails, so the allow-file states the differences
exactly. CI compares the inventories of a migration with no allow-file
(`docs/architecture.md`, §8).

Usage: compare_declaration_inventories.py BEFORE AFTER [ALLOW]
"""
import sys
from pathlib import Path

FIELDS = ("name", "modules", "kind", "type", "value", "axioms", "reducibility", "attributes")
COLUMNS = FIELDS[1:]
CHANGES = ("added", "removed") + COLUMNS
SHOWN = ("modules", "kind", "axioms", "reducibility", "attributes")  # reported as old -> new


class InventoryError(Exception):
    """A malformed inventory or allow-file."""


def read_inventory(path):
    """The rows of an inventory file, as dicts keyed by `FIELDS`, by name."""
    rows = {}
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        fields = line.split("\t")
        if len(fields) != len(FIELDS) or not all(fields):
            raise InventoryError(f"{path}: line {number}: expected {len(FIELDS)} fields: {line!r}")
        row = dict(zip(FIELDS, fields))
        if row["name"] in rows:
            raise InventoryError(f"{path}: line {number}: {row['name']} is listed twice")
        rows[row["name"]] = row
    return rows


def compare(before, after):
    """The differences between two inventories, given by name, sorted: (change, name,
    detail), where the detail shows the old and the new value of a short column."""
    changes = [("removed", name, "") for name in before.keys() - after.keys()]
    changes += [("added", name, "") for name in after.keys() - before.keys()]
    for name in before.keys() & after.keys():
        for column in COLUMNS:
            old, new = before[name][column], after[name][column]
            if old != new:
                changes.append((column, name, f"{old} -> {new}" if column in SHOWN else ""))
    order = {change: i for i, change in enumerate(CHANGES)}
    return sorted(changes, key=lambda c: (order[c[0]], c[1]))


def read_allowed(path):
    """The differences an allow-file lists, as (change, name) pairs."""
    allowed = []
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 2 or fields[0] not in CHANGES or not fields[1]:
            raise InventoryError(f"{path}: line {number}: expected <change><TAB><name>, with the change "
                                 f"one of {', '.join(CHANGES)}: {line!r}")
        allowed.append((fields[0], fields[1]))
    return allowed


def report(before, after, allowed=()):
    """The comparison's report, as lines, and whether it passes."""
    changes = compare(before, after)
    allowed_set = set(allowed)
    occurring = {(change, name) for change, name, _ in changes}
    unallowed = [c for c in changes if (c[0], c[1]) not in allowed_set]
    lines = [f"Declarations: {len(before)} before, {len(after)} after.",
             f"Differences: {len(changes)}, of which {len(changes) - len(unallowed)} allowed."]
    for change, name, detail in changes:
        mark = "" if (change, name) in allowed_set else "  (not allowed)"
        shown = f"\t{detail}" if detail else ""
        lines.append(f"  {change}\t{name}{shown}{mark}")
    stale = [a for a in allowed if a not in occurring]
    if stale:
        lines.append(f"Allowed differences that do not occur: {len(stale)}.")
        lines += [f"  {change}\t{name}" for change, name in stale]
    return lines, not unallowed and not stale


def main(argv):
    """Compare the inventories named in `argv`: 0 if they agree but for allowed differences,
    1 if not, and 2 on a usage or format error."""
    if len(argv) not in (3, 4):
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    try:
        before, after = read_inventory(argv[1]), read_inventory(argv[2])
        allowed = read_allowed(argv[3]) if len(argv) == 4 else []
    except InventoryError as err:
        print(err, file=sys.stderr)
        return 2
    lines, ok = report(before, after, allowed)
    print("\n".join(lines))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
