#!/usr/bin/env python3
"""Compare two declaration inventories, for the migration invariant.

`DeclarationInventory.lean` prints one line per project constant: name,
modules, kind, type hash, value hash, axioms, reducibility, attributes, parent
and origin. The modules column holds the declaring module, or several,
separated by commas, for a constant that Lean generated in each of them, such
as an equation lemma. The parent and origin columns say which constant a
generated one comes from, and how; an inventory without them, as earlier
versions printed it, is read too.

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

Without `--moves`, the comparison covers the columns from modules to
attributes. With `--moves`, for a declaration move, it covers the parent and
origin columns too, and both inventories must have them: the inventory before
the move is taken as if the listed declarations had moved
(`DeclarationInventory.lean --moves`), and the one after it with the same names
for realised constants (`--realised`). A constant whose origin is `realised` on
both sides is compared in every column but its modules: Lean realises it in each
module that needs it, so its modules follow the code that uses it. A declaration
moved without a row then shows as a change of modules, or for a private one as a
removed and an added name, and a listed declaration that did not move as the
reverse change. An allow-file may also name the parent and origin columns.

Usage: compare_declaration_inventories.py [--moves] BEFORE AFTER [ALLOW]
"""
import sys
from pathlib import Path

FIELDS = ("name", "modules", "kind", "type", "value", "axioms", "reducibility", "attributes")
ORIGIN_FIELDS = ("parent", "origin")  # the columns that follow, compared only under --moves
COLUMNS = FIELDS[1:]
MOVE_COLUMNS = COLUMNS + ORIGIN_FIELDS
CHANGES = ("added", "removed") + COLUMNS
MOVE_CHANGES = CHANGES + ORIGIN_FIELDS
SHOWN = ("modules", "kind", "axioms", "reducibility", "attributes") + ORIGIN_FIELDS  # old -> new


class InventoryError(Exception):
    """A malformed inventory or allow-file."""


def read_inventory(path, moves=False):
    """The rows of an inventory file, as dicts keyed by `FIELDS`, and `ORIGIN_FIELDS` if the
    file has them, by name. With `moves`, every row must have them."""
    rows = {}
    counts = (len(FIELDS) + len(ORIGIN_FIELDS),) if moves else (len(FIELDS), len(FIELDS) + len(ORIGIN_FIELDS))
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        fields = line.split("\t")
        if len(fields) not in counts or not all(fields):
            expected = " or ".join(str(count) for count in counts)
            raise InventoryError(f"{path}: line {number}: expected {expected} fields: {line!r}")
        row = dict(zip(FIELDS + ORIGIN_FIELDS, fields))
        if row["name"] in rows:
            raise InventoryError(f"{path}: line {number}: {row['name']} is listed twice")
        rows[row["name"]] = row
    return rows


def compare(before, after, moves=False):
    """The differences between two inventories, given by name, sorted: (change, name,
    detail), where the detail shows the old and the new value of a short column. With `moves`,
    the parent and origin columns are compared too, and a realised constant's modules are not."""
    changes = [("removed", name, "") for name in before.keys() - after.keys()]
    changes += [("added", name, "") for name in after.keys() - before.keys()]
    for name in before.keys() & after.keys():
        realised = moves and before[name]["origin"] == after[name]["origin"] == "realised"
        for column in MOVE_COLUMNS if moves else COLUMNS:
            if realised and column == "modules":
                continue
            old, new = before[name][column], after[name][column]
            if old != new:
                changes.append((column, name, f"{old} -> {new}" if column in SHOWN else ""))
    order = {change: i for i, change in enumerate(MOVE_CHANGES)}
    return sorted(changes, key=lambda c: (order[c[0]], c[1]))


def read_allowed(path, moves=False):
    """The differences an allow-file lists, as (change, name) pairs. With `moves`, a change may
    also be in the parent or the origin column."""
    allowed = []
    changes = MOVE_CHANGES if moves else CHANGES
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 2 or fields[0] not in changes or not fields[1]:
            raise InventoryError(f"{path}: line {number}: expected <change><TAB><name>, with the change "
                                 f"one of {', '.join(changes)}: {line!r}")
        allowed.append((fields[0], fields[1]))
    return allowed


def report(before, after, allowed=(), moves=False):
    """The comparison's report, as lines, and whether it passes."""
    changes = compare(before, after, moves)
    allowed_set = set(allowed)
    occurring = {(change, name) for change, name, _ in changes}
    unallowed = [c for c in changes if (c[0], c[1]) not in allowed_set]
    lines = ["Compared as a declaration move: every column, parent and origin included, but the "
             "modules of a realised constant."] if moves else []
    lines += [f"Declarations: {len(before)} before, {len(after)} after.",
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
    moves = argv[1:2] == ["--moves"]
    args = argv[2:] if moves else argv[1:]
    if len(args) not in (2, 3):
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    try:
        before, after = read_inventory(args[0], moves), read_inventory(args[1], moves)
        allowed = read_allowed(args[2], moves) if len(args) == 3 else []
    except InventoryError as err:
        print(err, file=sys.stderr)
        return 2
    lines, ok = report(before, after, allowed, moves)
    print("\n".join(lines))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
