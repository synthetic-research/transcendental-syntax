#!/usr/bin/env python3
"""Compare two declaration inventories, for the migration invariant.

`DeclarationInventory.lean` prints one line per project constant: name,
modules, kind, type hash, value hash and axioms. The modules column holds the
declaring module, or several, separated by commas, for a constant that Lean
generated in each of them, such as an equation lemma. This script compares an
inventory from before a change with one from after it. It reports:
- declarations added and removed;
- declarations whose kind, type, value or axioms changed;
- module changes, separately.

Declarations are matched by name. A private name (`_private.<Module>.0.…`)
or an auxiliary name (an `_aux_…` component, which writes its module with `_`
for `.`) embeds its module, so a move changes it: such names are matched
modulo their module, as the inventory normalises them for hashing, and
reported as matched that way. Where two declarations of one inventory have the
same name modulo their modules, they are matched by their content instead, or
else reported as added and removed.

Every reported change but a module change fails the comparison, unless the
allow-file, if given, lists it. Each line of the allow-file is a change as the
report prints it, `<change><TAB><name>`, where the change is `added`,
`removed`, `kind`, `type`, `value` or `axioms`, and the name is written modulo
its module, as in the report; lines starting with `#` are comments. An allowed
change that does not occur also fails, so the allow-file states the changes
exactly.

Usage: compare_declaration_inventories.py BEFORE AFTER [ALLOW]
"""
import sys
from collections import defaultdict
from pathlib import Path

FIELDS = ("name", "modules", "kind", "type", "value", "axioms")
CONTENT = ("kind", "type", "value", "axioms")
CHANGES = ("added", "removed") + CONTENT


class InventoryError(Exception):
    """A malformed inventory or allow-file."""


def read_inventory(path):
    """The rows of an inventory file, as dicts keyed by `FIELDS`, in file order."""
    rows, seen = [], set()
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        fields = line.split("\t")
        if len(fields) != len(FIELDS) or not all(fields):
            raise InventoryError(f"{path}: line {number}: expected {len(FIELDS)} fields: {line!r}")
        row = dict(zip(FIELDS, fields))
        if row["name"] in seen:
            raise InventoryError(f"{path}: line {number}: {row['name']} is listed twice")
        seen.add(row["name"])
        rows.append(row)
    return rows


def components(name):
    """The components of a name as Lean prints it: split at the dots outside «…»."""
    parts, current, escaped = [], "", False
    for ch in name:
        if ch == "." and not escaped:
            parts.append(current)
            current = ""
            continue
        if ch in "«»":
            escaped = ch == "«"
        current += ch
    return parts + [current]


def without_module(name, module):
    """`name` without `module` where it embeds it, as DeclarationInventory.lean normalises
    names before hashing: a private name `_private.<module>.0.<name>` becomes
    `_private.0.<name>`, and a component `_aux_…` drops the module, written with `_` for
    `.`, after its `_aux_` and after each `_private_`."""
    prefix = f"_private.{module}.0."
    if name.startswith(prefix):
        name = "_private.0." + name[len(prefix):]
    mangled = module.replace(".", "_")

    def drop_module(component):
        """The component without the module, if it is an auxiliary one."""
        if not component.strip("«»").startswith("_aux_"):
            return component
        return component.replace("_aux_" + mangled, "_aux_").replace("_private_" + mangled, "_private_")

    return ".".join(drop_module(c) for c in components(name))


def key(row):
    """The row's name modulo its modules: without each module where the name embeds it."""
    name = row["name"]
    for module in row["modules"].split(","):
        name = without_module(name, module)
    return name


def match(before, after):
    """Pairs of matched rows, then the unmatched rows of `before` and of `after`.

    Rows are matched by name; the rest by name modulo module when that is unique on
    both sides; the rest by name modulo module and content when that is unique; and
    what is left by name modulo module again, now that fewer rows share it."""
    pairs = []
    after_by_name = {row["name"]: row for row in after}
    left = []
    for row in before:
        other = after_by_name.pop(row["name"], None)
        if other is None:
            left.append(row)
        else:
            pairs.append((row, other))
    right = [row for row in after if row["name"] in after_by_name]
    for signature in (key, lambda row: (key(row),) + tuple(row[f] for f in CONTENT), key):
        groups_left, groups_right = defaultdict(list), defaultdict(list)
        for row in left:
            groups_left[signature(row)].append(row)
        for row in right:
            groups_right[signature(row)].append(row)
        matched = set()
        for sig, rows in groups_left.items():
            if len(rows) == 1 and len(groups_right.get(sig, ())) == 1:
                pairs.append((rows[0], groups_right[sig][0]))
                matched.add(id(rows[0]))
                matched.add(id(groups_right[sig][0]))
        left = [row for row in left if id(row) not in matched]
        right = [row for row in right if id(row) not in matched]
    return pairs, left, right


def compare(before, after):
    """The differences between two inventories: (changes, module changes, matched modulo
    module). A change is (change, name modulo module, detail)."""
    pairs, removed, added = match(before, after)
    changes = [("removed", key(row), row["name"]) for row in removed]
    changes += [("added", key(row), row["name"]) for row in added]
    moved, modulo = [], []
    for old, new in pairs:
        for field in CONTENT:
            if old[field] != new[field]:
                detail = f"{old[field]} -> {new[field]}" if field in ("kind", "axioms") else new["name"]
                changes.append((field, key(new), detail))
        if old["modules"] != new["modules"]:
            moved.append((new["name"], old["modules"], new["modules"]))
        if old["name"] != new["name"]:
            modulo.append((old["name"], new["name"]))
    order = {change: i for i, change in enumerate(CHANGES)}
    changes.sort(key=lambda c: (order[c[0]], c[1], c[2]))
    return changes, sorted(moved), sorted(modulo)


def read_allowed(path):
    """The changes an allow-file lists, as (change, name modulo module) pairs."""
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
    changes, moved, modulo = compare(before, after)
    allowed_set = set(allowed)
    occurring = {(change, name) for change, name, _ in changes}
    lines = [f"Declarations: {len(before)} before, {len(after)} after.",
             f"Module changes: {len(moved)}."]
    lines += [f"  {name}: {old} -> {new}" for name, old, new in moved]
    lines.append(f"Matched modulo their module (private or auxiliary names): {len(modulo)}.")
    lines += [f"  {old} -> {new}" for old, new in modulo]
    unallowed = [c for c in changes if (c[0], c[1]) not in allowed_set]
    lines.append(f"Changes: {len(changes)}, of which {len(changes) - len(unallowed)} allowed.")
    for change, name, detail in changes:
        mark = "" if (change, name) in allowed_set else "  (not allowed)"
        shown = "" if detail == name else f"\t{detail}"
        lines.append(f"  {change}\t{name}{shown}{mark}")
    stale = [a for a in allowed if a not in occurring]
    if stale:
        lines.append(f"Allowed changes that do not occur: {len(stale)}.")
        lines += [f"  {change}\t{name}" for change, name in stale]
    return lines, not unallowed and not stale


def main(argv):
    """Compare the inventories named in `argv`: 0 if they agree but for module changes
    and allowed changes, 1 if not, and 2 on a usage or format error."""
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
