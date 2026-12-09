#!/usr/bin/env python3
"""Enforce the import boundaries between the project's libraries.

- FiniteModel modules may import only FiniteModel and non-project modules.
- Primary modules, including the root `TranscendentalSyntax.lean`, must not
  import FiniteModel or the bridge. The bridge is the family of modules
  `TranscendentalSyntax/BinaryUnifier*.lean`; only they may import both.
- Primary modules, the bridge included, must not import the `Calibration`
  or `Experiments` libraries.
- `Calibration` modules must not import `Experiments`, FiniteModel or the
  bridge; `Experiments` modules must not import FiniteModel or the bridge.
- Every module of a library must be reachable from the library's aggregate
  root (`TranscendentalSyntax.lean`, `Calibration.lean`, `Experiments.lean`),
  because Lake builds only what a root reaches, and the library is what the
  roots expose. Every FiniteModel and bridge module must instead be reachable
  from BinaryUnifierCorrespondence, which CI builds separately. The axiom
  audit does not rely on reachability: `CheckAxioms.lean` finds every module
  in the source tree.
- The S0 metadata must exist: `docs/module-roles.tsv`, `docs/module-units.tsv`,
  `docs/layering-exceptions.tsv` and `docs/architecture.md`. A missing file
  fails the check, which never skips a rule for want of its file.
- `docs/module-roles.tsv` lists every module of the three
  libraries with its role (P, S, C or X) and whether the root imports it
  directly. Each module must live in the library its role names, the root
  must import exactly the listed root entries, every public (P) module of
  the main library except the bridge must be one, and `Calibration.lean` and
  `Experiments.lean` must import every module of their library.
- `SourceStellar*.lean` filenames are obsolete.
- `docs/module-units.tsv` gives every module of the three
  libraries, aggregate roots excluded, exactly one row: its target unit
  directory (`TranscendentalSyntax/<Unit>/…` or `Calibration/<Unit>/…`) or
  `deferred`, and, for a calibration, its subject. Every row names a module;
  only `Experiments` modules are deferred. A module whose path already lies in
  a unit directory must have that unit in the map.
- Every import between two modules with a unit, whether or not they have
  moved yet, must follow the unit DAG `UNIT_PREREQUISITES`: a module may
  import a module of its own unit or of a unit its unit depends on,
  transitively. This holds inside the main library, from `Calibration` into
  it, and inside `Calibration`. Imports from or of a deferred module are not
  checked against the DAG; an import of an aggregate root by a module with a
  unit breaks it, since a root has no unit. `docs/layering-exceptions.tsv`
  lists the imports that broke the DAG when it was introduced: an unlisted
  break fails, and so does a listed import that no longer breaks it.
- `docs/architecture.md` states the DAG in a table headed
  `| Unit | Direct prerequisites |`, which must agree with `UNIT_PREREQUISITES`.

FiniteModel is not a default build target, and CI compiles only the modules
the bridge imports, so header parsing fails closed: an unterminated block
comment, an `import` without a module name, or an `import` outside the
module header is reported as a violation.

**The ratchet.** With `--base BASE_ROOT`, the tree at BASE_ROOT is the pull
request's base, and the list of exceptions may only shrink: an exception is the
pair (importing module, imported module), and every exception of the head must
be the image of an exception of the base under the module map. So a new
prohibited import that comes with a matching exception fails, and so does
swapping one exception for another. The map is the file `--map MAP_FILE`, with
lines `<old module><TAB><new module>` as `migration_check.py` writes them after
validating a migration; without it, the map is the identity. For ordinary
development and for a declaration move, `migration_check.py` writes an empty map,
which is the identity too: a declaration move renames no module, so an exception of
the head must be an exception of the base as it stands, and a move that needs a new
prohibited import fails like any other change. A base without any
S0 metadata (unit map, exceptions file and contract) predates the ratchet, and is
reported and skipped; a base with only some of them fails. A BASE_ROOT that is not
a directory is a usage error, so that a mistyped path is never read as a base that
predates S0.

Usage: check_import_boundary.py [REPO_ROOT] [--base BASE_ROOT [--map MAP_FILE]]
"""
import re
import sys
from pathlib import Path

FINITE = "TranscendentalSyntax.FiniteModel"
BRIDGE_PREFIX = "TranscendentalSyntax.BinaryUnifier"
CALIBRATION = "Calibration"
EXPERIMENTS = "Experiments"
PROJECT_ROOTS = ("TranscendentalSyntax", CALIBRATION, EXPERIMENTS)

# The unit DAG of docs/architecture.md: each unit's direct prerequisites. A unit
# may import itself and every unit it reaches through them.
UNIT_PREREQUISITES = {
    "Mathematics": (),
    "Unification": ("Mathematics",),
    "ProofTheory": ("Mathematics",),
    "Stellar": ("Unification",),
    "Behaviours": ("Stellar",),
    "Logic": ("Behaviours", "ProofTheory"),
    "Models": ("Logic",),
}
UNIT_LIBRARIES = ("TranscendentalSyntax", CALIBRATION)  # directories organised by unit
ROLES_FILE = "docs/module-roles.tsv"
UNITS_FILE = "docs/module-units.tsv"
EXCEPTIONS_FILE = "docs/layering-exceptions.tsv"
ARCHITECTURE_FILE = "docs/architecture.md"
REQUIRED_METADATA = (ROLES_FILE, UNITS_FILE, EXCEPTIONS_FILE, ARCHITECTURE_FILE)
S0_METADATA = (UNITS_FILE, EXCEPTIONS_FILE, ARCHITECTURE_FILE)  # what a base before S0 lacks
DAG_TABLE_HEADER = "| Unit | Direct prerequisites |"
DEFERRED = "deferred"
CLAIM = "claim: "


class HeaderError(Exception):
    pass


def strip_comments(text):
    """Remove Lean comments; block comments nest, line comments end at a newline."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise HeaderError("unterminated block comment")
    return "".join(out)


def imports(text):
    """Modules imported by a Lean file.

    Header grammar: [module] [prelude] {[public] [meta] import [all] Name}.
    """
    tokens = strip_comments(text).split()
    names, i = [], 0
    while i < len(tokens) and tokens[i] in ("module", "prelude"):
        i += 1
    while i < len(tokens):
        j = i
        while j < len(tokens) and tokens[j] in ("public", "meta"):
            j += 1
        if j == len(tokens) or tokens[j] != "import":
            break
        j += 1
        if j < len(tokens) and tokens[j] == "all":
            j += 1
        if j == len(tokens) or tokens[j] in ("import", "public", "meta"):
            raise HeaderError("`import` without a module name")
        names.append(tokens[j].replace("«", "").replace("»", ""))
        i = j + 1
    if "import" in tokens[i:]:
        raise HeaderError("`import` outside the module header")
    return names


def within(name, library):
    return name == library or name.startswith(library + ".")


def is_finite(name):
    return within(name, FINITE)


def is_bridge(name):
    """A module of the bridge family, `TranscendentalSyntax.BinaryUnifier*`."""
    return name.startswith(BRIDGE_PREFIX)


def library_modules(repo, library):
    """The aggregate `Library.lean` and every module under `Library/`."""
    root, directory = repo / f"{library}.lean", repo / library
    found = [root] if root.exists() else []
    return found + sorted(directory.rglob("*.lean")) if directory.is_dir() else found


def check(repo, required=REQUIRED_METADATA):
    """Return boundary violations for the repository rooted at `repo`. Each metadata file in
    `required` must exist; the tests of single rules require fewer."""
    pkg = repo / "TranscendentalSyntax"
    finite_dir = pkg / "FiniteModel"
    violations = []

    def report(path, message):
        violations.append(f"{path.relative_to(repo)}: {message}")

    for name in required:
        if not (repo / name).is_file():
            report(repo / name, "is missing, and the S0 contract (docs/architecture.md) requires it")

    cache = {}

    def scan(path):
        if path not in cache:
            try:
                cache[path] = imports(path.read_text(encoding="utf-8"))
            except HeaderError as err:
                report(path, err)
                cache[path] = []
        return cache[path]

    for old in sorted(pkg.rglob("SourceStellar*.lean")):
        report(old, "obsolete source-provenance filename prefix")

    for module in sorted(finite_dir.rglob("*.lean")):
        for name in scan(module):
            if name.split(".")[0] in PROJECT_ROOTS and not is_finite(name):
                report(module, f"finite model imports {name}")

    primary = [repo / "TranscendentalSyntax.lean"] + sorted(
        p for p in pkg.rglob("*.lean") if finite_dir not in p.parents)
    for module in primary:
        names = scan(module)
        in_bridge = module.parent == pkg and is_bridge(f"TranscendentalSyntax.{module.stem}")
        for name in names:
            if within(name, CALIBRATION) or within(name, EXPERIMENTS) or (
                    not in_bridge and (is_finite(name) or is_bridge(name))):
                report(module, f"primary module imports {name}")

    for library, forbidden in ((CALIBRATION, (EXPERIMENTS,)), (EXPERIMENTS, ())):
        for module in library_modules(repo, library):
            for name in scan(module):
                if is_finite(name) or is_bridge(name) or any(within(name, f) for f in forbidden):
                    report(module, f"{library} module imports {name}")

    # The separate bridge build must reach every retained binary unifier module.
    bridge_root = pkg / "BinaryUnifierCorrespondence.lean"
    bridge_members = set(finite_dir.rglob("*.lean")) | set(pkg.glob("BinaryUnifier*.lean"))
    seen, stack = set(), [bridge_root]
    while stack:
        path = stack.pop()
        if path in seen or not path.exists():
            continue
        seen.add(path)
        for name in scan(path):
            target = repo / (name.replace(".", "/") + ".lean")
            if target in bridge_members:
                stack.append(target)
    for module in sorted(bridge_members - seen):
        report(module, "not reachable from TranscendentalSyntax.BinaryUnifierCorrespondence, "
               "so it is neither built nor audited")

    for library in PROJECT_ROOTS:
        root, directory = repo / f"{library}.lean", repo / library
        if not root.exists() or not directory.is_dir():
            continue
        members = {p for p in directory.rglob("*.lean")
                   if finite_dir not in p.parents
                   and not (p.parent == pkg and is_bridge(f"TranscendentalSyntax.{p.stem}"))}
        seen, stack = set(), [root]
        while stack:
            path = stack.pop()
            if path in seen:
                continue
            seen.add(path)
            for name in scan(path):
                target = repo / (name.replace(".", "/") + ".lean")
                if target in members:
                    stack.append(target)
        for module in sorted(members - seen):
            report(module, f"not reachable from {library}.lean, so it is neither built nor audited")

    roles_file = repo / ROLES_FILE
    if roles_file.exists():
        check_roles(repo, roles_file, finite_dir, scan, report)

    if (repo / UNITS_FILE).exists():
        check_units(repo, scan, report)
    if (repo / ARCHITECTURE_FILE).exists():
        check_architecture_doc(repo / ARCHITECTURE_FILE, report)

    return violations


ROLE_LIBRARY = {"P": "TranscendentalSyntax", "S": "TranscendentalSyntax",
                "C": CALIBRATION, "X": EXPERIMENTS}


def check_roles(repo, roles_file, finite_dir, scan, report):
    """Check the module-role list against the libraries and their roots."""
    listed = {}
    for number, line in enumerate(roles_file.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        module, role = fields[0], fields[1] if len(fields) > 1 else ""
        entry = fields[2] if len(fields) > 2 else ""
        if role not in ROLE_LIBRARY or entry not in ("", "root") or module in listed:
            report(roles_file, f"line {number}: malformed or duplicate entry {line!r}")
            continue
        listed[module] = (role, entry)
    files = {".".join(path.relative_to(repo).with_suffix("").parts)
             for library in PROJECT_ROOTS if (repo / library).is_dir()
             for path in (repo / library).rglob("*.lean") if finite_dir not in path.parents}
    for module in sorted(files - set(listed)):
        report(roles_file, f"{module} is missing")
    for module in sorted(set(listed) - files):
        report(roles_file, f"{module} has no module file")
    for module, (role, entry) in sorted(listed.items()):
        if not within(module, ROLE_LIBRARY[role]):
            report(roles_file, f"{module} has role {role} but is not in {ROLE_LIBRARY[role]}")
        if role == "P" and within(module, "TranscendentalSyntax") and not is_bridge(module) and entry != "root":
            report(roles_file, f"public module {module} must be a root entry")
        if entry == "root" and (is_bridge(module) or not within(module, "TranscendentalSyntax")):
            report(roles_file, f"{module} cannot be a root entry")
    root = repo / "TranscendentalSyntax.lean"
    if root.exists():
        imported = set(scan(root))
        entries = {m for m, (_, e) in listed.items() if e == "root"}
        for module in sorted(imported - entries):
            report(root, f"imports {module}, which docs/module-roles.tsv does not list as a root entry")
        for module in sorted(entries - imported):
            report(root, f"does not import {module}, a root entry in docs/module-roles.tsv")
    for library in (CALIBRATION, EXPERIMENTS):
        aggregate = repo / f"{library}.lean"
        if aggregate.exists():
            imported = set(scan(aggregate))
            for module in sorted(m for m in files if within(m, library) and m not in imported):
                report(aggregate, f"does not import {module}")


def allowed_units(prerequisites=None):
    """Each unit with the units it may import: itself and, transitively, its prerequisites.

    Raises ValueError if a prerequisite is not a unit or the prerequisites have a cycle.
    """
    prerequisites = UNIT_PREREQUISITES if prerequisites is None else prerequisites
    allowed, path = {}, []

    def visit(unit):
        if unit not in prerequisites:
            raise ValueError(f"{unit} is not a unit")
        if unit in path:
            raise ValueError("the units have a cycle: " + " -> ".join(path[path.index(unit):] + [unit]))
        if unit not in allowed:
            path.append(unit)
            reached = {unit}
            for prerequisite in prerequisites[unit]:
                reached |= visit(prerequisite)
            path.pop()
            allowed[unit] = frozenset(reached)
        return allowed[unit]

    for unit in prerequisites:
        visit(unit)
    return allowed


def in_dag_order(units):
    """`units` in the order of `UNIT_PREREQUISITES`, for messages."""
    return ", ".join(u for u in UNIT_PREREQUISITES if u in units)


def read_rows(path, width, report):
    """The rows of a TSV file with `width` columns, comment lines skipped, as (line number,
    fields); a row with another number of fields, or an empty one, is reported."""
    rows = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != width or not all(fields):
            report(path, f"line {number}: malformed row {line!r}")
            continue
        rows.append((number, fields))
    return rows


def unit_target(module, target):
    """The (library, unit) that a map row assigns to `module`, or None if it is deferred.

    Raises ValueError if the row is invalid: only `Experiments` modules are deferred, and a
    unit directory is `<Library>/<Unit>/…` in the module's own library."""
    if target == DEFERRED:
        if not within(module, EXPERIMENTS):
            raise ValueError(f"{module} must have a unit: only {EXPERIMENTS} modules are deferred")
        return None
    parts = target.split("/")
    if len(parts) < 2 or parts[0] not in UNIT_LIBRARIES or parts[1] not in UNIT_PREREQUISITES \
            or not all(parts):
        raise ValueError(f"{module} has the unit {target!r}, which is neither {DEFERRED!r} nor a "
                         f"directory <Library>/<Unit>/… with <Library> one of "
                         f"{', '.join(UNIT_LIBRARIES)} and <Unit> one of {in_dag_order(UNIT_PREREQUISITES)}")
    if not within(module, parts[0]):
        raise ValueError(f"{module} has the unit {target}, outside its library")
    return parts[0], parts[1]


def path_unit(module):
    """The (library, unit) of a module whose path already lies in a unit directory, or None."""
    parts = module.split(".")
    if len(parts) > 2 and parts[0] in UNIT_LIBRARIES and parts[1] in UNIT_PREREQUISITES:
        return parts[0], parts[1]
    return None


def check_units(repo, scan, report):
    """Check the unit map against the libraries, and every import against the unit DAG and
    the recorded exceptions."""
    units_file, exceptions_file = repo / UNITS_FILE, repo / EXCEPTIONS_FILE
    modules = {".".join(path.relative_to(repo).with_suffix("").parts): path
               for library in PROJECT_ROOTS if (repo / library).is_dir()
               for path in (repo / library).rglob("*.lean")}
    rows, unit = {}, {}  # unit: module -> (library, unit), or None if deferred
    for number, (module, target, subject) in read_rows(units_file, 3, report):
        if module in rows:
            report(units_file, f"line {number}: a second row for {module}")
            continue
        rows[module] = (number, target, subject)
        if module not in modules:
            report(units_file, f"line {number}: {module} has no module file")
            continue
        try:
            unit[module] = unit_target(module, target)
        except ValueError as err:
            report(units_file, f"line {number}: {err}")
    for module in sorted(set(modules) - set(rows)):
        report(units_file, f"{module} is missing")

    for module in sorted(unit):
        number, target, subject = rows[module]
        placed = path_unit(module)
        if placed is not None and unit[module] != placed:
            report(modules[module], f"lies in the unit directory {'/'.join(placed)}, but "
                   f"{UNITS_FILE} gives it {target}")
        if not within(module, CALIBRATION):
            if subject != "-":
                report(units_file, f"line {number}: {module} is not a calibration, so its subject is '-'")
        elif subject == "-" or (subject.startswith(CLAIM) and not subject[len(CLAIM):].strip()):
            report(units_file, f"line {number}: the calibration {module} needs a subject")
        elif not subject.startswith(CLAIM):
            for name in subject.split(", "):
                if not (within(name, "TranscendentalSyntax") and name in modules):
                    report(units_file, f"line {number}: the subject of {module} names {name!r}, "
                           f"which is not a main-library module of the map; give module names, "
                           f"separated by ', ', or {CLAIM!r} and a source claim")

    allowed = allowed_units()
    breaks = {}  # (importer, imported) -> message
    for module, here in sorted(unit.items()):
        if here is None:
            continue
        for name in scan(modules[module]):
            if name in PROJECT_ROOTS:
                breaks[(module, name)] = f"imports the aggregate root {name}, which has no unit"
            elif unit.get(name) is None or (within(module, "TranscendentalSyntax")
                                            and not within(name, "TranscendentalSyntax")):
                continue  # deferred, outside the libraries, without a valid row, or main to Calibration
            elif unit[name][1] not in allowed[here[1]]:
                breaks[(module, name)] = (
                    f"imports {name} ({unit[name][1]}), against the unit DAG of {ARCHITECTURE_FILE}: "
                    f"{here[1]} may import only {in_dag_order(allowed[here[1]])}")

    listed = {}
    if exceptions_file.exists():
        for number, (importer, imported) in read_rows(exceptions_file, 2, report):
            if (importer, imported) in listed:
                report(exceptions_file, f"line {number}: a second row for {importer} {imported}")
            listed.setdefault((importer, imported), number)
    for (module, name), message in sorted(breaks.items()):
        if (module, name) not in listed:
            report(modules[module], message)
    for (importer, imported), number in sorted(listed.items(), key=lambda item: item[1]):
        if (importer, imported) not in breaks:
            report(exceptions_file, f"line {number}: {importer} no longer imports {imported} "
                   f"against the unit DAG; delete the line")


def dag_table(text):
    """The unit DAG stated by the table headed `DAG_TABLE_HEADER`, as {unit: prerequisites}, or
    None if there is no such table. Cells name units in backquotes."""
    lines = [line.strip() for line in text.splitlines()]
    if DAG_TABLE_HEADER not in lines:
        return None
    table = {}
    for line in lines[lines.index(DAG_TABLE_HEADER) + 2:]:
        if not line.startswith("|"):
            break
        cells = line.strip("|").split("|")
        names = re.findall(r"`([^`]+)`", cells[0])
        table[names[0] if names else cells[0].strip()] = set(
            re.findall(r"`([^`]+)`", cells[1]) if len(cells) > 1 else ())
    return table


def check_architecture_doc(path, report):
    """Check that docs/architecture.md states the unit DAG `UNIT_PREREQUISITES`."""
    table = dag_table(path.read_text(encoding="utf-8"))
    if table is None:
        report(path, f"has no table headed {DAG_TABLE_HEADER!r} stating the unit DAG")
        return
    for unit in sorted(set(table) | set(UNIT_PREREQUISITES)):
        stated, expected = table.get(unit), set(UNIT_PREREQUISITES.get(unit, ()))
        if unit not in UNIT_PREREQUISITES or stated is None or stated != expected:
            report(path, f"its unit DAG gives {unit} the prerequisites "
                   f"{sorted(stated) if stated is not None else 'none, by omission'}, but "
                   f"UNIT_PREREQUISITES in check_import_boundary.py gives "
                   f"{sorted(expected) if unit in UNIT_PREREQUISITES else 'no such unit'}")


def read_module_map(path):
    """The module map in `path`, as {old module: new module}.

    Raises ValueError if a line is not `<old module><TAB><new module>`, or the map is not
    injective."""
    module_map = {}
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 2 or not all(fields):
            raise ValueError(f"{path}: line {number}: expected <old module><TAB><new module>: {line!r}")
        if fields[0] in module_map:
            raise ValueError(f"{path}: line {number}: {fields[0]} is mapped twice")
        module_map[fields[0]] = fields[1]
    if len(set(module_map.values())) != len(module_map):
        raise ValueError(f"{path}: two modules are mapped to one: the map is not injective")
    return module_map


def ratchet(repo, base, module_map):
    """The ratchet: violations if an exception of `repo` is not the image, under
    `module_map`, of an exception of the tree `base`; and notices, for a base without
    S0 metadata, which predates the ratchet."""
    present = [name for name in S0_METADATA if (base / name).is_file()]
    if not present:
        return [], [f"ratchet: the base {base} has none of {', '.join(S0_METADATA)}: it predates "
                    f"S0, so there is no list of exceptions to shrink"]
    if len(present) < len(S0_METADATA):
        missing = ", ".join(name for name in S0_METADATA if name not in present)
        return [f"ratchet: the base {base} has {', '.join(present)} but not {missing}"], []
    violations = []

    def report(path, message):
        violations.append(f"{path}: {message}")

    base_rows = read_rows(base / EXCEPTIONS_FILE, 2, lambda path, message: report(
        f"base {EXCEPTIONS_FILE}", message))
    images = {(module_map.get(a, a), module_map.get(b, b)) for _, (a, b) in base_rows}
    head_file = repo / EXCEPTIONS_FILE
    if not head_file.is_file():
        return [f"{EXCEPTIONS_FILE}: is missing"], []
    for number, (importer, imported) in read_rows(head_file, 2, lambda path, message: None):
        if (importer, imported) not in images:
            report(EXCEPTIONS_FILE, f"line {number}: {importer} {imported} is a new exception: no "
                   f"exception of the base is carried to it by the module map, and the list only shrinks")
    return violations, []


def main(argv):
    """Check the repository that `argv` names, and with `--base`, the ratchet: 0 if there is
    no violation, 1 if there is, and 2 on a usage error."""
    args, base, map_file = argv[1:], None, None
    while len(args) >= 2 and args[-2] in ("--base", "--map"):
        if args[-2] == "--base":
            base = Path(args[-1])
        else:
            map_file = Path(args[-1])
        args = args[:-2]
    if len(args) > 1 or (map_file is not None and base is None):
        print("usage: check_import_boundary.py [REPO_ROOT] [--base BASE_ROOT [--map MAP_FILE]]",
              file=sys.stderr)
        return 2
    if base is not None and not base.is_dir():
        print(f"check_import_boundary.py: the base {base} is not a directory", file=sys.stderr)
        return 2
    repo = Path(args[0]) if args else Path.cwd()
    violations = check(repo)
    if base is not None:
        try:
            module_map = read_module_map(map_file) if map_file is not None else {}
        except (OSError, ValueError) as err:
            violations.append(f"ratchet: the module map cannot be read: {err}")
        else:
            found, notices = ratchet(repo, base, module_map)
            violations += found
            for notice in notices:
                print(notice)
    if violations:
        print("\n".join(violations), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
