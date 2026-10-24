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
- `docs/module-roles.tsv`, when present, lists every module of the three
  libraries with its role (P, S, C or X) and whether the root imports it
  directly. Each module must live in the library its role names, the root
  must import exactly the listed root entries, every public (P) module of
  the main library except the bridge must be one, and `Calibration.lean` and
  `Experiments.lean` must import every module of their library.
- `SourceStellar*.lean` filenames are obsolete.

FiniteModel is not a default build target, and CI compiles only the modules
the bridge imports, so header parsing fails closed: an unterminated block
comment, an `import` without a module name, or an `import` outside the
module header is reported as a violation.

Usage: check_import_boundary.py [REPO_ROOT]
"""
import sys
from pathlib import Path

FINITE = "TranscendentalSyntax.FiniteModel"
BRIDGE_PREFIX = "TranscendentalSyntax.BinaryUnifier"
CALIBRATION = "Calibration"
EXPERIMENTS = "Experiments"
PROJECT_ROOTS = ("TranscendentalSyntax", CALIBRATION, EXPERIMENTS)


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


def check(repo):
    """Return boundary violations for the repository rooted at `repo`."""
    pkg = repo / "TranscendentalSyntax"
    finite_dir = pkg / "FiniteModel"
    violations = []

    def report(path, message):
        violations.append(f"{path.relative_to(repo)}: {message}")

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

    roles_file = repo / "docs" / "module-roles.tsv"
    if roles_file.exists():
        check_roles(repo, roles_file, finite_dir, scan, report)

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


def main(argv):
    repo = Path(argv[1]) if len(argv) > 1 else Path.cwd()
    violations = check(repo)
    if violations:
        print("\n".join(violations), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
