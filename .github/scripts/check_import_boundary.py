#!/usr/bin/env python3
"""Enforce the import boundaries between the project's libraries.

- FiniteModel modules may import only FiniteModel and non-project modules.
- Primary modules, including the root `TranscendentalSyntax.lean`, must not
  import FiniteModel or the BinaryUnifierCorrespondence bridge; only
  `TranscendentalSyntax/BinaryUnifierCorrespondence.lean` may import both.
- Primary modules, the bridge included, must not import the `Calibration`
  or `Experiments` libraries.
- `Calibration` modules must not import `Experiments`, FiniteModel or the
  bridge; `Experiments` modules must not import FiniteModel or the bridge.
- Every module of a library must be reachable from the library's aggregate
  root (`TranscendentalSyntax.lean`, `Calibration.lean`, `Experiments.lean`),
  because Lake builds, and the axiom audits import, only what a root reaches.
  FiniteModel and the bridge are exempt; CI builds and audits the bridge
  separately.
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
BRIDGE = "TranscendentalSyntax.BinaryUnifierCorrespondence"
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
        is_bridge = module == pkg / "BinaryUnifierCorrespondence.lean"
        for name in names:
            if within(name, CALIBRATION) or within(name, EXPERIMENTS) or (
                    not is_bridge and (is_finite(name) or name == BRIDGE)):
                report(module, f"primary module imports {name}")

    for library, forbidden in ((CALIBRATION, (EXPERIMENTS,)), (EXPERIMENTS, ())):
        for module in library_modules(repo, library):
            for name in scan(module):
                if is_finite(name) or name == BRIDGE or any(within(name, f) for f in forbidden):
                    report(module, f"{library} module imports {name}")

    bridge_file = pkg / "BinaryUnifierCorrespondence.lean"
    for library in PROJECT_ROOTS:
        root, directory = repo / f"{library}.lean", repo / library
        if not root.exists() or not directory.is_dir():
            continue
        members = {p for p in directory.rglob("*.lean")
                   if finite_dir not in p.parents and p != bridge_file}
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

    return violations


def main(argv):
    repo = Path(argv[1]) if len(argv) > 1 else Path.cwd()
    violations = check(repo)
    if violations:
        print("\n".join(violations), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
