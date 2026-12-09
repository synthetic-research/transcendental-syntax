#!/usr/bin/env python3
"""Enforce the import boundaries between the project's libraries.

- Main-library modules, including the root `TranscendentalSyntax.lean`, must
  not import the `Calibration` or `Experiments` libraries, and `Calibration`
  modules must not import `Experiments`.
- The reconstructed library (docs/reconstruction.md) stands on its own: a
  module under one of the directories in `NEW_DIRECTORIES` may import only
  modules under those directories, and modules outside the project. Until the
  old library is deleted, `Sources/` may import it, because it relates the
  sources and the old definitions to the new ones.
- Every module of a library must be reachable from the library's aggregate
  root (`TranscendentalSyntax.lean`, `Calibration.lean`, `Experiments.lean`),
  because Lake builds only what a root reaches. The axiom audit does not rely
  on reachability: `CheckAxioms.lean` finds every module in the source tree.

Header parsing fails closed: an unterminated block comment, an `import`
without a module name, or an `import` outside the module header is reported
as a violation.

Usage: check_import_boundary.py [REPO_ROOT]
"""
import sys
from pathlib import Path

MAIN = "TranscendentalSyntax"
CALIBRATION = "Calibration"
EXPERIMENTS = "Experiments"
LIBRARIES = (MAIN, CALIBRATION, EXPERIMENTS)
# The directories of the reconstructed library (docs/reconstruction.md, section 7).
NEW_DIRECTORIES = ("Terms", "Interactions", "Execution", "Composition", "Testing",
                   "Sources", "Examples")
TRANSITIONAL = ("Sources",)  # may import the old library until it is deleted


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


def within(name, prefix):
    return name == prefix or name.startswith(prefix + ".")


def new_directory(name):
    """The reconstructed-library directory of a main-library module, or None. Only modules
    strictly under the directory count: the old library has modules such as
    `TranscendentalSyntax.Execution` whose names are also directory names."""
    for directory in NEW_DIRECTORIES:
        if name.startswith(f"{MAIN}.{directory}."):
            return directory
    return None


def library_modules(repo, library):
    """The aggregate `Library.lean` and every module under `Library/`."""
    root, directory = repo / f"{library}.lean", repo / library
    found = [root] if root.exists() else []
    return found + sorted(directory.rglob("*.lean")) if directory.is_dir() else found


def module_name(repo, path):
    return ".".join(path.relative_to(repo).with_suffix("").parts)


def check(repo):
    """Return the boundary violations of the repository rooted at `repo`."""
    violations = []

    def report(path, message):
        violations.append(f"{path.relative_to(repo)}: {message}")

    graph = {}
    paths = {}
    for library in LIBRARIES:
        for path in library_modules(repo, library):
            name = module_name(repo, path)
            paths[name] = path
            try:
                graph[name] = imports(path.read_text(encoding="utf-8"))
            except HeaderError as err:
                report(path, err)
                graph[name] = []

    for name, imported in graph.items():
        path = paths[name]
        here = new_directory(name)
        for target in imported:
            if within(name, MAIN) and (within(target, CALIBRATION) or within(target, EXPERIMENTS)):
                report(path, f"imports {target}; the main library must not import "
                             "Calibration or Experiments")
            if within(name, CALIBRATION) and within(target, EXPERIMENTS):
                report(path, f"imports {target}; Calibration must not import Experiments")
            if (here is not None and here not in TRANSITIONAL and target in graph
                    and new_directory(target) is None):
                report(path, f"imports {target}; the reconstructed library must not "
                             "import the old one")

    for library in LIBRARIES:
        if library not in graph:
            continue
        seen, stack = set(), [library]
        while stack:
            current = stack.pop()
            if current in seen:
                continue
            seen.add(current)
            stack.extend(t for t in graph.get(current, []) if t in graph)
        for name in sorted(graph):
            if within(name, library) and name not in seen:
                report(paths[name], f"is not reachable from {library}.lean, so Lake "
                                    "does not build it")
    return violations


def main(argv):
    repo = Path(argv[1]) if len(argv) > 1 else Path(".")
    if not repo.is_dir():
        print(f"{repo}: not a directory", file=sys.stderr)
        return 2
    violations = check(repo.resolve())
    for v in violations:
        print(v)
    if violations:
        print(f"{len(violations)} import-boundary violation(s).")
        return 1
    print("Import boundaries hold.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
