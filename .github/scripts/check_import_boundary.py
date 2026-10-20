#!/usr/bin/env python3
"""Enforce the import boundary between the primary theory and FiniteModel.

- FiniteModel modules may import only FiniteModel and non-project modules.
- Primary modules, including the root `TranscendentalSyntax.lean`, must not
  import FiniteModel or the BinaryUnifierCorrespondence bridge; only
  `TranscendentalSyntax/BinaryUnifierCorrespondence.lean` may import both.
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


def is_finite(name):
    return name == FINITE or name.startswith(FINITE + ".")


def check(repo):
    """Return boundary violations for the repository rooted at `repo`."""
    pkg = repo / "TranscendentalSyntax"
    finite_dir = pkg / "FiniteModel"
    violations = []

    def report(path, message):
        violations.append(f"{path.relative_to(repo)}: {message}")

    def scan(path):
        try:
            return imports(path.read_text(encoding="utf-8"))
        except HeaderError as err:
            report(path, err)
            return []

    for old in sorted(pkg.rglob("SourceStellar*.lean")):
        report(old, "obsolete source-provenance filename prefix")

    for module in sorted(finite_dir.rglob("*.lean")):
        for name in scan(module):
            if name.split(".")[0] == "TranscendentalSyntax" and not is_finite(name):
                report(module, f"finite model imports {name}")

    primary = [repo / "TranscendentalSyntax.lean"] + sorted(
        p for p in pkg.rglob("*.lean") if finite_dir not in p.parents)
    for module in primary:
        names = scan(module)
        if module == pkg / "BinaryUnifierCorrespondence.lean":
            continue
        for name in names:
            if is_finite(name) or name == BRIDGE:
                report(module, f"primary module imports {name}")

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
