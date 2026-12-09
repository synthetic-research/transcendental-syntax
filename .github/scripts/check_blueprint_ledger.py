#!/usr/bin/env python3
"""Check the declarations named in the blueprint's §2 against the built libraries.

§2 of `docs/module-ownership-blueprint.md` maps the sources' notions and
claims to Lean declarations. In each of its tables headed
`| Source | Declarations (module) | Status |`, the declarations column lists
backticked names, and a parenthesised group of backticked module names files
every name before it, back to the previous group, under those modules:

    `A`, `B` (`M`); `C` (`N`, `O`)

files `A` and `B` under `M`, and `C` under `N` and `O`. Prose after a
group's module names, as in "(`M`, moved there from `P`)", is ignored. Module
names are written without their library prefix, unless two libraries have a
module of that name; `Calibration` and `Experiments` file a name under any
module of that library.

The check fails if, in the declarations column of §2:
- a backticked name matches no declaration and no module of the project's
  libraries, the bridge included;
- it matches only declarations or modules outside the modules it is filed
  under, or it is filed under no module;
- a group's module name names no module, or names modules in two libraries
  (an ambiguous name is never resolved by preferring one library);
- a row does not have three cells, as GitHub splits it, or the column has an
  unmatched backtick or parenthesis;
- a table of §2 has any header other than the ledger's or
  `| Source | Status |`, the header of the table of what is not yet
  formalised, which names no declarations. So a ledger table whose header is
  edited fails the check instead of dropping out of it.

A name matches a declaration whose full name ends with it, component by
component: `PresentationEquiv.refl` matches
`TranscendentalSyntax.SourceStellar.RawConstellation.PresentationEquiv.refl`.
Private declarations do not count, since they are not part of a module's
interface. A name may also be a module, as `ProofStructureExamples` filed
under `Calibration` is. Backticked text that is not a Lean identifier, such
as `Φ′ = ∅`, is notation and is not checked.

The declarations come from ListDeclarations.lean, run from the repository
root after `lake build` and
`lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/ListDeclarations.lean > declarations.tsv
    python3 .github/scripts/check_blueprint_ledger.py declarations.tsv

Usage: check_blueprint_ledger.py DECLARATIONS [BLUEPRINT]
"""
import sys
import unicodedata
from collections import defaultdict
from pathlib import Path

BLUEPRINT = Path("docs/module-ownership-blueprint.md")
HEADER = ["Source", "Declarations (module)", "Status"]
OTHER_HEADERS = (["Source", "Status"],)
LIBRARIES = ("Calibration", "Experiments")
MODULE_PREFIXES = ("TranscendentalSyntax.", "Calibration.", "Experiments.",
                   "TranscendentalSyntax.FiniteModel.")


def is_letter_like(c):
    """Lean's `isLetterLike`: Greek except λ, Π and Σ, Coptic, letter-like symbols."""
    v = ord(c)
    return ((0x3B1 <= v <= 0x3C9 and v != 0x3BB) or
            (0x391 <= v <= 0x3A9 and v not in (0x3A0, 0x3A3)) or
            0x3CA <= v <= 0x3FB or 0x1F00 <= v <= 0x1FFE or
            0x2100 <= v <= 0x214F or 0x1D49C <= v <= 0x1D59F)


def is_subscript(c):
    v = ord(c)
    return 0x2080 <= v <= 0x2089 or 0x2090 <= v <= 0x209C or 0x1D62 <= v <= 0x1D6A


def is_id_first(c):
    return (c.isascii() and c.isalpha()) or c == "_" or is_letter_like(c)


def is_id_rest(c):
    return (is_id_first(c) or (c.isascii() and c.isdigit()) or c in "'!?" or
            is_subscript(c))


def is_identifier(text):
    """Whether `text` is a dotted Lean identifier, without `«»` escapes."""
    text = unicodedata.normalize("NFC", text)
    return all(part and is_id_first(part[0]) and all(map(is_id_rest, part[1:]))
               for part in text.split("."))


def split_cells(line):
    """Split a table row into cells as GitHub does: on every `|` but `\\|`.

    A `|` inside a code span splits too, so it must be written `\\|` there.
    """
    cells, cur, i = [], [], 0
    while i < len(line):
        if line.startswith("\\|", i):
            cur.append("\\|")
            i += 2
        elif line[i] == "|":
            cells.append("".join(cur))
            cur = []
            i += 1
        else:
            cur.append(line[i])
            i += 1
    cells.append("".join(cur))
    if cells and not cells[0].strip():
        cells = cells[1:]
    if cells and not cells[-1].strip():
        cells = cells[:-1]
    return [c.strip() for c in cells]


def lex(cell):
    """Code spans, parentheses outside them, and the text between, in order.

    Yields ("code", text), ("open", None), ("close", None) and ("text", text)
    items. Raises ValueError on an unmatched backtick.
    """
    items, i = [], 0
    while i < len(cell):
        ch = cell[i]
        if ch == "`":
            end = cell.find("`", i + 1)
            if end < 0:
                raise ValueError("unmatched backtick")
            items.append(("code", cell[i + 1:end]))
            i = end + 1
        elif ch in "()":
            items.append(("open" if ch == "(" else "close", None))
            i += 1
        else:
            j = i
            while j < len(cell) and cell[j] not in "`()":
                j += 1
            items.append(("text", cell[i:j]))
            i = j
    return items


SEPARATORS = (",", ";", "and", ", and")


def parse_declarations(cell):
    """The names of a declarations cell, each with the modules it is filed under.

    Returns (names, module_names): names is a list of (name, modules) pairs,
    where modules is the tuple of module names of the first group after the
    name, empty if there is none; module_names lists every group's module
    names. A group is a parenthesis whose content starts with a code span: its
    leading run of code spans, separated by commas, semicolons or "and", names
    the modules. Raises ValueError on an unmatched backtick or parenthesis.
    """
    items = lex(cell)
    pending, names, module_names = [], [], []
    depth, i = 0, 0
    while i < len(items):
        kind, value = items[i]
        if kind == "open":
            j = i + 1
            if j < len(items) and items[j][0] == "text" and not items[j][1].strip():
                j += 1
            if depth == 0 and j < len(items) and items[j][0] == "code":
                modules = [items[j][1]]
                j += 1
                while (j + 1 < len(items) and items[j][0] == "text" and
                       items[j][1].strip() in SEPARATORS and items[j + 1][0] == "code"):
                    modules.append(items[j + 1][1])
                    j += 2
                inner = 1
                while j < len(items) and inner:
                    inner += {"open": 1, "close": -1}.get(items[j][0], 0)
                    j += 1
                if inner:
                    raise ValueError("unmatched parenthesis")
                module_names.extend(modules)
                names.extend((name, tuple(modules)) for name in pending)
                pending = []
                i = j
                continue
            depth += 1
        elif kind == "close":
            depth -= 1
            if depth < 0:
                raise ValueError("unmatched parenthesis")
        elif kind == "code" and is_identifier(value):
            pending.append(value)
        i += 1
    if depth:
        raise ValueError("unmatched parenthesis")
    names.extend((name, ()) for name in pending)
    return names, module_names


def ledger_rows(lines):
    """(line number, declarations cell) for each row of §2's ledger tables.

    Also returns the problems found while reading the tables, as
    (line number, message) pairs, the number being None for the whole section.
    """
    start = next((i for i, line in enumerate(lines) if line.startswith("## 2.")), None)
    if start is None:
        return [], [(None, "no section starting with '## 2.'")]
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith("## ")),
               len(lines))
    rows, problems, in_table, in_ledger, tables = [], [], False, False, 0
    for i in range(start, end):
        line, number = lines[i], i + 1
        if not line.startswith("|"):
            in_table = in_ledger = False
            continue
        cells = split_cells(line)
        if not in_table:
            in_table = True
            if cells == HEADER:
                in_ledger, tables = True, tables + 1
            elif cells not in OTHER_HEADERS:
                problems.append((number, f"a table headed | {' | '.join(cells)} |, where §2 "
                                 f"allows only | {' | '.join(HEADER)} | and "
                                 f"| {' | '.join(OTHER_HEADERS[0])} |"))
            continue
        if not in_ledger or all(set(c) <= set("-: ") for c in cells):
            continue
        if len(cells) != len(HEADER):
            problems.append((number, f"expected {len(HEADER)} cells, found {len(cells)}"))
            continue
        rows.append((number, cells[1]))
    if not tables:
        problems.append((None, f"§2 has no table headed | {' | '.join(HEADER)} |"))
    return rows, problems


def read_declarations(path):
    """Read ListDeclarations.lean's output.

    A line with one field is a module; a line `module<TAB>name` is a
    declaration of that module, and a third field `private` marks a private
    one. Returns the modules, the public declarations and the private ones,
    each declaration as a (name, module) pair.
    """
    modules, public, private = set(), [], []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        fields = line.split("\t")
        if len(fields) == 1 and fields[0]:
            modules.add(fields[0])
        elif len(fields) == 2:
            public.append((fields[1], fields[0]))
        elif len(fields) == 3 and fields[2] == "private":
            private.append((fields[1], fields[0]))
        elif line.strip():
            raise ValueError(f"{path}: unexpected line {line!r}")
    return modules, public, private


def suffix_index(entries):
    """Map each trailing run of components of each name to its (name, module) pairs."""
    index = defaultdict(set)
    for name, module in entries:
        parts = name.split(".")
        for k in range(len(parts)):
            index[".".join(parts[k:])].add((name, module))
    return index


class Index:
    """The project's modules and declarations, looked up by trailing components."""

    def __init__(self, modules, public, private=()):
        self.modules = set(modules)
        self.public = suffix_index(list(public) + [(m, m) for m in self.modules])
        self.private = suffix_index(private)

    def matches(self, name):
        """(full name, module) of each public declaration or module ending with `name`."""
        return self.public.get(name, set())

    def private_matches(self, name):
        return self.private.get(name, set())

    def module_filter(self, token):
        """A predicate on modules for a group's module name, or None if it names none."""
        if token in LIBRARIES:
            return lambda m: m == token or m.startswith(token + ".")
        found = self.modules_named(token)
        return found.__contains__ if found else None

    def modules_named(self, token):
        """The modules a module token names: itself, or itself after one library prefix."""
        return {token, *(p + token for p in MODULE_PREFIXES)} & self.modules


def places(found):
    return ", ".join(sorted({module for _, module in found})[:3])


def check_rows(index, rows):
    """Violations among (line number, declarations cell) rows, and the count of names."""
    violations, checked = [], 0
    for number, cell in rows:
        try:
            names, module_names = parse_declarations(cell)
        except ValueError as err:
            violations.append((number, f"{err} in the declarations column"))
            continue
        for token in module_names:
            if index.module_filter(token) is None:
                violations.append((number, f"module `{token}` names no module"))
            elif token not in LIBRARIES and len(index.modules_named(token)) > 1:
                named = ", ".join(sorted(index.modules_named(token)))
                violations.append((number, f"module `{token}` names more than one module "
                                   f"({named}); write its full name"))
        for name, filed in names:
            checked += 1
            found = index.matches(name)
            if not found:
                hidden = index.private_matches(name)
                detail = f"; it is private in {places(hidden)}" if hidden else ""
                violations.append((number, f"`{name}` matches no declaration or module{detail}"))
            elif not filed:
                violations.append((number, f"`{name}` is filed under no module; "
                                   f"it is in {places(found)}"))
            else:
                filters = [f for f in map(index.module_filter, filed) if f]
                if filters and not any(f(m) for _, m in found for f in filters):
                    violations.append((number, f"`{name}` is filed under {', '.join(filed)} "
                                       f"but is in {places(found)}"))
    return violations, checked


def check(declarations_path, blueprint_path):
    """Return the ledger's violations, as printable lines, and the count of names."""
    index = Index(*read_declarations(declarations_path))
    lines = Path(blueprint_path).read_text(encoding="utf-8").splitlines()
    rows, problems = ledger_rows(lines)
    violations, checked = check_rows(index, rows)
    report = [f"{blueprint_path}:{number}: {message}" if number else f"{blueprint_path}: {message}"
              for number, message in problems + violations]
    return report, checked


def main(argv):
    if len(argv) not in (2, 3):
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    blueprint = Path(argv[2]) if len(argv) > 2 else BLUEPRINT
    report, checked = check(Path(argv[1]), blueprint)
    if report:
        print("\n".join(report), file=sys.stderr)
        print(f"{len(report)} problem(s) in the declarations column of {blueprint} §2.",
              file=sys.stderr)
        return 1
    print(f"Checked {checked} declaration names in {blueprint} §2: each is a declaration "
          "or module in a module it is filed under.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
