#!/usr/bin/env python3
"""Decide a pull request's mode, and validate a migration's module map or a declaration
move's list of moves.

Git proposes which `.lean` files a pull request renames; the checks here are the
authority (`docs/architecture.md`, §8). The script compares the `.lean` files of
two trees, BASE before the pull request and HEAD after it, outside `.git` and
`.lake`, and its list of declaration moves, and decides the mode:

- a **declaration move** if the pull request adds rows to the list of declaration
  moves. Its module map is the identity;
- otherwise a **pure migration** if git detects a rename of a `.lean` file, or if
  the pull request both deletes a `.lean` file and adds another, which may be a
  rename that git did not detect;
- **ordinary development** otherwise. Its module map is the identity.

For a pure migration, git's rename detection (`git diff --no-index -M75%`)
proposes the renames, and the script validates them:

1. **Completeness.** Every deleted `.lean` file is paired with an added one, and
   every added one with a deleted one, so a relocation git did not detect fails.
2. **Uniqueness.** No file is a candidate for two pairings, and git's pairs are
   exactly the candidates. A candidate is a deleted and an added file whose
   similarity, as git estimates it, reaches the threshold; where a file has two,
   git would pick one, and the check fails instead.
3. **Permitted changes.** Every changed `.lean` file, renamed or not, equals its
   base version or its rename source once import lines are dropped and the map is
   applied to module names (the source check). A wrong pairing therefore fails.

The module map pairs each renamed library module with its new name. It is
written only if all three checks pass, so only a validated map reaches
`DeclarationInventory.lean --map` and `check_import_boundary.py --map`.

The source check drops the import lines of each file's header: the lines before its
first command, which hold only blank lines, comments, `module`, `prelude` and lines
that start with `import`, `public import`, `meta import` or `public meta import`. A
line after the header that merely starts with `import`, such as a line of a docstring,
is kept. The check splits the rest into words (letters,
digits, `_`, `'`, `!` and `?`, joined by `.` or `/`) and what lies between them.
What lies between must be equal, and so must each word, unless the old word names
a renamed module and the new word names its image: in full
(`TranscendentalSyntax.Syntax`), without the library (`Syntax`), or as a path
(`TranscendentalSyntax/Syntax.lean`, with or without `.lean`, or `Syntax.lean`).

The list of declaration moves, `docs/declaration-moves.tsv`, records every
declaration that a pull request moved from one module to another while both files
stayed in place. Its first line is the header `declaration<TAB>from<TAB>to`, and
each row is a move: the declaration's full name, as Lean prints it, the module it
leaves and the module it enters. The list is cumulative, so in every mode the check
fails if the pull request deletes the list, removes or changes one of its rows, or
writes a line that is neither the header nor a row. The rows it adds are its moves,
compared as a multiset, so their order does not matter. For a declaration move:

1. **Files.** The pull request renames and deletes no `.lean` file: file moves and
   declaration moves go in separate pull requests. Every `.lean` file it adds is a
   module that one of its moves enters.
2. **Rows.** Each move leaves a module of BASE and enters a module of HEAD, other
   than the one it leaves. A declaration written as a private name,
   `_private.<module>.0.<name>`, leaves that module. No declaration is listed twice,
   with or without its private prefix.

These checks look at files and names only. That the listed declarations moved, and
that nothing else changed, is the inventories' check:
`DeclarationInventory.lean --moves` takes BASE's inventory as if the moves had been
made, and `compare_declaration_inventories.py --moves` compares it with HEAD's.

Usage: migration_check.py BASE HEAD OUT [--github-output FILE]

Writes to the directory OUT:
- `migration-check.txt`, the report: the mode, the size of the list of moves and
  the moves, the renames git proposes with their similarity, the module map, and
  every failure;
- `renames.tsv`, the renames git proposes: `<similarity><TAB><old path><TAB><new path>`;
- `module-map.tsv`, the validated map: `<old module><TAB><new module>`, empty for
  ordinary development and for a declaration move, and not written if a check fails;
- `declaration-moves.tsv`, for a declaration move whose checks pass, the moves: the
  list's header and the rows the pull request adds, in the head's order.

With `--github-output FILE`, appends `mode=moves`, `mode=migration` or
`mode=ordinary`, and `map=valid` or `map=invalid`, to FILE. Exits with 0 if the
checks pass, 1 if one fails, and 2 on a usage or git error, including a BASE or
HEAD that is not a directory and a directory under them that cannot be read. Before
checking, it removes the map and the moves an earlier run left in OUT, so a later
step never reads a map or moves that this run did not validate.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

LIBRARIES = ("TranscendentalSyntax", "Calibration", "Experiments")
SKIPPED_DIRECTORIES = {".git", ".lake"}
MOVES_FILE = "docs/declaration-moves.tsv"  # the list of declaration moves, relative to a tree
MOVES_HEADER = "declaration\tfrom\tto"
THRESHOLD = 75  # percent, as in git's -M75%
MAX_SCORE = 60000.0  # git's scale for similarity (diffcore.h)
MINIMUM_SCORE = int(MAX_SCORE * THRESHOLD / 100)
HASHBASE = 107927  # git's span hash modulus (diffcore-delta.c)
USAGE = "usage: migration_check.py BASE HEAD OUT [--github-output FILE]"
IMPORT_LINE = re.compile(r"[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import(?:[ \t]|$)")
WORD = re.compile(r"([\w'!?]+(?:[./][\w'!?]+)*)")


class GitError(Exception):
    """Git failed, or printed what the script cannot read."""


def raise_error(error):
    """Raise `error`: `os.walk` would otherwise skip a directory it cannot read."""
    raise error


def lean_files(tree):
    """The `.lean` files under `tree`, outside `.git` and `.lake`, as {POSIX path relative
    to `tree`: absolute path}. A directory that cannot be read raises `OSError`."""
    found = {}
    for directory, subdirectories, files in os.walk(tree, onerror=raise_error):
        subdirectories[:] = sorted(d for d in subdirectories if d not in SKIPPED_DIRECTORIES)
        for name in files:
            if name.endswith(".lean"):
                path = Path(directory, name)
                found[path.relative_to(tree).as_posix()] = path
    return found


def module_name(path):
    """The library module that a `.lean` path names, or None for a file outside the
    libraries."""
    parts = path[:-len(".lean")].split("/")
    return ".".join(parts) if parts[0] in LIBRARIES else None


def git_renames(base_files, head_files, deleted, added):
    """The renames git proposes from the `deleted` files to the `added` ones, as
    (similarity in percent, old path, new path), sorted; and the files it leaves
    unpaired, as (deleted, added)."""
    with tempfile.TemporaryDirectory() as tmp:
        for side, files, paths in (("a", base_files, deleted), ("b", head_files, added)):
            Path(tmp, side).mkdir()
            for path in paths:
                target = Path(tmp, side, path)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(files[path], target)
        result = subprocess.run(
            ["git", "diff", "--no-index", "--no-color", "--no-ext-diff", "--name-status", "-z",
             f"-M{THRESHOLD}%", "-l0", "a", "b"], cwd=tmp, capture_output=True)
    if result.returncode not in (0, 1):
        raise GitError(f"git diff failed: {result.stderr.decode('utf-8', 'replace').strip()}")
    fields = result.stdout.decode("utf-8").split("\0")
    renames, unpaired_deleted, unpaired_added = [], [], []
    i = 0
    while i < len(fields) and fields[i]:
        status = fields[i]
        if status[0] == "R" and status[1:].isdigit() and i + 2 < len(fields):
            renames.append((int(status[1:]), strip_side(fields[i + 1], "a"), strip_side(fields[i + 2], "b")))
            i += 3
        elif status in ("D", "A") and i + 1 < len(fields):
            side = "a" if status == "D" else "b"
            (unpaired_deleted if status == "D" else unpaired_added).append(strip_side(fields[i + 1], side))
            i += 2
        else:
            raise GitError(f"unexpected entry in git's output: {fields[i:i + 3]!r}")
    return sorted(renames), (sorted(unpaired_deleted), sorted(unpaired_added))


def strip_side(path, side):
    """`path`, as git printed it, without the directory `side` it was staged under."""
    if not path.startswith(side + "/"):
        raise GitError(f"git printed {path!r}, outside {side}/")
    return path[len(side) + 1:]


def spans(data):
    """Git's estimate of a file's content: the number of bytes under each span hash, where a
    span ends at a newline or after 64 bytes, and a CR before an LF is skipped in text
    (`hash_chars` in git's diffcore-delta.c)."""
    is_text = 0 not in data[:8000]
    counts = {}
    n = accum1 = accum2 = 0
    size = len(data)
    i = 0
    while i < size:
        c = data[i]
        i += 1
        if is_text and c == 13 and i < size and data[i] == 10:
            continue
        old_1 = accum1
        accum1 = ((accum1 << 7) ^ (accum2 >> 25)) & 0xFFFFFFFF
        accum2 = ((accum2 << 7) ^ (old_1 >> 25)) & 0xFFFFFFFF
        accum1 = (accum1 + c) & 0xFFFFFFFF
        n += 1
        if n < 64 and c != 10:
            continue
        key = ((accum1 + accum2 * 0x61) & 0xFFFFFFFF) % HASHBASE
        counts[key] = counts.get(key, 0) + n
        n = accum1 = accum2 = 0
    if n > 0:
        key = ((accum1 + accum2 * 0x61) & 0xFFFFFFFF) % HASHBASE
        counts[key] = counts.get(key, 0) + n
    return counts


def similarity(source, destination):
    """Git's similarity score, out of `MAX_SCORE`, of a deleted file and an added one, each
    given as (size, spans): the bytes of the destination that the source supplies, over the
    larger size, and 0 if the sizes differ too much for the threshold (`estimate_similarity`
    in git's diffcore-rename.c)."""
    (source_size, source_spans), (destination_size, destination_spans) = source, destination
    max_size, base_size = max(source_size, destination_size), min(source_size, destination_size)
    if max_size * (MAX_SCORE - MINIMUM_SCORE) < (max_size - base_size) * MAX_SCORE:
        return 0
    if not destination_size:
        return 0
    copied = sum(min(count, destination_spans.get(key, 0)) for key, count in source_spans.items())
    return int(copied * MAX_SCORE / max_size)


def percent(score):
    """A similarity score as git prints it: whole percent, rounded down."""
    return int(score * 100 / MAX_SCORE)


def candidates(base_files, head_files, deleted, added):
    """Every (deleted, added) pair whose similarity reaches the threshold, with its score. Git
    pairs byte-identical files before it estimates anything, at 100%, empty files included, so
    such a pair scores `MAX_SCORE`; every other pair is still estimated, so that an exact match
    hides no ambiguity."""
    def estimate(files, path):
        data = files[path].read_bytes()
        return data, (len(data), spans(data))
    sources = {path: estimate(base_files, path) for path in deleted}
    destinations = {path: estimate(head_files, path) for path in added}
    found = {}
    for old, (old_data, source) in sources.items():
        for new, (new_data, destination) in destinations.items():
            score = MAX_SCORE if old_data == new_data else similarity(source, destination)
            if score >= MINIMUM_SCORE:
                found[(old, new)] = score
    return found


def outside_comments(line, depth):
    """The text of `line` outside comments, for a line that starts inside `depth` nested block
    comments, and the depth at its end. A doc comment (`/--` or `/-!`) opens a command, so it
    counts as text."""
    text, i = [], 0
    while i < len(line):
        if depth == 0 and line.startswith("--", i):
            break
        if line.startswith("/-", i) and (depth > 0 or not line.startswith(("/--", "/-!"), i)):
            depth, i = depth + 1, i + 2
        elif depth > 0 and line.startswith("-/", i):
            depth, i = depth - 1, i + 2
        else:
            if depth == 0:
                text.append(line[i])
            i += 1
    return "".join(text), depth


def without_imports(text):
    """`text` without the import lines of its header. The header ends at the first line with
    text outside comments other than `module` or `prelude`; a line that starts with `import`
    inside a comment, or after the header, is kept."""
    kept, depth, header = [], 0, True
    for line in text.splitlines(keepends=True):
        if header:
            rest, after = outside_comments(line, depth)
            is_import = depth == 0 and IMPORT_LINE.match(line)
            depth = after  # an import line may open a block comment
            if is_import:
                continue
            header = rest.strip() in ("", "module", "prelude")
        kept.append(line)
    return "".join(kept)


def module_forms(module_map):
    """Each way a source file may write a renamed module, with the ways it may write its
    image: {old form: {new forms}}."""
    forms = {}
    for old, new in module_map.items():
        old_path, new_path = old.replace(".", "/"), new.replace(".", "/")
        pairs = [(old, new), (old_path, new_path), (old_path + ".lean", new_path + ".lean")]
        if "." in old and "." in new:
            old_short, new_short = old.split(".", 1)[1], new.split(".", 1)[1]
            pairs += [(old_short, new_short),
                      (old_short.replace(".", "/") + ".lean", new_short.replace(".", "/") + ".lean")]
        for old_form, new_form in pairs:
            forms.setdefault(old_form, set()).add(new_form)
    return forms


def source_difference(old_text, new_text, forms):
    """The first place where `new_text` differs from `old_text`, other than in import lines
    and in module names that `forms` rewrites, as a message; None if there is none."""
    old_parts = WORD.split(without_imports(old_text))
    new_parts = WORD.split(without_imports(new_text))
    for i, (old, new) in enumerate(zip(old_parts, new_parts)):
        if old == new or (i % 2 == 1 and new in forms.get(old, ())):
            continue
        line = "".join(new_parts[:i]).count("\n") + 1
        what = "word" if i % 2 == 1 else "text between words"
        return f"line {line} (imports dropped): {what} {old!r} became {new!r}"
    if len(old_parts) != len(new_parts):
        line = "".join(new_parts[:len(old_parts)]).count("\n") + 1
        return f"line {line} (imports dropped): the {'new' if len(new_parts) > len(old_parts) else 'old'} " \
               f"file goes on"
    return None


def read_moves(tree):
    """The list of declaration moves in `tree`, or None if it has none: (rows, problems), where
    the rows are (line number, (declaration, from, to)) and the problems describe the lines that
    are neither the header, on the first line, nor a row."""
    path = Path(tree, MOVES_FILE)
    if not path.exists():
        return None
    lines = path.read_text(encoding="utf-8").splitlines()
    rows, problems = [], []
    if not lines or lines[0] != MOVES_HEADER:
        problems.append(f"line 1: expected the header {MOVES_HEADER!r}")
    for number, line in enumerate(lines[1:], 2):
        fields = line.split("\t")
        if len(fields) != 3 or not all(fields) or any(f != f.strip() for f in fields):
            problems.append(f"line {number}: expected <declaration><TAB><from><TAB><to>: {line!r}")
        else:
            rows.append((number, tuple(fields)))
    return rows, problems


def declaration_moves(base, head):
    """The rows that the pull request from `base` to `head` adds to the list of declaration
    moves, its failures on the list, and report lines: (moves, failures, lines). The moves are
    (line number in the head's list, (declaration, from, to)). The list is cumulative: the head
    must keep every row of the base's, and the rows it gains are the moves. Rows are compared as
    a multiset, so their order does not matter."""
    before, after = read_moves(base), read_moves(head)
    if before is None and after is None:
        return [], [], []
    failures = []
    if after is None:
        return [], [f"list: {MOVES_FILE} is deleted, and it records every declaration move"], [
            f"List of moves ({MOVES_FILE}): {len(before[0])} rows in the base, none in the head."]
    failures += [f"list: {MOVES_FILE}: {problem}" for problem in after[1]]
    base_rows = before[0] if before is not None else []
    unmatched = {}  # each row of the base, with the number of its copies the head has not matched
    for _, row in base_rows:
        unmatched[row] = unmatched.get(row, 0) + 1
    moves = []
    for number, row in after[0]:
        if unmatched.get(row, 0):
            unmatched[row] -= 1
        else:
            moves.append((number, row))
    for number, row in base_rows:
        if unmatched.get(row, 0):
            unmatched[row] -= 1
            failures.append(f"list: the base's row on line {number}, {' '.join(row)}, is removed or "
                            f"changed: rows are only ever added")
    counted = "no list" if before is None else f"{len(base_rows)} rows"
    lines = [f"List of moves ({MOVES_FILE}): {counted} in the base, {len(after[0])} rows in the head; "
             f"{len(moves)} added."]
    return moves, failures, lines


def private_module(declaration):
    """The module of a declaration written as a private name, `_private.<module>.0.<name>`, or
    None."""
    parts = declaration.split(".")
    if len(parts) > 3 and parts[0] == "_private" and "0" in parts[2:-1]:
        return ".".join(parts[1:parts.index("0", 2)])
    return None


def check_moves(moves, base_files, head_files, deleted, added, renames):
    """The failures of a declaration move: the pull request adds the rows `moves` to the list,
    renames or deletes no `.lean` file, and adds only the modules that moves enter."""
    failures = []
    renamed = {old: (score, new) for score, old, new in renames}
    for path in deleted:
        if path in renamed:
            score, new = renamed[path]
            failures.append(f"moves: {path} is renamed to {new} (R{score:03d}): file moves and "
                            f"declaration moves go in separate pull requests")
        else:
            failures.append(f"moves: {path} is deleted: a declaration move only adds and changes "
                            f".lean files")
    base_modules = {module_name(path) for path in base_files} - {None}
    head_modules = {module_name(path) for path in head_files} - {None}
    listed = {}
    for number, (declaration, source, target) in moves:
        if source not in base_modules:
            failures.append(f"moves: line {number}: {source} is not a module of the base")
        if target not in head_modules:
            failures.append(f"moves: line {number}: {target} is not a module of the head")
        if source == target:
            failures.append(f"moves: line {number}: {declaration} moves from {source} to itself")
        owner = private_module(declaration)
        if owner is not None and owner != source:
            failures.append(f"moves: line {number}: {declaration} is private to {owner}, but moves "
                            f"from {source}")
        # A private declaration may be written with its prefix `_private.<from>.0.` or without.
        key = (declaration[len(f"_private.{source}.0."):] if owner == source else declaration, source)
        if key in listed:
            failures.append(f"moves: line {number}: {declaration} is listed twice, on lines "
                            f"{listed[key]} and {number}")
        listed.setdefault(key, number)
    targets = {target for _, (_, _, target) in moves}
    for path in added:
        if module_name(path) not in targets:
            failures.append(f"moves: {path} is added, but no move enters it: a declaration move "
                            f"adds only the modules its moves enter")
    return failures


def check(base, head):
    """The mode, report lines, renames, module map and failures for the trees `base` and
    `head`: (mode, lines, renames, module map, failures). The module map of ordinary development
    and of a declaration move is the identity."""
    base_files, head_files = lean_files(base), lean_files(head)
    deleted = sorted(set(base_files) - set(head_files))
    added = sorted(set(head_files) - set(base_files))
    modified = sorted(p for p in set(base_files) & set(head_files)
                      if base_files[p].read_bytes() != head_files[p].read_bytes())
    lines = [f"Base: {base}", f"Head: {head}",
             f".lean files: {len(base_files)} before, {len(head_files)} after; {len(deleted)} deleted, "
             f"{len(added)} added, {len(modified)} changed in place."]
    moves, failures, list_lines = declaration_moves(base, head)
    lines += list_lines
    renames, unpaired = [], (deleted, added)
    if deleted and added:
        renames, unpaired = git_renames(base_files, head_files, deleted, added)
    if moves:
        lines.append("Mode: declaration moves.")
        lines.append(f"Moves the pull request adds: {len(moves)}.")
        lines += [f"  {declaration}\t{source}\t{target}" for _, (declaration, source, target) in moves]
        failures += check_moves(moves, base_files, head_files, deleted, added, renames)
        return "moves", lines, renames, {}, failures
    mode = "migration" if renames or (deleted and added) else "ordinary"
    lines.append(f"Mode: {'pure migration' if mode == 'migration' else 'ordinary development'}.")
    if mode == "ordinary":
        return mode, lines, renames, {}, failures

    lines.append(f"Renames git proposes at {THRESHOLD}%: {len(renames)}.")
    lines += [f"  R{score:03d}\t{old}\t{new}" for score, old, new in renames]

    # 1. Completeness.
    for path in unpaired[0]:
        failures.append(f"completeness: {path} is deleted, and git pairs it with no added file")
    for path in unpaired[1]:
        failures.append(f"completeness: {path} is added, and git pairs it with no deleted file")

    # 2. Uniqueness: an injective map, and git's pairs exactly the candidates.
    olds, news = [old for _, old, _ in renames], [new for _, _, new in renames]
    for paths, role in ((olds, "source"), (news, "destination")):
        for path in sorted({p for p in paths if paths.count(p) > 1}):
            failures.append(f"uniqueness: git pairs {path} twice, as a {role}: the map is not injective")
    found = candidates(base_files, head_files, deleted, added)
    for path in deleted:
        mine = sorted(new for old, new in found if old == path)
        if len(mine) > 1:
            failures.append(f"uniqueness: the deleted {path} is a candidate for {len(mine)} added files, "
                            + ", ".join(f"{new} ({percent(found[(path, new)])}%)" for new in mine))
    for path in added:
        mine = sorted(old for old, new in found if new == path)
        if len(mine) > 1:
            failures.append(f"uniqueness: the added {path} is a candidate for {len(mine)} deleted files, "
                            + ", ".join(f"{old} ({percent(found[(old, path)])}%)" for old in mine))
    proposed = {(old, new): score for score, old, new in renames}
    for pair in sorted(set(found) | set(proposed)):
        if pair not in found:
            failures.append(f"uniqueness: git pairs {pair[0]} with {pair[1]}, but the check estimates "
                            f"their similarity below {THRESHOLD}%")
        elif pair not in proposed:
            failures.append(f"uniqueness: {pair[0]} and {pair[1]} are a candidate pair "
                            f"({percent(found[pair])}%) that git does not propose")
        elif percent(found[pair]) != proposed[pair]:
            failures.append(f"uniqueness: git gives {pair[0]} and {pair[1]} a similarity of "
                            f"{proposed[pair]}%, and the check {percent(found[pair])}%")

    # The module map, from the renames of library modules.
    module_map = {}
    for _, old, new in renames:
        old_module, new_module = module_name(old), module_name(new)
        if (old_module is None) != (new_module is None):
            failures.append(f"permitted changes: {old} -> {new} moves a file into or out of the libraries")
        elif old_module is not None:
            module_map[old_module] = new_module
    lines.append(f"Module map: {len(module_map)} modules.")
    lines += [f"  {old}\t{new}" for old, new in sorted(module_map.items())]

    # 3. Permitted changes: the source check, on every renamed and every changed file.
    forms = module_forms(module_map)
    for old, new in [(old, new) for _, old, new in renames] + [(p, p) for p in modified]:
        difference = source_difference(base_files[old].read_text(encoding="utf-8"),
                                       head_files[new].read_text(encoding="utf-8"), forms)
        if difference is not None:
            source = f"{old} -> {new}" if old != new else old
            failures.append(f"permitted changes: {source}: {difference}")
    lines.append(f"Source check: {len(renames)} renamed and {len(modified)} changed files.")
    return mode, lines, renames, module_map, failures


def main(argv):
    """Run the checks on the trees `argv` names, and write the evidence: 0 if they pass, 1 if
    one fails, 2 on a usage or git error."""
    args = argv[1:]
    github_output = None
    if len(args) == 5 and args[3] == "--github-output":
        github_output, args = args[4], args[:3]
    if len(args) != 3:
        print(USAGE, file=sys.stderr)
        return 2
    base, head, out = (Path(a).resolve() for a in args)
    map_file, moves_file = out / "module-map.tsv", out / "declaration-moves.tsv"
    try:
        for stale in (map_file, moves_file):
            stale.unlink(missing_ok=True)  # never leave an earlier run's map or moves behind
        for tree in (base, head):
            if not tree.is_dir():
                raise NotADirectoryError(f"{tree} is not a directory")
        mode, lines, renames, module_map, failures = check(base, head)
        moves = declaration_moves(base, head)[0] if mode == "moves" else []
    except (GitError, OSError, UnicodeDecodeError) as err:
        print(f"migration_check.py: {err}", file=sys.stderr)
        return 2
    out.mkdir(parents=True, exist_ok=True)
    valid = not failures
    lines.append(f"Failures: {len(failures)}.")
    lines += [f"  {failure}" for failure in failures]
    if mode == "moves":
        lines.append("The moves are valid, and the module map is the identity." if valid else
                     "The moves are not valid, so neither they nor the module map are written.")
    else:
        lines.append("The module map is valid." if valid else "The module map is not valid, so it is not written.")
    (out / "migration-check.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (out / "renames.tsv").write_text("".join(f"{s}\t{o}\t{n}\n" for s, o, n in renames), encoding="utf-8")
    if valid:
        map_file.write_text("".join(f"{o}\t{n}\n" for o, n in sorted(module_map.items())), encoding="utf-8")
        if mode == "moves":
            moves_file.write_text(MOVES_HEADER + "\n" + "".join("\t".join(row) + "\n" for _, row in moves),
                                  encoding="utf-8")
    if github_output:
        with open(github_output, "a", encoding="utf-8") as stream:
            stream.write(f"mode={mode}\nmap={'valid' if valid else 'invalid'}\n")
    print("\n".join(lines))
    return 0 if valid else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
