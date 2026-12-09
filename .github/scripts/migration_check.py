#!/usr/bin/env python3
"""Decide a pull request's mode, and validate a migration's module map.

Git proposes which `.lean` files a pull request renames; the checks here are the
authority (`docs/architecture.md`, §8). The script compares the `.lean` files of
two trees, BASE before the pull request and HEAD after it, outside `.git` and
`.lake`, and decides the mode:

- a **pure migration** if git detects a rename of a `.lean` file, or if the pull
  request both deletes a `.lean` file and adds another, which may be a rename that
  git did not detect;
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

Usage: migration_check.py BASE HEAD OUT [--github-output FILE]

Writes to the directory OUT:
- `migration-check.txt`, the report: the mode, the renames git proposes with their
  similarity, the module map, and every failure;
- `renames.tsv`, the renames git proposes: `<similarity><TAB><old path><TAB><new path>`;
- `module-map.tsv`, the validated map: `<old module><TAB><new module>`, empty for
  ordinary development, and not written if a check fails.

With `--github-output FILE`, appends `mode=migration` or `mode=ordinary`, and
`map=valid` or `map=invalid`, to FILE. Exits with 0 if the checks pass, 1 if one
fails, and 2 on a usage or git error, including a BASE or HEAD that is not a
directory and a directory under them that cannot be read. Before checking, it
removes the map an earlier run left in OUT, so a later step never reads a map that
this run did not validate.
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


def check(base, head):
    """The mode, report lines, renames, module map and failures for the trees `base` and
    `head`: (mode, lines, renames, module map, failures)."""
    base_files, head_files = lean_files(base), lean_files(head)
    deleted = sorted(set(base_files) - set(head_files))
    added = sorted(set(head_files) - set(base_files))
    modified = sorted(p for p in set(base_files) & set(head_files)
                      if base_files[p].read_bytes() != head_files[p].read_bytes())
    lines = [f"Base: {base}", f"Head: {head}",
             f".lean files: {len(base_files)} before, {len(head_files)} after; {len(deleted)} deleted, "
             f"{len(added)} added, {len(modified)} changed in place."]
    renames, unpaired = [], (deleted, added)
    if deleted and added:
        renames, unpaired = git_renames(base_files, head_files, deleted, added)
    mode = "migration" if renames or (deleted and added) else "ordinary"
    lines.append(f"Mode: {'pure migration' if mode == 'migration' else 'ordinary development'}.")
    if mode == "ordinary":
        return mode, lines, renames, {}, []

    failures = []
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
    map_file = out / "module-map.tsv"
    try:
        map_file.unlink(missing_ok=True)  # never leave an earlier run's map behind
        for tree in (base, head):
            if not tree.is_dir():
                raise NotADirectoryError(f"{tree} is not a directory")
        mode, lines, renames, module_map, failures = check(base, head)
    except (GitError, OSError, UnicodeDecodeError) as err:
        print(f"migration_check.py: {err}", file=sys.stderr)
        return 2
    out.mkdir(parents=True, exist_ok=True)
    valid = not failures
    lines.append(f"Failures: {len(failures)}.")
    lines += [f"  {failure}" for failure in failures]
    lines.append("The module map is valid." if valid else "The module map is not valid, so it is not written.")
    (out / "migration-check.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (out / "renames.tsv").write_text("".join(f"{s}\t{o}\t{n}\n" for s, o, n in renames), encoding="utf-8")
    if valid:
        map_file.write_text("".join(f"{o}\t{n}\n" for o, n in sorted(module_map.items())), encoding="utf-8")
    if github_output:
        with open(github_output, "a", encoding="utf-8") as stream:
            stream.write(f"mode={mode}\nmap={'valid' if valid else 'invalid'}\n")
    print("\n".join(lines))
    return 0 if valid else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
