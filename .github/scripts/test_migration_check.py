#!/usr/bin/env python3
"""Regression tests for migration_check.py: one test for each way a migration's module map or a
declaration move's list of moves can fail, on small trees, with git's own rename detection."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from migration_check import (  # noqa: E402
    MINIMUM_SCORE, MOVES_FILE, MOVES_HEADER, candidates, check, git_renames, lean_files, main,
    module_forms, percent, source_difference)


def body(tag, lines=40):
    """The declarations of a fixture module: `lines` lines, which no other `tag` shares."""
    return [f"theorem {tag}_{i} : {i} + 0 = {i} := Nat.add_zero {i}" for i in range(lines)]


def module(imports=(), mentions=(), lines=None, namespace="Fixture"):
    """A fixture module: its imports, a docstring that mentions `mentions`, and `lines`."""
    text = [f"import {name}" for name in imports]
    text += ["", "/-! # A fixture", ""] + [f"See `{m}`." for m in mentions] + ["-/", ""]
    text += [f"namespace {namespace}", ""] + list(lines or []) + ["", f"end {namespace}", ""]
    return "\n".join(text)


OLD = "TranscendentalSyntax.Walks"
NEW = "TranscendentalSyntax.Mathematics.Graphs.Walks"
BASE = {
    "TranscendentalSyntax.lean": "import TranscendentalSyntax.Walks\nimport TranscendentalSyntax.Users\n",
    "TranscendentalSyntax/Walks.lean": module(["TranscendentalSyntax.Syntax"], ["Syntax"], body("walks")),
    "TranscendentalSyntax/Users.lean": module([OLD], [OLD, "Walks", "TranscendentalSyntax/Walks.lean"],
                                              body("users")),
    "TranscendentalSyntax/Syntax.lean": module(lines=body("syntax")),
    "Calibration/Other.lean": module(lines=body("other")),
}
# The pure move of Walks into Mathematics/Graphs: its path, and every import and mention of it.
MOVE = {
    "TranscendentalSyntax.lean": f"import {NEW}\nimport TranscendentalSyntax.Users\n",
    "TranscendentalSyntax/Walks.lean": None,
    "TranscendentalSyntax/Mathematics/Graphs/Walks.lean": BASE["TranscendentalSyntax/Walks.lean"],
    "TranscendentalSyntax/Users.lean": module(
        [NEW], [NEW, "Mathematics.Graphs.Walks", "TranscendentalSyntax/Mathematics/Graphs/Walks.lean"],
        body("users")),
}


class TreesTest(unittest.TestCase):
    def trees(self, changes, base=None):
        """A base tree with the files `base` (by default `BASE`) and a head tree with `changes`
        applied to them, where a file of None is deleted."""
        base = BASE if base is None else base
        head = {path: text for path, text in {**base, **changes}.items() if text is not None}
        roots = []
        for files in (base, head):
            tmp = tempfile.TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            for path, text in files.items():
                target = Path(tmp.name, path)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text, encoding="utf-8")
            roots.append(Path(tmp.name))
        return roots

    def run_check(self, changes, base=None):
        """`check` on the trees `changes` makes: (mode, module map, failures)."""
        mode, _, _, module_map, failures = check(*self.trees(changes, base))
        return mode, module_map, failures

    def assertFails(self, changes, kind, *fragments, base=None):
        """The trees `changes` makes are a migration whose failures include one of `kind` with
        each of `fragments`."""
        mode, _, failures = self.run_check(changes, base)
        self.assertEqual(mode, "migration")
        matching = [f for f in failures if f.startswith(kind + ":") and all(x in f for x in fragments)]
        self.assertTrue(matching, failures)
        return failures


class ModeTest(TreesTest):
    def test_no_change_is_ordinary(self):
        self.assertEqual(self.run_check({}), ("ordinary", {}, []))

    def test_new_module_is_ordinary(self):
        self.assertEqual(self.run_check({"TranscendentalSyntax/New.lean": module(lines=body("new"))}),
                         ("ordinary", {}, []))

    def test_deleted_module_is_ordinary(self):
        self.assertEqual(self.run_check({"Calibration/Other.lean": None}), ("ordinary", {}, []))

    def test_ordinary_changes_are_not_source_checked(self):
        changed = {"TranscendentalSyntax/Syntax.lean": module(lines=body("syntax")[1:] + ["theorem x : True := ⟨⟩"])}
        self.assertEqual(self.run_check(changed), ("ordinary", {}, []))

    def test_pure_move_passes(self):
        self.assertEqual(self.run_check(MOVE), ("migration", {OLD: NEW}, []))

    def test_files_outside_lake_and_git_only(self):
        base, _ = self.trees({})
        Path(base, ".lake", "build").mkdir(parents=True)
        Path(base, ".lake", "build", "Junk.lean").write_text("x", encoding="utf-8")
        self.assertEqual(sorted(lean_files(base)), sorted(BASE))


class CompletenessTest(TreesTest):
    """1. Every deleted `.lean` file is paired with an added one, and every added one with a
    deleted one."""

    def test_undetected_relocation_fails(self):
        # Moved and rewritten: git sees a deletion and an addition, so the pull request is a
        # migration, and neither file is paired.
        relocated = {"TranscendentalSyntax/Walks.lean": None,
                     "TranscendentalSyntax/Mathematics/Graphs/Walks.lean": module(lines=body("rewritten"))}
        failures = self.assertFails(relocated, "completeness", "TranscendentalSyntax/Walks.lean is deleted")
        self.assertTrue(any("Graphs/Walks.lean is added" in f for f in failures), failures)

    def test_unpaired_addition_fails(self):
        self.assertFails({**MOVE, "TranscendentalSyntax/New.lean": module(lines=body("new"))},
                         "completeness", "TranscendentalSyntax/New.lean is added")

    def test_unpaired_deletion_fails(self):
        self.assertFails({**MOVE, "Calibration/Other.lean": None},
                         "completeness", "Calibration/Other.lean is deleted")


class UniquenessTest(TreesTest):
    """2. No file is a candidate for two pairings, and git's pairs are exactly the candidates."""

    TWINS = {**BASE,
             "Calibration/A.lean": module(lines=body("twin") + ["theorem a : True := ⟨⟩"]),
             "Calibration/B.lean": module(lines=body("twin") + ["theorem b : True := ⟨⟩"])}

    def test_two_near_identical_sources_fail(self):
        moved = {"Calibration/A.lean": None, "Calibration/B.lean": None,
                 "Calibration/Logic/A.lean": self.TWINS["Calibration/A.lean"],
                 "Calibration/Logic/B.lean": self.TWINS["Calibration/B.lean"]}
        self.assertFails(moved, "uniqueness", "the added Calibration/Logic/A.lean is a candidate for 2 deleted files",
                         base=self.TWINS)

    def test_a_rename_and_a_copy_fail(self):
        copied = {"Calibration/A.lean": None,
                  "Calibration/Logic/A.lean": self.TWINS["Calibration/A.lean"],
                  "Calibration/Logic/C.lean": self.TWINS["Calibration/A.lean"].replace("theorem a", "theorem c")}
        self.assertFails(copied, "uniqueness", "the deleted Calibration/A.lean is a candidate for 2 added files",
                         base=self.TWINS)

    def test_the_estimate_agrees_with_git(self):
        # Pairs edited more and more, from none to below the threshold: git proposes exactly
        # the pairs the check estimates as candidates, with the same similarity.
        every = (1000, 20, 10, 7, 5, 4, 3)  # edit every n-th line
        base = {f"Calibration/E{k}.lean": module(lines=body(f"estimate{k}", 60)) for k in range(len(every))}
        head = {f"Calibration/Moved/E{k}.lean": module(lines=[f"-- edited {i}" if i % n == n - 1 else line
                                                               for i, line in enumerate(body(f"estimate{k}", 60))])
                for k, n in enumerate(every)}
        base_root, head_root = self.trees({**{p: None for p in base}, **head}, base=base)
        base_files, head_files = lean_files(base_root), lean_files(head_root)
        renames, _ = git_renames(base_files, head_files, sorted(base), sorted(head))
        found = candidates(base_files, head_files, sorted(base), sorted(head))
        self.assertEqual({(old, new): score for score, old, new in renames},
                         {pair: percent(score) for pair, score in found.items()})
        scores = sorted(score for score, _, _ in renames)
        self.assertLess(len(renames), len(every))  # the most edited pair falls below the threshold
        self.assertLess(scores[0], 85)
        self.assertEqual(scores[-1], 100)
        self.assertTrue(all(score >= MINIMUM_SCORE for score in found.values()))

    def test_identical_files_are_paired_at_100(self):
        # Git pairs byte-identical files before it estimates, at 100%: an empty file, and a
        # file with CRLF line ends, whose CRs git's estimate does not count.
        base = {**BASE, "Calibration/Empty.lean": "",
                "Calibration/Crlf.lean": module(lines=body("crlf")).replace("\n", "\r\n")}
        moved = {"Calibration/Empty.lean": None, "Calibration/Logic/Empty.lean": "",
                 "Calibration/Crlf.lean": None, "Calibration/Logic/Crlf.lean": base["Calibration/Crlf.lean"]}
        self.assertEqual(self.run_check(moved, base),
                         ("migration", {"Calibration.Empty": "Calibration.Logic.Empty",
                                        "Calibration.Crlf": "Calibration.Logic.Crlf"}, []))


class PermittedChangesTest(TreesTest):
    """3. Every changed `.lean` file equals its base version or rename source once imports are
    dropped, up to the module names the map rewrites."""

    def test_rename_with_an_edit_fails(self):
        edited = dict(MOVE)
        edited["TranscendentalSyntax/Mathematics/Graphs/Walks.lean"] = BASE["TranscendentalSyntax/Walks.lean"].replace(
            "walks_3 : 3 + 0 = 3", "walks_3 : 0 + 3 = 3")
        self.assertFails(edited, "permitted changes", "TranscendentalSyntax/Walks.lean -> ", "'3' became '0'")

    def test_a_wrong_pairing_fails(self):
        # A new module made by copying a deleted one and changing a statement: git pairs them,
        # and the source check rejects the pairing.
        changes = {"Calibration/Other.lean": None,
                   "Calibration/Logic/Fresh.lean": BASE["Calibration/Other.lean"].replace("other_7 : 7", "other_7 : 8")}
        self.assertFails(changes, "permitted changes", "Calibration/Other.lean -> Calibration/Logic/Fresh.lean")

    def test_a_changed_file_with_an_edit_fails(self):
        edited = {**MOVE, "TranscendentalSyntax/Syntax.lean": module(lines=body("syntax") + ["theorem y : True := ⟨⟩"])}
        self.assertFails(edited, "permitted changes", "TranscendentalSyntax/Syntax.lean:")

    def test_moving_out_of_the_libraries_fails(self):
        changes = {"Calibration/Other.lean": None, "scripts/Other.lean": BASE["Calibration/Other.lean"]}
        self.assertFails(changes, "permitted changes", "moves a file into or out of the libraries")

    def test_only_the_image_of_a_renamed_module_is_permitted(self):
        forms = module_forms({OLD: NEW})
        old = "See `TranscendentalSyntax.Walks`, `Walks` and TranscendentalSyntax/Walks.lean.\n"
        for new, ok in (("See `TranscendentalSyntax.Mathematics.Graphs.Walks`, `Mathematics.Graphs.Walks` and "
                         "TranscendentalSyntax/Mathematics/Graphs/Walks.lean.\n", True),
                        (old, True),  # a mention may stay as it was
                        ("See `TranscendentalSyntax.Stellar.Walks`, `Walks` and TranscendentalSyntax/Walks.lean.\n",
                         False),  # not the image
                        ("See `TranscendentalSyntax.Walks`, `Walks`, and TranscendentalSyntax/Walks.lean.\n",
                         False)):  # punctuation changed
            with self.subTest(new=new):
                self.assertEqual(source_difference(old, new, forms) is None, ok)
        # A module that is not renamed may not be rewritten.
        self.assertIsNotNone(source_difference("`TranscendentalSyntax.Syntax`", "`TranscendentalSyntax.Stellar.Syntax`",
                                               forms))

    def test_import_lines_of_every_form_are_dropped(self):
        old = "module\nimport A\npublic import B\nmeta import C\npublic meta import all D\n\ndef x := 1\n"
        new = "module\nimport A2\nimport all E\n\ndef x := 1\n"
        self.assertIsNone(source_difference(old, new, {}))
        self.assertIsNotNone(source_difference(old, new.replace("module\n", ""), {}))

    def test_only_the_header_imports_are_dropped(self):
        # Lines that start with `import` in a comment, or after the header, are text.
        old = ("/- Copyright.\nimport in a comment -/\nimport A /- a comment that\ngoes on -/\nimport B\n\n"
               "/-! # A module\nimport closure of a set\n-/\ndef x := 1\n")
        for new, ok in ((old.replace("import A", "import A2").replace("import B\n", ""), True),
                        (old.replace("import closure of a set", "import closure of a family"), False),
                        (old.replace("import in a comment", "import in a remark"), False),
                        (old.replace("goes on", "went on"), False)):
            with self.subTest(new=new):
                self.assertEqual(source_difference(old, new, {}) is None, ok)


class EvidenceTest(TreesTest):
    """4. Only a validated map is written, for the inventory and the ratchet."""

    def run_main(self, changes, out, github_output=None):
        """`main`'s exit status on the trees `changes` makes, writing the evidence to `out`."""
        base, head = self.trees(changes)
        argv = ["migration_check.py", str(base), str(head), str(out)]
        if github_output is not None:
            argv += ["--github-output", str(github_output)]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return main(argv)

    def test_valid_map_is_written(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out, output = Path(tmp.name, "evidence"), Path(tmp.name, "github-output")
        self.assertEqual(self.run_main(MOVE, out, output), 0)
        self.assertEqual((out / "module-map.tsv").read_text(encoding="utf-8"), f"{OLD}\t{NEW}\n")
        self.assertIn("Failures: 0.", (out / "migration-check.txt").read_text(encoding="utf-8"))
        self.assertTrue((out / "renames.tsv").read_text(encoding="utf-8").startswith("100\t"))
        self.assertEqual(output.read_text(encoding="utf-8"), "mode=migration\nmap=valid\n")

    def test_invalid_map_is_not_written(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out, output = Path(tmp.name, "evidence"), Path(tmp.name, "github-output")
        self.assertEqual(self.run_main(MOVE, out), 0)
        self.assertTrue((out / "module-map.tsv").exists())
        # A failing run removes the map an earlier run left.
        self.assertEqual(self.run_main({**MOVE, "Calibration/Other.lean": None}, out, output), 1)
        self.assertFalse((out / "module-map.tsv").exists())
        self.assertEqual(output.read_text(encoding="utf-8"), "mode=migration\nmap=invalid\n")

    def test_ordinary_development_writes_the_identity(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name, "evidence")
        self.assertEqual(self.run_main({"TranscendentalSyntax/New.lean": module(lines=body("new"))}, out), 0)
        self.assertEqual((out / "module-map.tsv").read_text(encoding="utf-8"), "")

    def test_usage(self):
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["migration_check.py", "base"]), 2)

    def test_missing_tree_is_an_error_and_removes_the_earlier_map(self):
        # A mistyped BASE or HEAD would otherwise read as an empty tree, and pass.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name, "evidence")
        base, head = self.trees(MOVE)
        missing = str(Path(tmp.name, "no-such-tree"))
        for argv in ([missing, str(head)], [str(base), missing]):
            with self.subTest(argv=argv):
                self.assertEqual(self.run_main(MOVE, out), 0)
                self.assertTrue((out / "module-map.tsv").exists())
                with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                    self.assertEqual(main(["migration_check.py", *argv, str(out)]), 2)
                self.assertFalse((out / "module-map.tsv").exists())


def moves_list(*rows):
    """A list of declaration moves with `rows`, each (declaration, from, to)."""
    return MOVES_HEADER + "\n" + "".join("\t".join(row) + "\n" for row in rows)


WALKS, SYNTAX = "TranscendentalSyntax.Walks", "TranscendentalSyntax.Syntax"
EARLIER = ("Fixture.syntax_39", SYNTAX, "Calibration.Other")
# The base of a declaration move: BASE, with a list that records one earlier move.
LISTED = {**BASE, MOVES_FILE: moves_list(EARLIER)}
# Moves `Fixture.walks_0` from Walks into Syntax: the theorem's line, and a row for it.
WALKS_0 = body("walks")[0]
MOVE_DECLARATION = {
    "TranscendentalSyntax/Walks.lean": module(["TranscendentalSyntax.Syntax"], ["Syntax"], body("walks")[1:]),
    "TranscendentalSyntax/Syntax.lean": module(lines=body("syntax") + [WALKS_0]),
    MOVES_FILE: moves_list(EARLIER, ("Fixture.walks_0", WALKS, SYNTAX)),
}


class DeclarationMovesTest(TreesTest):
    """5. A pull request that adds rows to the list of moves is a declaration move."""

    def assertMoveFails(self, changes, kind, *fragments, base=LISTED, mode="moves"):
        """The trees `changes` makes, from `base`, are in `mode`, and their failures include one
        of `kind` with each of `fragments`."""
        found, module_map, failures = self.run_check(changes, base)
        self.assertEqual(found, mode)
        if mode != "migration":
            self.assertEqual(module_map, {})
        matching = [f for f in failures if f.startswith(kind + ":") and all(x in f for x in fragments)]
        self.assertTrue(matching, failures)
        return failures

    def test_added_rows_make_a_declaration_move(self):
        self.assertEqual(self.run_check(MOVE_DECLARATION, LISTED), ("moves", {}, []))

    def test_a_move_into_a_new_module_passes(self):
        new = "TranscendentalSyntax.Mathematics.Walk"
        changes = {**MOVE_DECLARATION, "TranscendentalSyntax/Syntax.lean": BASE["TranscendentalSyntax/Syntax.lean"],
                   "TranscendentalSyntax/Mathematics/Walk.lean": module(lines=[WALKS_0]),
                   MOVES_FILE: moves_list(EARLIER, ("Fixture.walks_0", WALKS, new))}
        self.assertEqual(self.run_check(changes, LISTED), ("moves", {}, []))

    def test_a_first_list_with_moves_is_a_declaration_move(self):
        self.assertEqual(self.run_check({**MOVE_DECLARATION, MOVES_FILE: moves_list(("Fixture.walks_0", WALKS, SYNTAX))}),
                         ("moves", {}, []))

    def test_rows_compare_as_a_multiset(self):
        # The same rows in another order are no move; a repeated earlier row is one.
        self.assertEqual(self.run_check({MOVES_FILE: moves_list(("Fixture.walks_0", WALKS, SYNTAX), EARLIER)},
                                        {**BASE, MOVES_FILE: moves_list(EARLIER, ("Fixture.walks_0", WALKS, SYNTAX))}),
                         ("ordinary", {}, []))
        back = ("Fixture.syntax_39", "Calibration.Other", SYNTAX)
        mode, _, failures = self.run_check({MOVES_FILE: moves_list(EARLIER, back, EARLIER)},
                                           {**BASE, MOVES_FILE: moves_list(EARLIER, back)})
        self.assertEqual((mode, failures), ("moves", []))

    def test_a_renamed_file_fails(self):
        self.assertMoveFails({**MOVE, MOVES_FILE: moves_list(EARLIER, ("Fixture.users_0", "TranscendentalSyntax.Users",
                                                                        SYNTAX))},
                             "moves", "TranscendentalSyntax/Walks.lean is renamed to", "(R100)", "separate")

    def test_a_deleted_file_fails(self):
        self.assertMoveFails({**MOVE_DECLARATION, "Calibration/Other.lean": None},
                             "moves", "Calibration/Other.lean is deleted")

    def test_an_added_module_that_no_move_enters_fails(self):
        self.assertMoveFails({**MOVE_DECLARATION, "TranscendentalSyntax/New.lean": module(lines=body("new"))},
                             "moves", "TranscendentalSyntax/New.lean is added, but no move enters it")

    def test_a_move_from_a_module_not_in_the_base_fails(self):
        self.assertMoveFails({**MOVE_DECLARATION, MOVES_FILE: moves_list(EARLIER, ("Fixture.walks_0",
                                                                                   "TranscendentalSyntax.Walk", SYNTAX))},
                             "moves", "line 3", "TranscendentalSyntax.Walk is not a module of the base")

    def test_a_move_to_a_module_not_in_the_head_fails(self):
        self.assertMoveFails({**MOVE_DECLARATION, MOVES_FILE: moves_list(EARLIER, ("Fixture.walks_0", WALKS,
                                                                                   "TranscendentalSyntax.New"))},
                             "moves", "line 3", "TranscendentalSyntax.New is not a module of the head")

    def test_a_move_to_its_own_module_fails(self):
        self.assertMoveFails({**MOVE_DECLARATION, MOVES_FILE: moves_list(EARLIER, ("Fixture.walks_0", WALKS, WALKS))},
                             "moves", "line 3", "Fixture.walks_0 moves from TranscendentalSyntax.Walks to itself")

    def test_a_private_declaration_leaves_its_module(self):
        private = f"_private.{SYNTAX}.0.Fixture.walks_0"
        self.assertMoveFails({**MOVE_DECLARATION, MOVES_FILE: moves_list(EARLIER, (private, WALKS, SYNTAX))},
                             "moves", f"{private} is private to {SYNTAX}, but moves from {WALKS}")
        mode, _, failures = self.run_check(
            {**MOVE_DECLARATION, MOVES_FILE: moves_list(EARLIER, (f"_private.{WALKS}.0.Fixture.walks_0", WALKS, SYNTAX))},
            LISTED)
        self.assertEqual((mode, failures), ("moves", []))

    def test_a_declaration_listed_twice_fails(self):
        twice = moves_list(EARLIER, ("Fixture.walks_0", WALKS, SYNTAX), ("Fixture.walks_0", WALKS, "Calibration.Other"))
        self.assertMoveFails({**MOVE_DECLARATION, MOVES_FILE: twice},
                             "moves", "line 4: Fixture.walks_0 is listed twice, on lines 3 and 4")
        # Once with its private prefix and once without is twice too.
        twice = moves_list(EARLIER, ("Fixture.walks_0", WALKS, SYNTAX),
                           (f"_private.{WALKS}.0.Fixture.walks_0", WALKS, SYNTAX))
        self.assertMoveFails({**MOVE_DECLARATION, MOVES_FILE: twice}, "moves", "is listed twice, on lines 3 and 4")

    def test_a_removed_row_fails_in_every_mode(self):
        self.assertMoveFails({MOVES_FILE: moves_list()}, "list", "line 2", "is removed or changed", mode="ordinary")
        self.assertMoveFails({**MOVE, MOVES_FILE: moves_list()}, "list", "is removed or changed", mode="migration")

    def test_a_changed_row_fails(self):
        changed = ("Fixture.syntax_39", SYNTAX, "TranscendentalSyntax.Walks")
        self.assertMoveFails({MOVES_FILE: moves_list(changed)}, "list", "line 2", "is removed or changed")

    def test_a_deleted_list_fails(self):
        self.assertMoveFails({MOVES_FILE: None}, "list", f"{MOVES_FILE} is deleted", mode="ordinary")

    def test_a_malformed_list_fails(self):
        for text, fragment in ((moves_list(EARLIER).replace("declaration", "name"), "line 1: expected the header"),
                               (moves_list(EARLIER) + "Fixture.walks_0 TranscendentalSyntax.Walks\n", "line 3"),
                               (moves_list(EARLIER) + "Fixture.walks_0\t\tCalibration.Other\n", "line 3"),
                               (moves_list(EARLIER) + "Fixture.walks_0 \tA\tB\n", "line 3")):
            with self.subTest(text=text):
                self.assertMoveFails({MOVES_FILE: text}, "list", fragment, mode="ordinary")

    def test_a_new_list_without_rows_is_ordinary(self):
        self.assertEqual(self.run_check({MOVES_FILE: moves_list()}), ("ordinary", {}, []))


class MovesEvidenceTest(EvidenceTest):
    """6. Only validated moves are written, with the identity for a map. It also runs
    EvidenceTest's tests, on a base with a list, where the other modes must behave as before."""

    def run_main(self, changes, out, github_output=None, base=LISTED):
        """`main`'s exit status on the trees `changes` makes from `base`, writing the evidence to
        `out`."""
        base, head = self.trees(changes, base)
        argv = ["migration_check.py", str(base), str(head), str(out)]
        if github_output is not None:
            argv += ["--github-output", str(github_output)]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return main(argv)

    def test_valid_moves_are_written(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out, output = Path(tmp.name, "evidence"), Path(tmp.name, "github-output")
        self.assertEqual(self.run_main(MOVE_DECLARATION, out, output), 0)
        self.assertEqual((out / "declaration-moves.tsv").read_text(encoding="utf-8"),
                         moves_list(("Fixture.walks_0", WALKS, SYNTAX)))
        self.assertEqual((out / "module-map.tsv").read_text(encoding="utf-8"), "")
        report = (out / "migration-check.txt").read_text(encoding="utf-8")
        for line in ("Mode: declaration moves.", "Moves the pull request adds: 1.",
                     f"  Fixture.walks_0\t{WALKS}\t{SYNTAX}", "Failures: 0.",
                     f"List of moves ({MOVES_FILE}): 1 rows in the base, 2 rows in the head; 1 added."):
            self.assertIn(line + "\n", report)
        self.assertEqual(output.read_text(encoding="utf-8"), "mode=moves\nmap=valid\n")

    def test_invalid_moves_are_not_written(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out, output = Path(tmp.name, "evidence"), Path(tmp.name, "github-output")
        self.assertEqual(self.run_main(MOVE_DECLARATION, out), 0)
        self.assertTrue((out / "declaration-moves.tsv").exists())
        # A failing run removes the moves and the map an earlier run left.
        self.assertEqual(self.run_main({**MOVE_DECLARATION, "Calibration/Other.lean": None}, out, output), 1)
        self.assertFalse((out / "declaration-moves.tsv").exists())
        self.assertFalse((out / "module-map.tsv").exists())
        self.assertEqual(output.read_text(encoding="utf-8"), "mode=moves\nmap=invalid\n")

    def test_other_modes_write_no_moves(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name, "evidence")
        self.assertEqual(self.run_main(MOVE_DECLARATION, out), 0)
        self.assertEqual(self.run_main(MOVE, out), 0)
        self.assertFalse((out / "declaration-moves.tsv").exists())
        self.assertEqual((out / "module-map.tsv").read_text(encoding="utf-8"), f"{OLD}\t{NEW}\n")


if __name__ == "__main__":
    unittest.main()
