#!/usr/bin/env python3
"""Regression tests for migration_check.py: one test for each way a migration's module map can
fail, on small trees, with git's own rename detection."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from migration_check import (  # noqa: E402
    MINIMUM_SCORE, candidates, check, git_renames, lean_files, main, module_forms, percent,
    source_difference)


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


if __name__ == "__main__":
    unittest.main()
