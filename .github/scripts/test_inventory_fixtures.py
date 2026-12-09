#!/usr/bin/env python3
"""Regression tests for DeclarationInventory.lean and its module map, on fixture projects.

Each directory under `inventory-fixtures/` holds the sources of a small project. The tests
build the projects in a temporary directory, with the repository's toolchain, take their
inventories and compare them with `compare_declaration_inventories.py`. The base has two
modules, `A` and `B`, each with a private `helper` (bodies 1 and 2), and `A`'s public `pub`
refers to `A`'s `helper`. Each head moves `A` and `B` into `Moved/`:

- `renamed` is the pure move. Under the module map its inventory equals the base's, and
  without the map it does not: the map is what lets a pure move pass.
- `swapped-reference` makes `pub` refer to `B`'s `helper` instead, while both helpers keep
  their names and bodies. This is the review's regression: had the inventory erased the
  module from private names, the two references would hash alike and the swap would pass.
- `swapped-bodies` swaps the helpers' bodies, so each helper's row changes.

The tests also check that the inventory rejects a module map that is not injective, names a
module that is not in the tree, maps onto a module that stays in place, or maps a module that
auxiliary names write as they write another (`alike/`).

For declaration moves, `moves-base` has a module `Source` and `moved` moves most of its
declarations into a new module `Target`, and one into the existing module `Existing`: a
theorem, a definition with equation lemmas, a structure with derived instances, a private
theorem and its user, a theorem that realises the equation lemmas of `fib`, which stays, and
a notation, whose auxiliary names write the module. Three moves change which auxiliaries Lean
shares: `movedFin` and `movedSign` move into `Existing` after `existingFin` and `existingSign`,
whose auxiliary proof (of the same statement, by another proof) and matcher replace their own,
so that `movedFin`'s second auxiliary proof takes the first one's number, and `leavingFin`
leaves `staysFin`, which used its auxiliary proof and gets its own. Under the
list of these moves (`--moves`), the base's inventory equals the head's (`--realised`), but for
those auxiliaries, each with a twin on the other side. It does not under a list that leaves a
move out or lists a declaration that stays, and `moved-changed` changes a moved theorem's type
(a binder's name), a moved definition's value and a moved theorem's attributes, and moves
`classicalFin` into `Existing` after `existingClassical`, whose auxiliary proof of the same
statement is classical: `classicalFin`'s axioms change, and its own auxiliary has no twin.
It also deletes `written.match_1` and `written._proof_1` from `Existing`. They are written by
hand under auxiliaries' names, so they are declarations of their own, compared by name: their
deletion fails, although `written.match_2` and `written._proof_2` have the same content. The
tests also check each kind of parent, and that the inventory rejects a list that names a
constant that is not a declaration of its own, is not in the module it leaves, or is listed
twice.

Needs `lake` with the toolchain of `lean-toolchain`. Usage: test_inventory_fixtures.py
"""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))

from compare_declaration_inventories import compare, read_inventory, twins  # noqa: E402

REPOSITORY = SCRIPTS.parent.parent
FIXTURES = SCRIPTS / "inventory-fixtures"
INVENTORY = SCRIPTS / "DeclarationInventory.lean"
LAKEFILE = """name = "inventory-fixture"
version = "0.1.0"
defaultTargets = ["TranscendentalSyntax", "Calibration", "Experiments"]

[[lean_lib]]
name = "TranscendentalSyntax"

[[lean_lib]]
name = "Calibration"

[[lean_lib]]
name = "Experiments"
"""
MAP = "TranscendentalSyntax.A\tTranscendentalSyntax.Moved.A\nTranscendentalSyntax.B\tTranscendentalSyntax.Moved.B\n"
HELPER_A = "_private.TranscendentalSyntax.Moved.A.0.Fixture.helper"
HELPER_B = "_private.TranscendentalSyntax.Moved.B.0.Fixture.helper"
SOURCE, TARGET, EXISTING = "TranscendentalSyntax.Source", "TranscendentalSyntax.Target", "TranscendentalSyntax.Existing"
MOVES = [(declaration, SOURCE, TARGET) for declaration in (
    "Fixture.add_zero'", "Fixture.double", "Fixture.double_succ", "Fixture.Point", "Fixture.helper",
    "Fixture.uses_helper", "Fixture.fib_add_two", "Fixture.wrap", "Fixture.wrapNotation", "Fixture.leavingFin",
    "Fixture.classicalFin")]
MOVES += [(declaration, SOURCE, EXISTING) for declaration in ("Fixture.triple", "Fixture.movedFin", "Fixture.movedSign")]
# `moved-changed` moves `classicalFin` into `Existing` instead.
MOVES_CHANGED = [(d, SOURCE, EXISTING if d == "Fixture.classicalFin" else to) for d, _, to in MOVES]


def moves_text(rows):
    """A list of declaration moves with `rows`, each (declaration, from, to)."""
    return "declaration\tfrom\tto\n" + "".join("\t".join(row) + "\n" for row in rows)


def run(command, cwd):
    """Run `command` in `cwd`: its exit status, standard output and standard error."""
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    return result.returncode, result.stdout, result.stderr


class InventoryFixtureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.root = Path(cls.tmp.name)
        cls.inventories = {}
        for name, map_text in (("base", MAP), ("base", None), ("renamed", None), ("swapped-reference", None),
                               ("swapped-bodies", None)):
            project = cls.project(name, build=True)
            status, out, err = cls.inventory(project, map_text)
            if status != 0:
                raise AssertionError(f"the inventory of {name} failed: {err}")
            path = cls.root / f"{name}{'-mapped' if map_text else ''}.tsv"
            path.write_text(out, encoding="utf-8")
            cls.inventories[(name, map_text is not None)] = read_inventory(path)
        cls.moved = {}  # the heads of the declaration moves, as `--realised` and plainly
        for name, realised in (("moved", True), ("moved", False), ("moved-changed", True)):
            status, out, err = cls.inventory(cls.project(name, build=True), realised=realised)
            if status != 0:
                raise AssertionError(f"the inventory of {name} failed: {err}")
            path = cls.root / f"{name}{'-realised' if realised else ''}.tsv"
            path.write_text(out, encoding="utf-8")
            cls.moved[(name, realised)] = read_inventory(path, moves=True)
        cls.project("moves-base", build=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    @classmethod
    def project(cls, name, build):
        """The fixture project `name`, laid out (once) under the temporary directory, with a
        lakefile, the repository's toolchain and empty `Calibration` and `Experiments`
        libraries; built if `build`."""
        project = cls.root / name
        if not project.exists():
            shutil.copytree(FIXTURES / name, project)
            (project / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
            shutil.copyfile(REPOSITORY / "lean-toolchain", project / "lean-toolchain")
            for library in ("TranscendentalSyntax", "Calibration", "Experiments"):
                (project / library).mkdir(exist_ok=True)
                if not (project / f"{library}.lean").exists():
                    (project / f"{library}.lean").write_text("", encoding="utf-8")
            if build:
                status, modules, err = run(["lake", "env", "lean", "--run", str(INVENTORY), "--modules"], project)
                if status != 0:
                    raise AssertionError(f"listing the modules of {name} failed: {err}")
                status, out, err = run(["lake", "build"] + modules.split(), project)
                if status != 0:
                    raise AssertionError(f"building {name} failed: {out}{err}")
        return project

    @classmethod
    def inventory(cls, project, map_text=None, moves=None, realised=False):
        """The inventory of `project`, under the module map `map_text` if given, as if the list
        of moves `moves` had been made if given, and with `--realised` if `realised`: (exit
        status, standard output, standard error)."""
        command = ["lake", "env", "lean", "--run", str(INVENTORY)]
        if map_text is not None:
            map_file = project / "module-map.tsv"
            map_file.write_text(map_text, encoding="utf-8")
            command += ["--map", str(map_file)]
        if moves is not None:
            moves_file = project / "declaration-moves.tsv"
            moves_file.write_text(moves, encoding="utf-8")
            command += ["--moves", str(moves_file)]
        if realised:
            command.append("--realised")
        return run(command, project)

    def moved_base(self, rows):
        """The inventory of `moves-base` as if the moves `rows` had been made."""
        status, out, err = self.inventory(self.project("moves-base", build=True), moves=moves_text(rows))
        self.assertEqual(status, 0, err)
        path = self.root / "moves-base-moved.tsv"
        path.write_text(out, encoding="utf-8")
        return read_inventory(path, moves=True)

    def move_differences(self, rows, head="moved"):
        """The differences between `moves-base`, under the moves `rows`, and `head`, as the
        comparison of a declaration move finds them."""
        return [(change, name) for change, name, _ in compare(self.moved_base(rows), self.moved[(head, True)],
                                                                moves=True)]

    def differences(self, head):
        """The differences between the base, taken under the module map, and `head`."""
        return [(change, name) for change, name, _ in compare(self.inventories[("base", True)],
                                                                self.inventories[(head, False)])]

    def test_the_map_renames_the_private_helpers(self):
        base = self.inventories[("base", True)]
        self.assertIn(HELPER_A, base)
        self.assertIn(HELPER_B, base)
        self.assertEqual(base[HELPER_A]["modules"], "TranscendentalSyntax.Moved.A")
        self.assertNotEqual(base[HELPER_A]["value"], base[HELPER_B]["value"])

    def test_pure_move_passes_under_the_map(self):
        self.assertEqual(self.differences("renamed"), [])

    def test_pure_move_fails_without_the_map(self):
        differences = compare(self.inventories[("base", False)], self.inventories[("renamed", False)])
        changes = {(change, name) for change, name, _ in differences}
        self.assertIn(("removed", "_private.TranscendentalSyntax.A.0.Fixture.helper"), changes)
        self.assertIn(("added", HELPER_A), changes)
        self.assertIn(("modules", "Fixture.pub"), changes)

    def test_swapped_reference_fails(self):
        self.assertEqual(self.differences("swapped-reference"), [("value", "Fixture.pub")])

    def test_swapped_bodies_fail(self):
        self.assertEqual(self.differences("swapped-bodies"), [("value", HELPER_A), ("value", HELPER_B)])

    def test_invalid_maps_are_rejected(self):
        base = self.project("base", build=True)
        for map_text, message in (
                ("TranscendentalSyntax.A\tTranscendentalSyntax.C\nTranscendentalSyntax.B\tTranscendentalSyntax.C\n",
                 "the map is not injective"),
                ("TranscendentalSyntax.Z\tTranscendentalSyntax.C\n", "is not a module of this tree"),
                ("TranscendentalSyntax.A\tTranscendentalSyntax.B\n", "which stays in place"),
                ("TranscendentalSyntax.A\tTranscendentalSyntax.C\nTranscendentalSyntax.A\tTranscendentalSyntax.D\n",
                 "is mapped twice"),
                ("TranscendentalSyntax.A TranscendentalSyntax.C\n", "expected <old module><TAB><new module>")):
            with self.subTest(map_text=map_text):
                status, _, err = self.inventory(base, map_text)
                self.assertNotEqual(status, 0)
                self.assertIn(message, err)

    def test_ambiguous_auxiliary_names_are_rejected(self):
        alike = self.project("alike", build=False)  # the map is read before anything is imported
        status, _, err = self.inventory(alike, "TranscendentalSyntax.Alike_X\tTranscendentalSyntax.Other\n")
        self.assertNotEqual(status, 0)
        self.assertIn("cannot be renamed without ambiguity", err)

    def test_declaration_moves_pass_under_their_list(self):
        self.assertEqual(self.move_differences(MOVES), [])

    def test_generated_constants_follow_their_parent(self):
        base = self.moved_base(MOVES)
        for name, parent, origin in (
                ("Fixture.add_zero'", "-", "declaration"),
                ("_private.TranscendentalSyntax.Target.0.Fixture.helper", "-", "declaration"),
                ("Fixture.Point.mk", "Fixture.Point", "constructor"),
                ("Fixture.Point.x", "Fixture.Point", "projection"),
                ("Fixture.Point.rec", "Fixture.Point", "prefix"),
                ("Fixture.Point.mk.injEq", "Fixture.Point.mk", "prefix"),
                ("Fixture.instReprPoint", "Fixture.Point", "range"),
                ("Fixture.double.match_1", "Fixture.double", "prefix"),
                ("Fixture.double.eq_1", "Fixture.double", "realised"),
                ("_private.«*».0.Fixture.double.match_1.splitter", "Fixture.double.match_1", "realised"),
                ("Fixture._aux_TranscendentalSyntax_Target___macroRules_Fixture_wrapNotation_1",
                 "Fixture.wrapNotation", "range")):
            with self.subTest(name=name):
                self.assertIn(name, base)
                self.assertEqual((base[name]["modules"], base[name]["parent"], base[name]["origin"]),
                                 (TARGET, parent, origin))
        self.assertEqual(base["Fixture.triple"]["modules"], EXISTING)
        self.assertEqual(base["Fixture.keep"]["modules"], SOURCE)

    def test_shared_auxiliaries_may_have_twins(self):
        base, head = self.moved_base(MOVES), self.moved[("moved", True)]
        self.assertEqual(twins(base, head), {
            ("added", "Fixture.movedFin._proof_1"): "Fixture.movedFin._proof_2",
            ("added", "Fixture.staysFin._proof_1"): "Fixture.leavingFin._proof_1",
            ("removed", "Fixture.movedFin._proof_1"): "Fixture.existingFin._proof_1",
            ("removed", "Fixture.movedFin._proof_2"): "Fixture.movedFin._proof_1",
            ("removed", "Fixture.movedSign.match_1"): "Fixture.existingSign.match_1"})
        # Lean shares an auxiliary proof by its statement: `movedFin` now uses a different proof.
        self.assertNotEqual(base["Fixture.movedFin._proof_1"]["value"], head["Fixture.existingFin._proof_1"]["value"])
        self.assertEqual(base["Fixture.movedFin"]["value"], head["Fixture.movedFin"]["value"])
        # Only a declaration move hashes shared auxiliaries by their content.
        self.assertTrue(head["Fixture.existingFin._proof_1"]["type"].startswith("shared:"))
        self.assertFalse(self.moved[("moved", False)]["Fixture.existingFin._proof_1"]["type"].startswith("shared:"))

    def test_realised_constants_may_change_modules(self):
        # `fib` stays in `Source`, and its equation lemmas are realised where `fib_add_two` is.
        base, head = self.moved_base(MOVES), self.moved[("moved", True)]
        self.assertEqual((base["Fixture.fib.eq_1"]["modules"], head["Fixture.fib.eq_1"]["modules"]), (SOURCE, TARGET))
        for name in ("Fixture.fib.eq_1", "Fixture.fib.eq_def", "_private.«*».0.Fixture.fib.match_1.eq_1"):
            with self.subTest(name=name):
                self.assertEqual({k: v for k, v in base[name].items() if k != "modules"},
                                 {k: v for k, v in head[name].items() if k != "modules"})
        # Without `--realised`, the name of a privately realised constant writes its module.
        plain = self.moved[("moved", False)]
        self.assertIn("_private.TranscendentalSyntax.Target.0.Fixture.fib.match_1.eq_1", plain)
        self.assertNotIn("_private.«*».0.Fixture.fib.match_1.eq_1", plain)

    def test_a_move_without_a_row_fails(self):
        self.assertEqual(self.move_differences([m for m in MOVES if m[0] != "Fixture.add_zero'"]),
                         [("modules", "Fixture.add_zero'")])
        self.assertEqual(self.move_differences([m for m in MOVES if m[0] != "Fixture.helper"]),
                         [("added", "_private.TranscendentalSyntax.Target.0.Fixture.helper"),
                          ("removed", "_private.TranscendentalSyntax.Source.0.Fixture.helper"),
                          ("value", "Fixture.uses_helper")])

    def test_a_listed_declaration_that_stays_fails(self):
        self.assertEqual(self.move_differences(MOVES + [("Fixture.keep", SOURCE, TARGET)]),
                         [("modules", "Fixture.keep")])

    def test_a_moved_declaration_that_changes_fails(self):
        self.assertEqual(self.move_differences(MOVES_CHANGED, head="moved-changed"),
                         [("removed", "Fixture.classicalFin._proof_1"), ("removed", "Fixture.written._proof_1"),
                          ("removed", "Fixture.written.match_1"), ("type", "Fixture.add_zero'"),
                          ("value", "Fixture.triple"), ("axioms", "Fixture.classicalFin"),
                          ("attributes", "Fixture.double_succ")])

    def test_declarations_named_like_auxiliaries_are_not_shared(self):
        # Written by hand, they have a declaration range, so neither is hashed by its content.
        base = self.moved_base(MOVES)
        for name in ("Fixture.written.match_1", "Fixture.written._proof_1"):
            with self.subTest(name=name):
                self.assertEqual((base[name]["modules"], base[name]["parent"], base[name]["origin"]),
                                 (EXISTING, "-", "declaration"))
                self.assertFalse(base[name]["type"].startswith("shared:"))

    def test_invalid_moves_are_rejected(self):
        base = self.project("moves-base", build=True)
        for rows, message in (
                ([("Fixture.Point.mk", SOURCE, TARGET)], "its origin is constructor, from Fixture.Point"),
                ([("Fixture.instReprPoint", SOURCE, TARGET)], "its origin is range, from Fixture.Point"),
                ([("Fixture.fib.eq_1", SOURCE, TARGET)], "its origin is realised, from Fixture.fib"),
                ([("Fixture.missing", SOURCE, TARGET)], f"Fixture.missing is not a constant of {SOURCE}"),
                ([("Fixture.keep", "TranscendentalSyntax.User", TARGET)],
                 "Fixture.keep is not a constant of TranscendentalSyntax.User"),
                ([("Fixture.helper", SOURCE, TARGET), (f"_private.{SOURCE}.0.Fixture.helper", SOURCE, TARGET)],
                 "line 3: _private.TranscendentalSyntax.Source.0.Fixture.helper is listed twice, on lines 2 and 3"),
                ([("Fixture.keep", SOURCE, SOURCE)], "Fixture.keep moves from TranscendentalSyntax.Source to itself")):
            with self.subTest(rows=rows):
                status, _, err = self.inventory(base, moves=moves_text(rows))
                self.assertNotEqual(status, 0)
                self.assertIn(message, err)
        for text, message in (("name\tfrom\tto\n", "line 1: expected the header"),
                              (moves_text([]) + f"Fixture.keep\t{SOURCE}\n", "line 2: expected <declaration>")):
            with self.subTest(text=text):
                status, _, err = self.inventory(base, moves=text)
                self.assertNotEqual(status, 0)
                self.assertIn(message, err)


if __name__ == "__main__":
    unittest.main()
