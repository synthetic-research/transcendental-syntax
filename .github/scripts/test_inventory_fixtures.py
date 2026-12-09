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

from compare_declaration_inventories import compare, read_inventory  # noqa: E402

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
    def inventory(cls, project, map_text=None):
        """The inventory of `project`, under the module map `map_text` if given: (exit status,
        standard output, standard error)."""
        command = ["lake", "env", "lean", "--run", str(INVENTORY)]
        if map_text is not None:
            map_file = project / "module-map.tsv"
            map_file.write_text(map_text, encoding="utf-8")
            command += ["--map", str(map_file)]
        return run(command, project)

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


if __name__ == "__main__":
    unittest.main()
