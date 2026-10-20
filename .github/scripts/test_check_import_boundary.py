#!/usr/bin/env python3
"""Regression tests for check_import_boundary.py."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_import_boundary import HeaderError, check, imports  # noqa: E402

FINITE_TERM = "TranscendentalSyntax.FiniteModel.Term"


class ImportsTest(unittest.TestCase):
    def test_header_forms(self):
        text = (
            "module\nprelude\n"
            "public meta import all «TranscendentalSyntax».Syntax import A.B\n"
            "\ndef x := 1\n"
        )
        self.assertEqual(imports(text), ["TranscendentalSyntax.Syntax", "A.B"])

    def test_comments_are_ignored(self):
        text = (
            "-- import Bad.Line\n"
            "/- outer /- import Bad.Nested -/ still a comment -/\n"
            "/-- import Bad.Doc -/\n"
            "import Good\n"
        )
        self.assertEqual(imports(text), ["Good"])

    def test_header_ends_at_first_command(self):
        self.assertEqual(imports("import A\npublic section\ndef x := 1\n"), ["A"])

    def test_fails_closed(self):
        for text in (
            "import A\ndef x := 1\nimport B\n",  # import outside the header
            "import A\n/- unterminated\n",  # unterminated block comment
            "import\n",  # missing module name
            "import all\n",  # missing module name after `all`
        ):
            with self.subTest(text=text), self.assertRaises(HeaderError):
                imports(text)


class CheckTest(unittest.TestCase):
    def tree(self, files):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        contents = {
            "TranscendentalSyntax.lean": "import TranscendentalSyntax.Syntax\n",
            "TranscendentalSyntax/Syntax.lean": "def x := 1\n",
            "TranscendentalSyntax/FiniteModel/Term.lean": "def y := 1\n",
            "TranscendentalSyntax/BinaryUnifierCorrespondence.lean":
                f"import {FINITE_TERM}\n",
        }
        contents.update(files)
        for rel, text in contents.items():
            path = repo / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        return repo

    def assertViolation(self, files, expected):
        violations = check(self.tree(files))
        self.assertTrue(any(expected in v for v in violations), violations)

    def test_clean_tree(self):
        self.assertEqual(check(self.tree({})), [])

    def test_root_must_not_import_finite_model(self):
        self.assertViolation(
            {"TranscendentalSyntax.lean":
                f"import TranscendentalSyntax.Syntax import {FINITE_TERM}\n"},
            f"TranscendentalSyntax.lean: primary module imports {FINITE_TERM}")

    def test_primary_must_not_import_finite_model(self):
        for header in (
            f"import {FINITE_TERM}\n",
            "public meta import «TranscendentalSyntax».FiniteModel.Term\n",
            f"module\nimport all {FINITE_TERM}\n",
        ):
            with self.subTest(header=header):
                self.assertViolation(
                    {"TranscendentalSyntax/Syntax.lean": header},
                    f"primary module imports {FINITE_TERM}")

    def test_nested_primary_directory_is_checked(self):
        self.assertViolation(
            {"TranscendentalSyntax/Sub/Deep.lean": f"import {FINITE_TERM}\n"},
            "TranscendentalSyntax/Sub/Deep.lean: primary module imports")

    def test_commented_imports_are_allowed(self):
        files = {"TranscendentalSyntax/Syntax.lean":
                 f"/- /- import {FINITE_TERM} -/ -/\n-- import {FINITE_TERM}\n"}
        self.assertEqual(check(self.tree(files)), [])

    def test_bridge(self):
        self.assertViolation(
            {"TranscendentalSyntax/Syntax.lean":
                "import TranscendentalSyntax.BinaryUnifierCorrespondence\n"},
            "primary module imports TranscendentalSyntax.BinaryUnifierCorrespondence")
        self.assertViolation(
            {"TranscendentalSyntax.lean":
                "import TranscendentalSyntax.BinaryUnifierCorrespondence\n"},
            "TranscendentalSyntax.lean: primary module imports")
        bridge = {"TranscendentalSyntax/BinaryUnifierCorrespondence.lean":
                  f"import TranscendentalSyntax.Syntax\nimport {FINITE_TERM}\n"}
        self.assertEqual(check(self.tree(bridge)), [])

    def test_primary_must_not_import_new_libraries(self):
        for target in ("Calibration.Examples", "Experiments", "Experiments.Probe"):
            with self.subTest(target=target):
                self.assertViolation(
                    {"TranscendentalSyntax/Syntax.lean": f"import {target}\n"},
                    f"primary module imports {target}")
        self.assertViolation(
            {"TranscendentalSyntax.lean": "import Calibration\n"},
            "TranscendentalSyntax.lean: primary module imports Calibration")
        self.assertViolation(
            {"TranscendentalSyntax/BinaryUnifierCorrespondence.lean": "import Experiments.Probe\n"},
            "primary module imports Experiments.Probe")

    def test_calibration_boundaries(self):
        allowed = {"Calibration.lean": "import Calibration.Fixture\n",
                   "Calibration/Fixture.lean":
                       "import TranscendentalSyntax.Syntax\nimport Calibration.Other\n",
                   "Calibration/Other.lean": "def c := 1\n"}
        self.assertEqual(check(self.tree(allowed)), [])
        for target in ("Experiments.Probe", FINITE_TERM, "TranscendentalSyntax.BinaryUnifierCorrespondence"):
            with self.subTest(target=target):
                self.assertViolation(
                    {"Calibration/Fixture.lean": f"import {target}\n"},
                    f"Calibration/Fixture.lean: Calibration module imports {target}")

    def test_experiment_boundaries(self):
        allowed = {"Experiments.lean": "import Experiments.Probe\n",
                   "Experiments/Probe.lean":
                       "import TranscendentalSyntax.Syntax\nimport Calibration.Fixture\n",
                   "Calibration/Fixture.lean": "def c := 1\n"}
        self.assertEqual(check(self.tree(allowed)), [])
        for target in (FINITE_TERM, "TranscendentalSyntax.BinaryUnifierCorrespondence"):
            with self.subTest(target=target):
                self.assertViolation(
                    {"Experiments/Probe.lean": f"import {target}\n"},
                    f"Experiments/Probe.lean: Experiments module imports {target}")

    def test_finite_model_must_not_import_new_libraries(self):
        for target in ("Calibration.Fixture", "Experiments"):
            with self.subTest(target=target):
                self.assertViolation(
                    {"TranscendentalSyntax/FiniteModel/Term.lean": f"import {target}\n"},
                    f"finite model imports {target}")

    def test_every_module_reachable_from_its_root(self):
        reachable = {"TranscendentalSyntax.lean": "import TranscendentalSyntax.Public\n",
                     "TranscendentalSyntax/Public.lean": "import TranscendentalSyntax.Syntax\n",
                     "TranscendentalSyntax/BinaryUnifierCorrespondence.lean": f"import {FINITE_TERM}\ndef b := 1\n"}
        self.assertEqual(check(self.tree(reachable)), [])
        self.assertViolation(
            {**reachable, "TranscendentalSyntax/Orphan.lean": "def o := 1\n"},
            "TranscendentalSyntax/Orphan.lean: not reachable from TranscendentalSyntax.lean")
        self.assertViolation(
            {"Calibration.lean": "import Calibration.Fixture\n",
             "Calibration/Fixture.lean": "def c := 1\n",
             "Calibration/Unlisted.lean": "def u := 1\n"},
            "Calibration/Unlisted.lean: not reachable from Calibration.lean")

    def test_unreachable_finite_model_fails(self):
        self.assertViolation(
            {"TranscendentalSyntax/FiniteModel/Unused.lean": "def spare := 1\n"},
            "Unused.lean: not reachable from TranscendentalSyntax.BinaryUnifierCorrespondence")

    def test_unreachable_bridge_fails(self):
        self.assertViolation(
            {"TranscendentalSyntax/BinaryUnifierUnused.lean": "def spare := 1\n"},
            "BinaryUnifierUnused.lean: not reachable from TranscendentalSyntax.BinaryUnifierCorrespondence")

    def test_module_roles(self):
        roles = "# module, role, entry\nTranscendentalSyntax.Syntax\tP\troot\nTranscendentalSyntax.BinaryUnifierCorrespondence\tS\n"
        clean = {"docs/module-roles.tsv": roles}
        self.assertEqual(check(self.tree(clean)), [])
        self.assertViolation(
            {**clean, "TranscendentalSyntax/Helper.lean": "def h := 1\n",
             "TranscendentalSyntax/Syntax.lean": "import TranscendentalSyntax.Helper\n"},
            "docs/module-roles.tsv: TranscendentalSyntax.Helper is missing")
        self.assertViolation(
            {"docs/module-roles.tsv": roles + "TranscendentalSyntax.Lemma\tP\n",
             "TranscendentalSyntax/Lemma.lean": "def l := 1\n",
             "TranscendentalSyntax/Syntax.lean": "import TranscendentalSyntax.Lemma\n"},
            "public module TranscendentalSyntax.Lemma must be a root entry")
        self.assertViolation(
            {"docs/module-roles.tsv": roles + "TranscendentalSyntax.Public\tP\troot\n",
             "TranscendentalSyntax/Public.lean": "def q := 1\n",
             "TranscendentalSyntax/Syntax.lean": "import TranscendentalSyntax.Public\n"},
            "does not import TranscendentalSyntax.Public, a root entry")
        self.assertViolation(
            {"docs/module-roles.tsv": roles + "Calibration.Fixture\tX\n",
             "Calibration.lean": "import Calibration.Fixture\n",
             "Calibration/Fixture.lean": "def c := 1\n"},
            "Calibration.Fixture has role X but is not in Experiments")

    def test_bridge_family(self):
        family = {"TranscendentalSyntax/BinaryUnifierEncoding.lean": f"import {FINITE_TERM}\n",
                  "TranscendentalSyntax/BinaryUnifierCorrespondence.lean":
                      "import TranscendentalSyntax.BinaryUnifierEncoding\n"}
        self.assertEqual(check(self.tree(family)), [])
        self.assertViolation(
            {**family, "TranscendentalSyntax/Syntax.lean": "import TranscendentalSyntax.BinaryUnifierEncoding\n"},
            "primary module imports TranscendentalSyntax.BinaryUnifierEncoding")
        self.assertViolation(
            {**family, "Calibration.lean": "import Calibration.Fixture\n",
             "Calibration/Fixture.lean": "import TranscendentalSyntax.BinaryUnifierEncoding\n"},
            "Calibration module imports TranscendentalSyntax.BinaryUnifierEncoding")

    def test_finite_model_must_not_import_primary(self):
        for target in ("TranscendentalSyntax.Syntax", "TranscendentalSyntax"):
            with self.subTest(target=target):
                self.assertViolation(
                    {"TranscendentalSyntax/FiniteModel/Term.lean": f"import {target}\n"},
                    f"finite model imports {target}")

    def test_finite_model_headers_fail_closed(self):
        self.assertViolation(
            {"TranscendentalSyntax/FiniteModel/Term.lean":
                "def y := 1\nimport TranscendentalSyntax.Syntax\n"},
            "`import` outside the module header")
        self.assertViolation(
            {"TranscendentalSyntax/FiniteModel/Term.lean": "/- unterminated\n"},
            "unterminated block comment")

    def test_obsolete_filename(self):
        self.assertViolation(
            {"TranscendentalSyntax/SourceStellarOld.lean": "def z := 1\n"},
            "obsolete source-provenance filename prefix")


if __name__ == "__main__":
    unittest.main()
