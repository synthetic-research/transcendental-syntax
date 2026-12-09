#!/usr/bin/env python3
"""Regression tests for check_import_boundary.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_import_boundary import (  # noqa: E402
    REQUIRED_METADATA, UNIT_PREREQUISITES, HeaderError, allowed_units, imports, main, ratchet,
    read_module_map)
from check_import_boundary import check as full_check  # noqa: E402

FINITE_TERM = "TranscendentalSyntax.FiniteModel.Term"


def check(repo):
    """The violations of `repo` under the rules these tests exercise one at a time, without the
    requirement that the S0 metadata exist; `MetadataTest` covers the requirement."""
    return full_check(repo, required=())


def write_tree(test, contents):
    """Write `contents` (relative path -> text) into a temporary repository for `test`."""
    tmp = tempfile.TemporaryDirectory()
    test.addCleanup(tmp.cleanup)
    repo = Path(tmp.name)
    for rel, text in contents.items():
        path = repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    return repo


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


class UnitDagTest(unittest.TestCase):
    def test_dag_is_acyclic(self):
        allowed = allowed_units()
        self.assertEqual(set(allowed), set(UNIT_PREREQUISITES))
        self.assertEqual(allowed["Logic"], set(UNIT_PREREQUISITES) - {"Models"})
        self.assertEqual(allowed["Behaviours"], {"Mathematics", "Unification", "Stellar", "Behaviours"})
        self.assertEqual(allowed["ProofTheory"], {"Mathematics", "ProofTheory"})

    def test_cycles_and_unknown_units_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "cycle: Mathematics -> Logic -> Behaviours"):
            allowed_units({**UNIT_PREREQUISITES, "Mathematics": ("Logic",)})
        with self.assertRaisesRegex(ValueError, "Graphs is not a unit"):
            allowed_units({"Mathematics": ("Graphs",)})


class UnitLayeringTest(unittest.TestCase):
    """docs/module-units.tsv, the unit DAG and docs/layering-exceptions.tsv."""

    FILES = {
        "TranscendentalSyntax.lean":
            "import TranscendentalSyntax.Diagrams\nimport TranscendentalSyntax.Proofs\n",
        "TranscendentalSyntax/Syntax.lean": "def x := 1\n",
        "TranscendentalSyntax/Diagrams.lean": "import TranscendentalSyntax.Syntax\n",
        "TranscendentalSyntax/Proofs.lean": "def p := 1\n",
        "TranscendentalSyntax/FiniteModel/Term.lean": "def y := 1\n",
        "TranscendentalSyntax/BinaryUnifierCorrespondence.lean": f"import {FINITE_TERM}\n",
        "Calibration.lean": "import Calibration.Fixture\n",
        "Calibration/Fixture.lean": "import TranscendentalSyntax.Diagrams\n",
        "Experiments.lean": "import Experiments.Probe\n",
        "Experiments/Probe.lean": "import TranscendentalSyntax.Proofs\n",
    }
    UNITS = {
        "TranscendentalSyntax.Syntax": ("TranscendentalSyntax/Unification", "-"),
        "TranscendentalSyntax.Diagrams": ("TranscendentalSyntax/Stellar/Diagrams", "-"),
        "TranscendentalSyntax.Proofs": ("TranscendentalSyntax/ProofTheory", "-"),
        FINITE_TERM: ("TranscendentalSyntax/Unification/Certified/FiniteModel", "-"),
        "TranscendentalSyntax.BinaryUnifierCorrespondence": ("TranscendentalSyntax/Unification/Certified", "-"),
        "Calibration.Fixture": ("Calibration/Stellar", "TranscendentalSyntax.Diagrams"),
        "Experiments.Probe": ("deferred", "-"),
    }

    def tree(self, files=None, units=None, exceptions=None, extra=None):
        """A tree with a unit map; a unit of None drops the module's row."""
        rows = {**self.UNITS, **(units or {})}
        contents = {**self.FILES, **(files or {}), **(extra or {})}
        contents["docs/module-units.tsv"] = "# module, unit, subject\n" + "".join(
            f"{m}\t{u}\t{s}\n" for m, (u, s) in rows.items() if u is not None)
        if exceptions is not None:
            contents["docs/layering-exceptions.tsv"] = "# importer, imported\n" + "".join(
                f"{a}\t{b}\n" for a, b in exceptions)
        return write_tree(self, contents)

    def assertOnly(self, repo, expected):
        """`repo` has exactly one violation, and it contains `expected`."""
        violations = check(repo)
        self.assertEqual(len(violations), 1, violations)
        self.assertIn(expected, violations[0])

    def test_clean_tree(self):
        self.assertEqual(check(self.tree()), [])

    def test_new_violation_fails(self):
        self.assertOnly(
            self.tree({"TranscendentalSyntax/Proofs.lean": "import TranscendentalSyntax.Diagrams\n"}),
            "TranscendentalSyntax/Proofs.lean: imports TranscendentalSyntax.Diagrams (Stellar), against "
            "the unit DAG of docs/architecture.md: ProofTheory may import only Mathematics, ProofTheory")

    def test_listed_violation_passes(self):
        breaking = {"TranscendentalSyntax/Proofs.lean": "import TranscendentalSyntax.Diagrams\n"}
        listed = [("TranscendentalSyntax.Proofs", "TranscendentalSyntax.Diagrams")]
        self.assertEqual(check(self.tree(breaking, exceptions=listed)), [])

    def test_stale_exception_fails(self):
        # The first import follows the DAG, the second no longer exists, the third is deferred.
        for importer, imported in (("TranscendentalSyntax.Diagrams", "TranscendentalSyntax.Syntax"),
                                   ("TranscendentalSyntax.Proofs", "TranscendentalSyntax.Diagrams"),
                                   ("Experiments.Probe", "TranscendentalSyntax.Proofs")):
            with self.subTest(importer=importer):
                self.assertOnly(
                    self.tree(exceptions=[(importer, imported)]),
                    f"docs/layering-exceptions.tsv: line 2: {importer} no longer imports {imported} "
                    "against the unit DAG; delete the line")

    def test_missing_row_fails(self):
        self.assertOnly(self.tree(units={"Calibration.Fixture": (None, None)}),
                        "docs/module-units.tsv: Calibration.Fixture is missing")

    def test_extra_row_fails(self):
        self.assertOnly(
            self.tree(units={"TranscendentalSyntax.Gone": ("TranscendentalSyntax/Stellar", "-")}),
            "docs/module-units.tsv: line 9: TranscendentalSyntax.Gone has no module file")

    def test_malformed_and_duplicate_rows_fail(self):
        repo = self.tree()
        units = repo / "docs" / "module-units.tsv"
        text = units.read_text(encoding="utf-8")
        units.write_text(text + "TranscendentalSyntax.Proofs\tTranscendentalSyntax/Logic\t-\n"
                         + "Calibration.Fixture\tCalibration/Stellar\n", encoding="utf-8")
        violations = sorted(check(repo))
        self.assertEqual(len(violations), 2, violations)
        self.assertIn("line 10: malformed row", violations[0])
        self.assertIn("line 9: a second row for TranscendentalSyntax.Proofs", violations[1])

    def test_path_must_agree_with_the_map(self):
        moved = {"TranscendentalSyntax/Stellar/Walks.lean": "import TranscendentalSyntax.Syntax\n",
                 "TranscendentalSyntax.lean": self.FILES["TranscendentalSyntax.lean"]
                 + "import TranscendentalSyntax.Stellar.Walks\n"}
        # Sub-directories are for navigation only.
        self.assertEqual(check(self.tree(moved, units={
            "TranscendentalSyntax.Stellar.Walks": ("TranscendentalSyntax/Stellar/Execution", "-")})), [])
        self.assertOnly(
            self.tree(moved, units={"TranscendentalSyntax.Stellar.Walks": ("TranscendentalSyntax/Unification", "-")}),
            "TranscendentalSyntax/Stellar/Walks.lean: lies in the unit directory TranscendentalSyntax/Stellar, "
            "but docs/module-units.tsv gives it TranscendentalSyntax/Unification")

    def test_deferred_module_is_skipped(self):
        # The probe reaches every unit and a calibration; as a Mathematics module it would fail.
        probe = ("import TranscendentalSyntax.Proofs\nimport TranscendentalSyntax.Diagrams\n"
                 "import Calibration.Fixture\n")
        self.assertEqual(check(self.tree({"Experiments/Probe.lean": probe})), [])
        violations = check(self.tree(
            {"TranscendentalSyntax/Syntax.lean": "import TranscendentalSyntax.Proofs\n"},
            units={"TranscendentalSyntax.Syntax": ("TranscendentalSyntax/Mathematics", "-")}))
        self.assertTrue(any("TranscendentalSyntax/Syntax.lean: imports TranscendentalSyntax.Proofs" in v
                            for v in violations), violations)

    def test_only_experiments_are_deferred(self):
        self.assertOnly(self.tree(units={"TranscendentalSyntax.Proofs": ("deferred", "-")}),
                        "TranscendentalSyntax.Proofs must have a unit: only Experiments modules are deferred")
        self.assertOnly(self.tree(units={"Experiments.Probe": ("TranscendentalSyntax/Logic", "-")}),
                        "Experiments.Probe has the unit TranscendentalSyntax/Logic, outside its library")

    def test_units_must_be_unit_directories(self):
        for target in ("TranscendentalSyntax/Interaction", "TranscendentalSyntax", "Examples/Stellar",
                       "TranscendentalSyntax/Stellar//Diagrams"):
            with self.subTest(target=target):
                self.assertOnly(self.tree(units={"TranscendentalSyntax.Diagrams": (target, "-")}),
                                f"TranscendentalSyntax.Diagrams has the unit {target!r}, which is neither")
        self.assertOnly(
            self.tree(units={"Calibration.Fixture": ("TranscendentalSyntax/Stellar", "claim: a fixture")}),
            "Calibration.Fixture has the unit TranscendentalSyntax/Stellar, outside its library")

    def test_calibrations_follow_the_dag(self):
        self.assertOnly(
            self.tree({"Calibration/Fixture.lean":
                       "import TranscendentalSyntax.Diagrams\nimport TranscendentalSyntax.Proofs\n"}),
            "Calibration/Fixture.lean: imports TranscendentalSyntax.Proofs (ProofTheory), against the unit "
            "DAG of docs/architecture.md: Stellar may import only Mathematics, Unification, Stellar")
        upper = {"Calibration.lean": "import Calibration.Fixture\n",
                 "Calibration/Fixture.lean": "import Calibration.Upper\n",
                 "Calibration/Upper.lean": "import TranscendentalSyntax.Diagrams\nimport TranscendentalSyntax.Proofs\n"}
        units = {"Calibration.Upper": ("Calibration/Logic", "claim: a fixture")}
        self.assertOnly(self.tree(upper, units),
                        "Calibration/Fixture.lean: imports Calibration.Upper (Logic), against the unit DAG")
        upper["Calibration/Fixture.lean"] = "import TranscendentalSyntax.Diagrams\n"
        upper["Calibration.lean"] = "import Calibration.Fixture\nimport Calibration.Upper\n"
        self.assertEqual(check(self.tree(upper, units)), [])

    def test_aggregate_root_has_no_unit(self):
        self.assertOnly(self.tree({"Calibration/Fixture.lean": "import TranscendentalSyntax\n"}),
                        "Calibration/Fixture.lean: imports the aggregate root TranscendentalSyntax, which has no unit")

    def test_subjects(self):
        for subject in ("claim: ES2022 Example 2.9", "TranscendentalSyntax.Diagrams, TranscendentalSyntax.Syntax"):
            with self.subTest(subject=subject):
                self.assertEqual(check(self.tree(units={"Calibration.Fixture": ("Calibration/Stellar", subject)})), [])
        for subject, expected in (
                ("TranscendentalSyntax.Gone", "names 'TranscendentalSyntax.Gone', which is not a main-library module"),
                ("Diagrams", "names 'Diagrams'"),
                ("Experiments.Probe", "names 'Experiments.Probe'"),
                ("-", "the calibration Calibration.Fixture needs a subject"),
                ("claim: ", "the calibration Calibration.Fixture needs a subject")):
            with self.subTest(subject=subject):
                self.assertOnly(self.tree(units={"Calibration.Fixture": ("Calibration/Stellar", subject)}), expected)
        self.assertOnly(self.tree(units={"TranscendentalSyntax.Proofs": ("TranscendentalSyntax/ProofTheory", "claim: x")}),
                        "TranscendentalSyntax.Proofs is not a calibration, so its subject is '-'")

    def test_architecture_doc_mirrors_the_dag(self):
        table = "| Unit | Direct prerequisites |\n| --- | --- |\n" + "".join(
            f"| `{unit}` | {', '.join(f'`{p}`' for p in prerequisites) or 'none'} |\n"
            for unit, prerequisites in UNIT_PREREQUISITES.items())
        doc = "# Architecture\n\nThe DAG:\n\n" + table + "\nMore text.\n"
        self.assertEqual(check(self.tree(extra={"docs/architecture.md": doc})), [])
        wrong = doc.replace("| `Logic` | `Behaviours`, `ProofTheory` |", "| `Logic` | `Behaviours` |")
        self.assertOnly(self.tree(extra={"docs/architecture.md": wrong}),
                        "docs/architecture.md: its unit DAG gives Logic the prerequisites ['Behaviours'], "
                        "but UNIT_PREREQUISITES in check_import_boundary.py gives ['Behaviours', 'ProofTheory']")
        self.assertOnly(self.tree(extra={"docs/architecture.md": "# Architecture\n"}),
                        "docs/architecture.md: has no table headed '| Unit | Direct prerequisites |'")


def dag_document():
    """An architecture document whose table states the unit DAG `UNIT_PREREQUISITES`."""
    return "# Architecture\n\n| Unit | Direct prerequisites |\n| --- | --- |\n" + "".join(
        f"| `{unit}` | {', '.join(f'`{p}`' for p in prerequisites) or 'none'} |\n"
        for unit, prerequisites in UNIT_PREREQUISITES.items())


ROLES = {
    "TranscendentalSyntax.Syntax": "S",
    "TranscendentalSyntax.Diagrams": "P\troot",
    "TranscendentalSyntax.Proofs": "P\troot",
    "TranscendentalSyntax.BinaryUnifierCorrespondence": "S",
    "Calibration.Fixture": "C",
    "Experiments.Probe": "X",
}
# Proofs (ProofTheory) importing Diagrams (Stellar) breaks the DAG.
BREAK = {"TranscendentalSyntax/Proofs.lean": "import TranscendentalSyntax.Diagrams\n"}
EXCEPTION = ("TranscendentalSyntax.Proofs", "TranscendentalSyntax.Diagrams")


def complete_tree(test, files=None, units=None, roles=None, exceptions=(), drop=()):
    """A tree with every S0 metadata file but those in `drop`: `UnitLayeringTest`'s modules and
    unit map, with `ROLES`, the `exceptions` and a contract stating the DAG. A file, unit row
    or role of None in the overrides is left out."""
    def merged(defaults, overrides):
        return {k: v for k, v in {**defaults, **(overrides or {})}.items() if v is not None}
    contents = merged(UnitLayeringTest.FILES, files)
    contents["docs/module-units.tsv"] = "# module, unit, subject\n" + "".join(
        f"{m}\t{u}\t{s}\n" for m, (u, s) in merged(UnitLayeringTest.UNITS, units).items())
    contents["docs/module-roles.tsv"] = "# module, role, entry\n" + "".join(
        f"{m}\t{r}\n" for m, r in merged(ROLES, roles).items())
    contents["docs/layering-exceptions.tsv"] = "# importer, imported\n" + "".join(
        f"{a}\t{b}\n" for a, b in exceptions)
    contents["docs/architecture.md"] = dag_document()
    for name in drop:
        del contents[name]
    return write_tree(test, contents)


def quiet_main(argv):
    """`main`'s exit status on `argv`, with its output discarded."""
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return main(argv)


class MetadataTest(unittest.TestCase):
    """The S0 metadata must exist: the check fails closed."""

    def test_complete_tree_passes(self):
        repo = complete_tree(self)
        self.assertEqual(full_check(repo), [])
        self.assertEqual(quiet_main(["check", str(repo)]), 0)

    def test_each_missing_metadata_file_fails(self):
        for name in REQUIRED_METADATA:
            with self.subTest(missing=name):
                repo = complete_tree(self, drop=[name])
                self.assertIn(f"{name}: is missing, and the S0 contract (docs/architecture.md) requires it",
                              full_check(repo))
                self.assertEqual(quiet_main(["check", str(repo)]), 1)


class RatchetTest(unittest.TestCase):
    """With a base, the exceptions may only shrink, up to the module map."""

    def assertNew(self, head, base, module_map, exception):
        """The ratchet rejects exactly the head exception `exception`."""
        violations, notices = ratchet(head, base, module_map)
        self.assertEqual(notices, [])
        self.assertEqual(len(violations), 1, violations)
        self.assertIn(f"{exception[0]} {exception[1]} is a new exception", violations[0])

    def test_unchanged_exceptions_pass(self):
        base = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        head = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        self.assertEqual(ratchet(head, base, {}), ([], []))

    def test_new_edge_with_matching_exception_fails(self):
        # The head is consistent on its own: it lists the import it adds. The ratchet rejects it.
        base = complete_tree(self)
        head = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        self.assertEqual(full_check(head), [])
        self.assertNew(head, base, {}, EXCEPTION)
        self.assertEqual(quiet_main(["check", str(head), "--base", str(base)]), 1)

    def test_swapped_exception_fails(self):
        # The head discharges the base's exception and lists a new one instead: same count.
        base = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        swapped = ("TranscendentalSyntax.Syntax", "TranscendentalSyntax.Proofs")  # Unification -> ProofTheory
        head = complete_tree(self, files={"TranscendentalSyntax/Syntax.lean": "import TranscendentalSyntax.Proofs\n"},
                             exceptions=[swapped])
        self.assertEqual(full_check(head), [])
        self.assertNew(head, base, {}, swapped)

    def test_shrinking_passes(self):
        base = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        head = complete_tree(self)
        self.assertEqual(ratchet(head, base, {}), ([], []))
        self.assertEqual(quiet_main(["check", str(head), "--base", str(base)]), 0)

    def test_pure_move_is_carried_by_the_map(self):
        moved = "TranscendentalSyntax.ProofTheory.Proofs"
        base = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        head = complete_tree(
            self,
            files={"TranscendentalSyntax/Proofs.lean": None,
                   "TranscendentalSyntax/ProofTheory/Proofs.lean": BREAK["TranscendentalSyntax/Proofs.lean"],
                   "TranscendentalSyntax.lean": f"import TranscendentalSyntax.Diagrams\nimport {moved}\n"},
            units={"TranscendentalSyntax.Proofs": None, moved: ("TranscendentalSyntax/ProofTheory", "-")},
            roles={"TranscendentalSyntax.Proofs": None, moved: "P\troot"},
            exceptions=[(moved, EXCEPTION[1])])
        self.assertEqual(full_check(head), [])
        module_map = {EXCEPTION[0]: moved}
        self.assertEqual(ratchet(head, base, module_map), ([], []))
        # Without the map, the moved exception is a new one.
        self.assertNew(head, base, {}, (moved, EXCEPTION[1]))
        map_file = Path(head, "module-map.tsv")
        map_file.write_text(f"{EXCEPTION[0]}\t{moved}\n", encoding="utf-8")
        self.assertEqual(quiet_main(["check", str(head), "--base", str(base), "--map", str(map_file)]), 0)
        self.assertEqual(quiet_main(["check", str(head), "--base", str(base)]), 1)

    def test_declaration_move_uses_the_identity_map(self):
        # migration_check.py writes an empty map for a declaration move: no module is renamed.
        base = complete_tree(self, files=BREAK, exceptions=[EXCEPTION])
        empty = Path(base, "module-map.tsv")
        empty.write_text("", encoding="utf-8")
        self.assertEqual(read_module_map(empty), {})
        # A declaration moves into Proofs, which keeps its import and its exception.
        kept = complete_tree(self, files={"TranscendentalSyntax/Proofs.lean":
                                          BREAK["TranscendentalSyntax/Proofs.lean"] + "def q := 2\n"},
                             exceptions=[EXCEPTION])
        # The declaration that needed Diagrams moves out of Proofs, and the exception goes.
        dropped = complete_tree(self, files={"TranscendentalSyntax/Proofs.lean": "def p := 1\n"})
        # The declaration that needed Diagrams moves into Syntax, which then needs Proofs:
        # Unification -> ProofTheory, a new exception.
        needed = ("TranscendentalSyntax.Syntax", "TranscendentalSyntax.Proofs")
        added = complete_tree(self, files={"TranscendentalSyntax/Syntax.lean":
                                           "import TranscendentalSyntax.Proofs\ndef x := 1\n"},
                              exceptions=[needed])
        for head in (kept, dropped, added):
            self.assertEqual(full_check(head), [])
        for head, status in ((kept, 0), (dropped, 0), (added, 1)):
            with self.subTest(head=head):
                self.assertEqual(quiet_main(["check", str(head), "--base", str(base), "--map", str(empty)]), status)
        self.assertNew(added, base, {}, needed)

    def test_base_before_s0_is_skipped(self):
        base = complete_tree(self, drop=["docs/module-units.tsv", "docs/layering-exceptions.tsv",
                                         "docs/architecture.md"])
        head = complete_tree(self)
        violations, notices = ratchet(head, base, {})
        self.assertEqual(violations, [])
        self.assertEqual(len(notices), 1)
        self.assertIn("predates S0", notices[0])

    def test_base_with_part_of_the_metadata_fails(self):
        for kept in ("docs/module-units.tsv", "docs/layering-exceptions.tsv", "docs/architecture.md"):
            with self.subTest(kept=kept):
                base = complete_tree(self, drop=[n for n in ("docs/module-units.tsv", "docs/layering-exceptions.tsv",
                                                             "docs/architecture.md") if n != kept])
                violations, _ = ratchet(complete_tree(self), base, {})
                self.assertEqual(len(violations), 1, violations)
                self.assertIn(f"has {kept} but not", violations[0])

    def test_module_map_must_be_well_formed_and_injective(self):
        repo = complete_tree(self)
        for text in ("A\n", "A\tB\tC\n", "A\tB\nA\tC\n", "A\tC\nB\tC\n"):
            with self.subTest(text=text):
                map_file = Path(repo, "module-map.tsv")
                map_file.write_text(text, encoding="utf-8")
                with self.assertRaises(ValueError):
                    read_module_map(map_file)
                self.assertEqual(quiet_main(["check", str(repo), "--base", str(repo), "--map", str(map_file)]), 1)

    def test_usage(self):
        self.assertEqual(quiet_main(["check", ".", "--map", "module-map.tsv"]), 2)
        self.assertEqual(quiet_main(["check", "a", "b"]), 2)

    def test_missing_base_is_a_usage_error(self):
        # A mistyped base would otherwise have no S0 metadata, and pass as a base before S0.
        repo = complete_tree(self)
        self.assertEqual(quiet_main(["check", str(repo), "--base", str(Path(repo, "no-such-base"))]), 2)


if __name__ == "__main__":
    unittest.main()
