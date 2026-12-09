#!/usr/bin/env python3
"""Regression tests for check_blueprint_ledger.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_blueprint_ledger import (  # noqa: E402
    check, is_identifier, ledger_rows, main, parse_declarations, split_cells)

SS = "TranscendentalSyntax.SourceStellar"

DECLARATIONS = "\n".join([
    "TranscendentalSyntax.Syntax",
    f"TranscendentalSyntax.Syntax\t{SS}.Term",
    f"TranscendentalSyntax.Syntax\t{SS}.Term.rename",
    "TranscendentalSyntax.ConstellationIdentity",
    f"TranscendentalSyntax.ConstellationIdentity\t{SS}.RawConstellation.PresentationEquiv",
    f"TranscendentalSyntax.ConstellationIdentity\t{SS}.RawConstellation.PresentationEquiv.refl",
    f"TranscendentalSyntax.ConstellationIdentity\t{SS}.RawConstellation.helper\tprivate",
    "TranscendentalSyntax.ProofStructures",
    "TranscendentalSyntax.ProofStructures\tTranscendentalSyntax.MLL.ProofStructure",
    "TranscendentalSyntax.ProofStructures\tTranscendentalSyntax.MLL.ProofStructure.WellFormed",
    "TranscendentalSyntax.BinaryUnifierCorrespondence",
    f"TranscendentalSyntax.BinaryUnifierCorrespondence\t{SS}.certified",
    "Calibration.TwoPlusTwo",
    f"Calibration.TwoPlusTwo\t{SS}.TwoPlusTwo.correct2022",
    "Calibration.ProofStructureExamples",
    "Experiments.Probe",
    f"Experiments.Probe\t{SS}.probe",
    "TranscendentalSyntax.Twin",
    f"TranscendentalSyntax.Twin\t{SS}.twinMain",
    "Calibration.Twin",
    f"Calibration.Twin\t{SS}.twinCalibration",
]) + "\n"

HEADER = "| Source | Declarations (module) | Status |\n| --- | --- | --- |\n"


class IdentifierTest(unittest.TestCase):
    def test_identifiers(self):
        for text in ("Term", "RawConstellation.PresentationEquiv.refl", "atomTestStar?_eq",
                     "OneVariableExamples.Ψ", "Φclaw", "x₁", "foo'", "_root_.x"):
            with self.subTest(text=text):
                self.assertTrue(is_identifier(text))

    def test_notation_is_not_an_identifier(self):
        for text in ("Φ′ = ∅", "⊎", "Σ", "λ", "Ex_A(Φ)", "+t.Φ^ax_S", "1abc", "Foo..bar",
                     ".foo", "", "⊥^fin"):
            with self.subTest(text=text):
                self.assertFalse(is_identifier(text))


class CellsTest(unittest.TestCase):
    def test_only_escaped_pipes_do_not_split(self):
        line = r"| a `x \| y` \| b | `c` (`M`) | s |"
        self.assertEqual(split_cells(line), [r"a `x \| y` \| b", "`c` (`M`)", "s"])
        # GitHub splits a row at a pipe inside a code span, as here.
        self.assertEqual(split_cells("| a | `x | y` | s |"), ["a", "`x", "y`", "s"])


class ParseTest(unittest.TestCase):
    def test_groups(self):
        names, modules = parse_declarations("`A`, `B` (`M`); `C` (`N`, `O`), `D` (`P` and `Q`)")
        self.assertEqual(names, [("A", ("M",)), ("B", ("M",)), ("C", ("N", "O")),
                                 ("D", ("P", "Q"))])
        self.assertEqual(modules, ["M", "N", "O", "P", "Q"])

    def test_prose_after_the_modules_is_ignored(self):
        names, modules = parse_declarations("`A` (`M`, moved there from `P` in #195)")
        self.assertEqual((names, modules), ([("A", ("M",))], ["M"]))

    def test_a_name_is_filed_under_the_next_group(self):
        self.assertEqual(parse_declarations("`A`; `B` (`M`)")[0], [("A", ("M",)), ("B", ("M",))])
        self.assertEqual(parse_declarations("`A` (`M`); `B`")[0], [("A", ("M",)), ("B", ())])

    def test_prose_and_notation(self):
        names, _ = parse_declarations(
            "`X` with `refl` and `symm` (as in `Y`, see (#1)), not `Φ′ = ∅` (`M`) (bridge)")
        self.assertEqual(names, [(n, ("M",)) for n in ("X", "refl", "symm", "Y")])

    def test_unmatched(self):
        for cell in ("`A (`M`)", "`A` (`M`", "`A` (prose (`M`)", "`A`) (`M`)"):
            with self.subTest(cell=cell), self.assertRaises(ValueError):
                parse_declarations(cell)


class RowsTest(unittest.TestCase):
    def test_only_section_two_ledger_tables(self):
        lines = ("# T\n| Source | Declarations (module) | Status |\n| x | `Out` (`M`) | s |\n"
                 "## 2. Ledger\n" + HEADER + "| a | `A` (`M`) | s |\n\n"
                 "| Source | Status |\n| --- | --- |\n| b | `Not.checked` |\n"
                 "## 3. Next\n" + HEADER + "| c | `Out` (`M`) | s |\n").splitlines()
        rows, problems = ledger_rows(lines)
        self.assertEqual((rows, problems), ([(7, "`A` (`M`)")], []))

    def test_an_edited_header_fails(self):
        # One ledger table keeps its header and the other loses it: the second table
        # must fail the check, not drop out of it.
        for header in ("| Source | Declarations | Status |",
                       "| Sources | Declarations (module) | Status |",
                       "| Source | Declarations (module) | Status | Notes |"):
            with self.subTest(header=header):
                lines = ("## 2. Ledger\n" + HEADER + "| a | `A` (`M`) | s |\n\n" + header +
                         "\n| --- | --- | --- |\n| b | `B` (`M`) | s |\n").splitlines()
                rows, problems = ledger_rows(lines)
                self.assertEqual(rows, [(4, "`A` (`M`)")])
                self.assertEqual([number for number, _ in problems], [6])

    def test_fails_closed(self):
        self.assertEqual(ledger_rows(["# T"])[1], [(None, "no section starting with '## 2.'")])
        self.assertTrue(ledger_rows(["## 2. Ledger", "text"])[1])
        for row in ("| a | b | c | d |", "| a | `A` (`M`) | `|Ex|` is finite |"):
            with self.subTest(row=row):
                lines = ["## 2. Ledger", *HEADER.splitlines(), row]
                self.assertEqual(ledger_rows(lines)[1][0][0], 4)
        lines = ["## 2. Ledger", *HEADER.splitlines(), r"| a | `A` (`M`) | `\|Ex\|` is finite |"]
        self.assertEqual(ledger_rows(lines), ([(4, "`A` (`M`)")], []))


class CheckTest(unittest.TestCase):
    def run_check(self, rows):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "declarations.tsv").write_text(DECLARATIONS, encoding="utf-8")
        blueprint = root / "blueprint.md"
        blueprint.write_text("# B\n\n## 2. Ledger\n\n" + HEADER + "".join(
            f"| s | {cell} | ok |\n" for cell in rows) + "\n## 3. Next\n", encoding="utf-8")
        return check(root / "declarations.tsv", blueprint)

    def assertClean(self, rows):
        report, checked = self.run_check(rows)
        self.assertEqual(report, [])
        return checked

    def assertProblem(self, rows, expected):
        report, _ = self.run_check(rows)
        self.assertTrue(any(expected in line for line in report), report)

    def test_clean(self):
        checked = self.assertClean([
            "`Term`, `Term.rename` (`Syntax`)",
            "`RawConstellation.PresentationEquiv` with `refl` (`ConstellationIdentity`)",
            "`ProofStructure` with `WellFormed` (`ProofStructures`)",
            "`certified` (`BinaryUnifierCorrespondence`); `probe` (`Experiments`)",
            "`TwoPlusTwo.correct2022`, `ProofStructureExamples` (`Calibration`)",
            "`Φ′ = ∅` is notation; `Term` (`Syntax`, moved from `Gone` in #1)",
        ])
        self.assertEqual(checked, 11)

    def test_unknown_name(self):
        self.assertProblem(["`ProofStructure.passes` (`ProofStructures`)"],
                           ":7: `ProofStructure.passes` matches no declaration or module")

    def test_matching_is_by_whole_components(self):
        self.assertProblem(["`ename` (`Syntax`)"], "`ename` matches no declaration")
        self.assertProblem(["`Term.re` (`Syntax`)"], "`Term.re` matches no declaration")

    def test_private_declarations_do_not_count(self):
        self.assertProblem(["`RawConstellation.helper` (`ConstellationIdentity`)"],
                           "matches no declaration or module; it is private in "
                           "TranscendentalSyntax.ConstellationIdentity")

    def test_misfiled(self):
        self.assertProblem(["`Term.rename`, `TwoPlusTwo.correct2022` (`Calibration`)"],
                           "`Term.rename` is filed under Calibration but is in "
                           "TranscendentalSyntax.Syntax")
        self.assertProblem(["`certified` (bridge); `Term` (`Syntax`)"],
                           "`certified` is filed under Syntax but is in "
                           "TranscendentalSyntax.BinaryUnifierCorrespondence")
        self.assertProblem(["`probe` (`Calibration`)"], "`probe` is filed under Calibration")

    def test_unfiled(self):
        self.assertProblem(["`Term` (`Syntax`); `Term.rename`"],
                           "`Term.rename` is filed under no module; it is in "
                           "TranscendentalSyntax.Syntax")

    def test_unknown_module(self):
        self.assertProblem(["`Term` (`Syntx`)"], "module `Syntx` names no module")

    def test_ambiguous_module(self):
        # A token that names modules in two libraries is rejected, not resolved by preference.
        self.assertProblem(["`twinMain` (`Twin`)"],
                           "module `Twin` names more than one module "
                           "(Calibration.Twin, TranscendentalSyntax.Twin)")
        self.assertClean(["`twinMain` (`TranscendentalSyntax.Twin`)",
                          "`twinCalibration` (`Calibration.Twin`)"])

    def test_malformed_cell(self):
        self.assertProblem(["`Term` (`Syntax`"], "unmatched parenthesis in the declarations column")
        self.assertProblem(["`Term (`Syntax`)"], ":7: unmatched backtick in the declarations column")

    def test_main(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "d.tsv").write_text(DECLARATIONS, encoding="utf-8")
        good, bad = root / "good.md", root / "bad.md"
        good.write_text("## 2. L\n" + HEADER + "| s | `Term` (`Syntax`) | ok |\n", encoding="utf-8")
        bad.write_text("## 2. L\n" + HEADER + "| s | `Nope` (`Syntax`) | ok |\n", encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", str(root / "d.tsv"), str(good)]), 0)
            self.assertEqual(main(["x", str(root / "d.tsv"), str(bad)]), 1)
            self.assertEqual(main(["x"]), 2)


if __name__ == "__main__":
    unittest.main()
