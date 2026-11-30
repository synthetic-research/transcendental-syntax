#!/usr/bin/env python3
"""Regression tests for check_case_typed_ledger.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_case_typed_ledger import (  # noqa: E402
    COLUMNS, check, check_imports, check_rows, is_generated, main, module_scope,
    read_declarations, read_ledger)

CT = "TranscendentalSyntax.MLL.CaseTyped"
SHADOWS = "Experiments.CaseTyped.Shadows"
SORTS = "Experiments.CaseTyped.Sorts"
NATS = "Experiments.CaseTyped.Naturals.Sort"

DECLARATIONS = "\n".join([
    "TranscendentalSyntax.Syntax",
    "TranscendentalSyntax.Syntax\tTranscendentalSyntax.SourceStellar.Term",
    SORTS,
    f"{SORTS}\t{CT}.CaseSort",
    f"{SORTS}\t{CT}.CaseSort.one",
    f"{SORTS}\t{CT}.CaseSort.rec",
    f"{SORTS}\t{CT}.CaseSort.one.sizeOf_spec",
    f"{SORTS}\t{CT}.instDecidableEqCaseSort",
    f"{SORTS}\t{CT}.encode_injective",
    f"{SORTS}\t{CT}.encode_injective._proof_1",
    f"{SORTS}\t{CT}.encode.match_1",
    f"{SORTS}\t{CT}.helper\tprivate",
    SHADOWS,
    f"{SHADOWS}\t{CT}.PSh",
    f"{SHADOWS}\t{CT}.lemmaB",
    NATS,
    f"{NATS}\t{CT}.Naturals.natSort",
]) + "\n"

ROWS = {
    "CaseTyped.CaseSort": [SORTS, "base", "supplied", "S0.sorts", "-", "7230024791", "target"],
    "CaseTyped.CaseSort.one": [SORTS, "base", "supplied", "S0.sorts", "-", "-", "target"],
    "CaseTyped.encode_injective": [SORTS, "base", "support", "L.encoding", "-", "-", "proved"],
    "CaseTyped.PSh": [SHADOWS, "base", "supplied", "S0.psh", "-", "7236462179,7240128805",
                      "target"],
    "CaseTyped.lemmaB": [SHADOWS, "base", "target", "G0.lemmaB", "S0.*,S1.wire", "7230024791",
                         "target"],
    "CaseTyped.Naturals.natSort": [NATS, "naturals", "supplied", "S3.N", "-", "-", "target"],
}


def ledger_text(rows):
    lines = ["# a comment", "\t".join(COLUMNS)]
    lines += ["\t".join([decl] + fields) for decl, fields in rows.items()]
    return "\n".join(lines) + "\n"


class FilterTest(unittest.TestCase):
    def test_generated(self):
        for name in ("CaseSort.rec", "CaseSort.one.sizeOf_spec", "GTerm.var.injEq",
                     "GTerm.encode.match_1", "GTerm.encode._unsafe_rec", "lemma._proof_1_5",
                     "GTerm.SortedBy.eq_3", "GTerm.SortedBy.eq_def", "CaseSort.sum.elim",
                     "SortSignature.mk", "B4Sort.ofNat_ctorIdx", "CaseSort.brecOn.go",
                     "instDecidableEqCaseSort", "instDecidableEqCaseSort.decEq"):
            with self.subTest(name=name):
                self.assertTrue(is_generated(f"{CT}.{name}"))

    def test_public(self):
        for name in ("CaseSort", "CaseSort.one", "GTerm.encode_injective", "H3c.skeleton",
                     "RcAdmissible.toRcShaped", "inlTerm", "Fixtures.fixtureT7c2",
                     "LinkDiagram.Iso.refl"):
            with self.subTest(name=name):
                self.assertFalse(is_generated(f"{CT}.{name}"))

    def test_module_scope(self):
        self.assertEqual(module_scope(SORTS), "base")
        self.assertEqual(module_scope(NATS), "naturals")
        self.assertEqual(module_scope("Experiments.CaseTyped.InputEquality"), "shared-input")
        self.assertEqual(module_scope("Experiments.CaseTyped.Recursion.Folds"), "recursion")


class LedgerTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.declarations = self.root / "declarations.tsv"
        self.declarations.write_text(DECLARATIONS, encoding="utf-8")

    def problems(self, rows):
        modules, public = read_declarations(self.declarations)
        path = self.root / "ledger.tsv"
        path.write_text(ledger_text(rows), encoding="utf-8")
        parsed, problems = read_ledger(path)
        return [message for _, message in problems + check_rows(parsed, public, modules)]

    def assertProblem(self, rows, expected):
        problems = self.problems(rows)
        self.assertTrue(any(expected in p for p in problems), problems)

    def changed(self, decl, index, value):
        rows = {k: list(v) for k, v in ROWS.items()}
        rows[decl][index] = value
        return rows

    def test_read_declarations(self):
        modules, public = read_declarations(self.declarations)
        self.assertEqual(modules, {SORTS, SHADOWS, NATS})
        self.assertEqual(sorted(public), sorted(f"TranscendentalSyntax.MLL.{d}" for d in ROWS))

    def test_clean(self):
        self.assertEqual(self.problems(ROWS), [])

    def test_missing_and_unknown(self):
        rows = dict(ROWS)
        del rows["CaseTyped.CaseSort.one"]
        self.assertProblem(rows, "`CaseTyped.CaseSort.one` (Experiments.CaseTyped.Sorts) is not "
                           "listed")
        rows = dict(ROWS, **{"CaseTyped.CaseSort.rec": ROWS["CaseTyped.CaseSort"]})
        self.assertProblem(rows, "`CaseTyped.CaseSort.rec` is not a public declaration")
        rows = dict(ROWS, **{"CaseTyped.helper": ROWS["CaseTyped.CaseSort"]})
        self.assertProblem(rows, "`CaseTyped.helper` is not a public declaration")

    def test_wrong_module_and_duplicate(self):
        self.assertProblem(self.changed("CaseTyped.PSh", 0, SORTS),
                           "`CaseTyped.PSh` is in Experiments.CaseTyped.Shadows, not in")
        self.assertProblem(self.changed("CaseTyped.PSh", 0, "Experiments.CaseTyped.Gone"),
                           "is not a built CaseTyped module")
        path = self.root / "ledger.tsv"
        path.write_text(ledger_text(ROWS) + "\t".join(["CaseTyped.PSh"] + ROWS["CaseTyped.PSh"])
                        + "\n", encoding="utf-8")
        modules, public = read_declarations(self.declarations)
        rows, _ = read_ledger(path)
        self.assertTrue(any("listed twice" in m for _, m in check_rows(rows, public, modules)))

    def test_closed_vocabularies(self):
        self.assertProblem(self.changed("CaseTyped.PSh", 1, "global"), "scope 'global'")
        self.assertProblem(self.changed("CaseTyped.PSh", 2, "axiom"), "kind 'axiom'")
        self.assertProblem(self.changed("CaseTyped.PSh", 3, "S0.pole"), "item 'S0.pole'")
        self.assertProblem(self.changed("CaseTyped.PSh", 6, "done"), "lean 'done'")
        self.assertProblem(self.changed("CaseTyped.PSh", 5, "#58"), "records '#58'")
        self.assertProblem(self.changed("CaseTyped.lemmaB", 4, "S0.duality,S9.x"),
                           "given 'S9.x' is not a supplied id")

    def test_scopes(self):
        self.assertProblem(self.changed("CaseTyped.PSh", 1, "naturals"),
                           "scope naturals is not that of Experiments.CaseTyped.Shadows, base")
        self.assertProblem(self.changed("CaseTyped.Naturals.natSort", 3, "S0.sorts"),
                           "S0.sorts is supplied in scope base, not naturals")

    def test_kinds(self):
        self.assertProblem(self.changed("CaseTyped.PSh", 3, "G0.lemmaB"),
                           "a supplied row needs a supplied item")
        self.assertProblem(self.changed("CaseTyped.lemmaB", 3, "S0.psh"),
                           "a target row needs a generated item")
        self.assertProblem(self.changed("CaseTyped.PSh", 4, "S0.duality"),
                           "a supplied row rests on nothing it is given")

    def test_given_respects_the_scopes(self):
        self.assertProblem(self.changed("CaseTyped.lemmaB", 4, "S0.*,S3.N"),
                           "given S3.N is of scope naturals, which scope base does not rest on")
        # `S1.*` includes `S1.sl`, which only the sliced extension supplies.
        self.assertProblem(self.changed("CaseTyped.lemmaB", 4, "S1.*"),
                           "given S1.sl is of scope sliced")
        rows = self.changed("CaseTyped.Naturals.natSort", 2, "target")
        rows["CaseTyped.Naturals.natSort"][3] = "G3.exact"
        rows["CaseTyped.Naturals.natSort"][4] = "S0.*,S3.N"
        self.assertEqual(self.problems(rows), [])

    def test_malformed(self):
        path = self.root / "bad.tsv"
        path.write_text("declaration\tmodule\n", encoding="utf-8")
        self.assertTrue(read_ledger(path)[1])
        path.write_text("\t".join(COLUMNS) + "\nCaseTyped.PSh\tx\n", encoding="utf-8")
        self.assertEqual(read_ledger(path)[1][0][0], 2)
        path.write_text("# only a comment\n", encoding="utf-8")
        self.assertEqual(read_ledger(path)[1], [(None, "no header")])


class ImportsTest(unittest.TestCase):
    def check_tree(self, files):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        for name, text in files.items():
            path = repo / (name.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        return [message for _, message in check_imports(repo)]

    def test_base_imports_no_extension(self):
        problems = self.check_tree({
            "Experiments.CaseTyped.Sorts": "import Experiments.CaseTyped.Naturals.Sort\n",
            "Experiments.CaseTyped.Naturals.Sort": "import Experiments.CaseTyped.Sorts\n",
        })
        self.assertEqual(problems, ["a base module imports Experiments.CaseTyped.Naturals.Sort, "
                                    "of scope naturals"])

    def test_declared_dependencies(self):
        self.assertEqual(self.check_tree({
            "Experiments.CaseTyped.Sorts": "import TranscendentalSyntax.Syntax\n",
            "Experiments.CaseTyped.InputEquality": "import Experiments.CaseTyped.Sorts\n",
            "Experiments.CaseTyped.Naturals.Sort": "import Experiments.CaseTyped.Sorts\n",
            "Experiments.CaseTyped.Recursion.Folds": "import Experiments.CaseTyped.Naturals.Sort\n"
                                                     "import Experiments.CaseTyped.InputEquality\n",
        }), [])
        problems = self.check_tree({
            "Experiments.CaseTyped.Sliced.Labels": "import Experiments.CaseTyped.Empty.Zero\n",
            "Experiments.CaseTyped.Empty.Zero": "-- empty\n",
        })
        self.assertEqual(problems, ["a sliced module imports Experiments.CaseTyped.Empty.Zero, "
                                    "of scope empty"])

    def test_header_errors_are_reported(self):
        self.assertTrue(self.check_tree({"Experiments.CaseTyped.Sorts": "/- unterminated\n"}))


class MainTest(unittest.TestCase):
    def test_main(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "d.tsv").write_text(DECLARATIONS, encoding="utf-8")
        good, bad = root / "good.tsv", root / "bad.tsv"
        good.write_text(ledger_text(ROWS), encoding="utf-8")
        rows = dict(ROWS)
        del rows["CaseTyped.PSh"]
        bad.write_text(ledger_text(rows), encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", str(root / "d.tsv"), str(good), str(root)]), 0)
            self.assertEqual(main(["x", str(root / "d.tsv"), str(bad), str(root)]), 1)
            self.assertEqual(main(["x"]), 2)
        report, checked = check(root / "d.tsv", good, root)
        self.assertEqual((report, checked), ([], len(ROWS)))


if __name__ == "__main__":
    unittest.main()
