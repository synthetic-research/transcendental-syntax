#!/usr/bin/env python3
"""Regression tests for compare_declaration_inventories.py, on synthetic inventories."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from compare_declaration_inventories import (  # noqa: E402
    FIELDS, InventoryError, compare, main, read_inventory)


def row(name, modules="TranscendentalSyntax.Syntax", kind="theorem", type_="a1", value="b1",
        axioms="propext", reducibility="semireducible", attributes="-"):
    """An inventory row, as `read_inventory` gives it."""
    return {"name": name, "modules": modules, "kind": kind, "type": type_, "value": value,
            "axioms": axioms, "reducibility": reducibility, "attributes": attributes}


HELPER = "_private.TranscendentalSyntax.Syntax.0.TranscendentalSyntax.SourceStellar.helper"
BEFORE = [
    row("TranscendentalSyntax.SourceStellar.dual_symm"),
    row("TranscendentalSyntax.SourceStellar.Term", kind="inductive", value="-", axioms="-"),
    row(HELPER, type_="a2", value="b2"),
]


def by_name(rows):
    """`rows` keyed by name, as `read_inventory` returns them."""
    return {r["name"]: r for r in rows}


def quiet_main(argv):
    """`main`'s exit status on `argv`, with its report and errors discarded."""
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return main(argv)


class CompareTest(unittest.TestCase):
    def run_main(self, before, after, allowed=None, allowed_text=None):
        """`main`'s exit status on inventories written from `before` and `after`."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        paths = []
        for name, rows in (("before.tsv", before), ("after.tsv", after)):
            path = Path(tmp.name) / name
            path.write_text("".join("\t".join(r[f] for f in FIELDS) + "\n" for r in rows), encoding="utf-8")
            paths.append(str(path))
        if allowed is not None or allowed_text is not None:
            path = Path(tmp.name) / "allowed.tsv"
            text = allowed_text if allowed_text is not None else (
                "# allowed changes\n" + "".join(f"{c}\t{n}\n" for c, n in allowed))
            path.write_text(text, encoding="utf-8")
            paths.append(str(path))
        return quiet_main(["compare"] + paths)

    def test_identical_inventories_pass(self):
        self.assertEqual(compare(by_name(BEFORE), by_name(BEFORE)), [])
        self.assertEqual(self.run_main(BEFORE, BEFORE), 0)

    def test_every_column_change_fails(self):
        for column, value in (("modules", "TranscendentalSyntax.Unification.Syntax"), ("kind", "definition"),
                              ("type", "zz"), ("value", "zz"), ("axioms", "propext,sorryAx"),
                              ("reducibility", "irreducible"), ("attributes", "simp")):
            with self.subTest(column=column):
                after = [dict(r) for r in BEFORE]
                after[0][column] = value
                changes = compare(by_name(BEFORE), by_name(after))
                self.assertEqual([(c[0], c[1]) for c in changes], [(column, BEFORE[0]["name"])])
                self.assertEqual(self.run_main(BEFORE, after), 1)
                self.assertEqual(self.run_main(BEFORE, after, [(column, BEFORE[0]["name"])]), 0)

    def test_a_declaration_that_changes_module_fails(self):
        # A declaration may move only with its file: under the module map the base already
        # names the new module, so any module change left is a declaration moved between files.
        after = [dict(r) for r in BEFORE]
        after[0]["modules"] = "TranscendentalSyntax.Stellar.Syntax"
        self.assertEqual(compare(by_name(BEFORE), by_name(after)),
                         [("modules", BEFORE[0]["name"],
                           "TranscendentalSyntax.Syntax -> TranscendentalSyntax.Stellar.Syntax")])

    def test_names_are_matched_exactly(self):
        # A private name whose module changed is not matched modulo its module: without the
        # module map, a moved private helper is removed and another one is added.
        moved = "_private.TranscendentalSyntax.Unification.Syntax.0.TranscendentalSyntax.SourceStellar.helper"
        after = BEFORE[:2] + [dict(BEFORE[2], name=moved, modules="TranscendentalSyntax.Unification.Syntax")]
        changes = compare(by_name(BEFORE), by_name(after))
        self.assertEqual([(c[0], c[1]) for c in changes], [("added", moved), ("removed", HELPER)])
        self.assertEqual(self.run_main(BEFORE, after), 1)

    def test_swapped_private_references_fail(self):
        # The review's regression, as the inventories show it: two private helpers with one
        # suffix in two modules, and a public definition whose reference moves from one to the
        # other. The helpers keep their names and rows; the public definition's value changes.
        helpers = [row("_private.Calibration.A.0.helper", modules="Calibration.A", value="v1"),
                   row("_private.Calibration.B.0.helper", modules="Calibration.B", value="v2")]
        before = helpers + [row("Calibration.pub", modules="Calibration.A", value="refers-to-A")]
        after = helpers + [row("Calibration.pub", modules="Calibration.A", value="refers-to-B")]
        self.assertEqual([(c[0], c[1]) for c in compare(by_name(before), by_name(after))],
                         [("value", "Calibration.pub")])
        self.assertEqual(self.run_main(before, after), 1)

    def test_added_and_removed_fail(self):
        renamed = [dict(r) for r in BEFORE]
        renamed[0]["name"] = "TranscendentalSyntax.SourceStellar.dual_comm"
        changes = compare(by_name(BEFORE), by_name(renamed))
        self.assertEqual([(c[0], c[1]) for c in changes],
                         [("added", "TranscendentalSyntax.SourceStellar.dual_comm"),
                          ("removed", "TranscendentalSyntax.SourceStellar.dual_symm")])
        self.assertEqual(self.run_main(BEFORE, renamed), 1)
        allowed = [("removed", "TranscendentalSyntax.SourceStellar.dual_symm"),
                   ("added", "TranscendentalSyntax.SourceStellar.dual_comm")]
        self.assertEqual(self.run_main(BEFORE, renamed, allowed), 0)

    def test_allowed_change_that_does_not_occur_fails(self):
        self.assertEqual(self.run_main(BEFORE, BEFORE, [("type", BEFORE[0]["name"])]), 1)

    def test_malformed_allow_file_is_rejected(self):
        for text in ("type\n", "renamed\tx\n", "type\t\n"):
            with self.subTest(text=text):
                self.assertEqual(self.run_main(BEFORE, BEFORE, allowed_text=text), 2)

    def test_malformed_inventories_are_rejected(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        good = "\t".join(BEFORE[0][f] for f in FIELDS) + "\n"
        for text in ("a\tb\tc\n", good + good, good.replace("\ta1\t", "\t\t"),
                     "\t".join(BEFORE[0][f] for f in FIELDS[:6]) + "\n"):
            with self.subTest(text=text):
                path = Path(tmp.name) / "bad.tsv"
                path.write_text(text, encoding="utf-8")
                with self.assertRaises(InventoryError):
                    read_inventory(path)
                self.assertEqual(quiet_main(["compare", str(path), str(path)]), 2)

    def test_usage(self):
        self.assertEqual(quiet_main(["compare", "only-one.tsv"]), 2)


if __name__ == "__main__":
    unittest.main()
