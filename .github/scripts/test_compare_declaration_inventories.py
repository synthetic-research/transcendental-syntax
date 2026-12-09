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
    FIELDS, ORIGIN_FIELDS, InventoryError, compare, main, read_inventory, report, twins)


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


def moved_row(name, parent="-", origin="declaration", **columns):
    """An inventory row with the parent and origin columns, as `DeclarationInventory.lean`
    prints it now."""
    return dict(row(name, **columns), parent=parent, origin=origin)


MOVED = [
    moved_row("TranscendentalSyntax.SourceStellar.gluing", modules="TranscendentalSyntax.ObjectiveFragment"),
    moved_row("TranscendentalSyntax.SourceStellar.gluing.eq_1", parent="TranscendentalSyntax.SourceStellar.gluing",
              origin="realised", modules="TranscendentalSyntax.ObjectiveFragment"),
    moved_row("TranscendentalSyntax.SourceStellar.gluing.match_1", parent="TranscendentalSyntax.SourceStellar.gluing",
              origin="prefix", modules="TranscendentalSyntax.ObjectiveFragment"),
]


class MovesCompareTest(unittest.TestCase):
    def run_main(self, before, after, *flags, fields=FIELDS + ORIGIN_FIELDS):
        """`main`'s exit status on inventories written from `before` and `after`, with `fields`."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        paths = []
        for name, rows in (("before.tsv", before), ("after.tsv", after)):
            path = Path(tmp.name) / name
            path.write_text("".join("\t".join(r[f] for f in fields) + "\n" for r in rows), encoding="utf-8")
            paths.append(str(path))
        return quiet_main(["compare", *flags] + paths)

    def test_identical_inventories_pass(self):
        self.assertEqual(compare(by_name(MOVED), by_name(MOVED), moves=True), [])
        self.assertEqual(self.run_main(MOVED, MOVED, "--moves"), 0)

    def test_a_realised_constants_modules_are_not_compared(self):
        after = [dict(r) for r in MOVED]
        after[1]["modules"] = "TranscendentalSyntax.ObjectiveFragment,TranscendentalSyntax.Users"
        self.assertEqual(compare(by_name(MOVED), by_name(after), moves=True), [])
        self.assertEqual(self.run_main(MOVED, after, "--moves"), 0)
        # Without --moves, they are, as before.
        self.assertEqual([(c[0], c[1]) for c in compare(by_name(MOVED), by_name(after))],
                         [("modules", MOVED[1]["name"])])

    def test_every_other_column_is_compared(self):
        for index, column, value in ((0, "modules", "TranscendentalSyntax.StagedExecution"), (1, "value", "zz"),
                                     (1, "type", "zz"), (2, "parent", "TranscendentalSyntax.SourceStellar.other"),
                                     (2, "origin", "range"), (2, "modules", "TranscendentalSyntax.StagedExecution")):
            with self.subTest(column=column, index=index):
                after = [dict(r) for r in MOVED]
                after[index][column] = value
                changes = compare(by_name(MOVED), by_name(after), moves=True)
                self.assertEqual([(c[0], c[1]) for c in changes], [(column, MOVED[index]["name"])])
                self.assertEqual(self.run_main(MOVED, after, "--moves"), 1)

    def test_a_constant_realised_on_one_side_only_is_compared_in_full(self):
        after = [dict(r) for r in MOVED]
        after[1].update(origin="prefix", modules="TranscendentalSyntax.Users")
        self.assertEqual([(c[0], c[1]) for c in compare(by_name(MOVED), by_name(after), moves=True)],
                         [("modules", MOVED[1]["name"]), ("origin", MOVED[1]["name"])])

    def test_without_moves_the_new_columns_are_read_and_not_compared(self):
        after = [dict(r) for r in MOVED]
        after[2]["parent"] = "TranscendentalSyntax.SourceStellar.other"
        self.assertEqual(self.run_main(MOVED, after), 0)
        self.assertEqual(self.run_main(MOVED, after, "--moves"), 1)
        # An inventory as earlier versions printed it compares with one that has the columns.
        self.assertEqual(self.run_main(MOVED, MOVED, fields=FIELDS), 0)

    def test_a_shared_auxiliary_that_one_side_lacks_needs_a_twin(self):
        # The base's `gluing` had its own auxiliary proof; in the head, it uses `user`'s, whose
        # statement (the content key in the type column) is the same, and whose proof differs.
        own = moved_row("TranscendentalSyntax.SourceStellar.gluing._proof_1", type_="shared:k1", value="p1",
                        parent="TranscendentalSyntax.SourceStellar.gluing", origin="prefix")
        other = moved_row("TranscendentalSyntax.SourceStellar.user._proof_1", type_="shared:k1", value="p2",
                          parent="TranscendentalSyntax.SourceStellar.user", origin="prefix")
        before, after = by_name(MOVED + [own, other]), by_name(MOVED + [other])
        self.assertEqual(twins(before, after), {("removed", own["name"]): other["name"]})
        self.assertEqual(compare(before, after, moves=True), [])
        lines, ok = report(before, after, moves=True)
        self.assertTrue(ok)
        self.assertIn(f"  removed\t{own['name']}\tlike {other['name']}", lines)
        # Likewise the other way round: the head has an auxiliary that the base shared.
        self.assertEqual(twins(after, before), {("added", own["name"]): other["name"]})
        self.assertEqual(compare(after, before, moves=True), [])
        # A twin must agree in kind, type, axioms, reducibility and attributes.
        for column, value in (("kind", "definition"), ("type", "shared:k2"), ("axioms", "Classical.choice"),
                              ("reducibility", "irreducible"), ("attributes", "simp")):
            with self.subTest(column=column):
                changed = dict(other, **{column: value})
                before, after = by_name(MOVED + [own, changed]), by_name(MOVED + [changed])
                self.assertEqual(compare(before, after, moves=True),
                                 [("removed", own["name"], "a shared auxiliary, with no twin")])
        # An auxiliary that is not shared, and any constant without --moves, has no twin.
        plain_own, plain_other = dict(own, type="k1"), dict(other, type="k1")
        before, after = by_name(MOVED + [plain_own, plain_other]), by_name(MOVED + [plain_other])
        self.assertEqual(compare(before, after, moves=True), [("removed", own["name"], "")])
        before, after = by_name(MOVED + [own, other]), by_name(MOVED + [other])
        self.assertEqual(compare(before, after), [("removed", own["name"], "")])
        # A name that both sides have, with different keys, needs a twin on each side: when Lean
        # shares a declaration's first auxiliary away, its second takes the first one's number.
        second = dict(own, name="TranscendentalSyntax.SourceStellar.gluing._proof_2", type="shared:k2")
        renumbered = dict(second, name=own["name"])
        before, after = by_name(MOVED + [own, second, other]), by_name(MOVED + [renumbered, other])
        self.assertEqual(twins(before, after), {("removed", own["name"]): other["name"],
                                                ("removed", second["name"]): own["name"],
                                                ("added", own["name"]): second["name"]})
        self.assertEqual(compare(before, after, moves=True), [])
        before = by_name(MOVED + [own, dict(second, axioms="Classical.choice"), other])
        self.assertEqual(compare(before, after, moves=True),
                         [("added", own["name"], "a shared auxiliary, with no twin"),
                          ("removed", second["name"], "a shared auxiliary, with no twin")])
        # Both sides having it, with one key, it is compared in full, its value included.
        self.assertEqual([(c[0], c[1]) for c in compare(by_name(MOVED + [own]), by_name(MOVED + [dict(own, value="p3")]),
                                                         moves=True)], [("value", own["name"])])

    def test_moves_need_the_new_columns(self):
        self.assertEqual(self.run_main(MOVED, MOVED, "--moves", fields=FIELDS), 2)

    def test_usage(self):
        self.assertEqual(quiet_main(["compare", "--moves", "only-one.tsv"]), 2)


if __name__ == "__main__":
    unittest.main()
