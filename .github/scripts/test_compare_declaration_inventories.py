#!/usr/bin/env python3
"""Regression tests for compare_declaration_inventories.py, on synthetic inventories."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from compare_declaration_inventories import (  # noqa: E402
    FIELDS, InventoryError, compare, key, main, read_inventory)


def row(name, modules="TranscendentalSyntax.Syntax", kind="theorem", type_="a1", value="b1",
        axioms="propext"):
    """An inventory row, as `read_inventory` gives it."""
    return {"name": name, "modules": modules, "kind": kind, "type": type_, "value": value,
            "axioms": axioms}


BEFORE = [
    row("TranscendentalSyntax.SourceStellar.dual_symm"),
    row("TranscendentalSyntax.SourceStellar.Term", kind="inductive", value="-", axioms="-"),
    row("_private.TranscendentalSyntax.Syntax.0.TranscendentalSyntax.SourceStellar.helper",
        type_="a2", value="b2"),
    # A private macro's auxiliary name, as Lean makes it: the module after `_aux_` and in the
    # syntax kind's private name.
    row("_private.TranscendentalSyntax.Syntax.0.TranscendentalSyntax.MLL._aux_TranscendentalSyntax_Syntax"
        "___macroRules__private_TranscendentalSyntax_Syntax_0_TranscendentalSyntax_MLL_tacticIte_omega_1",
        kind="definition", type_="a3", value="b3", axioms="-"),
]


def moved(rows, module="TranscendentalSyntax.Unification.Syntax"):
    """`rows`, each of one module, moved to `module`, their private and auxiliary names
    rewritten as Lean would."""
    out = []
    for r in rows:
        old, new = r["modules"], module
        name = r["name"].replace(f"_private.{old}.0.", f"_private.{new}.0.")
        for marker in ("_aux_", "_private_"):
            name = name.replace(marker + old.replace(".", "_"), marker + new.replace(".", "_"))
        out.append({**r, "name": name, "modules": new})
    return out


class KeyTest(unittest.TestCase):
    def test_private_and_auxiliary_names_drop_their_module(self):
        self.assertEqual(key(BEFORE[2]), "_private.0.TranscendentalSyntax.SourceStellar.helper")
        self.assertEqual(key(BEFORE[3]), "_private.0.TranscendentalSyntax.MLL._aux____macroRules__private__0_"
                                         "TranscendentalSyntax_MLL_tacticIte_omega_1")
        self.assertEqual(key(BEFORE[0]), BEFORE[0]["name"])
        for old, new in zip(BEFORE, moved(BEFORE)):
            self.assertEqual(key(old), key(new))

    def test_a_namespace_spelled_like_the_module_is_kept(self):
        aux = row("TranscendentalSyntax.MLL._aux_TranscendentalSyntax_MLL___macroRules_TranscendentalSyntax_MLL_term_1",
                  modules="TranscendentalSyntax.MLL")
        self.assertEqual(key(aux), "TranscendentalSyntax.MLL._aux____macroRules_TranscendentalSyntax_MLL_term_1")
        self.assertEqual(key(moved([aux], "TranscendentalSyntax.Logic.MLL")[0]), key(aux))

    def test_escaped_components(self):
        aux = row("_private.TranscendentalSyntax.Coxeter.0.TranscendentalSyntax.«_aux_TranscendentalSyntax_Coxeter"
                  "___macroRules__private_TranscendentalSyntax_Coxeter_0_TranscendentalSyntax_term_≈[_]._1».x",
                  modules="TranscendentalSyntax.Coxeter")
        self.assertEqual(key(aux), "_private.0.TranscendentalSyntax.«_aux____macroRules__private__0_"
                                   "TranscendentalSyntax_term_≈[_]._1».x")
        self.assertEqual(key(moved([aux])[0]), key(aux))

    def test_only_the_own_module_is_dropped(self):
        # A private name of a module that extends the declaring module's name keeps it.
        other = row("_private.TranscendentalSyntax.Syntax.Sub.0.x", modules="TranscendentalSyntax.Syntax")
        self.assertEqual(key(other), other["name"])


class CompareTest(unittest.TestCase):
    def run_main(self, before, after, allowed=None):
        """`main`'s exit status on inventories written from `before` and `after`."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        paths = []
        for name, rows in (("before.tsv", before), ("after.tsv", after)):
            path = Path(tmp.name) / name
            path.write_text("".join("\t".join(r[f] for f in FIELDS) + "\n" for r in rows), encoding="utf-8")
            paths.append(str(path))
        if allowed is not None:
            path = Path(tmp.name) / "allowed.tsv"
            path.write_text("# allowed changes\n" + "".join(f"{c}\t{n}\n" for c, n in allowed), encoding="utf-8")
            paths.append(str(path))
        return main(["compare"] + paths)

    def test_identical_inventories(self):
        self.assertEqual(compare(BEFORE, BEFORE), ([], [], []))
        self.assertEqual(self.run_main(BEFORE, BEFORE), 0)

    def test_a_move_changes_only_modules(self):
        after = moved(BEFORE)
        changes, modules, modulo = compare(BEFORE, after)
        self.assertEqual(changes, [])
        self.assertEqual(len(modules), 4)
        self.assertIn(("TranscendentalSyntax.SourceStellar.dual_symm", "TranscendentalSyntax.Syntax",
                       "TranscendentalSyntax.Unification.Syntax"), modules)
        # The private and the auxiliary name are matched modulo their module, and reported so.
        self.assertEqual(modulo, sorted([(BEFORE[2]["name"], after[2]["name"]), (BEFORE[3]["name"], after[3]["name"])]))
        self.assertEqual(self.run_main(BEFORE, after), 0)

    def test_a_lemma_generated_in_several_modules_moves_with_them(self):
        lemma = row("TranscendentalSyntax.SourceStellar.size.eq_1", modules="Calibration.A,TranscendentalSyntax.B")
        after = dict(lemma, modules="Calibration.A,TranscendentalSyntax.Stellar.B")
        changes, modules, _ = compare([lemma], [after])
        self.assertEqual(changes, [])
        self.assertEqual(modules, [(lemma["name"], lemma["modules"], after["modules"])])
        self.assertEqual(self.run_main([lemma], [after]), 0)

    def test_content_changes_fail(self):
        for field, value in (("type", "zz"), ("value", "zz"), ("axioms", "propext,sorryAx"), ("kind", "definition")):
            with self.subTest(field=field):
                after = [dict(r) for r in BEFORE]
                after[0][field] = value
                changes, _, _ = compare(BEFORE, after)
                self.assertEqual([(c[0], c[1]) for c in changes], [(field, BEFORE[0]["name"])])
                self.assertEqual(self.run_main(BEFORE, after), 1)
                self.assertEqual(self.run_main(BEFORE, after, [(field, BEFORE[0]["name"])]), 0)

    def test_a_private_change_is_reported_modulo_module(self):
        after = moved(BEFORE)
        after[2]["value"] = "zz"
        changes, _, _ = compare(BEFORE, after)
        self.assertEqual([(c[0], c[1]) for c in changes], [("value", key(after[2]))])
        self.assertEqual(self.run_main(BEFORE, after), 1)
        self.assertEqual(self.run_main(BEFORE, after, [("value", key(after[2]))]), 0)

    def test_added_and_removed_fail(self):
        renamed = [dict(r) for r in BEFORE]
        renamed[0]["name"] = "TranscendentalSyntax.SourceStellar.dual_comm"
        changes, _, _ = compare(BEFORE, renamed)
        self.assertEqual([(c[0], c[1]) for c in changes],
                         [("added", "TranscendentalSyntax.SourceStellar.dual_comm"),
                          ("removed", "TranscendentalSyntax.SourceStellar.dual_symm")])
        self.assertEqual(self.run_main(BEFORE, renamed), 1)
        allowed = [("removed", "TranscendentalSyntax.SourceStellar.dual_symm"),
                   ("added", "TranscendentalSyntax.SourceStellar.dual_comm")]
        self.assertEqual(self.run_main(BEFORE, renamed, allowed), 0)

    def test_allowed_change_that_does_not_occur_fails(self):
        self.assertEqual(self.run_main(BEFORE, BEFORE, [("type", BEFORE[0]["name"])]), 1)

    def test_equal_private_names_in_two_modules_are_matched_by_content(self):
        twins = [row("_private.TranscendentalSyntax.A.0.TranscendentalSyntax.helper", modules="TranscendentalSyntax.A",
                     type_="t1"),
                 row("_private.TranscendentalSyntax.B.0.TranscendentalSyntax.helper", modules="TranscendentalSyntax.B",
                     type_="t2")]
        after = [row("_private.Calibration.B.0.TranscendentalSyntax.helper", modules="Calibration.B", type_="t2"),
                 row("_private.Calibration.A.0.TranscendentalSyntax.helper", modules="Calibration.A", type_="t1")]
        changes, modules, _ = compare(twins, after)
        self.assertEqual(changes, [])
        self.assertEqual([(m[1], m[2]) for m in modules],
                         [("TranscendentalSyntax.A", "Calibration.A"), ("TranscendentalSyntax.B", "Calibration.B")])
        # If one changes, the other is matched by content, and then the changed one by name.
        after[0]["type"] = "t3"
        changes, _, _ = compare(twins, after)
        self.assertEqual(changes, [("type", key(after[0]), after[0]["name"])])
        # If both change, they cannot be told apart: added and removed.
        after[1]["type"] = "t4"
        changes, _, _ = compare(twins, after)
        self.assertEqual(sorted(c[0] for c in changes), ["added", "added", "removed", "removed"])

    def test_malformed_inventories_are_rejected(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        for text in ("a\tb\tc\n", "a\tm\ttheorem\tt\tv\t-\na\tm\ttheorem\tt\tv\t-\n", "a\tm\ttheorem\t\tv\t-\n"):
            with self.subTest(text=text):
                path = Path(tmp.name) / "bad.tsv"
                path.write_text(text, encoding="utf-8")
                with self.assertRaises(InventoryError):
                    read_inventory(path)
                self.assertEqual(main(["compare", str(path), str(path)]), 2)


if __name__ == "__main__":
    unittest.main()
