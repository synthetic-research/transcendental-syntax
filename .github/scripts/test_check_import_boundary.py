#!/usr/bin/env python3
"""Regression tests for check_import_boundary.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_import_boundary import HeaderError, check, imports, main  # noqa: E402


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


def roots(main_imports=(), calibration_imports=(), experiments_imports=()):
    """The three aggregate roots, importing the given modules."""
    def root(names):
        return "".join(f"import {n}\n" for n in names)
    return {
        "TranscendentalSyntax.lean": root(main_imports),
        "Calibration.lean": root(calibration_imports),
        "Experiments.lean": root(experiments_imports),
    }


class ImportsTest(unittest.TestCase):
    def test_header_forms(self):
        text = (
            "module\n"
            "/- a /- nested -/ comment -/\n"
            "public import A.B -- trailing\n"
            "meta import all C\n"
            "import «D».E\n"
            "def x := 1\n"
        )
        self.assertEqual(imports(text), ["A.B", "C", "D.E"])

    def test_fails_closed(self):
        for text in ("/- open\nimport A\n", "import\n", "import A\ndef x := 1\nimport B\n"):
            with self.subTest(text=text), self.assertRaises(HeaderError):
                imports(text)


class BoundaryTest(unittest.TestCase):
    def test_clean_tree(self):
        repo = write_tree(self, {
            **roots(["TranscendentalSyntax.Terms.Term", "TranscendentalSyntax.Old"],
                    ["Calibration.C"], ["Experiments.E"]),
            "TranscendentalSyntax/Terms/Term.lean": "",
            "TranscendentalSyntax/Old.lean": "import TranscendentalSyntax.Terms.Term\n",
            "Calibration/C.lean": "import TranscendentalSyntax.Old\n",
            "Experiments/E.lean": "import Calibration.C\n",
        })
        self.assertEqual(check(repo), [])

    def test_library_boundaries(self):
        repo = write_tree(self, {
            **roots(["TranscendentalSyntax.A"], ["Calibration.C"], ["Experiments.E"]),
            "TranscendentalSyntax/A.lean": "import Calibration.C\n",
            "Calibration/C.lean": "import Experiments.E\n",
            "Experiments/E.lean": "",
        })
        found = check(repo)
        self.assertTrue(any("main library must not import" in v for v in found))
        self.assertTrue(any("Calibration must not import Experiments" in v for v in found))

    def test_new_library_stands_alone(self):
        repo = write_tree(self, {
            **roots(["TranscendentalSyntax.Interactions.A", "TranscendentalSyntax.Sources.S",
                     "TranscendentalSyntax.Interactions"]),
            "TranscendentalSyntax/Old.lean": "",
            # An old module whose name is also a new directory's is not in the new library.
            "TranscendentalSyntax/Interactions.lean": "import TranscendentalSyntax.Old\n",
            "TranscendentalSyntax/Interactions/A.lean": "import TranscendentalSyntax.Old\n",
            "TranscendentalSyntax/Sources/S.lean": "import TranscendentalSyntax.Old\n",
        })
        found = check(repo)
        self.assertEqual(len([v for v in found if "must not import the old one" in v]), 1)
        self.assertTrue(any(v.startswith("TranscendentalSyntax/Interactions/A.lean")
                            for v in found))

    def test_reachability(self):
        repo = write_tree(self, {
            **roots(["TranscendentalSyntax.A"]),
            "TranscendentalSyntax/A.lean": "",
            "TranscendentalSyntax/Orphan.lean": "",
        })
        found = check(repo)
        self.assertEqual(len(found), 1)
        self.assertIn("Orphan.lean", found[0])
        self.assertIn("not reachable", found[0])

    def test_header_error_is_a_violation(self):
        repo = write_tree(self, {
            **roots(["TranscendentalSyntax.A"]),
            "TranscendentalSyntax/A.lean": "/- never closed\n",
        })
        self.assertTrue(any("unterminated block comment" in v for v in check(repo)))

    def test_main_exit_codes(self):
        good = write_tree(self, {**roots()})
        bad = write_tree(self, {**roots(), "TranscendentalSyntax/Orphan.lean": ""})
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["x", str(good)]), 0)
            self.assertEqual(main(["x", str(bad)]), 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", str(good / "missing")]), 2)


if __name__ == "__main__":
    unittest.main()
