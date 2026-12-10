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


def root(*names):
    """The root `TranscendentalSyntax.lean`, importing the given modules."""
    return {"TranscendentalSyntax.lean": "".join(f"import {n}\n" for n in names)}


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


class CheckTest(unittest.TestCase):
    def test_clean_tree(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Execution.Execution",
                   "TranscendentalSyntax.Composition.Hiding.Union"),
            "TranscendentalSyntax/Terms/Term.lean": "",
            "TranscendentalSyntax/Execution/Execution.lean":
                "import TranscendentalSyntax.Terms.Term\nimport Lean\n",
            # Subdirectories of the library's directories are part of it.
            "TranscendentalSyntax/Composition/Hiding/Union.lean":
                "import TranscendentalSyntax.Terms.Term\n",
        })
        self.assertEqual(check(repo), [])

    def test_outside_the_directories(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Old", "TranscendentalSyntax.Execution",
                   "TranscendentalSyntax.Other.A", "TranscendentalSyntax.Terms.Term"),
            "TranscendentalSyntax/Terms/Term.lean": "",
            "TranscendentalSyntax/Old.lean": "",
            # A module named like a directory is outside it.
            "TranscendentalSyntax/Execution.lean": "",
            "TranscendentalSyntax/Other/A.lean": "",
        })
        found = check(repo)
        self.assertEqual(len(found), 3)
        self.assertTrue(all("outside the library's directories" in v for v in found))
        self.assertEqual(sorted(v.split(":")[0] for v in found),
                         ["TranscendentalSyntax/Execution.lean", "TranscendentalSyntax/Old.lean",
                          "TranscendentalSyntax/Other/A.lean"])

    def test_reachability(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Terms.A"),
            "TranscendentalSyntax/Terms/A.lean": "import TranscendentalSyntax.Terms.B\n",
            "TranscendentalSyntax/Terms/B.lean": "",
            "TranscendentalSyntax/Examples/Orphan.lean": "import TranscendentalSyntax.Terms.A\n",
        })
        found = check(repo)
        self.assertEqual(len(found), 1)
        self.assertIn("Examples/Orphan.lean", found[0])
        self.assertIn("not reachable", found[0])

    def test_missing_root(self):
        repo = write_tree(self, {"TranscendentalSyntax/Terms/A.lean": ""})
        found = check(repo)
        self.assertTrue(any("root is missing" in v for v in found))
        self.assertTrue(any("Terms/A.lean" in v and "not reachable" in v for v in found))

    def test_header_error_is_a_violation(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Terms.A"),
            "TranscendentalSyntax/Terms/A.lean": "/- never closed\n",
        })
        self.assertTrue(any("unterminated block comment" in v for v in check(repo)))

    def test_main_exit_codes(self):
        good = write_tree(self, {**root()})
        bad = write_tree(self, {**root(), "TranscendentalSyntax/Terms/Orphan.lean": ""})
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["x", str(good)]), 0)
            self.assertEqual(main(["x", str(bad)]), 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", str(good / "missing")]), 2)


if __name__ == "__main__":
    unittest.main()
