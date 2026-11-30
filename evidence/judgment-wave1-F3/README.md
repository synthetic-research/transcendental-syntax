# F3's two counterexamples, computed with the sources' executor

PR #481 (F3, the tree lemma) found two statements of the sources false at R00 sites. `ce_check.py` runs both counterexamples through VH's copy of the executor (`../judgment-B4/verifyH/vh.py`, identical to TFa's `vh.py`):

    python3 -I ce_check.py ../judgment-B4/verifyH/vh.py

`ce_check.out` is its output:
- **CE1** refutes "H3_c and a forest skeleton exclude replication" (H report ll. 203–205; VH report ll. 192–197). The pair is typed, H3_c holds, and it passes with 2 diagrams in 1 class. Both diagrams replicate: each holds the two alternatives of the split at d′.
- **CE2** refutes "the skeleton is a tree, so every correct saturated diagram covers it with a single shadow" (VH report l. 179). The pair is typed and H3_c holds, but it fails with 2 diagrams in 2 classes.

Both statements hold at case-typed sites. The Lean theorems in `CaseTyped.TreeComponents` carry the exact hypotheses: `BundleRaysApart` for T2, and `BundleRaysReached` for the single shadow.
