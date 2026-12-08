# Agent SPEC's specification of enriched execution and hiding, with its scripts

This folder keeps research evidence; it is not part of the Lean library. The coordinator's check of the note is posted on #58.

- `note.md` is the note. Its first section, "Hiding: verdict", states hiding adequacy and how it was resolved; "For the paper" collects the exact statements.
- `spec_lib.py` adds the enriched calculus (execution relative to a support, enrichment, hiding, stubs and the K4 gadget) to `stellar.py`, the shared enumerator. `stellar.py` and `check_A_examples.py` are unchanged copies of the files in `research/compositionality-cmp/` on the branch of that name.
- `spec_checks.py` runs the note's bounded checks by section (A, B, C, D, D_examples, E, F); `spec_checks_c2.py` reruns section C with a cap on matchings. Each `.out` file holds the output the agent got: `spec_checks_AFED.out` for sections A, F, E and D_examples, and `spec_checks_C2.out` for the capped run. The uncapped run of section C was stopped with no output and is superseded.

Run a script with `python3 -I <script> [sections]` from inside this folder; none of them uses temporary files. §11 of the note gives each section's bounds and seeds.
