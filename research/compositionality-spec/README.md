# Agent SPEC's specification of enriched execution and hiding, and the author's walkthrough

This folder keeps research evidence; it is not part of the Lean library. The coordinator's check of the note is posted on #58.

- `note.md` is the note. Its first section, "Hiding: verdict", states hiding adequacy and how it was resolved; "For the paper" collects the exact statements.
- `spec_lib.py` adds the enriched calculus (execution relative to a support, enrichment, hiding, stubs and the K4 gadget) to `stellar.py`, the shared enumerator. `stellar.py` and `check_A_examples.py` are unchanged copies of the files in `research/compositionality-cmp/` on the branch of that name.
- `spec_checks.py` runs the note's bounded checks by section (A, B, C, D, D_examples, E, F); `spec_checks_c2.py` reruns section C with a cap on matchings. Each `.out` file holds the output the agent got: `spec_checks_AFED.out` for sections A, F, E and D_examples, and `spec_checks_C2.out` for the capped run. The uncapped run of section C was stopped with no output and is superseded.

Run a script with `python3 -I <script> [sections]` from inside this folder; none of them uses temporary files. §11 of the note gives each section's bounds and seeds.

## The author's walkthrough

- `walkthrough.md` is agent WALK's walkthrough of the paper's results for its author: five parts, each with definitions, a worked example, the argument in steps and exercises, then the answers. The coordinator checked it and made three changes, listed in the record on #58 that announces it. Agent WALK2 then brought its statements to the manuscript (`paper/compositionality` 397b07fd) and its status labels to main at aece8687, restated Part 5, and added §2.12 and §5.11, which map the arguments of T1 and HA to the Lean modules and theorems.
- Its label (stellar.py: Pn.m) points to a check in `walk_checks.py`, and (spec_lib.py: Sn) to one in `walk_spec_checks.py`. `walk_checks.out` and `walk_spec_checks.out` hold their outputs; the coordinator reran both scripts and got the same bytes. They take no arguments.

## The adversarial check

- `vha-report.md` is agent VHA's referee report on the note, as it was handed back. The coordinator's check of it is the #58 record that cites it.
- `vha_lib.py` is VHA's own enumerator. It uses `stellar.py`'s terms but not its execution. `vha_sanity.py` compares the two, and compares `vha_lib.py` with `spec_lib.py`.
- `vha_checks.py` runs the bounded checks by section: HA, HAV, PRS, PR and CO. Its arguments are the section, a seed, a number of trials, a weight bound and a time limit per trial. `vha_p54.py` counts the two families with infinite multiplicities, and `vha_small.py` computes the small counterexamples (a) to (e).
- The `.out` files hold the outputs of the runs the report cites, named by section, bound and seed. §6 of the report gives each command. The coordinator reran `vha_small.py` and `vha_p54.py 6` and got the same bytes.

## The Lean design for hiding adequacy

- `lean-design-hiding.md` is agent HAP's design for formalising the enriched calculus and hiding adequacy in Lean, as it was handed back. It covers the representation, why enriched execution is not an instance of the library's execution, the proof map onto T1's blocks, the milestones with estimates, the risks, the readings of the paper, and the decisions for the user.
- The definitions and HA's targets were first stated on branch `stellar/enriched-statements`. They are now on main (aece8687), in `TranscendentalSyntax/EnrichedExecution.lean`, with the proofs in the other `EnrichedExecution…` modules. The walkthrough's §5.9 says what is proved and what stays on paper, and its §5.11 maps the modules.
