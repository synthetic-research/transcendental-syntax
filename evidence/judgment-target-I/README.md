# Evidence of Target I(a), and of the parallel tracks (#58, programme C3)

This folder keeps the briefs, reports, scripts and outputs of the four agents that worked after review 27, recorded on issue #58 (issuecomment-7221944162). Review 27 chose Target I, duplication and comprehension, with the identity of points from Target II in parallel. It asked for the evidence to be kept durably.

This is a research branch. It is not meant to be merged, and nothing here runs in CI.

**These are finite checks and hand arguments.** A computation can refute a claim, not establish one. The coordinator's checks of each result are recorded on #58:

| Record | Content |
|---|---|
| issuecomment-7222919049 | Agent P (the identity of points) and agent B (preparing I(b)) |
| issuecomment-7223562759 | Agent N (I(a1) and I(a3)); corrections; the fork for I(b) |
| the I(a2) record (agent Q) | Posted after this commit |

## Folders
| Folder | Agent | Task | Main results (scope as in the records) |
|---|---|---|---|
| `agentN/` | N | I(a1) and I(a3) | **N2:** no single duplicator in R00 duplicates two members that are not `~E` (class-linearity). **N4:** the parity, for arrows of nonnegative defect. **N5, N6:** no reusable layer in the sign-tested sector, and thinness once ternary products exist (Lemma T). **N9:** commutative ⅋-comonoids on the negative literals in the admissible sector |
| `agentQ/` | Q | I(a2) | **Theorem 1:** no binary products A × A in the sign-tested sector, proved by counting at Γ_N. Terminal objects in small full subcategories. **Theorem 2:** constraints on two-object full subcategories |
| `agentP/` | P | Target II: points | Dispute adequacy in R00; the realisers of atoms; the covariant action of arrows on realisers (`wiredCut_mem`); nondegeneracy |
| `agentB/` | B | Preparing I(b), from sources only | Girard's TS III example σ = β⊗β, encoded as stellar unions (`girard_sigma_calibration.py`); sketches of the mechanisms; Hughes's unification nets |
| `coordinator-checks/` | the coordinator | Checks of the above | The parity computation (`copy_discard.py`, `.out`); the R00 run of B's cases (`b_r00_run.out`); reruns of N's comonoid scripts (`n_comonoid_adm*_rerun.out`, identical to N's outputs) |

Each agent folder holds:
- `brief.md`, the agent's initial brief;
- `final-report.md`, its final report.

Reports are model output, relayed from the agents' final messages. N and Q were interrupted once by a usage limit and resumed from their saved folders; the coordinator also sent them relay messages, summarised in the records. Later records on #58 supersede the reports where they differ.

## How to run
- **Python 3,** standard library only. The runs were made with Python 3.14.0.
- **Run in isolated mode:** `python3 -I <path to script>`.
- **Imports.** The scripts of N, Q and P import local copies of agent M's evaluator from their own folders: N's and Q's copies sit beside their scripts, and P's are in `agentP/evalM/`. These copies are unchanged from `evidence/foundational/agentM`.
- **B's case file and `copy_discard.py`** import agent M's evaluator from `evidence/foundational/agentM`. Their paths were changed from absolute scratch paths to relative ones when they were added here. `girard_sigma_calibration.py` was rerun from this branch and reproduces `coordinator-checks/b_r00_run.out` exactly.
- **Some scripts write their output to the working directory.** Run them from their own folder if the output file names matter.

## Not included
- downloaded papers, page renders and extracted texts (Benton's report, Hughes, thin spans, TS III renders);
- bytecode caches.

## Limitations
- **Bounds.** Every computation is bounded: atoms, leaves and formula sizes as stated in each report.
- **Re-implementations.** The Python models are re-implementations of the localised stellar model. They are not the Lean library. Q validated its linking library and composition against agent M's enumerator and static fusion.
- **Unchecked hand arguments.** Some are named in the records: N's Fox transcription in general, Q's Theorem 2, and B's address emendation.
