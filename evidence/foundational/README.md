# Computational evidence of the foundational phase (#58, programme C3)

This branch preserves the scripts, outputs, Lean check files and agent reports behind the foundational phase. Review 26 asked for it (issuecomment-7211902964 on issue #58). It is a research branch: it is not meant to be merged into `main`, and nothing here runs in CI.

The conclusions are recorded on issue #58. The foundational phase report, once published, cites this branch. **These are finite checks.** They can refute a claim, not establish one. Every result called Established in the phase records rests on a hand proof or on Lean, not on these runs.

## How to run
- **Python 3**, standard library only. The runs were made with Python 3.14.0.
- **Run from the repository root,** in isolated mode:

  ```
  python3 -I evidence/foundational/<folder>/<script>.py [arguments]
  ```

  Scripts that use a model, such as verifier V's `vmodel.py` or agent S's copy in `agentS/vlib/`, find it relative to their own file.
- **Recorded outputs** are the `.out` and `.txt` files next to each script. Where a script takes a case argument, the output file names the case, as in `run_tens6.txt` or `propF_*.out`.
- **Lean check files** (`coordinator-checks/lean/`, `agentL/check*.lean`) print statements and axioms.
  - Run them in a worktree of `research/c3-linear-sector` after `lake build Probe`, with `lake env lean <file>`.
  - The recorded output for the final head is `coordinator-checks/lean/axioms-cc00813.txt`.

## Repository states
| Reference | Commit |
|---|---|
| `main` (library facts cited as [Lean main]) | 02af312 |
| The L2 linear-sector probe, `research/c3-linear-sector` | 3e6b510 (tree 16de64d) |
| M2.9 in Lean, the same branch | cc00813 (tree 0d0409a) |

## Folders
| Folder | Who | Phase item | Records on #58 |
|---|---|---|---|
| `agentA/` | agent A | M3 reference rows; M2 sub-sectors (separation, closure, sub-sector checks); input to L2 | 7197397598 |
| `agentB/scripts/` | agent B | M5 survey checks: hypermaps, phase semantics, RST reductions | 7197397598 |
| `agentC/` | agent C | M1 abstract regimes: census of poles and local sets, T1–T3 and T8, composition by block fusion | 7197397598 |
| `agentD/` | agent D | M4: one Lean scratch check | 7197397598 |
| `agentE/` | verifier E | The refutation of the candidate H-PI | 7197397598 |
| `agentL/` | agent L | The L2 Lean probe: check files, axiom list, fibre computations; reports in `reports/` | 7199501107 |
| `agentM/` | agent M | M2.9 by hand (about 8.7 million pairs; its evaluator validated against Lean); the forgetful map (about 1.7 million composites; fibre characterisations); the Lean phase; reports in `reports/` | 7201175353, 7201809465, 7202126526 |
| `agentR/` | agent R | The C-a4 regimes: approved definitions, checks, final report | 7198671844 |
| `agentS/` | agent S | D2: saturation, R11° vs R11, reuse, Theorem P; P_inst's consequence and ablations; Proposition F and exact covers; extremal values; single-atom steps; I_cl; H3. All its reports are in `reports/` | 7201121888 to 7211740014 |
| `agentV/` | verifier V | The adversarial verification of Theorem P, with an independent model (`vmodel.py`, `vformulas.py`, `vcheck.py`) | 7209521599 |
| `coordinator-checks/` | the coordinator | Lean verification of the probe and of M2.9; the fibre checks; minimal instantiation families; anchor multiplicity; the extremal brute force | 7200304227, 7209999813, 7210437939 |
| `reports/` | relayed final reports | agent A (M3, M2, L2), agent C (M1), agent D (M4, with an addendum), verifier E | 7197397598 |

Agent reports are model output, relayed from transcripts. Later records on #58 supersede them where they differ (see "Corrections" below).

## Counterexamples and adversarial results
These changed or bounded what the phase claims:

| What | Where | Effect |
|---|---|---|
| H-PI fails realisability: the identity at ⊢ X, X^⊥ fails a test of the instantiated sequent | `agentE/hpi_check.py`, `agentE/hpi_general.py`, `reports/report-a83480d2e68ddbd71.md` | H-PI refuted; P_inst stayed Open until H-PI⚓ |
| M2.9 case (b): agent A's hypothesis H19 is not exhaustive (2,316 of 13,392 fibre-mate pairs uncovered) | `coordinator-checks/fibres-check/caseb.py` | A full hand reconstruction was required before Lean (review 20) |
| Lemma T as worded (one constant) lets a (+,+) pair survive: Φ₀ at ⊢ X⊗X^⊥, X, X^⊥ | `agentV/vprobe1.py` | Theorem P's proof repaired: distinct constants, or Lemma P2 |
| Without H3, copycat guardians enter the repeated-anchor superego | `agentV/vprobe2.py`, `agentS/abl_c*.py` | H3 load-bearing under the repeated-anchor pole only |
| P2's cycles | `agentV/vcycle.py` | evidence for Lemma P2 |
| Anchor multiplicity: the fused pair passes single-atom steps only if ⚓ may repeat | `coordinator-checks/scripts/anc.py` | the pole was fixed to exactly one ⚓ (review 23) |
| An equal and an unequal combination on every pair of atoms is not enough: [+0(x), +1(x), +2(x)] passes ⊗⅋⅋, ⅋⊗⅋, ⅋⅋⊗ | `coordinator-checks/scripts/fam.py rows3` | conditions on pairs alone do not decide the untyped case. The exact condition is the exact-cover criterion (issuecomment-7210638619): full pairwise coverage is sufficient but not necessary, since the two-atom family {⊗⊗, ⊗⅋, ⅋⅋} suffices without it (corrected; see below) |
| Typed atomic tests: {all-⊗, all-⅋} gives exactly the MLL nets on 13 sequents | `coordinator-checks/scripts/fam.py typed2`, `typed2.out` | evidence for the two-instantiation theorem |
| f(1..4) = 1, 2, 4, 10 | `coordinator-checks/scripts/extremal.py` | small values of the extremal function |
| Proposition F against the model, on 21 sequents | `agentS/fam_propF.py`, `propF_*.out` | evidence for Proposition F |
| Dead stars, and designs with internal links, in R01 without H3 | `agentS/h3_atoms.py`, `h3_garbage_diag.py`, `h3_ilink.py`, `h3_designs.py` | H3 not recovered in R01 |

## Limitations
- **Bounds.** Every computation is bounded: numbers of leaves, stars, rays, atoms, sequents, and the diagram search bound. The bounds are stated in each script's header or in the report that cites it. "Undecided" means the search bound was hit.
- **Re-implementations.** The Python models are independent re-implementations of the localised stellar model's diagrams, classes and static saturation for these unions. They are not the Lean library.
  - They can disagree with the library on details that were not modelled. For example, V's model counted a class as anchored when ⚓ occurred at least once, which is the repeated-anchor pole, not the strict one adopted in review 23.
  - Agreement with the library was spot-checked: agent M validated its evaluator against Lean.
- **Interrupted runs.** Some long runs were stopped and rerun with smaller bounds: agent S's 5-ray design searches, and the (c) run on a reduced guardian family. Only the reported bounds count.
- **Corrections.** Early reports contain claims that were later corrected on #58, notably:
  - agent S's task-1 claim about complete saturation;
  - the wording of Lemma T;
  - "H3 is load-bearing", under the repeated-anchor pole only.

  The issue records and the phase report are authoritative.

## Not included
- Downloaded papers and page renders: the sources are cited in the #58 records and the phase report.
- Cached pickles: `agentC/census6.pkl` can be regenerated by `agentC/census.py`.
- Copies of #58 comments.
- Copies of repository files.

## Corrections to this manifest
- **2026-11-27:** the row on the three one-tensor assignments first said "pairwise coverage needed in the untyped case". That was superseded by the exact-cover theorem: pairwise coverage is sufficient, not necessary. The review of PR 447 asked for this correction. The scripts and outputs are unchanged.
