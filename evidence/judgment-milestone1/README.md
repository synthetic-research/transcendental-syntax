# Evidence of Milestone 1 of "From interaction to mathematical judgment" (#58, programme C3)

This folder keeps the four literature reports, the coordinator's verification scripts and the synthesis behind Milestone 1. Review 27, recorded on issue #58, asked for it to be kept durably.

This is a research branch. It is not meant to be merged into `main`, and nothing here runs in CI. It extends `research/c3-foundational-evidence`, whose R00 evaluator (`evidence/foundational/agentM/`) the scripts below reuse.

The conclusions are recorded on issue #58:
- the plan: issuecomment-7214134663;
- the synthesis: issuecomment-7220591379, corrected in place after review 27;
- the review 27 record.

**These are finite checks.** They can refute a claim, not establish one.

## How to run
- **Python 3,** standard library only. The runs were made with Python 3.14.0.
- **Run from the repository root,** in isolated mode:

  ```
  python3 -I evidence/judgment-milestone1/coordinator-checks/<script>.py [arguments]
  ```

  - `t1_char2.py` takes `NMIN NMAX`, the range of leaf counts.
  - `t1_char3.py` takes `NMIN NMAX lin`, which restricts it to linear G-nets.
- **The evaluator.** The scripts import agent M's R00 evaluator from `evidence/foundational/agentM/` (`stellar.py`, `gnets.py`, `m29.py`). It is unchanged from the foundational phase, where it was validated against Lean.

## Repository state
| Reference | Commit |
|---|---|
| `main` (library facts cited as [Lean main]) | c00059e |

## Folders
| Folder | Who | Scope |
|---|---|---|
| `agentG/` | agent G | Girard's later transcendental syntax (TS I–IV, ヲ) and Ludics |
| `agentR/` | agent R (its report says R2) | Realisability, implicative algebras, orthogonality categories and Isbell nuclei, linear realisability |
| `agentC/` | agent C (C2) | Categorical semantics of dependent types, HoTT as a target structure, #20's gate |
| `agentA/` | agent A (A2) | Contextual adequacy and open objects (B1.5) |
| `coordinator-checks/` | the coordinator | The checks listed below |
| `plan.md`, `synthesis.md` | the coordinator | The texts of the plan and of the synthesis, as posted on #58 (the synthesis with its corrections) |

Each agent folder holds:
- `brief.md`, the agent's initial brief;
- `final-report.md`, its final report.

Reports are model output, relayed from the agents' final messages. Later records on #58 supersede them where they differ. The synthesis (§3.2) corrects:
- G's paraphrase of Locus Solum Prop 16 (the observation is normal forms against the partial counter-designs, Def 47);
- G's attribution of "totally useless" (Girard's oral answer, reported by Eng);
- R's section number for the thesis's associativity premise (§69.43);
- A's citation of a declaration from #247, which was closed unmerged.

## Coordinator checks
| Script | What it checks | Output | Result |
|---|---|---|---|
| `t1_check.py` | A's T1 (v)–(vi): Φ₁ and Φ₂ at ⊢ X⊗X, X^⊥, X^⊥, Y; ρ at ⊢ Y^⊥, Z, Z^⊥; their cuts | `t1_check.out` | All are G-nets. Φ₁ and Φ₂ agree on all 96 tests of 𝒯_D, and M2.9's lone-leaf test separates them. 16 colour tests separate the cuts, so 𝒯_D-equivalence is not a congruence for cut |
| `t1_char2.py 2 4`, `t1_char2.py 5 5` | A's T1 (i)–(ii) on all G-nets with up to 5 leaves over two atoms. Sequents are taken up to commutativity, the order of formulas and the renaming of atoms | `t1_char2_n2-4.out`, `t1_char2_n5.out` | No exception (14,743 nets; 73,527 pairs). The 1,042 pairs that differ only in where a lone leaf is attached are invisible to 𝒯_D |
| `t1_char3.py 6 6 lin` | A's T1 (i), (ii) and (iv) on all linear G-nets with 6 leaves | `t1_char3_n6_lin.out` | No exception (14,437 nets; 24,012 pairs). All 3,655 fibre-mate pairs are invisible to 𝒯_W and separated by 𝒯_D |
| `recombine.py` | A term shared by two rays of one star and recombined in a second star | `recombine.out` | A solvable 2-cycle, hence infinitely many classes. With no sharing, one class |
| `broadcast.py` | The star [−0(x), +1(x), +2(x)] at ⊢ X^⊥, X, X | `broadcast.out` | It passes the sign test, but only by acceptance by failure. It is not a G-net, and it fails every colour-tree test with a non-constant colouring |

**Provenance of the outputs.**
- `t1_char2_n5.out` and `t1_char3_n6_lin.out` were produced by these scripts before the evaluator import was switched from an absolute scratch path to the relative path above.
- After the switch, `t1_check.py` and `t1_char2.py 2 4` were rerun from this branch and reproduce their outputs exactly.
- `recombine.out` and `broadcast.out` were produced from this branch.

## Limitations
- **Bounds.** Every computation is bounded: two atoms, the stated leaf counts, and sequents up to the stated symmetries.
- **Re-implementation.** The evaluator is a Python re-implementation of the localised stellar model's classes, diagrams and static saturation. It is not the Lean library.
- **Interruptions.** All four agents were interrupted once by a usage limit and resumed from their saved folders. Only the initial brief is kept.
- **Not included:**
  - downloaded papers, page renders and extracted texts (the reports cite sources with pages);
  - copies of issue comments;
  - the agents' working notes and helper scripts.

## Corrections to the synthesis (after review 27)
- **§0, point 3:** comprehension needs a context layer with copying and discarding, not the copying of every object. Linear resources can sit beside such a layer (Vákár's Γ;Δ).
- **§4, Target I:** a negative outcome of (b) is scoped to the investigated regimes and their observations. It would not show that every interaction-generated indexing layer is impossible.
