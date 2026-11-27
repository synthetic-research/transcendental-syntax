# Evidence of I(b1) and I(b2), inside R00 (#58, programme C3)

Review 28 (issue #58, issuecomment-7224054690) changed the order of Target I(b). It now starts inside R00:
- B1: separation on the admissible reusable layer (agent D);
- B2: the cartesian structure of that layer (agent K).

This folder keeps their briefs, reports, scripts and outputs, together with the coordinator's checks. It is a research branch: not to be merged, and nothing here runs in CI. Finite checks and hand arguments only.

## Folders
| Folder | Agent | Main results (scope as in the #58 record of B1 and B2) |
|---|---|---|
| `agentD/` | D (B1) | **Theorem D2:** pass/fail against universe tests separates admissible arrows exactly up to ~E, in a T₁ form. It fails beyond the admissible sector (shadowed rays). **D3:** the layer's operations descend to the ~E quotient. **Theorem D4:** the formulas that carry a commutative ⅋-comonoid in 𝐀 are exactly the ⅋s of negative literals, and the structure is unique |
| `agentK/` | K (B2) | **K1:** f_z breaks uniqueness and the partial identity g breaks existence. **Theorem F:** Fox's theorem in the category C of comonoid morphisms. **K3:** comonoid morphisms between negative ⅋-products are the total typed unary term maps, so C_neg ≃ Fam_×(M) on nonempty families. **Theorem T:** C has no terminal object. Substitutes: a formal C⁺, a restriction structure (sketch), and slices C/B with pullbacks from mgus (some are missing) |
| `coordinator-checks/` | the coordinator | `fz_naturality.py` and `.out`: f_z against the term map x ↦ i·x. It uses agent N's `wired` from `../../judgment-target-I/agentN`, and reproduces from this branch. `d4_rerun.out`: identical to D's `d4_classify.out`. `k_reruns/`: K's four scripts rerun; three are identical and `k3_morphisms` differs only in its elapsed-time stamps |

Each agent folder holds `brief.md` and `final-report.md`, and the agent's copies of the scripts and evaluators it ran (copied from agents N and M). Reports are model output; the #58 records supersede them where they differ.

## How to run
- Python 3.14.0, standard library, isolated mode: `python3 -I <script>`.
- The scripts import local copies from their own folder. Run them from that folder if output file names matter.

## Not included
Bytecode caches.
