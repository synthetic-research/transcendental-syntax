# Evidence of I(b1)–I(b3), inside R00 (#58, programme C3)

Review 28 (issue #58, issuecomment-7224054690) changed the order of Target I(b). It now starts inside R00:
- B1: separation on the admissible reusable layer (agent D);
- B2: the cartesian structure of that layer (agent K);
- B3: relative and dependent contexts (agents E and F, in parallel).

This folder keeps their briefs, reports, scripts and outputs, together with the coordinator's checks. It is a research branch: not to be merged, and nothing here runs in CI. Finite checks and hand arguments only.

## Folders
| Folder | Agent | Main results (scope as in the #58 records: B1 and B2 in issuecomment-7224838632, B3 in issuecomment-7225524588 and issuecomment-7225925637) |
|---|---|---|
| `agentD/` | D (B1) | **Theorem D2:** pass/fail against universe tests separates admissible arrows exactly up to ~E, in a T₁ form. It fails beyond the admissible sector (shadowed rays). **D3:** the layer's operations descend to the ~E quotient. **Theorem D4:** the formulas that carry a commutative ⅋-comonoid in 𝐀 are exactly the ⅋s of negative literals, and the structure is unique |
| `agentK/` | K (B2) | **K1:** f_z breaks uniqueness and the partial identity g breaks existence. **Theorem F:** Fox's theorem in the category C of comonoid morphisms. **K3:** comonoid morphisms between negative ⅋-products are the total typed unary term maps, so C_neg ≃ Fam_×(M) on nonempty families. **Theorem T:** C has no terminal object. Substitutes: a formal C⁺, a restriction structure (sketch), and slices C/B with pullbacks from mgus (some are missing) |
| `agentE/` | E (B3, display maps) | **Theorem P:** a pullback exists iff each attachment component is unifiable, well-typed, and leaves exactly one free variable. **Theorem S:** the stable display maps are the isomorphisms and the product projections. **Theorem R:** lifts are a proposition times a constant. Only constant families in C, C⁺ and C/B; with a formal 0, only propositional ones |
| `agentF/` | F (B3, codes and witnesses) | **F1:** W is the hom-functor of 𝐀, not representable on C, with no witnesses at a terminal stage (F1.4). **F2:** codes and decodings; no internal correlation of a point with a term (F2.6). **F3.4:** the carrable maps are product projections, so the target fails in C, C⁺ and the slices. **F3.6–F3.8:** in C⁰ it holds in propositional form only |
| `coordinator-checks/` | the coordinator | `fz_naturality.py` and `.out`: f_z against the term map x ↦ i·x. It uses agent N's `wired` from `../../judgment-target-I/agentN`, and reproduces from this branch. `d4_rerun.out`: identical to D's `d4_classify.out`. `k_reruns/`: K's four scripts rerun; three are identical and `k3_morphisms` differs only in its elapsed-time stamps. `e_reruns/` and `f_reruns/`: E's stellar-level scripts and F's five scripts, all rerun and identical (E's large randomised pullback run was not rerun) |

Each agent folder holds `brief.md` and `final-report.md`, and the agent's copies of the scripts and evaluators it ran (copied from agents N and M). Reports are model output; the #58 records supersede them where they differ.

## How to run
- Python 3.14.0, standard library, isolated mode: `python3 -I <script>`.
- The scripts import local copies from their own folder. Run them from that folder if output file names matter.

## Not included
Bytecode caches.
