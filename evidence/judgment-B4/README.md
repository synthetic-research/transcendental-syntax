# Evidence of B4, designated case analysis, and of the Lean work of review 29 (#58, programme C3)

Review 29 (issue #58, issuecomment-7226312781) started two kinds of work.
- **B4.** It starts with designated case analysis, aiming at a genuinely varying proof-relevant dependent family. Two agents ran in parallel:
  - agent H: the semantics. The regime, the pole, execution, observation and the η-law.
  - agent J: dependency, comprehension and adequacy.
- **Lean.** The established R00 results are formalised in parallel, by agents L1–L4, each on its own research branch.

This folder keeps the B4 agents' briefs, reports, scripts and outputs, the Lean agents' briefs and reports, and the coordinator's checks.
- It is a research branch: not to be merged, and nothing here runs in CI.
- B4's results are hand arguments and finite checks. The Lean results are on the branches named below.

## Folders
| Folder | Agent | Main results (scope as in the #58 records) |
|---|---|---|
| `agentH/` | H (B4, semantics) | **The regime R_c:** typed duality at case-typed sites, a typed universe with sorted variables, the bundle condition H3_c, and the pole P_sh (one class up to the choice of alternatives). **T3:** composition is branchwise substitution. **η-ref:** η is a theorem of the pole. **Observation:** a D2 analogue, ≃_c = ~Eη. **Common fragment:** P_sh is R00's pole off case-typed sites. §1.13 answers J's hypotheses. `first-handback.md` is H's first report, before my relay of J's results |
| `agentJ/` | J (B4, dependency) | **Classification:** C_c ≃ Fam_×(M_c). **Dependency gate:** p's fibres at stage B are 4, 2, 2 and 1. **Comprehension:** stable on C_c^fin, with every finite size supplied, and on the finite-to-one arrows 𝒞_fto. **Adequacy:** on single-leaf domains. **Obstructions (O4)–(O6).** Conditional on H's pole, through (J-H1)–(J-H6) |
| `lean/agentL3/` | L3 | Brief and first report. Q's Theorem 1 and Lemma CL are proved; N2 is stated, with its step 1 proved. Branch `research/c3-r00-obstructions` |
| `lean/agentL4/` | L4 | Brief and report. Lemma U for free terms; F3.4 and F3.6–F3.8 in Fam_×(M). Branch `research/c3-free-term-lifts` |
| `coordinator-checks/` | the coordinator | `h_reruns/` and `j_reruns/`: all eight of H's scripts and all nine of J's, rerun with identical output. `lean-axioms/`: the `#print axioms` files used to check L3 and L4 |

Each B4 agent folder holds `brief.md`, `final-report.md` and the agent's scripts with their outputs.
- Reports are model output. The #58 records supersede them where they differ, and they record my checks and corrections.
- The briefs name the coordinator's scratchpad, which is not durable. This folder is the durable copy.

## How to run
- Python 3.14.0, standard library only, in isolated mode: `python3 -I <script>`, run from the script's own folder.
- Each script imports its local library (`rc.py`, or `rclib.py`, `rcexec.py`, `msem.py` and `pbcheck.py`) from its own folder.
- `j3_pullbacks.py` takes a few minutes. The others take under two minutes each, except `h6_eta.py`, which takes several.

## Not included
- The agents' downloads of ES2022 and their text extracts.
- Their copies of #58 records and of other agents' files.
- Bytecode caches.
