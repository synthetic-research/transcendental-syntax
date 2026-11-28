# Agent PP: the promotion package for the established R00 Lean results (review 32, P0)

You are agent PP. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP. Work at maximum care.

**Your task is to plan, not to port.** You write the promotion package: an exact, checkable plan for moving the established headline R00 results from the research branches into the repository's libraries. I check it and post it on #58. Extraction PRs follow later, by parts, and every merge needs the user's approval.

## The decision (review 32)
- **Promote all established headline R00 results.**
  - Substrate-independent mathematics goes to the generic library.
  - R00-specific results go to the experimental R00 semantics.
- **Preserve exact theorem scopes,** and keep the abstract completion results apart from their transported R00 forms.
- **Prepare a coherent package** with stable theorem statements, source contracts, dependency ownership and negative regression fixtures. Do not merge the research branches wholesale.
- **Promotion must not imply** that R00 is the uniquely correct interpretation of stellar resolution, or that its results hold for Eng–Seiller's published calculus without qualification.

**Read first,** with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7235747978, review 32's record. Its §2 refines the destinations from the imports:
  - Lemma U (`FreeTermLifts`) imports only `TranscendentalSyntax.Syntax`;
  - Lemma CL imports only main-library execution modules;
  - `FamM` imports `Experiments.LocalisedStellar.Core`, so the abstract Fam_×(M) files are not substrate-independent as they stand.
- **The Lean records:**
  - L1: 7227598704 and 7228101774;
  - L2, phases 1–6: 7228052142, 7228641003, 7229628964, 7230482761, 7231409837 and 7232119622;
  - L3: 7227273746 and 7228250117;
  - L4: 7227228119.
- **Reviews 29 and 30:** 7226312781 and 7227703178.

## Where things are
**Research branches**, with read-only worktrees under /root/research-worktrees/transcendental-syntax/:
- `research/c3-r00-products` at 408998d, worktree c3-r00-products. It contains:
  - L2's work: Fox, Lemma S, Theorem T, K3, the bridge and explicit K3;
  - L1's merged branch, D2 and D4 (`research/c3-r00-separation`, 7d5beff);
  - L4's merged branch, Lemma U and the abstract Fam_×(M) (`research/c3-free-term-lifts`, 34de672).
- `research/c3-r00-obstructions` at 3af604e, worktree c3-r00-obstructions: L3's work, Q's Theorem 1, Lemma CL and N2. It is not merged into products.
- **All probe files are in each branch's `Probe/` library.**

**Main** is at c00059e. Its reading copy is d2-reading.
- **Libraries:** TranscendentalSyntax (main), Calibration, Experiments. R00 is Experiments/LocalisedStellar.
- **Read the repository's own rules:** README.md, docs/, the lakefile and the CI. Find the library roles, naming, module headers and docstrings, and the declarations ledger.
  - CI covers axioms audit, boundary, bridge, imports, ledger and self-test. Find out what each checks.
  - Find the local command that reproduces CI. GitHub Actions cannot start at present (billing), so the local run is each PR's gate.

## What the package must contain
1. **Inventory.** For every headline result:
   - its Lean name or names, file and branch;
   - its statement, quoted;
   - its hypotheses, such as `hMGU`, nonempty families or the reusable class;
   - its axioms, from the branch's `Probe/R00Axioms.lean` output or the records.

   The headline results are:
   - Lemma U, including its abstract form;
   - Lemma CL;
   - D2 and D4;
   - Fox, Lemma S and Theorem T;
   - K3: unary, one input, general and explicit;
   - Q's Theorem 1, with `no_binary_product`;
   - N2 and its general forms;
   - the abstract Fam_×(M) results: F3.4, F3.6–F3.8 and the C⁰ and C⁺ models;
   - the bridge: `everyObjectReusable`, `negParIsoFamObj`, `reusableIsoFamObj` and the `_R00` forms.

   Say which supporting results are themselves worth stating as library theorems, for example the one-star and multi-link composite tools.
2. **Dependency closure.**
   - For each headline, the probe declarations it needs, transitively, and the main modules it imports.
   - Port the essential closure, not every probe declaration.
   - List the probe declarations that are not needed. They stay on the research branches, and are recorded on #58.
3. **Destinations.**
   - Map each closure to a library and module path, consistent with the repository's library rule. As I understand it, roles follow a module's relationship to the sources, not its maturity, and models, metatheory and examples go to Experiments.
   - Use the refined mapping in the review-32 record as the starting point:
     - Lemma U and Lemma CL to the main library;
     - Fam_×(M) to Experiments as R00's term category, with the C⁰ results scoped as abstract-model-only;
     - everything else to Experiments/LocalisedStellar.
   - Say where a destination conflicts with a repository rule, and give your recommendation.
4. **Names.**
   - Final names under the repository's naming conventions, with no probe prefixes such as `k3_`, `bt_`, `er_`, `dc_` or `mc_`, and no edition prefixes.
   - Give a rename map.
   - Check every final name against main and against the other headlines, for clashes.
5. **Source contracts.** For each headline, the docstring content:
   - its scope: the R00 regime, `hMGU`, nonempty families;
   - the source formulation it follows or departs from, ES2022 or the thesis;
   - what it does not claim.
6. **Negative regression fixtures.** The counterexample and obstruction theorems to keep as tests, and where the repository keeps such fixtures. Examples: `oneInputK3_nil_fails`, `famHom_nil_input_fails`, `encode_not_injective`, `noTerminal_negPar`, `no_binary_product`, `not_carrable_indexDotX_R00`, and the false-as-stated calibrations.
7. **PR plan.**
   - An order of extraction PRs by parts. Each is self-contained and builds on its own, stacked where needed.
   - Give each one's size, and the local CI command that gates it.
8. **Risks.** For example:
   - duplicates of lemmas already in main;
   - definitions through `Classical.choose`;
   - deprecations, large files;
   - how `hMGU` is threaded;
   - interactions with the declarations ledger and the import checks.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Read other trees by absolute path, from your folder.** Read-only git commands with `git -C <worktree>` are allowed: `log`, `show`, `diff`, `grep`, `ls-files`.
   - Never write in any worktree.
   - Never run `lake`, a build, or a git command that changes state: no checkout, branch, commit, fetch or worktree.
3. **No GitHub writes.** Read-only `gh api` calls are allowed.
4. **No Python is needed.** If you write a helper script anyway, it uses the standard library only, is saved as a file in your folder, and runs as `python3 -I <script>`. Never `python3 -`, `-c` or `-m`.
5. **Do not contact** other agents, and launch no agents of your own.
6. **Slips.** End your report with a "Slips" section. List anything that broke these rules, however small.

## Your report
Your final message is the package, and I extract it verbatim. Use these sections:
0. **Summary:** the headline list, destinations and PR order, in brief.
1. **Inventory.**
2. **Closure.**
3. **Destinations.**
4. **Names.**
5. **Source contracts.**
6. **Fixtures.**
7. **PR plan.**
8. **Risks and questions for the user.** Ask only where there is no clear recommendation.
9. **Files.**
10. **Slips.**
