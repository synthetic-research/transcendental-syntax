# Porter E3: the reusable objects, D4's forward direction (promotion wave 4)

You are porter E3.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-reusable-objects.
- **Branch:** `promo/c3-reusable-objects`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E3.

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d): agent L1's D4, forward direction.
  - `ReusableObjects` (133 rows) and the D4 part of `R00Statements` (7 rows; its D2 part went to E2, #457).
  - Records: #58 issuecomment-7227598704 (L1, phase 1: D4 up to "no tensor") and 7228101774 (L1, phase 2: D4 in full); agent D's hand results, 7224838632 (the reusable objects).
- **The target** (PP's report §3), role X, in `Experiments/LocalisedStellar/`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`: `ReusableObjects` (with `R00Statements`' D4 part).
- **The rows:** the 140 E3 rows of `rename-map-v2.tsv`:
  - 136 essential, and one kept by the re-audit: `copyArrow_polar` (δ_A has a polar pair in every star, so it is a G-net's star set; stated in the header);
  - 1 inlined statement proposition, `D4ForwardStatement`;
  - 2 replaceable: the probe's `IsNegPar` by E1's (`NegParArrows`, #454), which stays the one canonical inductive; `d4_subst_siteRay` by the model's `subst_siteRay` (`GNetFusion`).
- **The contract** (PP's §5): D4 with `hMGU` (the first explicit argument; never discharged); composites by `repComp`; formulas without units; (i) up to `~E` and (ii) up to `~ps`. Not claimed: closure under isomorphism, or `~ps` uniqueness under (i) alone. The converse and uniqueness are E4, a later PR of the package.
- **From the user's reviews:**
  - keep `IsNegPar` canonical, and keep Lemma S's one-star result distinct from the two-ray normal form (#454);
  - D2 (#457) is exact separation for admissible-shaped constellations and its universe: where D4 uses it, use its proved `AdmissibleShaped` hypothesis and a separately established composition congruence, and do not generalise it.
- **Suggested PR title:** "Add the reusable objects: D4's forward direction", refined from the research header.

## The package
- **The plan.** Review 32 decided to promote the established R00 Lean results.
  - Agent PP planned the package: #58 issuecomment-7236523004.
  - Review 33 approved it with amendments: issuecomment-7236752909.
  - PP's addendum worked the amendments out: issuecomment-7237456343, updated in place.
  - PP's gate tools, and the decision to drop E15: issuecomment-7238176614.
- **Waves 1, 2 and 3 are merged.**
  - Wave 1: #449 (PermutationCount), #450 (ClassLinearity) and #451 (TermVariables). Record: issuecomment-7237721469.
  - Wave 2: #452 (FreeTermLifts, Lemma U), #453 (CarrableTransfer) and #454 (NegParArrows, Lemma S). Records: issuecomment-7239323791 and issuecomment-7241325359.
  - Wave 3: #455 (ComonoidCategory, FoxTheorem), #456 (TermCategory, TermCategoryCarrable, TermCategoryZero) and #457 (InstanceTerms, AdmissibleShape, HubTests, AdmissibleSeparation). Records: issuecomment-7242595770 and issuecomment-7243246239.
  - **Read the user's reviews of all nine PRs, #449 to #457,** (`gh api repos/synthetic-research/transcendental-syntax/pulls/<n>/reviews`). They set the standard for imports and headers. The rules below include their lessons.
- **The tables,** read-only, in /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/PP/:
  - `final-report.md`: the package. Read §§3–7 for your PR.
  - `addendum/addendum-report.md`: the amendments.
  - `addendum/rename-map-v2.tsv`: **the rename map.** It supersedes `rename-map-final.tsv`. Columns: pr, research_module, research_name, final_name, category, note, kind.
  - `addendum/api-reaudit.tsv`: which declarations stay public and why.
  - `addendum/discharges.tsv`: wave 4 has no rows there.
- **The user merges. Never merge.**

## Where you work
- **Your worktree.** Create it from origin/main, which is now 3c4934c4, with waves 1–3:
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/<worktree> -b <branch> origin/main`.
  - If origin/main has moved past 3c4934c4, say so in your report, and work from the new head.
- **The build cache.** Before your first build, copy the `.lake` of /root/research-worktrees/transcendental-syntax/cum-w3b, a fresh build of main's exact tree (ac8eaf8d). Do not use d2-reading's cache, which is stale.
- **Main's baselines,** for the hash gates, are in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave4/:
  - `hash-main.tsv`: statement hashes;
  - `values-main.tsv`: kinds, type hashes and value hashes, internal constants included.

  Copy them into your notes folder.
- **The research sources** are read-only, under `Probe/`: /root/research-worktrees/transcendental-syntax/c3-r00-products (`research/c3-r00-products`, 408998d) for E3, and /root/research-worktrees/transcendental-syntax/c3-r00-obstructions (`research/c3-r00-obstructions`, 3af604e) for E13 and E14.
- **Repository conventions.** Read the module headers of neighbouring modules, `docs/module-roles.tsv`, the blueprint and its ledger, and `.github/` (the CI and its scripts), and follow them. Waves 2 and 3's modules (for example `NegParArrows`, `AdmissibleSeparation`, `TermCategory`) are the nearest examples of role X ports.

## Porting rules
- **Scope.** Port exactly your PR's rows of `rename-map-v2.tsv`, under their final names.
  - Rows marked "replaceable" are replaced by the library declaration the map names. If that declaration has moved since the map was written (for example by wave 2), use its current owner on main, and say so.
  - Rows marked "inlined" are statement propositions: their content becomes the type of the theorem that named them, and they are not ported.
  - Rows marked "merged" are identical restatements: the declaration the note names carries the statement.
- **No dependency on research.** Do not import from `Probe`; the PR must not depend on a research branch.
- **Existing modules.** Do not change any existing module's statements or names, except the edits your brief lists.
- **Duplicates, by type hash.** Before you push, look up each new declaration's type hash in `hash-main.tsv`.
  - If main already states it, use main's, provided you can import it without crossing a library boundary or pulling in unrelated machinery.
  - Otherwise stop, and report the options.
- **Imports (the user's reviews).**
  - Import the modules that own what you use, not a module that merely brings it in transitively.
  - Never import a subject-specific module (for example an MLL construction) for one generic lemma it happens to host. Stop and report that case instead of working around it. (The user accepted one exception in #452: `RayDuality`, which imports only `Syntax`, for `SourceDualDescent.subst_subst`. Its move next to `Term.subst` is a tracked consolidation item, not part of this wave.)
  - Minimise imports by build and CheckImports, and give the final import list, with the reason for each, in your report.
- **Headers (the user's reviews).** When a header describes another module's declaration, check its exact binders and signature in the source. Each new module's header states:
  - what it proves;
  - its exact hypotheses;
  - its source contract (PP's report §5 for your group);
  - what it does not claim;
  - the #58 records of the proofs.

  And from the wave-2 reviews:
  - **Name formal notions exactly.** Where a Lean name suggests a standard notion that the definition does not match, say so in one line. Examples from #453: `FullyFaithfulTransfer` is a fully faithful functor between categories reindexed on an index type, not a functor on the image objects; `CospanEquiv` is an equivalence of legs, not an isomorphism of cospans.
  - **Pointwise is not natural.** Distinguish pointwise statements (a bijection at each stage) from naturality or functoriality, and say what a construction depends on (#452: the padding of Lemma U is pointwise, and `UnusedAssignment A p` depends on the stage A). Claim no comprehension or CwF structure that the Lean statements do not state.
  - **Later PRs.** Do not cite a module of a later PR as if it existed. Say "a later PR of the package (E7)".
  - **Model-independent is not main.** A model-free module of this package stays in Experiments (review 33; the user's #453 review).

  And from the wave-3 reviews:
  - **Docstrings, not only headers.** Check every lemma's docstring against its binders: the direction of an instance or an implication, and the strength of a hypothesis (wave 3 had one reversed instance direction, and one "ground" where the lemma asks only "plain").
  - **Say what a counterexample refutes:** the specific construction, not every conceivable one (the user's #456 review of `encode_not_injective`).
  - **Classical arguments are named as such.** Where an argument is classical (Fox's theorem, an elementary obstruction), say so; what is new is its formalisation in this setting. No priority claims (the user's #455 review).
  - **Stages and fibres.** Do not support a claim about one stage with a comparison across stages (the user's #456 review).
- **Generic helpers hosted elsewhere.** If you need a generic helper that a subject module hosts and the import is small, you may import it, but say so in the PR and list the helper as a consolidation candidate (wave 3 did this for `SitePartition.siteOf` and for `TestFrames`' two `indexTerm` lemmas). If the import is heavy or subject-specific, stop and report.
- **Duplicates found by type hash** are used from main, and the map's row is reported for reclassification as "replaceable" (wave 3 reported three).
- **Generic facts with another owner.** If your rows contain facts that belong to a generic owner (as #454's `Tree.not_double` and `Connected.closed` belong to `SitePartition`), port them as the map says, do not move or duplicate them, and list them in your report as consolidation candidates.
- **Public API (review 33).** Keep public exactly what `api-reaudit.tsv` and the map keep, headlines included, and list them in the header. Proof machinery is `private`, or stays in the module's own namespace, as the map says. Report the resulting public surface.
- **Every PR also updates:**
  - `docs/module-roles.tsv`;
  - the aggregates that list modules of your role, as the boundary check requires, and as wave 2 did;
  - the blueprint's ledger rows, for new headline names and for moved names.
- **Shared lists.** The three wave-4 PRs all add lines to the same lists (`docs/module-roles.tsv`, the aggregates, the blueprint and its ledger). Expect conflicts there after the first merge. Do not try to pre-empt them; the coordinator resolves them by merging main into the later PRs.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against main,** with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against main.** Main's existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder.
   - Run the research side for your PR's rows: on c3-r00-products with `--tree products --import @work/modules-products.txt` (E3), or on c3-r00-obstructions with `--tree obstructions --import @work/modules-obstructions.txt` (E13, E14). Without those flags every row is reported missing. Then run the ported side on your worktree.
   - Compare: expect OK for every row, apart from the changes your PR declares in the tools' `declared.tsv` format.
   - Report the summary line.
5. **The assumption comparison (review 33).** For every ported theorem, its hypotheses must equal the research theorem's under the map: none added, removed or strengthened. The tool's binder signature covers this; also report a table.
6. **`#print axioms`** on your headline theorems: within {propext, Classical.choice, Quot.sound}, and equal to the research build's.
7. **No** `sorry`, `admit`, `native_decide` or new `axiom`.

## The PR
- **Commits.** Commit with `--cleanup=verbatim`, with no message line starting with '#' and no attribution lines.
- **Pushing.** Push your branch with an explicit refspec (`git push -u origin <branch>:<branch>`). Never force-push, and never touch main or another branch.
- **Open a PR against main.** Its body starts "Part of #58 (C3)." and then gives:
  - the headline statements;
  - "Changes from the research proofs";
  - "Changes to existing modules";
  - "What is not claimed";
  - the gate results, with the hashes, the axioms and the comparisons.
- **Do not merge.** Report the PR number.
- **Build** with one `lake build` at a time.
- **Review follow-ups, later:** commit and push at once, then rerun the gates.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <absolute path> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough. A `Monitor` or background command needs the same first line.
2. **Write only in your own worktree,** and in your notes folder under /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/.
   - The research worktrees, d2-reading, the cache worktree and the evidence worktree are read-only.
   - No git command, not even `git status`, may run in them. The one exception is `git fetch` and `git worktree add`, run from d2-reading as shown above.
3. **Python**, if you need it, is a file run as `python3 -I <script>`. Never `python3 -`, `-c` or `-m`, and never `/dev/stdin` as the script.
4. **GitHub writes** are limited to pushing your branch and opening your PR.
5. **Do not contact** other agents, and launch no agents of your own.
6. **Slips.** End your report with a "Slips" section, listing anything that broke these rules, however small.

