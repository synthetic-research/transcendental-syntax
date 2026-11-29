# Porter E6: Fox's theorem, Theorem T and the reusable objects in R00 (the chain's second PR, stacked on E4)

You are porter E6.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-reusable-comonoids.
- **Branch:** `promo/c3-reusable-comonoids`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E6.

## Stacked on E4
- **E4 is PR #461** (branch `promo/c3-reusable-uniqueness`, head aac7d14d), open and under review. Your PR stacks on it, because E6 needs E4's `comonoid_classification`.
- **Create your worktree from E4's branch, not from main:**
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/promo-reusable-comonoids -b promo/c3-reusable-comonoids origin/promo/c3-reusable-uniqueness`.
  - If E4's branch has moved past aac7d14d, say so, and work from its new head.
- **The build cache:** copy the `.lake` of /root/research-worktrees/transcendental-syntax/promo-reusable-uniqueness (E4's worktree, a fresh build of aac7d14d). It is read-only for you.
- **Your baselines are E4's head, not main:** `hash-e4.tsv` and `values-e4.tsv` in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave5/. Your gates compare against them: 0 missing, 0 changed, only your additions.
- **Open your PR with `--base promo/c3-reusable-uniqueness`,** so that its diff shows only E6. Say in the body that it is stacked on #461. If E4 changes during review, the coordinator merges E4's branch into yours (no rebase).

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d): agent L2's R00 instances.
  - `R00FoxModel` (10 rows), `R00NoTerminal` (8) and `R00Objects` (33).
  - Records: #58 issuecomment-7228052142 (L2: Fox's theorem in C and Theorem T) and 7228641003 (L2, phase 2: R00's C has objects, so Fox's theorem and Theorem T are not vacuous; Lemma M); agent K's hand results, 7224838632.
- **The targets** (PP's report §3), role X, in `Experiments/LocalisedStellar/`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`: `AdmissibleCotensor`, `NoTerminal` and `ReusableComonoids`.
- **The rows:** the 51 E6 rows of `rename-map-v2.tsv`:
  - 38 essential, and 2 kept by the re-audit: `negParObj_carrier` and `Generated.isReusable`;
  - 4 discharged: `eq_negParObj`, `fox_negPar_canonical`, `parObj_negParObj` and `structure_eq_negParObj`. Their hypothesis `D4Unique` is discharged by E4's `(comonoid_classification hMGU A).2.2.2`, as `discharges.tsv` gives row by row;
  - 5 merged wrappers, carried by the discharged forms; 1 inlined statement proposition, `D4Unique`;
  - 1 replaceable: `isNegPar_iff_L1`, which is `Iff.rfl` now that `IsNegPar` is one inductive.
- **The contract** (PP's §5): Fox, Theorem T and the objects in R00, with `hMGU` (the first explicit argument; never discharged), R00's C up to `~ps`. C has no terminal object, so K3 (later PRs) is for nonempty families.
- **The fixtures stay beside the theorems they bound** (PP's §6): `noTerminal_negPar`, `noTerminal_C`, `noTerminal_generated`, `admCotensor_noTerminal`, `proj_ne_literal` and `admCotensor_proj_ne`.

## The user's requirements for this PR (reviews of #455 and #460)
1. **One canonical category adapter, and Fox as `CategoryData.IsProd` through it.** There is no bundled category of comonoid morphisms yet. Add one, once, in a new model-free module (for example `ComonoidCategoryData`, importing `FoxTheorem` and `CarrableTransfer`):
   - a `CategoryData` whose objects are `CObj S`, whose homs are the subtype of unary arrows satisfying `IsCMor`, and whose composition and identities come from `ucomp` and `idt`, with the laws from the proved closure and unit lemmas (`PresDelta.ucomp`, `PresEps.ucomp`, `presDelta_idt`, `presEps_idt`, `idt_ucomp`, `ucomp_idt`, `ucomp_assoc`);
   - Fox's theorem stated as `IsProd` of that `CategoryData`, derived from `Cotensor.fox`, which stays the mathematical source.

   Then state Fox in R00 through this adapter, instead of a second product proof. Add no competing category record, and do not duplicate the product proof in R00 (E12, the bridge, will reuse the adapter). These are new declarations: list them in the PR as such, with their statements.
2. **Compatibility with the abstract interfaces.** Show how R00's objects and arrows meet the abstract `IsComonoid`, `StarPoly` and cotensor interfaces (the research's `R00FoxModel` and `R00Objects` do this through `admissibleArrows_rightStarUnits` and `tensorArrow_isCotensor`). Two readings of Shulman's cotensor now coexist, E5's `Cotensor` and `CyclicOperadLaws.IsCotensor`: say exactly how they are connected here (`tensorArrow_isCotensor`, `cotensorClass`).
3. **No naturality of copying for arbitrary arrows.** The comonoid laws hold for the objects; copying commutes with the comonoid morphisms only. Do not state or suggest more.
4. **The relative no-terminal result is not the later terminal completion.** `no_terminal` and its R00 forms say that the full subcategory on a class has no terminal object. Keep that apart, in every description, from any later formal completion with a terminal object.
5. **From the other reviews:** `CommParComonoid` is a representative-level predicate (#460), and E4's `counitCocomm_of_commParComonoid` is its bridge to `CounitCocomm`; keep uniqueness up to erasure distinct from plain-site equivalence. Keep `IsNegPar` canonical (#454).
- **Suggested PR title:** "Add Fox's theorem, Theorem T and the reusable objects in R00", refined from the research headers.

## The package
- **The plan.** Review 32 decided to promote the established R00 Lean results.
  - Agent PP planned the package: #58 issuecomment-7236523004.
  - Review 33 approved it with amendments: issuecomment-7236752909.
  - PP's addendum worked the amendments out: issuecomment-7237456343, updated in place.
  - PP's gate tools, and the decision to drop E15: issuecomment-7238176614.
- **Waves 1 to 4 are merged.**
  - Wave 1: #449 (PermutationCount), #450 (ClassLinearity) and #451 (TermVariables). Record: issuecomment-7237721469.
  - Wave 2: #452 (FreeTermLifts, Lemma U), #453 (CarrableTransfer) and #454 (NegParArrows, Lemma S). Records: issuecomment-7239323791 and issuecomment-7241325359.
  - Wave 3: #455 (ComonoidCategory, FoxTheorem), #456 (TermCategory, TermCategoryCarrable, TermCategoryZero) and #457 (InstanceTerms, AdmissibleShape, HubTests, AdmissibleSeparation). Records: issuecomment-7242595770 and issuecomment-7243246239.
  - Wave 4: #458 (NoBinaryProducts), #459 (ErasedMatching, ErasedStarSites, DuplicatorLinks, UniformDuplicator) and #460 (ReusableObjects, with four lemmas moved into `Core`). Records: issuecomment-7243944638 and issuecomment-7251878386.
  - **Read the user's reviews of all twelve PRs, #449 to #460,** (`gh api repos/synthetic-research/transcendental-syntax/pulls/<n>/reviews`). They set the standard for imports and headers. The rules below include their lessons.
- **The tables,** read-only, in /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/PP/:
  - `final-report.md`: the package. Read §§3–7 for your PR.
  - `addendum/addendum-report.md`: the amendments.
  - `addendum/rename-map-v2.tsv`: **the rename map.** It supersedes `rename-map-final.tsv`. Columns: pr, research_module, research_name, final_name, category, note, kind.
  - `addendum/api-reaudit.tsv`: which declarations stay public and why.
  - `addendum/discharges.tsv`: E6 has four rows there, as your brief lists.
- **The user merges. Never merge.**

## Where you work
- **Your worktree, its base, the build cache and your baselines** are given above, under "Stacked on E4". Main is 58ac0dbf (tree 911bb09b), with waves 1–4; E4's branch is based on it.
- Copy the baselines into your notes folder. Do not use d2-reading's cache, which is stale.
- **The research sources** are read-only, under `Probe/`: /root/research-worktrees/transcendental-syntax/c3-r00-products (`research/c3-r00-products`, 408998d). E4's worktree (promo-reusable-uniqueness) is read-only too: copy its `.lake`, and run nothing in it.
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

  And from the wave-4 reviews:
  - **Say exactly what an obstruction excludes** (the user's #458 review: self-products, not all binary products; weak ones included).
  - **No iff name on a one-way lemma** (the user's #459 review: `singleClass_hasVertexAt_iff` became `eq_of_singleClass_hasVertexAt`).
  - **Keep a theorem's asymmetric hypotheses in every short description:** the module lists in `Core`, the blueprint's rows and the PR's summary (the user's #459 review).
  - **A generic lemma in a heavy module:** stop and report before moving anything. #460 moved four such lemmas, unchanged, into `Core` on the coordinator's decision.
- **Generic helpers hosted elsewhere.** If you need a generic helper that a subject module hosts and the import is small, you may import it, but say so in the PR and list the helper as a consolidation candidate (wave 3 did this for `SitePartition.siteOf` and for `TestFrames`' two `indexTerm` lemmas). If the import is heavy or subject-specific, stop and report.
- **Duplicates found by type hash** are used from main, and the map's row is reported for reclassification as "replaceable" (wave 3 reported three).
- **Generic facts with another owner.** If your rows contain facts that belong to a generic owner (as #454's `Tree.not_double` and `Connected.closed` belong to `SitePartition`), port them as the map says, do not move or duplicate them, and list them in your report as consolidation candidates.
- **Public API (review 33).** Keep public exactly what `api-reaudit.tsv` and the map keep, headlines included, and list them in the header. Proof machinery is `private`, or stays in the module's own namespace, as the map says. Report the resulting public surface.
- **Every PR also updates:**
  - `docs/module-roles.tsv`;
  - the aggregates that list modules of your role, as the boundary check requires, and as wave 2 did;
  - the blueprint's ledger rows, for new headline names and for moved names.
- **Shared lists.** Your PR adds lines after E4's in the same lists (`docs/module-roles.tsv`, the aggregates, the blueprint and its ledger). The coordinator resolves any conflicts when E4 changes or merges.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against E4's head** (your baselines), with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against E4's head.** Its existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder.
   - Run the research side for your PR's rows: on c3-r00-products with `--tree products --import @work/modules-products.txt`. Without those flags every row is reported missing. Then run the ported side on your worktree.
   - Compare: expect OK for every row, apart from the changes your PR declares in the tools' `declared.tsv` format.
   - Report the summary line.
5. **The assumption comparison (review 33).** For every ported theorem, its hypotheses must equal the research theorem's under the map: none added, removed or strengthened. The tool's binder signature covers this; also report a table.
6. **`#print axioms`** on your headline theorems: within {propext, Classical.choice, Quot.sound}, and equal to the research build's.
7. **No** `sorry`, `admit`, `native_decide` or new `axiom`.

## The PR
- **Commits.** Commit with `--cleanup=verbatim`, with no message line starting with '#' and no attribution lines.
- **Pushing.** Push your branch with an explicit refspec (`git push -u origin <branch>:<branch>`). Never force-push, and never touch main or another branch.
- **Open a PR with `--base promo/c3-reusable-uniqueness`** (stacked on #461). Its body starts "Part of #58 (C3). Stacked on #461." and then gives:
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

