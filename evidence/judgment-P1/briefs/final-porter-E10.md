# Porter E10: the explicit representative of K3, and the multi-link composite with several cut rays per star (the chain's sixth PR, stacked on E9)

You are porter E10.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-explicit-representative.
- **Branch:** `promo/c3-explicit-representative`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E10.

## Stacked on E9
- **E9 is PR #465** (branch `promo/c3-family-functor`, head 51e7dd3d). It targets main, where E4, E6, E7 and E8 are merged. Your PR stacks on E9: your probes use E9's decomposition and family functor (`decompF_eq_cls_of`, `famK3F_eq_iff`, `famProj_famK3F`, `dc_rays`, `dc_repComp_inner_of` and others, under their final names).
- **Create your worktree from E9's branch, not from main:**
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/promo-explicit-representative -b promo/c3-explicit-representative origin/promo/c3-family-functor`.
  - If E9's branch has moved past 51e7dd3d, say so, and work from its new head.
- **The build cache:** copy the `.lake` of /root/research-worktrees/transcendental-syntax/promo-family-functor (E9's worktree, a fresh build of 51e7dd3d). It is read-only for you.
- **Your baselines are E9's head, not main:** `hash-465.tsv` and `values-465.tsv` in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave8/. Your gates compare against them: 0 missing, 0 changed, only your additions and your declared changes.
- **Open your PR with `--base promo/c3-family-functor`,** so that its diff shows only E10.
  - If #465 has merged before you push, stop and report. The coordinator gives the steps for main, as for E9.
  - If E9 changes during review, the coordinator merges it into your branch (no rebase).

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d): `R00ExplicitRepStatements` (8 rows), `R00GenMultiCut` (43), `R00ExplicitRep` (37) and `R00ExplicitRepFinal` (2).
- **Not the bridge.** `R00ExplicitRepStatements` imports `Probe/R00Bridge.lean` (E12's), but your rows use none of the bridge's declarations. I checked all 174 bridge names: `leafAtoms_spec` occurs only in a docstring, and `famIndexDotX` only in an `example`. If you find a use, stop and report.
- **Examples.** The probes' `example`s are not rows. Do not port them; one of them needs E12's `famIndexDotX`.
- **The records** (#58):
  - issuecomment-7224838632: agents D and K, by hand (K3);
  - agent L2's Lean records:
    - issuecomment-7230482761, its phase 4: the multi-link composite and K3 for every nonempty family (E8's and E9's);
    - issuecomment-7232119622: the explicit representative of K3 (yours).
- **The targets** (PP's report §3), role X, in `Experiments/LocalisedStellar/`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`:
  - `GeneralMultiCut`: `R00GenMultiCut`, with the statement's definitions `genHeldLeaves`, `genKeptRays` and `genFusedRays` from `R00ExplicitRepStatements`. It holds the multi-link composite with several cut rays per star, `wiredCut_genMulti`, and its proof device, the structure `GenMultiCutData`. The probe's helpers `gm_*` go to the module namespace `GeneralMultiCut`, as the map names them.
  - `ExplicitRepresentative`: `R00ExplicitRep`, with `explicitRays` from `R00ExplicitRepStatements`, and `R00ExplicitRepFinal`. It holds `explicitRays`, `explicitRaysOneOutput`, `explicitRays_isAdmissibleArrow`, `famF_eq_cls_explicitRays` and `explicitRays_isCMor`. The probe's helpers `er_*` go to the module namespace `ExplicitRepresentative`.
  - Settle the order and the imports, and report them with reasons. `ExplicitRepresentative` discharges `G` by `wiredCut_genMulti`, so it presumably comes after `GeneralMultiCut`.
- **The rows:** the 90 E10 rows of `rename-map-v2.tsv` (the evidence copy):
  - **78 essential.**
  - **6 discharged,** exactly as `addendum/discharges.tsv` gives them, with the binders that its column `other_binders` lists, in that order:
    - 5 discharge `(G : GenMultiCutStatement hMGU)` by your `wiredCut_genMulti hMGU`: `ExplicitRepresentative.cls`, `repComp_cot`, `repComp_gen`, `explicitRays_isCMor` and `famF_eq_cls_explicitRays`;
    - 1, `ExplicitRepresentative.repComp_outer`, discharges `(T₂ : MultiCutStatement hMGU)` by E8's `wiredCut_multi hMGU`.
  - **2 merged:** `R00ExplicitRepFinal`'s wrappers `explicitRep` and `explicitRepCMor`, whose discharged `_of` theorems take their statements: `famF_eq_cls_explicitRays` from `explicitRep_of`, and `explicitRays_isCMor` from `explicitRepCMor_of`. Check that each wrapper is the discharged form of its `_of` theorem, and report any difference.
  - **4 inlined:** `GenMultiCutStatement`, `ExplicitRepStatement`, `ExplicitRepCMorStatement` and `ExplicitRaysOneOutputStatement`. Each is written out as the type of the theorem that named it, and must be exactly the proposition's content.
- **The duplicate check,** as E8 and E9 did: by type hash against `hash-465.tsv`, and for the definitions by value hash against `values-465.tsv`. Between them, E8's and E9's checks found four copies of earlier declarations. Report any duplicate you find, with options, before pushing. Expect near-restatements of E8's `MultiCutData` lemmas for `GenMultiCutData`: the research header says that the union and its links are "those of `MultiCutData`, restated without `b`". Different structures do not collide by type hash, so list them as consolidation candidates, with `genFusedRays` against E8's `fusedRays`. Do not merge them now.

## The contract (PP's report §5, K3)
- **`hMGU`.** It is the first explicit argument wherever a composite or a class occurs, and it is never discharged. Describe it as the library's assumption that every solvable single equation over `Fin n` admits a principal unifier. Where the research binders put it after the data, as in E8's `MultiCutData` theorems, keep them, and say so in the header.
- **Nonempty families.** A family is written `i :: l`. `famObj []` is a junk value.
- **The multi-link composite with several cut rays per star** (`wiredCut_genMulti`), with its hypotheses exactly as `GenMultiCutStatement` states them. It is a presentation equivalence of representatives, not a general cut theorem.
- **The explicit representative.**
  - `explicitRays f s`: the rays of the star of the input leaf `s`.
  - `explicitRaysOneOutput`: the agreement with E9's `Decomposition.rays` for one output.
  - `explicitRays_isAdmissibleArrow`: `⊎ₛ [explicitRays f s]` is an admissible arrow, unconditionally.
  - `famF_eq_cls_explicitRays`: `famF f` is its class.
  - `explicitRays_isCMor`: it is a comonoid morphism.

  Classes are up to `~ps`, and the explicit ray order is not canonical.
- **Not claimed:**
  - the named equivalence (E12's `famF_isEquivalence`), and essential surjectivity (E12's `reusableIsoFamObj`);
  - that the ray order is canonical, or that the representative is unique beyond `~ps`;
  - composites outside the stated hypotheses;
  - anything about other regimes.

## The user's requirements for this PR (from the reviews of #452 to #465)
1. **One category of comonoid morphisms:** E8's `CHom`, the adapter's hom-set, with its `comp` and `id`. Add no category record or composite.
2. **Nonempty context combination, not a terminal completion** (#462): `famObj []` is junk, neither terminal nor a unit.
3. **The explicit representative is proved, not assumed** (the review of #464, issuecomment-7258382249). In the review's words, "E10 must prove admissibility and identification of explicit multi-output representatives, rather than assume the representation by the categorical pairing."
   - `explicitRays_isAdmissibleArrow` is proved by the operational composites: route (B), `repComp_mem`, the computations by `wiredCut_multi`, the relocation and main's par rule.
   - `famF_eq_cls_explicitRays` goes through the uniqueness of Fox's pairing. The research header shows that the explicit arrow's class satisfies the pairing's characterisation, with the composite `∂ ∘ E` computed by `wiredCut_genMulti`.
   - State both precisely in the header: the representative is not defined as the pairing; it is shown admissible, and its class is shown to be `famF f`.
   - If any step takes the identification or the admissibility as a hypothesis (other than `G` and `T₂`, which are discharged), stop and report.
4. **The input occurrence** (#463). In `explicitRays f s`, the star of the input `s` carries the outputs `k` with `f.φ k = s`, so the input occurrence is part of the representative's data, ground terms included. State this in one line.
5. **`FamHom`.** It abbreviates `TermCategory.Hom` over `ctxOfList` (E7): the ordinary `Hom` over every pair of lists, not `HomZero`. K3 uses it between nonempty lists; with an empty list it is a hom of C⁺. E7's, E8's and E9's wording are the models.
   - The addendum listed `ExplicitRepresentative.genFused_eq`, `held_cons`, `cutRay_eq` and `repComp_outer`, and the definition `explicitRays`, as items that a later `FamHom` change would restate.
   - With the abbreviation and K3's accessors from E7 on, check that their text, type hashes, binders and (for `explicitRays`) value hash are unchanged, and report.
6. **From #454 and #457:** keep `IsNegPar` canonical, and Lemma S's one-star result apart from the two-ray normal form. If you use D2, use it as proved; do not generalise it.
7. **The header texts** (the addendum's §3, adjusted to the E15 decision). "`ExplicitRepresentative`: stated with `FamHom`, which abbreviates `TermCategory.Hom` over `ctxOfList` (E7), and `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)` (E8). The equivalence theorem is E12's `famF_isEquivalence`."
8. **Forward references.** Find the existing texts that name E10 as a later PR with `grep -rn '\bE10\b' Experiments docs`. They are in E7's `OneStarCut`, E8's `MultiCut` and `FamilyProducts`, E9's `Decomposition` and `FamilyFunctor`, E6's and E11's modules, and the blueprint.
   - Update each to name your modules for what E10 provides, and keep E12 for the rest.
   - A sentence about the records' history may stay as it is.
   - These are text-only edits; list them under "Changes to existing modules".
- **Suggested PR title:** "Add the explicit representative of K3 in R00, and the multi-link composite with several cut rays per star", refined from the research headers.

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
- **The chain so far:** these are merged:
  - #461 (E4: `ReusableShape`, `ReusablePayloads`, `ReusableUniqueness`);
  - #462 (E6: Fox's theorem, Theorem T and the reusable objects in R00, with `comonoidCategory`, `cobj_isReusable` and `negParObjBijection`);
  - #463 (E7: K3 on the literals, the one-star composite and K3's term level, with `FamHom` as `TermCategory.Hom` over `ctxOfList`);
  - #464 (E8: the multi-link composite `wiredCut_multi` and K3 for one input, with `CHom` as the adapter's hom-set).

  #465 (E9: K3's decomposition and the family functor, `decompF_bijective` and `famF_fullyFaithful`) targets main.
  - **Read the user's reviews of every PR from #449 to #464, and of #465 if there is one** (`gh api repos/synthetic-research/transcendental-syntax/pulls/<n>/reviews`, and the PRs' issue comments, where the user posts some reviews). They set the standard for imports and headers. The rules below include their lessons.
- **The tables,** read-only, in /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/PP/:
  - `final-report.md`: the package. Read §§3–7 for your PR.
  - `addendum/addendum-report.md`: the amendments.
  - `addendum/rename-map-v2.tsv`: **the rename map.** It supersedes `rename-map-final.tsv`. Columns: pr, research_module, research_name, final_name, category, note, kind.
  - `addendum/api-reaudit.tsv`: which declarations stay public and why.
  - `addendum/discharges.tsv`: E10 has 6 rows there (your brief lists them).
- **The user merges. Never merge.**

## Where you work
- **Your worktree, its base, the build cache and your baselines** are given above, under "Stacked on E9". Main is c5ff7a62 (tree f70a11fa), with waves 1–4 and E4, E6, E7 and E8; E9's branch targets it.
- Copy the baselines into your notes folder. Do not use d2-reading's cache, which is stale.
- **The research sources** are read-only, under `Probe/`: /root/research-worktrees/transcendental-syntax/c3-r00-products (`research/c3-r00-products`, 408998d). E9's worktree (promo-family-functor) is read-only too: copy its `.lake`, and run nothing in it, not even `ls` or `du`.
- **Repository conventions.** Read the module headers of neighbouring modules, `docs/module-roles.tsv`, the blueprint and its ledger, and `.github/` (the CI and its scripts), and follow them. Waves 2 and 3's modules (for example `NegParArrows`, `AdmissibleSeparation`, `TermCategory`), and those of E4 to E9, are the nearest examples of role X ports. E9's PR body (#465) is the nearest example of a PR body, with its coordinator's decision and verification.

## Porting rules
- **Scope.** Port exactly your PR's rows of `rename-map-v2.tsv`, under their final names.
  - Rows marked "replaceable" are replaced by the library declaration the map names. If that declaration has moved since the map was written (for example by wave 2), use its current owner on main, and say so.
  - Rows marked "inlined" are statement propositions: their content becomes the type of the theorem that named them, and they are not ported.
  - Rows marked "merged" are identical restatements: the declaration the note names carries the statement.
- **No dependency on research.** Do not import from `Probe`; the PR must not depend on a research branch.
- **Existing modules.** Do not change any existing module's statements or names, except the edits your brief lists.
- **Duplicates, by type hash.** Before you push, look up each new declaration's type hash in your baselines (`hash-465.tsv`), and each new definition's value hash in `values-465.tsv`.
  - If main already states it, use main's, provided you can import it without crossing a library boundary or pulling in unrelated machinery.
  - Otherwise stop, and report the options.
- **Imports (the user's reviews).**
  - Import the modules that own what you use, not a module that merely brings it in transitively.
  - Never import a subject-specific module (for example an MLL construction) for one generic lemma it happens to host. Stop and report that case instead of working around it. In #461 E4 imported Theorem D2's module for three generic lemmas; the user preferred moving them, with their names, to the modules of their notions, and the coordinator did so. Propose such a move in your report; do not make it yourself. (The user accepted one exception in #452: `RayDuality`, which imports only `Syntax`, for `SourceDualDescent.subst_subst`. Its move next to `Term.subst` is a tracked consolidation item, not part of this wave.)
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

  And from the review of #461 (E4):
  - **State `hMGU` exactly.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)` is the library's assumption that every solvable single equation over `Fin n` admits a principal unifier. Never write that every single equation has a most general unifier.
  - **Scope.** The results hold in the repaired R00 model (intrinsic polarity, the one-class pole, the localised universe, admissibility, static saturation, the wired cut, H1–H4), not in ES2022 as printed or in unrestricted stellar resolution. Admissibility is supplied from outside: nothing here shows that interaction tests alone determine the reusable sector.
  - **No general structure from local facts.** Do not infer a general exponential modality, natural copying for arbitrary arrows, or dependent comprehension.
- **Generic helpers hosted elsewhere.** If you need a generic helper that a subject module hosts and the import is small, you may import it, but say so in the PR and list the helper as a consolidation candidate (wave 3 did this for `SitePartition.siteOf` and for `TestFrames`' two `indexTerm` lemmas). If the import is heavy or subject-specific, stop and report.
- **Duplicates found by type hash** are used from main, and the map's row is reported for reclassification as "replaceable" (wave 3 reported three).
- **Generic facts with another owner.** If your rows contain facts that belong to a generic owner (as #454's `Tree.not_double` and `Connected.closed` belong to `SitePartition`), port them as the map says, do not move or duplicate them, and list them in your report as consolidation candidates.
- **Public API (review 33).** Keep public exactly what `api-reaudit.tsv` and the map keep, headlines included, and list them in the header. Proof machinery is `private`, or stays in the module's own namespace, as the map says. Report the resulting public surface.
- **Every PR also updates:**
  - `docs/module-roles.tsv`;
  - the aggregates that list modules of your role, as the boundary check requires, and as wave 2 did;
  - the blueprint's ledger rows, for new headline names and for moved names.
- **Shared lists.** Your PR adds lines after E9's in the same lists (`docs/module-roles.tsv`, the aggregates, `Core`'s two header lists, the blueprint and its ledger). The coordinator resolves any conflicts when E9 changes or merges.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against E9's head** (your baselines), with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against E9's head.** Its existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder, and regenerate their inputs with `prepare.py` from the evidence's current `rename-map-v2.tsv` (it gained E8's six and E9's two reclassified rows, evidence df40c06d and fae91cce). Add declared rows, in the format of E8's three `CHom` rows, only for changes your PR makes; your brief expects none.
   - Run the research side for your PR's rows: on c3-r00-products with `--tree products --import @work/modules-products.txt`. Without those flags every row is reported missing. Then run the ported side on your worktree.
   - Compare: expect OK for every row, apart from the changes your PR declares in the tools' `declared.tsv` format.
   - Report the summary line.
5. **The assumption comparison (review 33).** For every ported theorem, its hypotheses must equal the research theorem's under the map: none added, removed or strengthened. The tool's binder signature covers this; also report a table.
6. **`#print axioms`** on your headline theorems: within {propext, Classical.choice, Quot.sound}, and equal to the research build's.
7. **No** `sorry`, `admit`, `native_decide` or new `axiom`.

## The PR
- **Commits.** Commit with `--cleanup=verbatim`, with no message line starting with '#' and no attribution lines.
- **Pushing.** Push your branch with an explicit refspec (`git push -u origin <branch>:<branch>`). Never force-push, and never touch main or another branch.
- **Open a PR with `--base promo/c3-family-functor`** (stacked on #465). Its body starts "Part of #58 (C3). Stacked on #465, which targets main." and then gives:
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

