# Porter E12: the bridge from R00's term category to `C`, and K3 as one equivalence theorem (stacked on E9, beside E10)

You are porter E12.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-term-category-bridge.
- **Branch:** `promo/c3-term-category-bridge`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E12.

## Stacked on E9, beside E10
- **E9 is PR #465** (branch `promo/c3-family-functor`, head 51e7dd3d). It targets main, where E4, E6, E7 and E8 are merged.
  - Your PR stacks on E9: `Probe/R00BridgeStatements.lean` imports `Probe/R00GeneralK3.lean` (E9's) and `Probe/FamMZero.lean` (E11's, on main).
  - Your probes do not use E10's explicit representative. E10 is being ported at the same time, also stacked on E9, by another porter: do not touch its worktree or branch.
- **Create your worktree from E9's branch, not from main:**
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/promo-term-category-bridge -b promo/c3-term-category-bridge origin/promo/c3-family-functor`.
  - If E9's branch has moved past 51e7dd3d, say so, and work from its new head.
- **The build cache:** copy the `.lake` of /root/research-worktrees/transcendental-syntax/promo-family-functor (E9's worktree, a fresh build of 51e7dd3d). It is read-only for you.
- **Your baselines are E9's head:** `hash-465.tsv` and `values-465.tsv` in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave8/. Your gates compare against them: 0 missing, 0 changed, only your additions and your declared changes.
- **Open your PR with `--base promo/c3-family-functor`,** so that its diff shows only E12.
  - If #465 has merged before you push, stop and report. The coordinator gives the steps for main.
  - If E9 changes during review, the coordinator merges it into your branch (no rebase). E10's and your lines in the shared lists will conflict when the first of the two merges; the coordinator resolves that.

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d): `R00BridgeStatements` (26 rows), `R00BridgeBasics` (24), `R00BridgeTransport` (51) and `R00Bridge` (8). With them comes the new `famF_isEquivalence` (1 row). Some rows of these probes went to earlier PRs: the identification to E7, `everyObjectReusable` to E6 (as `cobj_isReusable`), and the transfer core to G5's `CarrableTransfer`. The map says which.
- **The records** (#58):
  - issuecomment-7224838632: agents D and K, by hand (K3);
  - issuecomment-7231409837: agent L2's bridge;
  - review 33, issuecomment-7236752909: amendments 5 and 6;
  - PP's addendum, issuecomment-7237456343: its §3 for the identification, §4 for the named equivalence and §5 for the discharges;
  - issuecomment-7238176614: `FamHom` as `TermCategory.Hom` from E7 on.
- **The target** (PP's report §3), role X: `Experiments/LocalisedStellar/TermCategoryBridge.lean`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with the probes' helpers in the namespace `TermCategoryBridge`, as the map names them.
  - It holds the bridge's statements, basics, categories and transfers, the transported forms, and the equivalence theorem.
  - If one module is too large for the build or for review, propose a split, with reasons.
- **The rows:** the 110 E12 rows of `rename-map-v2.tsv` (the evidence copy):
  - **67 essential.**
  - **1 kept by the re-audit:** `TermCategoryBridge.reach_all`.
  - **19 discharged,** exactly as `addendum/discharges.tsv` gives them, with the binders that its column `other_binders` lists, in that order. They discharge statements by:
    - E7's `mIffInM`, `homFamHom_bijection`, `homFamHom_functor` and `ctxOfList_spec`;
    - your own `reusableIsoFamObj hMGU`;
    - E6's `cobj_isReusable hMGU`, for `hEvery` in `reach_all`. The review of #462 moved it there, from the map's E12 row `everyObjectReusable`.
  - **8 merged:** `R00Bridge`'s `_R00` wrappers. Their discharged `_of` theorems carry the statements (`cCarrable_famF_iff` and the others). Check that each wrapper is the discharged form, and report any difference.
  - **13 inlined:** the bridge's statement propositions. Each is written out as the type of the theorem that named it.
  - **1 dropped:** `bb_oneVar_iff_isUnary`, which is `rfl` since E7's abbreviations.
  - **1 new:** `famF_isEquivalence` (below).
- **The duplicate check,** as E8 and E9 did: by type hash against `hash-465.tsv`, and for the definitions by value hash against `values-465.tsv`. This module restates categorical notions and lemmas for `C` and for TermCategory, so read "One category" below before you decide that something is new.

## One category and one product source: the main design point (the reviews of #455, #460, #462, #463 and #464)
The user asked for one canonical category adapter, and no competing category record. Categorical properties are to be transferred through that adapter, and products are to come from one source, with research-level views as proved consequences (the review of #462, issuecomment-7256397472, follow-ups 2–4). The bridge probe was written before that adapter, so it defines its own notions. Port them as views of the adapter, as E8 did with `CHom` (three declared value changes, approved in the review of #464):
1. **`TermCategoryBridge.comonoidCat`** (`bt_cCat`) has the fields of E6's adapter: objects `CObj`, and `CHom`, `CHom.comp`, `CHom.id` and their laws, which since E8 are the adapter's. Define it as `noncomputable abbrev TermCategoryBridge.comonoidCat : CategoryData := comonoidCategory (admStar hMGU)`, with its binders as on the research branch. Its type is unchanged, and its value is a declared change.
2. **`C`'s own notions** in `R00BridgeStatements`, "L4's field for field": `CIsIso`, `CCone`, `CCone.IsPullback`, `CHasPullback` and `CCarrable`, and the slice versions `CSliceCone`, `CSliceCone.IsPullback`, `CHasSlicePullback` and `CSliceCarrable`.
   - These are research-level views. The research already proves them equivalent to the notions of `bt_cCat`, which after item 1 is E6's adapter itself: `cHasPullback_iff`, `cCarrable_iff`, `cNoCone_iff`, `cNoWeak`, `cHasSlicePullback_iff` and `cSliceCarrable_iff`.
   - Port them as the map says, as views with proved equivalences. The review of #462 accepts exactly this: "research-level views as proved consequences". Say so in the header.
   - Two notions have no proved equivalence with the adapter in the probes. Add one for each, as a short new lemma listed as new:
     - `CIsIso f ↔ (comonoidCategory (admStar hMGU)).IsIso f`;
     - for `TermCategoryBridge.IsProd` (next item), its equivalence with the adapter's `IsProd (fun _ => True)`.
   - The slice notions have no `CategoryData` counterpart. List "slices in `CategoryData`" as a consolidation candidate.
3. **`TermCategoryBridge.IsProd`** (`bb_IsProd`) is `C`'s binary product, in `CHom` terms: a view, with the equivalence just named.
   - Its lemmas restate `CategoryData`'s generic lemmas at the adapter, for example `TermCategoryBridge.isIso_id`, `cancel_left`, `isProd_iso`, `isProd_postIso` and `isProd_assoc`. Keep the research proofs, and list them as consolidation candidates: they can later be derived from the generic lemmas through the equivalences.
   - Where a statement is literally an existing declaration's (type hash), report it as a duplicate for reclassification.
4. **One product source.** `C`'s products come from E6's `admCotensor_fox_isProd`, through `isProductIn_iff_isProd` and E8's `famObj_isProductIn`. The bridge's product facts must be consequences of that source, not new proofs of a product property:
   - `TermCategoryBridge.fox_isProd`, `isProd_of_isProductIn`, `famObj_append_isProd`, `fam_isProd` and `isProd_famAppend`;
   - `iso_famObj_append`: `famObj (δs ++ δs′)` is isomorphic to Fox's object, not equal.

   Check each, and report how it is derived.
5. **TermCategory as a category.**
   - `TermCategoryBridge.termCat` (`bt_l4Cat`) is TermCategory as a `CategoryData`. `familyCat` (`bt_famCat`) is its reindexing along `ctxOfList`, since `FamHom` is `TermCategory.Hom` over `ctxOfList` (E7): its data are TermCategory's, so there are not two independent sources of structure. Say so in the header.
   - `termCat`'s natural owner may be TermCategory's module; list that as a consolidation candidate, and do not move it.
   - `famFTransfer` (K3 as a `FullyFaithfulTransfer` into the adapter) and `identificationTransfer` are instances of G5's structure; with E7's identity maps the latter is the identity.
6. **If `comonoidCat`'s abbreviation changes a statement's text or type hash,** or proofs fail beyond local adjustments, stop and report the options.

## The named equivalence `famF_isEquivalence` (amendment 6; the addendum's §4)
- **The statement.** State it as the addendum's plain named conjunction, in this module. Its parts:
  - `famF`, read through `famHomOfHom`, is a bijection on every hom-set of TermCategory between nonempty families;
  - it preserves identities;
  - it preserves composites;
  - the objects of TermCategory are exactly the families `ctxOfList (i :: l)`;
  - every object of `C` is isomorphic to some `famObj (i :: l)`. State this with the adapter's `(comonoidCategory (admStar hMGU)).IsIso`, not with the view `CIsIso`, through the new equivalence of item 2. The review of #463 asked that the named equivalence be presented through the adapter. The addendum's plan wrote `CIsIso`; the theorem is new, so its statement can follow the review.
- **The inputs:**
  - `famHomOfHom` is E7's, without `hM`;
  - the hom-level laws are those of E8's `CHom`, the adapter's;
  - essential surjectivity is `reusableIsoFamObj hMGU Z (cobj_isReusable hMGU Z)`;
  - the rest comes from E9's `famF_fullyFaithful`, by the addendum's proof outline (about 20 lines).
- **The object domain** (the review of #464, issuecomment-7258382249, P2.1). The equivalence's object map is on the actual nonempty domain, so that the junk value `famObj []` cannot be mistaken for a terminal object.
  - Keep the plan's head and tail form, `(i, l) ↦ famObj hMGU (i :: l)`, with `TermCategory.ObC Γ ↔ ∃ i l, Γ = ctxOfList (i :: l)`.
  - If you name the object map, define it as the restriction of `famObj`, with no second recursion.
  - The nil fixtures stay as boundary regressions, not as objects of the equivalence.
- **The header** says exactly what it states:
  - a fully faithful, essentially surjective functor in the standard sense, given as a conjunction;
  - no quasi-inverse constructed;
  - no `CategoryLaws` or `MapLaws` record, for the addendum's reasons.

  The addendum's possible corollary (a `FullyFaithfulTransfer` with `Reach`) is optional: add it only if it is one declaration with no new instance.
- **It is new,** with no research row. Gate it by the build, the axioms and the assumption table; PP's comparison does not cover it.

## The list projections and TermCategory's (the review of #463, issuecomment-7257417444, P2)
The review asked: "Keep `FamHom.fst`/`snd`/`pair` as the list view for E8–E10, but in E12 prove compatibility with the canonical TermCategory product/projection interface along the explicit `ctxOfList_append` equality (not `rfl`)… Where TermCategory lacks an operation, add it at the canonical owner rather than create another category."
- The research has `appendIso`, an isomorphism of TermCategory between `ctxOfList (γs ++ βs)` and `(ctxOfList γs).append (ctxOfList βs)`, built by `reindex`. It also has `fst_appendIso`: TermCategory's `fst` after `appendIso` is `FamHom.fst`.
- **Do:**
  1. State `ctxOfList_append : ctxOfList (γs ++ βs) = (ctxOfList γs).append (ctxOfList βs)`, a propositional equality, and show that `appendIso` is the reindexing along it (or along its length equation, which `reindex` takes).
  2. TermCategory has no `snd` or pairing over `Ctx.append`. Add them at TermCategory's owner (E11's `TermCategory`), with their laws (`fst_pair`, `snd_pair`, `pair_fst_snd`). Then prove that `FamHom.snd` and `FamHom.pair` are compatible after `appendIso`, as `fst_appendIso` does for `fst`.
- These are new declarations, not from the research: list them as new, under "Changes to existing modules" for TermCategory's additions.
- If this needs more than local work (for example casts that do not settle), finish the port, stop and report the options. It is the review's request, not a blocker of the port.

## The contract (PP's report §5, the bridge)
- **The stages** are the reusable objects, which are all the objects (E6's `cobj_isReusable`). Fox's `parObj` stands in for concatenation, and `famObj (δs ++ δs′)` is isomorphic to it, not equal.
- **Not transported, and stated so:** F3.6 in C⁰, F3.8, and C⁺'s terminal object. Nothing is invented to replace them.
- **Fixtures.** F3.7's transported obstructions stay beside the theorems they bound (PP's §6): `not_cCarrable_of_ground`, `no_weak_cPullback_of_ground`, `no_weak_cPullback_of_ground_reusable`, `not_cCarrable_indexDotX` and `indexDotX_cPullback_or_noCone`. Say what each refutes: the specific construction, not every conceivable one.
- **`hMGU`.** It is the first explicit argument wherever a composite or a class occurs, and it is never discharged. Describe it as the library's assumption that every solvable single equation over `Fin n` admits a principal unifier.
- **Not claimed:**
  - dependent comprehension;
  - the recovery of a terminal object from unrestricted interaction (the review of #464);
  - naturality beyond what is stated;
  - anything about other regimes.

## The user's requirements for this PR (from the reviews of #452 to #465)
1. **One category and one product source,** above.
2. **Nonempty context combination, not a terminal completion** (#462). `famObj []` is junk. C⁺'s terminal object is not transported, and `C` has none (E6's `noTerminal_C`). Terminality through the adapter waits until `CategoryData` has terminality (#462, follow-up 2); add none here.
3. **The classification of the morphisms is complete:** E7 on the literals, E8 for one input, E9 for every nonempty family, and here the named equivalence, with essential surjectivity.
4. **The input occurrence** (#463) is part of the morphism. The equivalence reads E9's `famF_fullyFaithful`, so nothing is quotiented by the values of the terms.
5. **`FamHom`.** It is the ordinary `Hom` over every pair of lists, not `HomZero`. TermCategoryZero's C⁰ results are not transported. E7's, E8's and E9's wording are the models.
   - The addendum listed some E12 items that a later `FamHom` change would restate: `TermCategoryBridge.famGroundSigma`, `getElem_groundAtt_ne`, `groundAtt_val` and `no_weak_cPullback_of_ground_reusable`; the inlined `cCarrable_famF_iff`, `not_cCarrable_of_ground` and `no_weak_cPullback_of_ground`; and the definition `IsFamGroundSigma`.
   - Check that their text, type hashes, binders and (for the definition) value hash are unchanged, and report.
6. **From #454 and #457:** keep `IsNegPar` canonical, and use D2 only as proved.
7. **The header text** (the addendum's §3): "`TermCategoryBridge`: the transported statements and the equivalence theorem, against TermCategory on its objects `ObC`." Add one sentence on the one category: `C` is read through E6's adapter, and TermCategory through `termCat`.
8. **Forward references.** Find the existing texts that name E12 as a later PR with `grep -rn '\bE12\b' Experiments docs`. Update each to name `TermCategoryBridge` for what E12 provides. These are text-only edits; list them under "Changes to existing modules".
- **Suggested PR title:** "Add the bridge from R00's term category to C, with K3 as one equivalence theorem", refined from the research headers.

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
  - `addendum/discharges.tsv`: E12 has 19 rows there (your brief describes them).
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
- **Shared lists.** Your PR adds lines after E9's in the same lists (`docs/module-roles.tsv`, the aggregates, `Core`'s two header lists, the blueprint and its ledger). E10, ported at the same time, adds its lines there too; the coordinator resolves the conflicts when E9 or E10 changes or merges.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against E9's head** (your baselines), with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against E9's head.** Its existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder, and regenerate their inputs with `prepare.py` from the evidence's current `rename-map-v2.tsv` (it gained E8's six and E9's two reclassified rows, evidence df40c06d and fae91cce). Add declared rows, in the format of E8's three `CHom` rows, for exactly the values and kinds that your PR changes: your brief expects one, the value of `comonoidCat` ("One category").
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

