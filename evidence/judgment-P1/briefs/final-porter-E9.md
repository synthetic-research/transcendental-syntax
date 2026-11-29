# Porter E9: K3 for every nonempty family in R00 (the chain's fifth PR, stacked on E8)

You are porter E9.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-family-functor.
- **Branch:** `promo/c3-family-functor`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E9.

## Stacked on E8
- **E8 is PR #464** (branch `promo/c3-family-products`, head 601eeadb). It is stacked on #463 (E7, branch `promo/c3-unary-k3`), which targets main, since #462 (E6) is merged. Your PR stacks on E8: the probe `R00Decomposition` imports `R00MultiCutStatement` (now E8's `MultiCut`), and `R00DecompositionStatement` imports `R00K3Fam` (now E8's `FamilyProducts`).
- **Create your worktree from E8's branch, not from main:**
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/promo-family-functor -b promo/c3-family-functor origin/promo/c3-family-products`.
  - If E8's branch has moved past 601eeadb, say so, and work from its new head.
- **The build cache:** copy the `.lake` of /root/research-worktrees/transcendental-syntax/promo-family-products (E8's worktree, a fresh build of 601eeadb). It is read-only for you.
- **Your baselines are E8's head, not main:** `hash-464.tsv` and `values-464.tsv` in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave7/. They were dumped on 9b801e42; E8's head 601eeadb changed comments only, so its hashes are the same. Your gates compare against them: 0 missing, 0 changed, only your additions and your declared changes.
- **Open your PR with `--base promo/c3-family-products`,** so that its diff shows only E9. If E7 or E8 changes or merges during review, the coordinator merges it into your branch (no rebase).

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d): `R00DecompositionStatement` (2 rows), `R00Decomposition` (87), `R00K3General` (13) and `R00GeneralK3` (5).
- **The records** (#58):
  - issuecomment-7224838632: agents D and K, by hand (K3);
  - agent L2's Lean record of its phase 4, issuecomment-7230482761: the multi-link composite (E8's) and K3 for every nonempty family (yours).
- **The targets** (PP's report §3), role X, in `Experiments/LocalisedStellar/`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`:
  - `Decomposition`: `R00DecompositionStatement` and `R00Decomposition`. Every comonoid morphism from `famObj (i :: l)` into a literal is `F(t) ∘ π_j` for exactly one input `j` and one typed term `t` (`decompF`, `decompF_bijective`). The probe's helpers `dc_*` go to the module namespace `Decomposition`, as the map names them.
  - `FamilyFunctor`: `R00K3General` with `R00GeneralK3`. `famF`, its identities, composites and one-input case, and K3 for every nonempty family (`famF_injective`, `famF_surjective`, `famF_fullyFaithful`), with the fixture `famHom_nil_input_fails`.
  - Settle the order and the imports, and report them with reasons. `famF_injective`, `famF_surjective` and `famF_fullyFaithful` discharge `D` by `decompF_bijective`, so `FamilyFunctor` presumably comes after `Decomposition`.
- **The rows:** the 107 E9 rows of `rename-map-v2.tsv` (the evidence copy):
  - **77 essential,** the fixture `famHom_nil_input_fails` among them.
  - **21 discharged,** exactly as `addendum/discharges.tsv` gives them, with the binders that its column `other_binders` lists, in that order:
    - 18 discharge `(T₂ : MultiCutStatement hMGU)` by E8's `wiredCut_multi hMGU`;
    - 3, `famF_injective`, `famF_surjective` and `famF_fullyFaithful`, discharge `(D : DecompositionStatement hMGU)` by `fun i l γ => decompF_bijective hMGU i l γ`, your own theorem.
  - **5 merged:** `R00GeneralK3`'s wrappers `decomposition`, `decompF_bijective`, `generalK3`, `famK3F_injective` and `famK3F_surjective`. They are not ported: the discharged `_of` theorems take their names and statements (`decompF_bijective` from `decomposition_of`, `famF_fullyFaithful` from `generalK3_of`, `famF_injective` and `famF_surjective` from `famK3F_injective_of` and `famK3F_surjective_of`). Check that each wrapper's statement is the discharged form of its `_of` theorem, and report any difference.
  - **3 replaceable:**
    - `dc_rayRef_starsOf` and `dc_starsOf_apply`, by E8's `MultiCut.rayRef_starsOf` and `MultiCut.starsOf_apply`;
    - `dc_subst_siteRay`, by the model's `subst_siteRay` (`GNetFusion`; use its current owner, and say so if it has moved).
  - **1 inlined:** `DecompositionStatement`, written out as the type of `decompF_bijective`. E10 and E12 discharge `D : DecompositionStatement hMGU` by your `decompF_bijective`, so its statement must be exactly the proposition's content.
- **The duplicate check,** as E8 did:
  - by type hash against `hash-464.tsv`;
  - for the definitions, also by value hash against `values-464.tsv`.

  E8 found two duplicates this way, the probe's copy of E7's `oneStarRays` and of E3's `IsNegPar.route_negative`, and the coordinator decided both. Report any you find, with options, before pushing. One known relation is not a duplicate: `unaryF_X` and `unaryF_comp_unaryF` (below).

## One category of comonoid morphisms (the reviews of #455, #460, #462 and #463)
- E9 states its arrows with E8's `CHom`, which is the hom-set of E6's adapter `(comonoidCategory (admStar hMGU)).Hom X Y`, and with `CHom.comp` and `CHom.id`, the adapter's `comp` and `id`. No category record or new composite is added.
- **`unaryF_X` and `unaryF_comp_unaryF`** are the `CHom` forms of E7's `unaryF_functor`, which is stated on the underlying arrows. They are proved by subtype equality from E7's `typedClass_X` and `typedClass_comp`, not by a second proof of unary composition. This is what the review of #463 asks of the hom-level laws: through the adapter, with subtype equality. Say so in their docstrings and in the header.
- **Proofs may need local adjustments,** as in E8. There, one `rw` needed an explicit argument, because `rw` matches at reducible transparency, where `CHom` is the adapter's hom-set rather than the subtype that `unaryF` returns. Anonymous constructors and `Subtype.ext` may need similar care.
- If a statement changes, or proofs fail beyond such local adjustments, stop and report the options.
- **Products stay as E6 and E8 proved them** (`famObj_isProduct`, `famProj_injective`, `famProj_surjective`, through the one product source). Do not re-prove a product property.

## The contract (PP's report §5, K3)
- **`hMGU`.** It is the first explicit argument wherever a composite or a class occurs, and it is never discharged. Describe it as the library's assumption that every solvable single equation over `Fin n` admits a principal unifier. Where the research binders put it elsewhere (as E8's `MultiCutData` theorems do), keep them, and say so in the header.
- **Nonempty families.** A family is written `i :: l`, nonempty by its shape. `parList []`, and so `famObj []`, is a junk value.
  - The fixture `famHom_nil_input_fails` stays beside the theorems it bounds (PP's §6). It shows why the input families are nonempty: `FamHom [] (j :: l′)` is empty, as there is no `φ : Fin (j :: l′).length → Fin 0`, while `C(famObj [], famObj (j :: l′))` is not, `famObj []` being the junk `Y₀`.
  - Say what it refutes: K3 for the empty input family with that junk value, not with every conceivable object for `[]`. E8's `oneInputFamF_nil_fails` is the case of the empty output family.
- **The decomposition** (`decompF_bijective`), as its Lean statement gives it. Check its exact form, and state it in the header with its domain and codomain.
- **K3 for every nonempty family,** as the Lean statements give it:
  - `famF_injective` and `famF_surjective`: a bijection on each hom-set, between `FamHom (i :: l) (j :: l′)` and `C(famObj (i :: l), famObj (j :: l′))`;
  - `famF_id` and `famF_comp`: identities and composites preserved;
  - `famF_singleton`: on one input it is E8's `oneInputFamF`;
  - `famF_fullyFaithful`: the package.

  Name exactly what `famF_fullyFaithful` states: a conjunction or a structure, and of what. Name the notion in one line where it differs from the standard one, as the review of #453 asked of `FullyFaithfulTransfer`. A fully faithful functor on the nonempty families, onto the full subcategory on the objects `famObj (i :: l)`, is not an equivalence of categories.
- **Not claimed:**
  - the explicit representative of `F(φ, t)` (E10);
  - the equivalence of categories as one theorem, and essential surjectivity onto all objects of `C` (E12's `famF_isEquivalence` and `reusableIsoFamObj`);
  - the injectivity of `famObj` on objects, or that the explicit ray order is canonical (classes are up to `~ps`);
  - that `famObj []` is terminal or a unit;
  - naturality or structure beyond the functoriality that is stated;
  - anything about other regimes.

## The user's requirements for this PR (from the reviews of #452 to #463)
1. **One category of comonoid morphisms,** above.
2. **Nonempty context combination, not a terminal completion** (#462). E4 and E6 give a nonempty category of reusable objects, with binary products and no terminal object. `famObj` combines nonempty contexts, and a terminal completion would be extra structure. Do not suggest that `famObj []` is terminal or a unit.
3. **The morphism classification.** K3 for every nonempty family is its third part, after E7's literals and E8's one input. Pointwise bijections with functoriality as stated are a fully faithful functor, not an equivalence (#452: pointwise is not natural; say what is functorial and what is pointwise).
4. **The input occurrence is part of the morphism** (#463, issuecomment-7257417444). For several inputs, the chosen input occurrence is part of the morphism even when the output term is ground: two input positions can carry the same sort and give the same ground output term, `FamHom`'s `φ` (TermCategory's `att`) distinguishes them, and faithfulness must distinguish their classes. Nothing may be quotiented by the extensional values of the payloads.
   - Check that `famF_injective`, through `decompF_injective`, distinguishes the pairs `(j, t)` when `t` is ground and the two input positions have the same sort.
   - Report the lemma or proof step that separates the positions, and state it in the header.
   - If any hypothesis excludes ground terms, or the classes of two such homs could be equal, stop and report.
5. **`FamHom`.** It abbreviates `TermCategory.Hom` over `ctxOfList` (E7). It is the ordinary `Hom` over every pair of lists, not `HomZero`, so keep them distinct. K3 uses it between nonempty lists, where it is a hom of `Fam_×(M)`. With an empty list it is a hom of C⁺, not an arrow between objects of `Fam_×(M)` or of R00's `C`. E7's wording (cdbf4244) and E8's are the models. The probe's statements in K3's list view keep their text through K3's accessors `φ` and `t`. The addendum listed `famF_eq_iff` and `famProj_famF` as statements that a later `FamHom` change would restate; with the abbreviation and the accessors from E7 on, check that their text, type hashes and binders are unchanged, and report.
6. **From #454 and #457:** keep `IsNegPar` canonical, and Lemma S's one-star result apart from the two-ray normal form. If you use D2, use it as proved; do not generalise it.
7. **The header texts** (the addendum's §3, adjusted to the E15 decision):
   - "`FamilyFunctor`: stated with `FamHom`, which abbreviates `TermCategory.Hom` over `ctxOfList` (E7), and `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)` (E8). The equivalence theorem is E12's `famF_isEquivalence`."
   - The same for `Decomposition`, where it states its results with them.
8. **Forward references.** Several existing texts say that K3 for several inputs is in a later PR (E9):
   - E6's `ReusableComonoids` (three places) and `NoTerminal`;
   - E7's `TypedTerms`, `TypedArrows`, `UnaryComposites` (two places) and `TermCategoryLists`;
   - E8's `FamilyProducts` (four places) and `MultiCut` (three);
   - E11's `TermCategory` (two places);
   - the blueprint's rows (find them with `grep -n '\bE9\b'`).

   Update each to name your modules for what E9 provides, and keep later PRs (E10, E12) for the rest. A sentence about the records' history may stay as it is, for example "PP's addendum (… for the discharges of the statement in a later PR, E9)" in `MultiCut`. These are text-only edits; list them under "Changes to existing modules".
- **Suggested PR title:** "Add K3 for every nonempty family in R00: the decomposition and the family functor", refined from the research headers.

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
- **The chain so far:** #461 (E4: `ReusableShape`, `ReusablePayloads`, `ReusableUniqueness`) and #462 (E6: Fox's theorem, Theorem T and the reusable objects in R00, with `comonoidCategory`, `cobj_isReusable` and `negParObjBijection`) are merged. #463 (E7: K3 on the literals, the one-star composite and K3's term level, with `FamHom` as `TermCategory.Hom` over `ctxOfList`) targets main; #464 (E8: the multi-link composite `wiredCut_multi` and K3 for one input, with `CHom` as the adapter's hom-set) is stacked on it.
  - **Read the user's reviews of every PR from #449 to #463, and of #464 if there is one** (`gh api repos/synthetic-research/transcendental-syntax/pulls/<n>/reviews`, and the PRs' issue comments, where the user posts some reviews). They set the standard for imports and headers. The rules below include their lessons.
- **The tables,** read-only, in /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/PP/:
  - `final-report.md`: the package. Read §§3–7 for your PR.
  - `addendum/addendum-report.md`: the amendments.
  - `addendum/rename-map-v2.tsv`: **the rename map.** It supersedes `rename-map-final.tsv`. Columns: pr, research_module, research_name, final_name, category, note, kind.
  - `addendum/api-reaudit.tsv`: which declarations stay public and why.
  - `addendum/discharges.tsv`: E9 has 21 rows there (your brief lists them); E10's and E12's rows discharge `D` by your `decompF_bijective`.
- **The user merges. Never merge.**

## Where you work
- **Your worktree, its base, the build cache and your baselines** are given above, under "Stacked on E8". Main is ae65bca7 (tree e4fed969), with waves 1–4, E4 and E6; E7's branch targets it, and E8's is stacked on E7's.
- Copy the baselines into your notes folder. Do not use d2-reading's cache, which is stale.
- **The research sources** are read-only, under `Probe/`: /root/research-worktrees/transcendental-syntax/c3-r00-products (`research/c3-r00-products`, 408998d). E8's worktree (promo-family-products) is read-only too: copy its `.lake`, and run nothing in it, not even `ls` or `du`. E7's worktree (promo-unary-k3) is not yours to touch at all.
- **Repository conventions.** Read the module headers of neighbouring modules, `docs/module-roles.tsv`, the blueprint and its ledger, and `.github/` (the CI and its scripts), and follow them. Waves 2 and 3's modules (for example `NegParArrows`, `AdmissibleSeparation`, `TermCategory`), and E4's, E6's, E7's and E8's, are the nearest examples of role X ports. E8's PR body (#464) is the nearest example of a PR body, with its coordinator's decisions and verification.

## Porting rules
- **Scope.** Port exactly your PR's rows of `rename-map-v2.tsv`, under their final names.
  - Rows marked "replaceable" are replaced by the library declaration the map names. If that declaration has moved since the map was written (for example by wave 2), use its current owner on main, and say so.
  - Rows marked "inlined" are statement propositions: their content becomes the type of the theorem that named them, and they are not ported.
  - Rows marked "merged" are identical restatements: the declaration the note names carries the statement.
- **No dependency on research.** Do not import from `Probe`; the PR must not depend on a research branch.
- **Existing modules.** Do not change any existing module's statements or names, except the edits your brief lists.
- **Duplicates, by type hash.** Before you push, look up each new declaration's type hash in your baselines (`hash-464.tsv`), and each new definition's value hash in `values-464.tsv`.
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
- **Shared lists.** Your PR adds lines after E8's in the same lists (`docs/module-roles.tsv`, the aggregates, `Core`'s two header lists, the blueprint and its ledger). The coordinator resolves any conflicts when E7 or E8 changes or merges.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against E8's head** (your baselines), with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against E8's head.** Its existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder, and regenerate their inputs with `prepare.py` from the evidence's current `rename-map-v2.tsv` (it gained E8's six reclassified rows, evidence df40c06d). Add declared rows, in the format of E8's three `CHom` rows, only for changes your PR makes; your brief expects none.
   - Run the research side for your PR's rows: on c3-r00-products with `--tree products --import @work/modules-products.txt`. Without those flags every row is reported missing. Then run the ported side on your worktree.
   - Compare: expect OK for every row, apart from the changes your PR declares in the tools' `declared.tsv` format.
   - Report the summary line.
5. **The assumption comparison (review 33).** For every ported theorem, its hypotheses must equal the research theorem's under the map: none added, removed or strengthened. The tool's binder signature covers this; also report a table.
6. **`#print axioms`** on your headline theorems: within {propext, Classical.choice, Quot.sound}, and equal to the research build's.
7. **No** `sorry`, `admit`, `native_decide` or new `axiom`.

## The PR
- **Commits.** Commit with `--cleanup=verbatim`, with no message line starting with '#' and no attribution lines.
- **Pushing.** Push your branch with an explicit refspec (`git push -u origin <branch>:<branch>`). Never force-push, and never touch main or another branch.
- **Open a PR with `--base promo/c3-family-products`** (stacked on #464). Its body starts "Part of #58 (C3). Stacked on #464, which is stacked on #463." (say instead that #464 targets main if #463 has merged by then) and then gives:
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

