# Porter E7: K3 on the literals, the one-star composite and K3's term level in R00 (the chain's third PR, stacked on E6)

You are porter E7.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-unary-k3.
- **Branch:** `promo/c3-unary-k3`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E7.

## Stacked on E6
- **E6 is PR #462** (branch `promo/c3-reusable-comonoids`, head 2f2aa83f), itself stacked on #461 (E4, branch `promo/c3-reusable-uniqueness`). Your PR stacks on E6, because E7's typed arrows use E6's objects (the probe `R00TypedArrows` imports `R00Objects`).
- **Create your worktree from E6's branch, not from main:**
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/promo-unary-k3 -b promo/c3-unary-k3 origin/promo/c3-reusable-comonoids`.
  - If E6's branch has moved past 2f2aa83f, say so, and work from its new head.
- **The build cache:** copy the `.lake` of /root/research-worktrees/transcendental-syntax/promo-reusable-comonoids (E6's worktree, a fresh build of 2f2aa83f). It is read-only for you.
- **Your baselines are E6's head, not main:** `hash-e6.tsv` and `values-e6.tsv` in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave6/. Your gates compare against them: 0 missing, 0 changed, only your additions and your declared changes.
- **Open your PR with `--base promo/c3-reusable-comonoids`,** so that its diff shows only E7. Say in the body that it is stacked on #462, which is stacked on #461. If E4 or E6 changes during review, the coordinator merges it into your branch (no rebase).

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d):
  - `R00TypedTerms` (35 rows), `R00TypedArrows` (32), `R00OneStarStatement` (2), `R00OneStarCut` (34), `R00Composites` (55) and `R00UnaryK3` (10);
  - the identification of K3's list view with TermCategory, from the bridge: `R00BridgeBasics` (5 rows) and `R00BridgeStatements` (5 rows, and four statement propositions, below).
- **The records** (#58):
  - issuecomment-7224838632: agents D and K, by hand (K's Lemma M and `C_neg ≃ Fam_×(M)`);
  - agent L2's Lean records: issuecomment-7228641003 (phase 2: the objects, Lemma M), issuecomment-7229628964 (phase 3: the one-star composite `wiredCut_oneStar` and unary K3) and issuecomment-7231409837 (phase 5: the bridge, whose identification part comes here).
- **The targets** (PP's report §3, with the addendum's §3), role X, in `Experiments/LocalisedStellar/`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`:
  - `TypedTerms`, `TypedArrows`, `OneStarCut` and `UnaryComposites` (`R00Composites` with `R00UnaryK3`);
  - `TermCategoryLists`, new: the identification.
  - The module boundaries and their order are yours to settle, with acyclic imports. `FamHom` (below) needs `ctxOfList`, so `ctxOfList` must come first. Report the layout and the reason for each import.
- **The rows:** the 182 E7 rows of `rename-map-v2.tsv` (the evidence copy, updated for this brief):
  - 151 essential, and 3 kept by the re-audit: `typedStar_X`, `typedClass_X_isCMor` and `inst_eq_substX`;
  - 16 discharged. Their hypothesis `T : OneStarCutStatement hMGU` is discharged by `wiredCut_oneStar hMGU`, which this PR proves (`OneStarCut`), as `discharges.tsv` gives row by row. Each research name is the final name with `_of` added; `unaryK3_of` becomes `unaryF_fullyFaithful`;
  - `homOfFamHom` and `famHomOfHom` (essential rows, with discharge rows): their `hM : MIffInMStatement` is discharged by `mIffInM`, and then the argument is removed, since the two typings are now the same proposition. The gate's rules R2 and R3 make them compare equal when ported this way;
  - 6 merged wrappers, carried by the discharged forms;
  - 5 inlined statement propositions: `OneStarCutStatement`, and the four that come with the identification, `CtxOfListStatement`, `HomFamHomBijectionStatement`, `HomFamHomFunctorStatement` and `MIffInMStatement`. The map filed these four under E12; the addendum (§3) moves them to E7, and I corrected their rows;
  - 1 replaceable: `k3_plainTerm_cutSubst`, replaced by `oneStar_plainTerm_cutSubst` (`R00OneStarCut`, this PR).

## One canonical presentation (review 33's amendment 5)
Read the live addendum, §3 (issuecomment-7237456343, updated in place), PP's gate report §2 (`gate/gate-report.md` in the evidence) and my decision on E15 (issuecomment-7238176614, §3): E15 is dropped, and its step is folded into E7.
1. **The term level is merged,** in `TypedTerms`: `abbrev InM := TermCategory.M`, `abbrev IsUnary := TermCategory.OneVar` and `abbrev substX t' t := TermCategory.inst t t'`. About nine proof steps in your sources unfold the old bodies and need adjusting (`R00TypedTerms` 3, `R00TypedArrows` 3, `R00Composites` 3). The three value and kind changes are already declared in `declared.tsv`.
2. **`FamHom` is the abbreviation from E7 on:** `abbrev FamHom δs γs := TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`.
   - K3's accessors `φ`, `t` and `typed` stay, as abbreviations or a theorem over `att`, `term` and `typed`. So no field is renamed, and no statement changes.
   - The API: `id`, `comp`, `ext` and the three laws; and `fst`, `snd` and `pair` over `δs ++ δs′`, with `fst_pair`, `snd_pair` and `pair_fst_snd`.
   - Follow PP's probe, which elaborates against 408998d with 0 errors: `e15/E15Probe.lean` and `e15/E15Probe.out` in the evidence's `PP/` folder. The cast arises only against `Ctx.append`, which is not yours: the bridge (E12) handles it.
   - **Declared changes.** Uncomment the rows of `declared.tsv` that are yours, and no others: `FamHom` (structure to abbreviation), `FamHom.typed` (field to theorem), `FamHom.id`, `FamHom.comp`, `FamHom.fst`, `FamHom.snd`, `FamHom.pair`, `homOfFamHom` and `famHomOfHom` (now identities). `famIndexDotX` is E12's and `ExplicitRepresentative.tail` is E10's. If anything else changes, stop and report it.
3. **The identification,** in `TermCategoryLists`: `ctxOfList`, `listOfCtx`, `TermCategoryLists.ctx_ext` (the research's `bb_ctx_ext`), `ctxOfList_spec`, `homOfFamHom`, `famHomOfHom`, `mIffInM` (by `Iff.rfl`), `homFamHom_bijection`, `homFamHom_functor` and `inst_eq_substX`.
4. **The header texts,** from the addendum's §3, adjusted to the E15 decision:
   - `TypedTerms`: "`InM`, `IsUnary` and `substX` are K3's names for TermCategory's `M`, `OneVar` and `inst` (abbreviations). `FamHom` abbreviates `TermCategory.Hom` over `ctxOfList`, with K3's accessors kept."
   - `TermCategoryLists`: the identification of K3's list view with the canonical presentation: `ctxOfList` and `listOfCtx` are inverse; `ctxOfList l` is an object exactly when `l ≠ []`; `homOfFamHom` and `famHomOfHom` are the identity, inverse and functorial by `rfl`; the terms agree by definition (`inst_eq_substX`, `mIffInM`).
5. **An edit to an existing module:** `TermCategory`'s header says that `FamHom` "is defined in a later PR of the package (E7)". Make it name your module, as E4 did for `ReusableObjects`' forward references. Check `TermCategory`'s other forward references to E7 the same way, and leave those to E8–E10 and E12 as they are.

## The contract (PP's report §5, K3)
- With `hMGU`, the first explicit argument wherever a composite occurs, never discharged. Describe it as the library's assumption that every solvable single equation over `Fin n` admits a principal unifier.
- R00's `C` up to `~ps`. Your results are about the literal objects `Yᵢ`: `F : M(i, i′) → C(Yᵢ, Yᵢ′)` is a bijection on each hom-set, and it preserves identities and composition (`unaryF_fullyFaithful`). This holds for each pair `i, i′`. Nonempty families, and K3 for them, are later PRs (E8, E9).
- **Fullness, as the Lean statements give it** (PP §5):
  1. `literal_arrow_one_star`: by Lemma S at the literals, every admissible arrow `Yᵢ → Yᵢ′` has one star, holding both leaves;
  2. `exists_typedArrow_of_presEps`: (M2) makes it exactly `[+0(X), −1(q′)]` up to presentation, with `q′` plain;
  3. `isUnary_of_presDelta`: (M1) makes `q′` unary;
  4. `typedArrow_isAdmissibleArrow_iff` puts `q′` in `M(i, i′)`.
- **Not claimed:** an equivalence of categories stated as one theorem (that is E12's `famF_isEquivalence`, from `famF_fullyFaithful` of E9 and E12's `reusableIsoFamObj`); the injectivity of `famObj` on objects; the empty families; that the explicit ray order is canonical (classes are up to `~ps`).

## The user's requirements for this PR (from the reviews of #453 to #461)
1. **Lemma S stays what it is** (#454): keep `IsNegPar` canonical, and keep Lemma S's one-star result (step 1 above) apart from the two-ray normal form that (M2) gives (step 2). Lemma S does not classify payloads, copying or discarding, composition, the equality of arrows, or K3's fullness.
2. **D2 and composition** (#457): where Fact 0 or D2 is used, use it as proved, for admissible-shaped constellations. A congruence under composition comes from its own lemma (`~ps` is a congruence of `repComp`), not from D2. Do not generalise D2.
3. **One canonical presentation and one typed interface** (#453, #455, #456): TermCategory is the canonical presentation of `Fam_×(M)`. `CategoryData` is the canonical typed interface, and E6's adapter is the one category of comonoid morphisms. Add no category record of your own. If you state anything categorical about `C(Yᵢ, Yᵢ′)`, say how it reads through E6's adapter.
4. **Pointwise is not natural** (#452): `unaryF_fullyFaithful` is a bijection on each hom-set, with identities and composition preserved. Claim no naturality, equivalence or comprehension beyond that.
5. **From #460 and #461:** `CommParComonoid` is a representative-level predicate, and uniqueness up to erasure (`~E`) stays distinct from plain-site equivalence (`~ps`). Copying commutes with the comonoid morphisms only: claim no natural copying for arbitrary arrows, no exponential modality, and no dependent comprehension.
- **Suggested PR title:** "Add K3 on the literals in R00: the comonoid morphisms between literals are the typed unary terms", refined from the research headers.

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
- **The chain so far:** #461 (E4: `ReusableShape`, `ReusablePayloads`, `ReusableUniqueness`), and #462 (E6: Fox's theorem, Theorem T and the reusable objects in R00), stacked on #461.
  - **Read the user's reviews of every PR from #449 to #461, and of #462 if there is one** (`gh api repos/synthetic-research/transcendental-syntax/pulls/<n>/reviews`, and the PRs' issue comments, where the user posts some reviews). They set the standard for imports and headers. The rules below include their lessons.
- **The tables,** read-only, in /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/PP/:
  - `final-report.md`: the package. Read §§3–7 for your PR.
  - `addendum/addendum-report.md`: the amendments.
  - `addendum/rename-map-v2.tsv`: **the rename map.** It supersedes `rename-map-final.tsv`. Columns: pr, research_module, research_name, final_name, category, note, kind.
  - `addendum/api-reaudit.tsv`: which declarations stay public and why.
  - `addendum/discharges.tsv`: E7 has 18 rows there, as your brief lists.
- **The user merges. Never merge.**

## Where you work
- **Your worktree, its base, the build cache and your baselines** are given above, under "Stacked on E6". Main is 58ac0dbf (tree 911bb09b), with waves 1–4; E4's branch is based on it, and E6's on E4's.
- Copy the baselines into your notes folder. Do not use d2-reading's cache, which is stale.
- **The research sources** are read-only, under `Probe/`: /root/research-worktrees/transcendental-syntax/c3-r00-products (`research/c3-r00-products`, 408998d). E6's worktree (promo-reusable-comonoids) is read-only too: copy its `.lake`, and run nothing in it.
- **Repository conventions.** Read the module headers of neighbouring modules, `docs/module-roles.tsv`, the blueprint and its ledger, and `.github/` (the CI and its scripts), and follow them. Waves 2 and 3's modules (for example `NegParArrows`, `AdmissibleSeparation`, `TermCategory`), and E4's and E6's, are the nearest examples of role X ports.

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
- **Shared lists.** Your PR adds lines after E6's in the same lists (`docs/module-roles.tsv`, the aggregates, the blueprint and its ledger). The coordinator resolves any conflicts when E4 or E6 changes or merges.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against E6's head** (your baselines), with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against E6's head.** Its existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder, and regenerate their inputs with `prepare.py` from the evidence's current `rename-map-v2.tsv` (it gained E7's four identification rows for this brief).
   - Run the research side for your PR's rows: on c3-r00-products with `--tree products --import @work/modules-products.txt`. Without those flags every row is reported missing. Then run the ported side on your worktree.
   - Compare: expect OK for every row, apart from the changes your PR declares in the tools' `declared.tsv` format.
   - Report the summary line.
5. **The assumption comparison (review 33).** For every ported theorem, its hypotheses must equal the research theorem's under the map: none added, removed or strengthened. The tool's binder signature covers this; also report a table.
6. **`#print axioms`** on your headline theorems: within {propext, Classical.choice, Quot.sound}, and equal to the research build's.
7. **No** `sorry`, `admit`, `native_decide` or new `axiom`.

## The PR
- **Commits.** Commit with `--cleanup=verbatim`, with no message line starting with '#' and no attribution lines.
- **Pushing.** Push your branch with an explicit refspec (`git push -u origin <branch>:<branch>`). Never force-push, and never touch main or another branch.
- **Open a PR with `--base promo/c3-reusable-comonoids`** (stacked on #462). Its body starts "Part of #58 (C3). Stacked on #462, which is stacked on #461." and then gives:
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

