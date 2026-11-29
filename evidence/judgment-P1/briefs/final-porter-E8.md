# Porter E8: K3 for one input and the multi-link composite in R00 (the chain's fourth PR, stacked on E7)

You are porter E8.
- **Worktree:** /root/research-worktrees/transcendental-syntax/promo-family-products.
- **Branch:** `promo/c3-family-products`.
- **Notes folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/porter-E8.

## Stacked on E7
- **E7 is PR #463** (branch `promo/c3-unary-k3`, head 08151b88). It is stacked on #462 (E6, branch `promo/c3-reusable-comonoids`), which targets main, since #461 (E4) is merged. Your PR stacks on E7, because the probe `R00K3Fam` imports `R00UnaryK3`, now E7's `UnaryComposites`.
- **Create your worktree from E7's branch, not from main:**
  - `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`
  - then `git fetch -q origin && git worktree add /root/research-worktrees/transcendental-syntax/promo-family-products -b promo/c3-family-products origin/promo/c3-unary-k3`.
  - If E7's branch has moved past 08151b88, say so, and work from its new head.
- **The build cache:** copy the `.lake` of /root/research-worktrees/transcendental-syntax/promo-unary-k3 (E7's worktree, a fresh build of 08151b88). It is read-only for you.
- **Your baselines are E7's head, not main:** `hash-463.tsv` and `values-463.tsv` in /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/wave6/. Your gates compare against them: 0 missing, 0 changed, only your additions and your declared changes.
- **Open your PR with `--base promo/c3-unary-k3`,** so that its diff shows only E8. Say in the body that it is stacked on #463, which is stacked on #462. If E6 or E7 changes during review, the coordinator merges it into your branch (no rebase).

## Your PR
- **The sources,** under `Probe/` on `research/c3-r00-products` (408998d): `R00K3Fam` (41 rows), `R00MultiCutStatement` (3) and `R00MultiCut` (65).
- **The records** (#58):
  - issuecomment-7224838632: agents D and K, by hand (K3);
  - agent L2's Lean records: issuecomment-7229628964 (phase 3: K3 for one input, the family objects and `oneInputK3_bijective`) and issuecomment-7230482761 (phase 4: the multi-link composite and K3 for every nonempty family, of which E8 has the multi-link composite).
- **The targets** (PP's report §3), role X, in `Experiments/LocalisedStellar/`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`:
  - `MultiCut`: `R00MultiCutStatement` and `R00MultiCut`, the multi-link composite `wiredCut_multi`. The probe's helpers `mc_*` go to the module's namespace `MultiCut`, as the map names them;
  - `FamilyProducts`: `R00K3Fam`, the family objects, the projections, the products of literals and K3 for one input (`oneInputFamF_*`).
  - The probes of the two do not import each other. Settle the order and the imports, report them with reasons.
- **The rows:** the 109 E8 rows of `rename-map-v2.tsv` (the evidence copy):
  - 96 essential, and 3 kept by the re-audit: `famObj_singleton`, `famProj_nil` and `famProj_zero`, the definitional characterisations the header states;
  - 9 replaceable, by E7's lemmas of `OneStarCut`: `mc_erasedPos`, `mc_erasedPos_inj`, `mc_erasedPos_lt`, `mc_erasedPos_unerasedPos`, `mc_getElem_eraseIdx_erasedPos`, `mc_unerasedPos`, `mc_unerasedPos_lt`, `mc_unerasedPos_ne` and `mc_plainTerm_cutSubst`, as the notes name them. E7's `erasedPos` stays (its duplicate `ListIso.skipIdx` is a consolidation item, not yours);
  - 1 inlined: `MultiCutStatement`, written out as the type of `wiredCut_multi`.
  - No discharges here. E9's rows discharge `T₂ : MultiCutStatement hMGU` by your `wiredCut_multi hMGU`, so its statement must be exactly the proposition's content.

## One category of comonoid morphisms (the reviews of #455, #460 and #462)
The probe's `CHom X Y` is `{f : (admStar hMGU).Hom [(admStar hMGU).dual X.carrier, Y.carrier] // IsCMor X Y f}`, with `CHom.comp`, `CHom.id` and three laws: the same data as E6's adapter, `(comonoidCategory (admStar hMGU)).Hom X Y` with its `comp` and `id` (`LocalisedStellar.ComonoidCategoryData`). The user asked for one canonical adapter and no competing category record. So port `CHom` as a view of the adapter, not as a second category API:
- `abbrev CHom (X Y : CObj (admStar hMGU)) : Type := (comonoidCategory (admStar hMGU)).Hom X Y`;
- `CHom.comp g f` is the adapter's `comp g f`, and `CHom.id X` its `id X`. The three laws come from the adapter's (`id_comp`, `comp_id`, `assoc`; check the direction of `assoc` against `CHom.comp_assoc`'s statement).
- Statements keep their text, so their type hashes do not change. Add declared rows to your copy of `declared.tsv` for exactly the values (and kinds, if they change) of `CHom`, `CHom.comp` and `CHom.id`, in the format of E7's rows.
- Proofs may need local adjustments: the adapter is an ordinary definition, so an anonymous constructor `⟨p, hp⟩ : CHom …` may need `Subtype.mk`, or a `show`. If the abbreviation changes any statement, or proofs fail beyond such local adjustments, stop and report the options.
- Products stay as E6 proved them. `famObj_isProductIn` comes from E6's `fox_negPar_canonical`, which E6 derives through the adapter (`isProductIn_iff_isProd` and `admCotensor_fox_isProd`, the one product source). Do not re-prove a product property. Where your header describes a product in `C`, say how it reads as `IsProd` in `comonoidCategory (admStar hMGU)`.

## The contract (PP's report §5, K3)
- With `hMGU`, the first explicit argument wherever a composite or a class occurs, never discharged. Describe it as the library's assumption that every solvable single equation over `Fin n` admits a principal unifier.
- **Nonempty families.** A family is written `i :: l`, nonempty by its shape. `parList []`, and so `famObj []`, is a junk value. The fixture `oneInputFamF_nil_fails` shows why the families are nonempty; it stays beside the theorems it bounds (PP's §6).
- **K3 for one input,** as the Lean statements give it (`oneInputFamF_bijective`, `oneInputFamF_id`, `oneInputFamF_comp`, `oneInputFamF_comp_unary`): a bijection on each hom-set `C(Yᵢ, famObj (j :: l))`, with identities and composition preserved as stated. It is pointwise, not an equivalence of categories.
- **The multi-link composite** (`wiredCut_multi`), with its hypotheses exactly as `MultiCutStatement` states them.
- **Not claimed:** K3 for many inputs (E9), the explicit representative (E10), an equivalence of categories as one theorem (E12's `famF_isEquivalence`), the injectivity of `famObj` on objects, or that the explicit ray order is canonical (classes are up to `~ps`).

## The user's requirements for this PR (from the reviews of #452 to #462)
1. **One category of comonoid morphisms,** above.
2. **Nonempty context combination, not a terminal completion** (#462). E4 and E6 give a nonempty category of reusable objects, with binary products and no terminal object. Your `famObj` combines nonempty contexts; a terminal completion is extra structure. Do not suggest that `famObj []` is terminal or a unit.
3. **The morphism classification** is the next essential step after the objects (#462). K3 for one input is its second part, after E7's literals, and it is pointwise (#452: pointwise is not natural).
4. **`FamHom`** abbreviates `TermCategory.Hom` over `ctxOfList` (E7). It is the ordinary family `Hom`, not `HomZero`: keep them distinct. The probe's statements in K3's list view keep their text through K3's accessors.
5. **From #454 and #457:** keep `IsNegPar` canonical, and Lemma S's one-star result apart from the two-ray normal form. If you use D2, use it as proved; do not generalise it.
6. **The header texts** (the addendum's §3, adjusted to the E15 decision): "`FamilyProducts`: stated with `FamHom`, which abbreviates `TermCategory.Hom` over `ctxOfList` (E7), and `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)`. The equivalence theorem is E12's `famF_isEquivalence`."
7. **Forward references.** Several existing texts say that K3 for families is in later PRs (E8–E10): E6's `ReusableComonoids` and `NoTerminal`, E7's `OneStarCut`, `TypedTerms`, `TypedArrows` and `UnaryComposites`, E11's `TermCategory`, and the blueprint. Update each to name your modules for what E8 provides (K3 for one input, the multi-link composite), and keep later PRs (E9, E10) for the rest. These are text-only edits. List them under "Changes to existing modules".
- **Suggested PR title:** "Add K3 for one input and the multi-link composite in R00", refined from the research headers.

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
- **The chain so far:** #461 (E4: `ReusableShape`, `ReusablePayloads`, `ReusableUniqueness`) is merged. #462 (E6: Fox's theorem, Theorem T and the reusable objects in R00, with `comonoidCategory`, `cobj_isReusable` and `negParObjBijection`) targets main; #463 (E7: K3 on the literals, the one-star composite and K3's term level, with `FamHom` as `TermCategory.Hom` over `ctxOfList`) is stacked on it.
  - **Read the user's reviews of every PR from #449 to #462, and of #463 if there is one** (`gh api repos/synthetic-research/transcendental-syntax/pulls/<n>/reviews`, and the PRs' issue comments, where the user posts some reviews). They set the standard for imports and headers. The rules below include their lessons.
- **The tables,** read-only, in /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/PP/:
  - `final-report.md`: the package. Read §§3–7 for your PR.
  - `addendum/addendum-report.md`: the amendments.
  - `addendum/rename-map-v2.tsv`: **the rename map.** It supersedes `rename-map-final.tsv`. Columns: pr, research_module, research_name, final_name, category, note, kind.
  - `addendum/api-reaudit.tsv`: which declarations stay public and why.
  - `addendum/discharges.tsv`: E8 has no rows there; E9's rows discharge `T₂` by your `wiredCut_multi`.
- **The user merges. Never merge.**

## Where you work
- **Your worktree, its base, the build cache and your baselines** are given above, under "Stacked on E7". Main is 22640951 (tree 3efeb88a), with waves 1–4 and E4; E6's branch targets it, and E7's is stacked on E6's.
- Copy the baselines into your notes folder. Do not use d2-reading's cache, which is stale.
- **The research sources** are read-only, under `Probe/`: /root/research-worktrees/transcendental-syntax/c3-r00-products (`research/c3-r00-products`, 408998d). E7's worktree (promo-unary-k3) is read-only too: copy its `.lake`, and run nothing in it, not even `ls` or `du`.
- **Repository conventions.** Read the module headers of neighbouring modules, `docs/module-roles.tsv`, the blueprint and its ledger, and `.github/` (the CI and its scripts), and follow them. Waves 2 and 3's modules (for example `NegParArrows`, `AdmissibleSeparation`, `TermCategory`), and E4's, E6's and E7's, are the nearest examples of role X ports.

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
- **Shared lists.** Your PR adds lines after E7's in the same lists (`docs/module-roles.tsv`, the aggregates, the blueprint and its ledger). The coordinator resolves any conflicts when E6 or E7 changes or merges.
- **If something cannot be ported cleanly,** stop and report it precisely: a dependency outside the plan, a clash, a statement that would need to change, or a gate that fails for a reason outside your PR.

## Gates (all must pass locally; GitHub Actions cannot start)
1. **The local CI.** Run `bash /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/pr1-tools/ci_local_I.sh <path>` through a symlink to your worktree inside your notes folder, so that the logs land there. All 7 steps must be ok: boundary, build (`--wfail`), bridge, imports, ledger, axioms and self-test.
2. **Statement hashes against E7's head** (your baselines), with `TypeHashes.lean` and `cmp_hash.py` from the same tools folder: 0 missing, 0 changed, and only your additions.
3. **Value hashes against E7's head.** Its existing declarations must be unchanged, except the edits your brief lists.
4. **The comparison with the research build, with PP's gate tools** (the cumulative gate's steps 5–7). The tools are in the scratchpad's target-P1/PP/gate/, with a README.
   - Copy them into your notes folder, and regenerate their inputs with `prepare.py` from the evidence's current `rename-map-v2.tsv`. Use E7's declared rows as E7's PR body lists them only if a row of yours needs them; add your own rows for `CHom`.
   - Run the research side for your PR's rows: on c3-r00-products with `--tree products --import @work/modules-products.txt`. Without those flags every row is reported missing. Then run the ported side on your worktree.
   - Compare: expect OK for every row, apart from the changes your PR declares in the tools' `declared.tsv` format.
   - Report the summary line.
5. **The assumption comparison (review 33).** For every ported theorem, its hypotheses must equal the research theorem's under the map: none added, removed or strengthened. The tool's binder signature covers this; also report a table.
6. **`#print axioms`** on your headline theorems: within {propext, Classical.choice, Quot.sound}, and equal to the research build's.
7. **No** `sorry`, `admit`, `native_decide` or new `axiom`.

## The PR
- **Commits.** Commit with `--cleanup=verbatim`, with no message line starting with '#' and no attribution lines.
- **Pushing.** Push your branch with an explicit refspec (`git push -u origin <branch>:<branch>`). Never force-push, and never touch main or another branch.
- **Open a PR with `--base promo/c3-unary-k3`** (stacked on #463). Its body starts "Part of #58 (C3). Stacked on #463, which is stacked on #462." and then gives:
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

