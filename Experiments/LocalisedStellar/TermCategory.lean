import TranscendentalSyntax.FreeTermLifts
import Experiments.LocalisedStellar.TestFrames

/-!
# R00's term category Fam_×(M): its canonical presentation

The canonical presentation of Fam_×(M): sorts `M`, families `Ctx`, homs `Hom`, and the stages
`ObC`, `ObCPlus`. K3's list-indexed view `FamHom` is defined in
`LocalisedStellar.TermCategoryLists` (E7), as an abbreviation of `TermCategory.Hom`.

The namespace is `TranscendentalSyntax.MLL.TermCategory`, beside the model's
`TranscendentalSyntax.MLL.LocalisedStellar`, whose `Hom` is another notion.

**The presentation.**
- *Terms.* The terms of the main library's vehicle signature `signature` (`ProofStructureVehicle`):
  the binary `dot` (written `t·u`), the constants `l = branchTerm .left` and
  `r = branchTerm .right`, the variable `x = X` (the variable `0`), and the model's index numerals
  `indexTerm i` (`LocalisedStellar.Core`: `indexTerm 0 = r` and
  `indexTerm (i + 1) = l·indexTerm i`). `OneVar b` is the set `T({x})`: `b` is plain and has no
  variable but `x`; ground terms are included.
- *Sorts and `M`.* A sort is a natural number. `M i i' t` (agent K's Lemma M, taken as the
  definition) holds when `t = x` and `i = i'`, or when `t = (indexTerm i')·b` with `OneVar b`: the
  terms from the sort `i` to the sort `i'`.
- *Composition is substitution.* `inst w t` replaces every variable of `t` by `w`; on `T({x})` it
  is `t[w/x]`.
- *Families and arrows.* A family (`Ctx`) is a length `len` with sorts `sort : Fin len → Nat`,
  possibly empty. An arrow `Hom Δ Γ` gives each output `k` of `Γ` the component `att k` of `Δ` that
  it comes from and a term `term k`, with `M (Δ.sort (att k)) (Γ.sort k) (term k)` (`typed`).
  `Hom.id` takes each output from its own component, with the term `x`; `Hom.comp g f` takes the
  output `k` of `g` from `f.att (g.att k)`, with the term `inst (f.term (g.att k)) (g.term k)`.
- *The stages.* `ObC Γ` is `0 < Γ.len`: the objects of Fam_×(M) are the nonempty families.
  `ObCPlus` holds of every family: the objects of C⁺, where the empty family is a formal terminal
  object. That the empty family receives exactly one arrow from each family and sends none to a
  nonempty one follows from the definition of `Hom`; it is not stated as a theorem.
- *Concatenation*, `Ctx.append Γ B` (written `Γ ⅋ B`), with the projections `fst Γ B` and
  `snd Γ B`, the pairing `pair f g` and `Hom.parId σ B` (`σ ⅋ B`). Agent K's Theorem F (by hand)
  makes it the product of Fam_×(M); its universal property is stated by `fst_pair`, `snd_pair` and
  `pair_fst_snd` (below).
- *Cones, pullbacks and carrability, relative to a class `Ob : Ctx → Prop` of stages.* A cone over
  `E →p Γ ←σ Δ` from a stage `D` (`Cone`) is a commuting square. A pullback cone
  (`Cone.IsPullback Ob`) is one through which every cone from a stage in `Ob` factors uniquely;
  `HasPullback Ob p σ` asks for one with its apex in `Ob`, and `Carrable Ob p` for one along every
  arrow into the codomain of `p` from a stage in `Ob`. These are pullbacks among the stages in `Ob`,
  not among all families, unless `Ob` holds of every family, as `ObCPlus` does.
- *The unused components* of `φ : Fin n → Fin m`: `unusedList φ`, the components that `φ` does not
  reach, in increasing order, with their positions (`unusedIndex`); `Ctx.unused E φ`, the family of
  those components of `E`, with the projection onto it, `Ctx.toUnused E φ`; and `withUnused φ`, `φ`
  followed by them.

**What is proved.**
- *Three facts about `M`* (agent F) *and two of agent E's.*
  - (M-a) `M_two_constants i i'`: `M i i'` contains the two distinct constants `(indexTerm i')·l`
    and `(indexTerm i')·(l·l)`.
  - (M-b) `M.ne_l_ll`: no element of `M i i'` is `l` or `l·l`.
  - (M-c) `inst_injective`: if `x` occurs in `t` (`Term.HasVar 0 t`), then `w ↦ inst w t` is
    injective. This is Lemma U(a), the main library's `FreeTermLifts.eq_of_subst_eq`.
  - `M.sort_unique`: an element of `M d e` and of `M d e'` gives `e = e'` (agent E's Lemma 1(a)).
  - `not_M_of_subterm_indexTerm`: no subterm of an index term lies in `M` (agent E's Lemma 1(d)).
- *Composition.* `M` is closed under it (`M.comp`), and the converse that F3.6 uses holds
  (`M.of_inst`): if `OneVar b`, `M d δ v` and `M d e (inst v b)`, then `M δ e b`. A ground element
  of `M i i'` lies in every `M j i'` (`M.of_ground`).
- *The category laws*, as Lean equalities of arrows: `Hom.comp_id`, `Hom.id_comp` and
  `Hom.comp_assoc`, with extensionality (`Hom.ext`, and pointwise `Hom.ext_iff'`). Isomorphisms
  (`Hom.IsIso`, an arrow with a two-sided inverse) compose (`Hom.IsIso.comp`, in
  `LocalisedStellar.TermCategoryData` from #468's S2 on), and an arrow with the term `x` everywhere
  and a bijective `att` is one (`Hom.isIso_of_bijective`).
- *Concatenation is a product* (`fst_pair`, `snd_pair`, `pair_fst_snd`): an arrow `Δ → Γ ⅋ B` is
  exactly the pairing of its two projections, for every family `Δ`; for nonempty families this is
  the binary product of Fam_×(M), and with an empty one it concerns C⁺. `snd`, `pair` and these
  three laws are added by the bridge's PR (E12), at the request of the review of #463 (P2), and
  `LocalisedStellar.TermCategoryBridge` compares K3's list projections with them.
- *The unused components.* `withUnused φ` is surjective, and injective when `φ` is
  (`withUnused_surjective`, `withUnused_injective`).

**The hypotheses**, exactly. Beyond the sorts, terms, families, arrows and functions that each
statement names, the theorems assume:
- `ground_dot`: `Term.Ground t` and `Term.Ground u`; `inst_of_ground`: `Term.Ground t`;
  `oneVar_of_ground`: `PlainTerm b` and `Term.Ground b`;
- `subterm_branchTerm`, `subterm_dot`, `subterm_indexTerm`, `subterm_ll` and
  `not_M_of_subterm_indexTerm`: that `s` is a subterm (`FreeTermLifts.Subterm`) of, in turn,
  `branchTerm b`, `dot t u`, `indexTerm n`, `l·l` and `indexTerm n`;
- `plainTerm_of_dot`: `PlainTerm (dot t u)`; `eq_dot_of_subst_eq_dot`: `b.subst θ = dot t u`;
- `oneVar_dot`: `OneVar t` and `OneVar u`; `OneVar.of_dot`: `OneVar (dot t u)`; `OneVar.inst_X`:
  `OneVar b`; `oneVar_inst`: `OneVar w` and `OneVar b`; `M_dot`: `OneVar b`;
- `M.oneVar` and `M.ne_l_ll`: `M i i' t`; `M.comp`: `M i i' w` and `M i' i'' t`; `M.of_ground`:
  `M i i' t` and `Term.Ground t`; `M.sort_unique`: `M d e t` and `M d e' t`; `inst_injective`:
  `Term.HasVar 0 t`; `M.of_inst`: `OneVar b`, `M d δ v` and `M d e (inst v b)`;
- `Hom.ext`: `f.att = g.att` and `f.term = g.term`; `Hom.isIso_of_bijective`: `∀ k, f.term k = X`,
  and `f.att` injective and surjective;
- `funext_addCases`: agreement on every `Fin.castAdd n i` and on every `Fin.natAdd m j`;
  `getElem_unusedIndex`: `∀ k, φ k ≠ j` (also the definition `unusedIndex`'s);
  `unusedIndex_getElem`: `∀ k, φ k ≠ (unusedList φ)[i]`; `withUnused_injective`: `φ` injective;
- the others: nothing.

No `hMGU`.

**Source contract** (the promotion package's §5 for this group). Terms, families and arrows only: no
constellation, no execution and no `hMGU`. Fam_×(M) is the term level of the regime R00 of the
localised stellar model ((V0) in #58, C3). K3 identifies it, on nonempty families, with the comonoid
morphisms between negative `⅋`-products in R00's `C`: on the literals in
`LocalisedStellar.UnaryComposites` (E7), for one input in `LocalisedStellar.FamilyProducts` (E8),
and for several inputs in `LocalisedStellar.Decomposition` and `LocalisedStellar.FamilyFunctor`
(E9), with the explicit representative in `LocalisedStellar.ExplicitRepresentative` (E10), with
`hMGU`, on the library's ray-injective execution (ES2022 Def 2.27 read through ES2020 Def 18 and
thesis §49.16, with ES2022's correctness); the bridge, `LocalisedStellar.TermCategoryBridge` (E12),
carries its results to `C`.
R00 is intrinsic polarity, the one-class pole, H3 and static saturation, under the hypotheses H1–H4
of `LocalisedStellar.Core`'s header. Like the rest of the model, this is an experimental alternative
in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction
in the main library. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus without
qualification.

**What is not claimed.**
- Anything about constellations, execution or R00's `C`: that `M` types the comonoid morphisms
  (K3) is `LocalisedStellar.UnaryComposites`' (E7) on the literals,
  `LocalisedStellar.FamilyProducts`' (E8) for one input and `LocalisedStellar.FamilyFunctor`'s
  (E9) for several inputs, with the explicit representative
  `LocalisedStellar.ExplicitRepresentative`'s (E10), and that results here hold in `C` is
  `LocalisedStellar.TermCategoryBridge`'s (E12).
- That `M` is more than its definition: agent K's Lemma M is taken as the definition here, and its
  stellar characterisation, the membership and admissibility of K3's arrows, is in
  `LocalisedStellar.TypedArrows` (E7).
- The terminal object of C⁺, as a theorem (above).
- Pullbacks among all families. The cones, pullbacks and carrability here are relative to a class
  of stages, and they are the term level's own predicates, stated on `Hom` directly. Field for field
  they are `LocalisedStellar.CategoryData`'s (`LocalisedStellar.CarrableTransfer`) read in this
  category, but no adapter between the two is stated here: `LocalisedStellar.TermCategoryData`
  relates them (`TermCategoryBridge.termCat` and its bridges, which were
  `LocalisedStellar.TermCategoryBridge`'s, E12, until #468's S2), as the review of #453 asks.
- A category with families, or comprehension: nothing here defines either.
- A result of the sources: this is new mathematics from #58's research.

**The public surface** (review 33): all 89 declarations, 84 of the 85 that the promotion's map keeps
and the five that the bridge's PR (E12) adds; none is private. The 85th, `Hom.IsIso.comp`, is
`LocalisedStellar.TermCategoryData`'s from #468's S2 on, under its name. With the fields of the
structures `Ctx` (`len`, `sort`), `Hom` (`att`, `term`, `typed`) and `Cone` (`fst`, `snd`, `comm`):
- the definitions: `M`, `OneVar`, `inst`, `Ctx`, `ObC`, `ObCPlus`, `single`, `Hom`, `Hom.id`,
  `Hom.comp`, `Hom.IsIso`, `Ctx.append`, `fst`, `snd`, `pair`, `Hom.parId`, `Cone`,
  `Cone.IsPullback`, `HasPullback`, `Carrable`, `unusedList`, `unusedIndex`, `Ctx.unused`,
  `Ctx.toUnused` and `withUnused`;
- the terms: `dot_ne_var`, `branchTerm_ne_var`, `dot_ne_branchTerm`, `branchTerm_left_ne_right`,
  `indexTerm_ne_left`, `hasVar_dot`, `ground_branchTerm`, `ground_dot`, `inst_X`, `inst_dot`,
  `inst_indexTerm`, `inst_branchTerm`, `inst_inst`, `inst_of_ground`, `subtermAt_branchTerm_cons`,
  `subterm_branchTerm`, `subterm_dot`, `subterm_indexTerm`, `subterm_ll`, `plainTerm_of_dot` and
  `eq_dot_of_subst_eq_dot`;
- `T({x})` and `M`: `oneVar_X`, `oneVar_of_ground`, `oneVar_branchTerm`, `oneVar_indexTerm`,
  `oneVar_dot`, `OneVar.of_dot`, `OneVar.inst_X`, `oneVar_inst`, `M_X`, `M_dot`, `M_X_iff`,
  `M.oneVar`, `M.comp`, `M.of_ground`, `M.sort_unique`, `M_two_constants`, `M.ne_l_ll`,
  `inst_injective`, `not_M_of_subterm_indexTerm` and `M.of_inst`;
- the category: `Hom.ext`, `Hom.ext_iff'`, `Hom.comp_att`, `Hom.comp_term`, `Hom.id_att`,
  `Hom.id_term`, `Hom.comp_id`, `Hom.id_comp`, `Hom.comp_assoc`, `Hom.isIso_of_bijective`,
  `funext_addCases`, `Ctx.append_sort_castAdd`, `Ctx.append_sort_natAdd`, `fst_pair`, `snd_pair`
  and `pair_fst_snd`;
- the unused components: `mem_unusedList`, `nodup_unusedList`, `unused_getElem`,
  `getElem_unusedIndex`, `unusedIndex_getElem`, `withUnused_injective` and `withUnused_surjective`.

`Hom.ext_iff'` is kept by the promotion's re-audit of the public API, as `Hom`'s pointwise
extensionality.

**Its place.** An experimental alternative (role X), in `Experiments`, beside the model, whose index
numerals it uses; review 32 placed R00's term category there. F3.4 is in
`LocalisedStellar.TermCategoryCarrable`, and the formal empty object, F3.6–F3.8 and the encoding of
arrows by term tuples are in `LocalisedStellar.TermCategoryZero`. From #468's S2 on, its reading as
`LocalisedStellar.CategoryData` is `LocalisedStellar.TermCategoryData`, above it, so that this
module, the owner of the canonical syntax, does not import the transfer machinery
(`LocalisedStellar.CarrableTransfer`).

**The records** (#58). Agent K stated Lemma M and K3 by hand (issuecomment-7224838632, §2). Agents
F and E gave (M-a)–(M-c) and the two lemmas above in their B3 reports, whose records are
issuecomment-7225925637 and issuecomment-7225524588. Review 29 asked for Fam_×(M) in Lean
(issuecomment-7226312781), and agent L4 built it, on `research/c3-free-term-lifts` at 34de672
(issuecomment-7227228119). Review 32
(issuecomment-7235747978) decided to promote it; agent PP's package (issuecomment-7236523004),
review 33 (issuecomment-7236752909) and PP's addendum (issuecomment-7237456343, §3: this
presentation is canonical) set its names, contract and public surface, and issuecomment-7238176614
made `FamHom` an abbreviation from E7 on.

**Changes from the research proofs.** The source is the probe `Probe/FamM.lean` of branch
`research/c3-r00-products` at 408998d (blob 5aea183, as last changed on
`research/c3-free-term-lifts` at 34de672). Of its 89 declarations, 85 are here, with statements and
proofs unchanged but for the following.
- *The namespace* is `MLL.TermCategory`, for the probe's `MLL.ProbeFamM`. No other name changes.
- *Two copies are dropped*, for the library's declarations. `ground_indexTerm` is the model's
  `LocalisedStellar.ground_indexTerm` (`LocalisedStellar.TestFrames`), the same statement once
  `Ground` is `Term.Ground`. `hasVar_iff_main`, which said that the probe's occurrence was the
  library's, is `Iff.rfl` now that the occurrence is `Term.HasVar`. Two `rfl` facts that nothing
  used, `arity_dot` and `arity_branchTerm`, are not promoted.
- *G2's vocabulary*, as in `FreeTermLifts` (#452). The probe's `FreeTermLifts.HasVar` and
  `FreeTermLifts.Ground` (with `Ground t := ∀ x, ¬ HasVar x t`) are the library's `Term.HasVar`,
  with the same arguments, and `Term.Ground`, which is structural and equivalent
  (`Term.ground_iff_forall_not_hasVar`). Seven statements change by this: `Term.Ground` in
  `ground_branchTerm`, `ground_dot`, `inst_of_ground`, `oneVar_of_ground` and `M.of_ground`, and
  `Term.HasVar` in `hasVar_dot` and `inst_injective`; and so does the value of `OneVar`. In five
  proofs (`ground_branchTerm`, `ground_dot`, `oneVar_of_ground`, `M.of_ground` and `M.of_inst`),
  the probe's use of `Ground`'s definition goes through `Term.ground_iff_forall_not_hasVar`; and the
  probe's `subst_subst` and `subst_of_ground` are `SourceDualDescent.subst_subst` and
  `Term.subst_of_ground`.
- *Docstrings.* The module header is new. `Ctx.append`'s docstring names its universal property.
- *Not from the probe*: `snd`, `pair`, `fst_pair`, `snd_pair` and `pair_fst_snd`, added by the
  bridge's PR (E12) at TermCategory's owner, as the review of #463 (P2) asks for the operations
  that TermCategory lacked, rather than another category.

**Changes in #468's S2** (the plan of #468's section 2, issuecomment-7278319056, S2, approved with
its constraints in issuecomment-7285254931). One declaration moves out; nothing else changes, the
imports included.
- *`Hom.IsIso.comp` moves* to `LocalisedStellar.TermCategoryData`, under its name and with its
  statement unchanged. There it is `CategoryData.IsIso.comp` read in `TermCategoryBridge.termCat`,
  whose `IsIso` is `Hom.IsIso` by definition; its proof here is deleted. Nothing in this module
  used it, and its one user, F3.4's `carrable_iff_projection`, is in
  `LocalisedStellar.TermCategoryCarrable`, which imports that module. So, of the probe's 89
  declarations, 84 are here.
- *Why there*: the plan's choice 2, as approved. `termCat` is in a thin module above this one, so
  that this module, the owner of the canonical syntax, does not import
  `LocalisedStellar.CarrableTransfer`, and `Hom.IsIso.comp` can be `CategoryData`'s only where
  `termCat` is.
- *An import-level change of API* (recorded in #468's S3, as the review of #473 asks, its P2). The
  move keeps the lemma's name and statement, but not the module that provides it: a client that
  imports only `LocalisedStellar.TermCategory` no longer gets `TermCategory.Hom.IsIso.comp`, and
  must import `LocalisedStellar.TermCategoryData`, or a module above it. The layering is kept, so
  the change is recorded, not reversed.
- *The header*: the public surface (89 declarations), the hypotheses, the paragraphs on
  isomorphisms and on `CategoryData`, and its place.

**Imports.** `TranscendentalSyntax.FreeTermLifts`, for Lemma U's positions and substitution lemmas
(`FreeTermLifts.Subterm`, `subtermAt`, `subtermAt_nil`, `subtermAt_app_cons`, `eq_of_subst_eq`,
`hasVar_subst`, `subst_eq_self`, `subterm_subst_of_hasVar`); its imports bring the owners of
`Term.HasVar`, `Term.Ground`, `Term.ground_iff_forall_not_hasVar` and `Term.subst_of_ground`
(`TermVariables`) and of `SourceDualDescent.subst_subst` (`RayDuality`).
`Experiments.LocalisedStellar.TestFrames`, for `LocalisedStellar.ground_indexTerm`; its imports
bring `LocalisedStellar.Core` (`indexTerm`, `indexTerm_injective`, `subst_indexTerm`,
`plainTerm_indexTerm`) and the main library's vehicle terms (`signature`, `dot`, `branchTerm`, `X`,
`dot_inj`, `subst_dot`, `plainTerm_dot`, `PlainTerm`). `TestFrames` adds only itself to the import
closure, since `Core` and `TermVariables`, its imports, are needed anyway.
-/

namespace TranscendentalSyntax.MLL.TermCategory

open SourceStellar
open LocalisedStellar (indexTerm indexTerm_injective subst_indexTerm plainTerm_indexTerm
  ground_indexTerm)
open SourceStellar.FreeTermLifts (Subterm subtermAt subtermAt_app_cons subtermAt_nil
  eq_of_subst_eq hasVar_subst subst_eq_self subterm_subst_of_hasVar)

/-! ## Terms -/

section Terms

theorem dot_ne_var (t u : Term signature) (y : Nat) : dot t u ≠ .var y := by
  intro h
  cases h

theorem branchTerm_ne_var (b : Branch) (y : Nat) : branchTerm b ≠ .var y := by
  cases b <;> (intro h; cases h)

theorem dot_ne_branchTerm (t u : Term signature) (b : Branch) : dot t u ≠ branchTerm b := by
  intro h
  cases b <;> (unfold dot branchTerm at h; injection h with hh; injection hh with hf; omega)

theorem branchTerm_left_ne_right : branchTerm .left ≠ branchTerm .right := by
  intro h
  unfold branchTerm at h
  injection h with hh
  injection hh with hf
  omega

/-- **No index term is `l`.** -/
theorem indexTerm_ne_left : ∀ n, indexTerm n ≠ branchTerm .left
  | 0 => fun h => branchTerm_left_ne_right h.symm
  | _ + 1 => dot_ne_branchTerm _ _ _

/-- **The variables of `t · u`** are those of `t` and of `u`. -/
theorem hasVar_dot {y : Nat} {t u : Term signature} :
    Term.HasVar y (dot t u) ↔ Term.HasVar y t ∨ Term.HasVar y u := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · exact .inl (by simpa [h0] using hi)
    · exact .inr (by simpa [h0] using hi)
  · rintro (h | h)
    · exact ⟨⟨0, by decide⟩, by simpa using h⟩
    · exact ⟨⟨1, by decide⟩, by simpa using h⟩

theorem ground_branchTerm (b : Branch) : Term.Ground (branchTerm b) := by
  refine Term.ground_iff_forall_not_hasVar.mpr fun x h => ?_
  cases b
  · exact (show ∃ i : Fin 0, Term.HasVar x (Fin.elim0 i : Term signature) from h).elim
      fun i _ => i.elim0
  · exact (show ∃ i : Fin 0, Term.HasVar x (Fin.elim0 i : Term signature) from h).elim
      fun i _ => i.elim0

theorem ground_dot {t u : Term signature} (ht : Term.Ground t) (hu : Term.Ground u) :
    Term.Ground (dot t u) :=
  Term.ground_iff_forall_not_hasVar.mpr fun x h =>
    (hasVar_dot.mp h).elim (Term.ground_iff_forall_not_hasVar.mp ht x)
      (Term.ground_iff_forall_not_hasVar.mp hu x)

/-- **`t[w/x]`**: every variable of `t` replaced by `w`. On `T({x})`, and so on `M`, this is the
substitution of `w` for `x`. Composition in `Fam_×(M)` is `inst`. -/
def inst (w t : Term signature) : Term signature :=
  t.subst fun _ => w

@[simp] theorem inst_X (w : Term signature) : inst w X = w := rfl

@[simp] theorem inst_dot (w t u : Term signature) : inst w (dot t u) = dot (inst w t) (inst w u) :=
  subst_dot _ t u

@[simp] theorem inst_indexTerm (w : Term signature) (n : Nat) : inst w (indexTerm n) = indexTerm n :=
  subst_indexTerm _ n

@[simp] theorem inst_branchTerm (w : Term signature) (b : Branch) :
    inst w (branchTerm b) = branchTerm b :=
  subst_branchTerm _ b

/-- **Composition is associative.** -/
theorem inst_inst (w v t : Term signature) : inst w (inst v t) = inst (inst w v) t :=
  SourceDualDescent.subst_subst _ _ t

theorem inst_of_ground {t : Term signature} (h : Term.Ground t) (w : Term signature) :
    inst w t = t :=
  Term.subst_of_ground h _

theorem subtermAt_branchTerm_cons (b : Branch) (i : Nat) (π : List Nat) :
    subtermAt (branchTerm b) (i :: π) = none := by
  cases b <;> exact dite_eq_right fun h => absurd h (Nat.not_lt_zero i)

/-- **The subterms of `l` and `r`**: themselves. -/
theorem subterm_branchTerm {s : Term signature} {b : Branch} (h : Subterm s (branchTerm b)) :
    s = branchTerm b := by
  obtain ⟨π, hπ⟩ := h
  cases π with
  | nil => exact (Option.some.inj ((subtermAt_nil _).symm.trans hπ)).symm
  | cons i π =>
      rw [subtermAt_branchTerm_cons] at hπ
      cases hπ

/-- **The subterms of `t · u`**: itself, and those of `t` and of `u`. -/
theorem subterm_dot {s t u : Term signature} (h : Subterm s (dot t u)) :
    s = dot t u ∨ Subterm s t ∨ Subterm s u := by
  obtain ⟨π, hπ⟩ := h
  cases π with
  | nil => exact .inl (Option.some.inj ((subtermAt_nil _).symm.trans hπ)).symm
  | cons i π =>
      rw [dot, subtermAt_app_cons] at hπ
      by_cases hi : i < (Head.plain 1 : Head signature).arity
      · rw [dite_eq_left hi] at hπ
        by_cases h0 : i = 0
        · simp only [h0, ↓reduceIte] at hπ
          exact .inr (.inl ⟨π, hπ⟩)
        · simp only [h0, ↓reduceIte] at hπ
          exact .inr (.inr ⟨π, hπ⟩)
      · rw [dite_eq_right hi] at hπ
        cases hπ

/-- **The subterms of an index term** are `l` and index terms. -/
theorem subterm_indexTerm {s : Term signature} :
    ∀ {n : Nat}, Subterm s (indexTerm n) → s = branchTerm .left ∨ ∃ m, s = indexTerm m
  | 0, h => .inr ⟨0, subterm_branchTerm h⟩
  | n + 1, h =>
      match subterm_dot h with
      | .inl h => .inr ⟨n + 1, h⟩
      | .inr (.inl h) => .inl (subterm_branchTerm h)
      | .inr (.inr h) => subterm_indexTerm h

/-- **The subterms of `l · l`**: itself and `l`. -/
theorem subterm_ll {s : Term signature} (h : Subterm s (dot (branchTerm .left) (branchTerm .left))) :
    s = dot (branchTerm .left) (branchTerm .left) ∨ s = branchTerm .left := by
  rcases subterm_dot h with h | h | h
  · exact .inl h
  · exact .inr (subterm_branchTerm h)
  · exact .inr (subterm_branchTerm h)

theorem plainTerm_of_dot {t u : Term signature} (h : PlainTerm (dot t u)) :
    PlainTerm t ∧ PlainTerm u := by
  unfold dot at h
  cases h with
  | app f args hargs =>
      exact ⟨by simpa using hargs ⟨0, by decide⟩, by simpa using hargs ⟨1, by decide⟩⟩

/-- **A term whose substitution is a `·`** is a variable, or a `·` of terms substituted into the
two factors. -/
theorem eq_dot_of_subst_eq_dot {θ : Nat → Term signature} {b t u : Term signature}
    (h : b.subst θ = dot t u) :
    (∃ y, b = .var y) ∨ ∃ t' u', b = dot t' u' ∧ t'.subst θ = t ∧ u'.subst θ = u := by
  cases b with
  | var y => exact .inl ⟨y, rfl⟩
  | app head args =>
      refine .inr ?_
      change Term.app head (fun i => (args i).subst θ) = dot t u at h
      unfold dot at h
      injection h with hhead hargs
      subst hhead
      have hargs := eq_of_heq hargs
      refine ⟨args ⟨0, by decide⟩, args ⟨1, by decide⟩, ?_, ?_, ?_⟩
      · unfold dot
        refine congrArg (Term.app (.plain 1)) (funext fun i => ?_)
        have hi : i.val < 2 := i.isLt
        by_cases h0 : i.val = 0
        · rw [ite_eq_left h0]
          exact congrArg args (Fin.ext h0)
        · rw [ite_eq_right h0]
          exact congrArg args (Fin.ext (by simp only; omega))
      · simpa using congrFun hargs ⟨0, by decide⟩
      · simpa using congrFun hargs ⟨1, by decide⟩

end Terms

/-! ## `T({x})` and `M` -/

section TypedTerms

/-- **`T({x})`**: plain, and no variable other than `x` (the variable `0`). Ground terms are
included. -/
def OneVar (b : Term signature) : Prop :=
  PlainTerm b ∧ ∀ y, Term.HasVar y b → y = 0

theorem oneVar_X : OneVar X :=
  ⟨.var 0, fun _ h => h.symm⟩

theorem oneVar_of_ground {b : Term signature} (hp : PlainTerm b) (hg : Term.Ground b) :
    OneVar b :=
  ⟨hp, fun y h => absurd h (Term.ground_iff_forall_not_hasVar.mp hg y)⟩

theorem oneVar_branchTerm (b : Branch) : OneVar (branchTerm b) :=
  oneVar_of_ground (plainTerm_branchTerm b) (ground_branchTerm b)

theorem oneVar_indexTerm (n : Nat) : OneVar (indexTerm n) :=
  oneVar_of_ground (plainTerm_indexTerm n) (ground_indexTerm n)

theorem oneVar_dot {t u : Term signature} (ht : OneVar t) (hu : OneVar u) : OneVar (dot t u) :=
  ⟨plainTerm_dot ht.1 hu.1, fun y h => (hasVar_dot.mp h).elim (ht.2 y) (hu.2 y)⟩

theorem OneVar.of_dot {t u : Term signature} (h : OneVar (dot t u)) : OneVar t ∧ OneVar u :=
  ⟨⟨(plainTerm_of_dot h.1).1, fun y hy => h.2 y (hasVar_dot.mpr (.inl hy))⟩,
    ⟨(plainTerm_of_dot h.1).2, fun y hy => h.2 y (hasVar_dot.mpr (.inr hy))⟩⟩

/-- **`x` is a right unit for substitution on `T({x})`.** -/
theorem OneVar.inst_X {b : Term signature} (h : OneVar b) : inst X b = b :=
  subst_eq_self fun y hy => by rw [h.2 y hy]; rfl

theorem oneVar_inst {w b : Term signature} (hw : OneVar w) (hb : OneVar b) : OneVar (inst w b) :=
  ⟨PlainTerm.subst_closed hb.1 _ fun _ => hw.1, fun y hy => by
    obtain ⟨_, -, h⟩ := hasVar_subst.mp hy
    exact hw.2 y h⟩

/-- **`M(i, i′)`, the typed unary terms** (agent K's Lemma M): `x` when `i = i′`, and every
`(indexTerm i′)·b` with `b` in `T({x})`. -/
def M (i i' : Nat) (t : Term signature) : Prop :=
  (i = i' ∧ t = X) ∨ ∃ b, OneVar b ∧ t = dot (indexTerm i') b

theorem M_X (i : Nat) : M i i X :=
  .inl ⟨rfl, rfl⟩

theorem M_dot (i i' : Nat) {b : Term signature} (hb : OneVar b) : M i i' (dot (indexTerm i') b) :=
  .inr ⟨b, hb, rfl⟩

/-- **`x ∈ M(i, i′)` exactly when `i = i′`.** -/
theorem M_X_iff {i i' : Nat} : M i i' X ↔ i = i' := by
  constructor
  · rintro (⟨h, -⟩ | ⟨b, -, h⟩)
    · exact h
    · exact absurd h.symm (dot_ne_var _ _ 0)
  · rintro rfl
    exact M_X i

theorem M.oneVar {i i' : Nat} {t : Term signature} (h : M i i' t) : OneVar t := by
  rcases h with ⟨-, rfl⟩ | ⟨b, hb, rfl⟩
  · exact oneVar_X
  · exact oneVar_dot (oneVar_indexTerm i') hb

/-- **`M` is closed under composition.** -/
theorem M.comp {i i' i'' : Nat} {w t : Term signature} (hw : M i i' w) (ht : M i' i'' t) :
    M i i'' (inst w t) := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨b, hb, rfl⟩
  · exact hw
  · rw [inst_dot, inst_indexTerm]
    exact M_dot i i'' (oneVar_inst hw.oneVar hb)

/-- **A ground element of `M(i, i′)` lies in every `M(j, i′)`.** -/
theorem M.of_ground {i i' : Nat} {t : Term signature} (h : M i i' t) (hg : Term.Ground t)
    (j : Nat) : M j i' t := by
  rcases h with ⟨-, rfl⟩ | ⟨b, hb, rfl⟩
  · exact absurd rfl (Term.ground_iff_forall_not_hasVar.mp hg 0)
  · exact M_dot j i' hb

/-- **An element of `M(e, i)` determines `i`** (agent E's Lemma 1(a)). -/
theorem M.sort_unique {d e e' : Nat} {t : Term signature} (h : M d e t) (h' : M d e' t) : e = e' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨b, -, rfl⟩
  · exact M_X_iff.mp h'
  · rcases h' with ⟨-, h'⟩ | ⟨b', -, h'⟩
    · exact absurd h' (dot_ne_var _ _ 0)
    · exact indexTerm_injective (dot_inj h').1

/-- **(M-a)**: every `M(i, i′)` contains the two distinct constants `(indexTerm i′)·l` and
`(indexTerm i′)·(l·l)`. -/
theorem M_two_constants (i i' : Nat) :
    M i i' (dot (indexTerm i') (branchTerm .left)) ∧
      M i i' (dot (indexTerm i') (dot (branchTerm .left) (branchTerm .left))) ∧
      dot (indexTerm i') (branchTerm .left) ≠
        dot (indexTerm i') (dot (branchTerm .left) (branchTerm .left)) :=
  ⟨M_dot i i' (oneVar_branchTerm .left),
    M_dot i i' (oneVar_dot (oneVar_branchTerm .left) (oneVar_branchTerm .left)),
    fun h => dot_ne_branchTerm _ _ .left (dot_inj h).2.symm⟩

/-- **(M-b)**: no element of `M` is `l` or `l·l`: an element is `x` or has the form
`(indexTerm i′)·b`, and `indexTerm i′` is never `l`. -/
theorem M.ne_l_ll {i i' : Nat} {t : Term signature} (h : M i i' t) :
    t ≠ branchTerm .left ∧ t ≠ dot (branchTerm .left) (branchTerm .left) := by
  rcases h with ⟨-, rfl⟩ | ⟨b, -, rfl⟩
  · exact ⟨fun h => branchTerm_ne_var .left 0 h.symm, fun h => dot_ne_var _ _ 0 h.symm⟩
  · exact ⟨dot_ne_branchTerm _ _ .left, fun h => indexTerm_ne_left i' (dot_inj h).1⟩

/-- **(M-c)**: if `t` contains `x`, then `w ↦ t[w/x]` is injective. This is Lemma U(a). -/
theorem inst_injective {t : Term signature} (ht : Term.HasVar 0 t) :
    Function.Injective fun w => inst w t :=
  fun _ _ h => eq_of_subst_eq (θ := fun _ => _) (θ' := fun _ => _) ht h

/-- **No subterm of an index term lies in `M`** (agent E's Lemma 1(d)). -/
theorem not_M_of_subterm_indexTerm {s : Term signature} {n d δ : Nat}
    (h : Subterm s (indexTerm n)) : ¬ M d δ s := by
  intro hs
  rcases subterm_indexTerm h with rfl | ⟨m, rfl⟩
  · exact hs.ne_l_ll.1 rfl
  · rcases hs with ⟨-, h⟩ | ⟨b, -, h⟩
    · cases m with
      | zero => exact branchTerm_ne_var .right 0 h
      | succ m => exact dot_ne_var _ _ 0 h
    · cases m with
      | zero => exact dot_ne_branchTerm _ _ .right h.symm
      | succ m => exact indexTerm_ne_left δ (dot_inj h).1.symm

/-- **The reverse of composition**: if `b ∈ T({x})`, `v ∈ M(d, δ)` and `b[v/x] ∈ M(d, e)`, then
`b ∈ M(δ, e)`. -/
theorem M.of_inst {b v : Term signature} {d δ e : Nat} (hb : OneVar b) (hv : M d δ v)
    (h : M d e (inst v b)) : M δ e b := by
  rcases h with ⟨rfl, h⟩ | ⟨b'', -, h⟩
  · -- `b[v/x] = x`, so `b` is a variable, which is `x`, and `v = x`.
    cases b with
    | var y =>
        have hy : y = 0 := hb.2 y rfl
        subst hy
        change v = X at h
        subst h
        exact M_X_iff.mpr (M_X_iff.mp hv).symm
    | app head args =>
        exact absurd h (by intro h; cases h)
  · rcases eq_dot_of_subst_eq_dot h with ⟨y, rfl⟩ | ⟨t', u', rfl, ht', -⟩
    · -- `b = x` and `v = (indexTerm e)·b''`, so `δ = e`.
      have hy : y = 0 := hb.2 y rfl
      subst hy
      change v = _ at h
      subst h
      exact M_X_iff.mpr (hv.sort_unique (M_dot d e (hv.oneVar.of_dot.2)))
    · by_cases hg : Term.Ground t'
      · rw [Term.subst_of_ground hg] at ht'
        subst ht'
        exact M_dot δ e hb.of_dot.2
      · -- `t'` has a variable, so `v` is a subterm of `t'[v/x] = indexTerm e`.
        rw [Term.ground_iff_forall_not_hasVar] at hg
        obtain ⟨y, hy⟩ := Classical.not_forall.mp hg
        have hs := subterm_subst_of_hasVar (fun _ => v) (Classical.not_not.mp hy)
        rw [ht'] at hs
        exact absurd hv (not_M_of_subterm_indexTerm hs)

end TypedTerms

/-! ## The category `Fam_×(M)` -/

section Category

/-- **A family of sorts** `(δ_j)_{j < len}`, possibly empty. -/
structure Ctx where
  len : Nat
  sort : Fin len → Nat

/-- **The objects of `Fam_×(M)`**: the nonempty families. -/
def ObC (Γ : Ctx) : Prop :=
  0 < Γ.len

/-- **The objects of `C⁺`**: all families. The empty one is the formal terminal object `1`: it
receives exactly one arrow from each family, and sends none to a nonempty one. -/
def ObCPlus (_ : Ctx) : Prop :=
  True

/-- **`Y_i`**: the family with one component, of sort `i`. -/
abbrev single (i : Nat) : Ctx :=
  ⟨1, fun _ => i⟩

/-- **An arrow** `(δ_j)_{j<m} → (γ_k)_{k<n}`: for each output `k`, the component `att k` of the
source it comes from, and a term `term k ∈ M(δ_{att k}, γ_k)`. -/
structure Hom (Δ Γ : Ctx) where
  att : Fin Γ.len → Fin Δ.len
  term : Fin Γ.len → Term signature
  typed : ∀ k, M (Δ.sort (att k)) (Γ.sort k) (term k)

namespace Hom

variable {C D E Γ Δ : Ctx}

theorem ext {f g : Hom Δ Γ} (h₁ : f.att = g.att) (h₂ : f.term = g.term) : f = g := by
  cases f
  cases g
  cases h₁
  cases h₂
  rfl

theorem ext_iff' {f g : Hom Δ Γ} :
    f = g ↔ (∀ k, f.att k = g.att k) ∧ ∀ k, f.term k = g.term k :=
  ⟨fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩, fun ⟨h₁, h₂⟩ => ext (funext h₁) (funext h₂)⟩

/-- **The identity**: each output comes from its own component, with the term `x`. -/
def id (Γ : Ctx) : Hom Γ Γ where
  att k := k
  term _ := X
  typed _ := M_X _

/-- **Composition is substitution**: `g ∘ f` takes output `k` of `g` from the component of `f`'s
output `g.att k`, with the term `(g.term k)[f.term (g.att k)/x]`. -/
def comp (g : Hom E Γ) (f : Hom Δ E) : Hom Δ Γ where
  att k := f.att (g.att k)
  term k := inst (f.term (g.att k)) (g.term k)
  typed k := (f.typed (g.att k)).comp (g.typed k)

@[simp] theorem comp_att (g : Hom E Γ) (f : Hom Δ E) (k : Fin Γ.len) :
    (g.comp f).att k = f.att (g.att k) := rfl

@[simp] theorem comp_term (g : Hom E Γ) (f : Hom Δ E) (k : Fin Γ.len) :
    (g.comp f).term k = inst (f.term (g.att k)) (g.term k) := rfl

@[simp] theorem id_att (Γ : Ctx) (k : Fin Γ.len) : (Hom.id Γ).att k = k := rfl

@[simp] theorem id_term (Γ : Ctx) (k : Fin Γ.len) : (Hom.id Γ).term k = X := rfl

theorem comp_id (g : Hom E Γ) : g.comp (Hom.id E) = g :=
  ext rfl (funext fun k => (g.typed k).oneVar.inst_X)

theorem id_comp (f : Hom Δ Γ) : (Hom.id Γ).comp f = f :=
  ext rfl rfl

theorem comp_assoc (h : Hom E Γ) (g : Hom D E) (f : Hom C D) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext rfl (funext fun _ => inst_inst _ _ _)

/-- **An isomorphism.** -/
def IsIso (f : Hom Δ Γ) : Prop :=
  ∃ g : Hom Γ Δ, f.comp g = Hom.id Γ ∧ g.comp f = Hom.id Δ

/-- **An arrow with the term `x` everywhere and a bijective `att` is an isomorphism**: a
permutation of components. -/
theorem isIso_of_bijective (f : Hom Δ Γ) (hX : ∀ k, f.term k = X)
    (hi : Function.Injective f.att) (hs : Function.Surjective f.att) : f.IsIso := by
  have hsort : ∀ k, Δ.sort (f.att k) = Γ.sort k := fun k => by
    have := f.typed k
    rw [hX k] at this
    exact M_X_iff.mp this
  refine ⟨⟨fun j => Classical.choose (hs j), fun _ => X, fun j => M_X_iff.mpr ?_⟩, ?_, ?_⟩
  · rw [← hsort, Classical.choose_spec (hs j)]
  · refine ext (funext fun k => hi (Classical.choose_spec (hs (f.att k)))) (funext fun k => ?_)
    rw [comp_term, hX k]
    rfl
  · refine ext (funext fun j => Classical.choose_spec (hs j)) (funext fun j => ?_)
    rw [comp_term]
    exact hX _

end Hom

/-- Functions on `Fin (m + n)` agree when they agree on both summands. -/
theorem funext_addCases {m n : Nat} {α : Type} {f g : Fin (m + n) → α}
    (h₁ : ∀ i, f (Fin.castAdd n i) = g (Fin.castAdd n i))
    (h₂ : ∀ j, f (Fin.natAdd m j) = g (Fin.natAdd m j)) : f = g :=
  funext fun i => by
    induction i using Fin.addCases with
    | left i => exact h₁ i
    | right j => exact h₂ j

/-- **`Γ ⅋ B`**: the concatenation of two families. Agent K's Theorem F (Fox's theorem in C, by
hand) makes it the product of `Fam_×(M)`; its universal property is `fst_pair`, `snd_pair` and
`pair_fst_snd`, below. -/
abbrev Ctx.append (Γ B : Ctx) : Ctx :=
  ⟨Γ.len + B.len, Fin.addCases Γ.sort B.sort⟩

@[simp] theorem Ctx.append_sort_castAdd (Γ B : Ctx) (k : Fin Γ.len) :
    (Γ.append B).sort (Fin.castAdd B.len k) = Γ.sort k :=
  Fin.addCases_left (motive := fun _ => Nat) k

@[simp] theorem Ctx.append_sort_natAdd (Γ B : Ctx) (j : Fin B.len) :
    (Γ.append B).sort (Fin.natAdd Γ.len j) = B.sort j :=
  Fin.addCases_right (motive := fun _ => Nat) j

/-- **The first projection** `π₁ : Γ ⅋ B → Γ`. -/
def fst (Γ B : Ctx) : Hom (Γ.append B) Γ where
  att k := Fin.castAdd B.len k
  term _ := X
  typed k := by
    rw [Ctx.append_sort_castAdd]
    exact M_X _

/-- **`σ ⅋ B`**: `σ` on the first factor and the identity on `B`. -/
def Hom.parId {Δ Γ : Ctx} (σ : Hom Δ Γ) (B : Ctx) : Hom (Δ.append B) (Γ.append B) where
  att := Fin.addCases (fun k => Fin.castAdd B.len (σ.att k)) fun j => Fin.natAdd Δ.len j
  term := Fin.addCases σ.term fun _ => X
  typed i := by
    induction i using Fin.addCases with
    | left k =>
        simp only [Fin.addCases_left]
        exact σ.typed k
    | right j =>
        simp only [Fin.addCases_right]
        exact M_X _

/-- **The second projection** `π₂ : Γ ⅋ B → B`: each output of `B` from its own component in the
second factor, with the term `x`. -/
def snd (Γ B : Ctx) : Hom (Γ.append B) B where
  att k := Fin.natAdd Γ.len k
  term _ := X
  typed k := by
    rw [Ctx.append_sort_natAdd]
    exact M_X _

/-- **The pairing** `⟨f, g⟩ : Δ → Γ ⅋ B`: the outputs of `Γ` as in `f`, those of `B` as in `g`. -/
def pair {Δ Γ B : Ctx} (f : Hom Δ Γ) (g : Hom Δ B) : Hom Δ (Γ.append B) where
  att := Fin.addCases f.att g.att
  term := Fin.addCases f.term g.term
  typed i := by
    induction i using Fin.addCases with
    | left k =>
        simp only [Fin.addCases_left]
        exact f.typed k
    | right j =>
        simp only [Fin.addCases_right]
        exact g.typed j

/-- **`π₁ ∘ ⟨f, g⟩ = f`.** -/
theorem fst_pair {Δ Γ B : Ctx} (f : Hom Δ Γ) (g : Hom Δ B) : (fst Γ B).comp (pair f g) = f := by
  refine Hom.ext (funext fun k => ?_) (funext fun k => ?_)
  · show Fin.addCases f.att g.att (Fin.castAdd B.len k) = f.att k
    exact Fin.addCases_left k
  · show inst (Fin.addCases f.term g.term (Fin.castAdd B.len k)) X = f.term k
    exact (inst_X _).trans (Fin.addCases_left k)

/-- **`π₂ ∘ ⟨f, g⟩ = g`.** -/
theorem snd_pair {Δ Γ B : Ctx} (f : Hom Δ Γ) (g : Hom Δ B) : (snd Γ B).comp (pair f g) = g := by
  refine Hom.ext (funext fun k => ?_) (funext fun k => ?_)
  · show Fin.addCases f.att g.att (Fin.natAdd Γ.len k) = g.att k
    exact Fin.addCases_right k
  · show inst (Fin.addCases f.term g.term (Fin.natAdd Γ.len k)) X = g.term k
    exact (inst_X _).trans (Fin.addCases_right k)

/-- **Concatenation is a product**: an arrow into `Γ ⅋ B` is the pairing of its two projections.
With `fst_pair` and `snd_pair`, the arrows `Δ → Γ ⅋ B` are exactly the pairs of arrows `Δ → Γ` and
`Δ → B`, for every family `Δ`: for nonempty families this is the binary product of `Fam_×(M)`,
and with an empty one it concerns C⁺. -/
theorem pair_fst_snd {Δ Γ B : Ctx} (h : Hom Δ (Γ.append B)) :
    pair ((fst Γ B).comp h) ((snd Γ B).comp h) = h := by
  refine Hom.ext (funext_addCases (fun k => ?_) (fun j => ?_))
    (funext_addCases (fun k => ?_) (fun j => ?_))
  · show Fin.addCases (fun k => h.att (Fin.castAdd B.len k)) (fun j => h.att (Fin.natAdd Γ.len j))
      (Fin.castAdd B.len k) = h.att (Fin.castAdd B.len k)
    exact Fin.addCases_left k
  · show Fin.addCases (fun k => h.att (Fin.castAdd B.len k)) (fun j => h.att (Fin.natAdd Γ.len j))
      (Fin.natAdd Γ.len j) = h.att (Fin.natAdd Γ.len j)
    exact Fin.addCases_right j
  · show Fin.addCases (fun k => inst (h.term (Fin.castAdd B.len k)) X)
      (fun j => inst (h.term (Fin.natAdd Γ.len j)) X) (Fin.castAdd B.len k) =
        h.term (Fin.castAdd B.len k)
    exact (Fin.addCases_left k).trans (inst_X _)
  · show Fin.addCases (fun k => inst (h.term (Fin.castAdd B.len k)) X)
      (fun j => inst (h.term (Fin.natAdd Γ.len j)) X) (Fin.natAdd Γ.len j) =
        h.term (Fin.natAdd Γ.len j)
    exact (Fin.addCases_right j).trans (inst_X _)

/-! ## Cones and pullbacks -/

variable {E Γ Δ : Ctx}

/-- **A cone** over the cospan `E →p Γ ←σ Δ`, from the stage `D`: a commuting square. -/
structure Cone (p : Hom E Γ) (σ : Hom Δ Γ) (D : Ctx) where
  fst : Hom D E
  snd : Hom D Δ
  comm : p.comp fst = σ.comp snd

/-- **A pullback cone**, relative to the class `Ob` of stages: every cone from a stage in `Ob`
factors through it, uniquely. -/
def Cone.IsPullback (Ob : Ctx → Prop) {p : Hom E Γ} {σ : Hom Δ Γ} {P : Ctx} (c : Cone p σ P) :
    Prop :=
  ∀ D, Ob D → ∀ d : Cone p σ D, ∃ m : Hom D P, (c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) ∧
    ∀ m' : Hom D P, c.fst.comp m' = d.fst → c.snd.comp m' = d.snd → m' = m

/-- **`p` has a pullback along `σ`**, relative to `Ob`: a pullback cone whose apex is in `Ob`. -/
def HasPullback (Ob : Ctx → Prop) (p : Hom E Γ) (σ : Hom Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ c : Cone p σ P, c.IsPullback Ob

/-- **`p` is carrable**, relative to `Ob`: it has a pullback along every arrow into its codomain
from an object of `Ob`. -/
def Carrable (Ob : Ctx → Prop) (p : Hom E Γ) : Prop :=
  ∀ Δ, Ob Δ → ∀ σ : Hom Δ Γ, HasPullback Ob p σ

/-! ## The unused components -/

/-- **The components that `φ` does not reach**, in increasing order. -/
def unusedList {n m : Nat} (φ : Fin n → Fin m) : List (Fin m) :=
  (List.finRange m).filter fun j => decide (∀ k, φ k ≠ j)

theorem mem_unusedList {n m : Nat} {φ : Fin n → Fin m} {j : Fin m} :
    j ∈ unusedList φ ↔ ∀ k, φ k ≠ j := by
  simp [unusedList, List.mem_filter, List.mem_finRange]

theorem nodup_unusedList {n m : Nat} (φ : Fin n → Fin m) : (unusedList φ).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange m)

theorem unused_getElem {n m : Nat} (φ : Fin n → Fin m) (i : Fin (unusedList φ).length) (k : Fin n) :
    φ k ≠ (unusedList φ)[i] :=
  mem_unusedList.mp (List.getElem_mem _) k

/-- **The position of an unused component** in `unusedList φ`. -/
def unusedIndex {n m : Nat} (φ : Fin n → Fin m) (j : Fin m) (hj : ∀ k, φ k ≠ j) :
    Fin (unusedList φ).length :=
  ⟨(unusedList φ).idxOf j, List.idxOf_lt_length_iff.mpr (mem_unusedList.mpr hj)⟩

theorem getElem_unusedIndex {n m : Nat} (φ : Fin n → Fin m) (j : Fin m) (hj : ∀ k, φ k ≠ j) :
    (unusedList φ)[unusedIndex φ j hj] = j :=
  List.getElem_idxOf _

theorem unusedIndex_getElem {n m : Nat} (φ : Fin n → Fin m) (i : Fin (unusedList φ).length)
    (h : ∀ k, φ k ≠ (unusedList φ)[i]) : unusedIndex φ (unusedList φ)[i] h = i :=
  Fin.ext ((nodup_unusedList φ).getElem_inj.mp (getElem_unusedIndex φ _ h))

/-- **`E`'s unused components**: the family of the components of `E` that `φ` does not reach. -/
abbrev Ctx.unused (E : Ctx) {n : Nat} (φ : Fin n → Fin E.len) : Ctx :=
  ⟨(unusedList φ).length, fun i => E.sort (unusedList φ)[i]⟩

/-- **The projection onto the unused components.** -/
def Ctx.toUnused (E : Ctx) {n : Nat} (φ : Fin n → Fin E.len) : Hom E (E.unused φ) where
  att i := (unusedList φ)[i.val]'i.isLt
  term _ := X
  typed _ := M_X _

/-- **`φ`, then the unused components.** -/
def withUnused {n m : Nat} (φ : Fin n → Fin m) : Fin (n + (unusedList φ).length) → Fin m :=
  Fin.addCases φ fun i => (unusedList φ)[i]

theorem withUnused_injective {n m : Nat} {φ : Fin n → Fin m} (hφ : Function.Injective φ) :
    Function.Injective (withUnused φ) := by
  intro a b h
  induction a using Fin.addCases with
  | left a =>
      induction b using Fin.addCases with
      | left b =>
          simp only [withUnused, Fin.addCases_left] at h
          rw [hφ h]
      | right b =>
          simp only [withUnused, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h (unused_getElem φ b a)
  | right a =>
      induction b using Fin.addCases with
      | left b =>
          simp only [withUnused, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h.symm (unused_getElem φ a b)
      | right b =>
          simp only [withUnused, Fin.addCases_right] at h
          rw [Fin.ext ((nodup_unusedList φ).getElem_inj.mp h)]

theorem withUnused_surjective {n m : Nat} (φ : Fin n → Fin m) :
    Function.Surjective (withUnused φ) := by
  intro j
  by_cases h : ∃ k, φ k = j
  · obtain ⟨k, rfl⟩ := h
    exact ⟨Fin.castAdd _ k, Fin.addCases_left k⟩
  · have hj : ∀ k, φ k ≠ j := fun k hk => h ⟨k, hk⟩
    refine ⟨Fin.natAdd n (unusedIndex φ j hj), ?_⟩
    simp only [withUnused, Fin.addCases_right]
    exact getElem_unusedIndex φ j hj

end Category

end TranscendentalSyntax.MLL.TermCategory
