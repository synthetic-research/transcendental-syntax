import Experiments.CaseTyped.FreshNormalisation

/-!
# R_c⁺: determinacy from the copy law, D4's four arms, and the K3 analogue

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module combines the fresh-variable criterion
(`CaseTyped.FreshVariables`) and the observational normalisation (`CaseTyped.FreshNormalisation`)
with IC6, for DT's D4 (DT report §0, ll. 68–74; §1.10, ll. 320–331) and its K3 analogue, as the
review of #490 asks: "Then combine with IC6, carefully respecting its current RcAdmissible domain
or proving the shaped strengthening, for the K3 analogue. Do not call the full four-way theorem
proved yet." After the reviews of #509 (issuecomment-7342955052, item 6 (i)) and #518 (item 5 (ii))
the arms, and then the K3 analogue, are proved over any sort signature, and their statements at
the generated types are instances.

**What it proves.**
- *IC6 on R_c-shaped arrows* (`arrowSequent_iff_exhaustiveAt`): an R_c-shaped arrow is a member of
  `⊢ A^⊥, B` iff it is exhaustive. IC6's proof reads no determinacy (the review of #487 noted that
  it uses the shape only); it was restated here with the shaped hypothesis. After the review of
  #509 (issuecomment-7342955052, item 3) it is stated once, over any sort signature with a value of
  each sort, beside IC6 (`arrowSequent_iff_exhaustiveAt_at`, in `CaseTyped.InternalCompleteness`),
  and `arrowSequent_iff_exhaustiveAt` is its instance at the generated types, its statement
  unchanged. IC6's target, `memberIffExhaustive`, stays on its `RcAdmissible` domain.
- *The arms over any sort signature `S`* (the general forms `…_at`), each with the data it reads:
  - none, for the arms that read only the arrow's shape: a determinate arrow has no fresh output
    variable, so an R_c-admissible arrow's relation is functional
    (`freshOutputsOneValue_of_determinate_at`, `functional_of_rcAdmissible_at`);
  - a sort oracle, for arms (3) and (4) (`totalFunction_iff_exhaustive_freshOutputs_at`), through
    the criterion's necessity;
  - a sort oracle, a value `d s` of each sort and an exact singleton-sort classifier `u`
    (`hu : ∀ τ, OneValueSort S τ ↔ u τ = true`), for the arms that normalise: *semantic determinacy
    with its witness named* (`caseArrow_freshNormalAt`: the normal form `f°` of an exhaustive
    R_c-shaped arrow with a functional relation is a case-defined arrow with the relation of `f`,
    and `f ≃_c f°`), and arm (2) in its three readings (`equivC_rcAdmissible_iff_at`,
    `equivC_caseArrow_iff_at`, `equivC_exhaustiveAdmissible_iff_at`);
  - principal unifiers, a sort oracle, a code of the sorts and inhabited sorts, for arm (1)
    (`copyDiscard_iff_totalFunction_at`, from `copy_law` and `discard_law`);
  - all of them, for the four-way statement (`copyLaw_tfae_at`).
- *R_c-admissible arrows are functional* (`freshOutputsOneValue_of_determinate`,
  `functional_of_rcAdmissible`): a determinate arrow has no fresh output variable, so the
  criterion's sufficiency applies.
- *The arms of DT's four-way statement* (DT report ll. 69–73), for a non-empty R_c-shaped
  `f : A → B` between generated types, each against arm (3), `R_f` a total function
  (`ArrowRelTotalFunction`):
  - (1) copy, in `⅋` form, and discard, with principal unifiers (`copyDiscard_iff_totalFunction`,
    from `copyLaw_holds`);
  - (2) `f ≃_c` an arrow of `M_c^gen`, an R_c-admissible member (`CaseArrow`;
    `equivC_caseArrow_iff`), or, equivalently by IC6, `f ≃_c` an exhaustive R_c-admissible arrow,
    VDT's repair R7 (`equivC_exhaustiveAdmissible_iff`);
  - (4) `f` exhaustive with every fresh output variable of a one-value type
    (`totalFunction_iff_exhaustive_freshOutputs`).

  `copyLaw_tfae` collects the three equivalences: D4's four-way equivalence, with the second arm in
  that reading and the first in `⅋` form. Each is the instance of its general form at the generated
  types' oracle `SortOracle.gen`, code `SortCode.gen`, values `genValue` and exact classifier
  `unitLike`, its name and statement unchanged.
- *The second arm with Gate 0's `RcAdmissible`* (`equivC_rcAdmissible_iff`): `f ≃_c` an
  R_c-admissible arrow iff every fibre of `R_f` has at most one element, the copy law alone. So in
  that reading, admissibility without exhaustiveness (choice 4 of the review of #474), the second
  arm is not equivalent to the others: a partial determinate arrow, as `[+i(inl(⋆)), −o(⋆)]` at
  `1+1 → 1`, is R_c-admissible and `≃_c` to itself, and fails the discard law (calibrated in
  `CaseTyped.DeterminacyCalibration`, `calPartialArrow_admissible_not_totalFunction`).
- *The K3 analogue* (`equivC_caseArrow_iff_member`, `equivC_caseArrow_iff_member_copyLaw`, with
  `caseArrow_functional`; DT report ll. 330–331, "M_c^gen(A,B) = (members satisfying the copy
  law)/≃_c"): a non-empty R_c-shaped `f` is `≃_c` to an arrow of `M_c^gen` iff it is a member of
  `⊢ A^⊥, B` satisfying the copy law, and every arrow of `M_c^gen` is such a member. So the
  `≃_c`-classes of `M_c^gen(A, B)` are those of the R_c-shaped members satisfying the copy law.
  Each is the instance at the generated types of its form over a sort signature
  (`caseArrow_functional_at`, which reads no datum of the signature;
  `equivC_caseArrow_iff_member_at`, with a sort oracle, a value of each sort and an exact
  singleton-sort classifier; `equivC_caseArrow_iff_member_copyLaw_at`, with principal unifiers and
  a code of the sorts too), as IK and VIK read K3 at N (VIK report l. 138, "the K3 analogue … None
  uses the size of a sort").

**Source contract.**
- DT's final report: §0, ll. 68–74 (D4: the four arms, ll. 69–73; "K3 analogue: M_c^gen(A,B) =
  {members satisfying the copy law}/≃_c", l. 74); §1.10, ll. 320–331 (the theorem, l. 323; the
  admissible partner, l. 324; the proof, ll. 326–328; the K3 analogue, ll. 330–331).
- VDT's final report: l. 11 ("Adm(A, B): the exhaustive determinate admissible arrows. DT never
  defines it"); l. 27 and l. 213 (claim 4e, the four-way equivalence and the K3 analogue up to
  `≃_c`, confirmed); l. 297 (repair R7, "Define Adm(A, B) as the exhaustive admissible arrows").
- The DT/GC record 7236434619 §1 ("The theorem (D4)"; "So M_c^gen(A, B) = {members satisfying the
  copy law} / ≃_c"); the VDT record 7238091634; the TFa record 7230024791 (corrected) §1 (IC6)
  and §2.
- The reviews of #474 (choice 4, admissibility without exhaustiveness), #487 (IC6 uses the shape
  only) and #490.
- For the general forms: IK report §1.3, ll. 216–229 (A3, "DT's D4 equivalences hold up to ≃_c";
  "the one-value sorts are still the products of 1"); the review of #506 (issuecomment-7339544419),
  its P1 ("functional exhaustive RcShaped → freshNormal CaseArrow, same relation and EquivC"); the
  review of #509 (issuecomment-7342955052), item 6 (i); and the review of #518, items 5 (ii) and 7
  ("generic functionality criterion and fresh singleton normalization").

**What is not claimed.**
- The `×` form of the copy law in the first arm, VDT's literal form and DT's P (D-5); the literal
  and erasure laws.
- Members that are not R_c-shaped: that every member of `⊢ A^⊥, B` is, up to pads, an exhaustive
  R_c-shaped split is D1-a, proved in `CaseTyped.Members` (wave 4); the K3 analogue is stated here
  for R_c-shaped candidates, and there for every member.
- A classifier of every sort signature, or anything at a signature with an empty sort: the general
  arms and the K3 analogue's general forms take the classifier as data and a value of every sort,
  as `CaseTyped.FreshNormalisation`'s general forms do.
- That the classes of the case-defined arrows at another signature form a category, or its
  comparison with the generated types': K3 over a signature characterises the classes only.
- DT's "Beyond R_c shape" (ll. 335–342), composition on the classes (l. 332), and the categorical
  structure.
- The first arm without principal unifiers: the copy and discard laws are `copyLaw_holds`', which
  assumes `HMGU`.

**Choices made here.**
- *The second arm*, "f ≃_c an admissible arrow", is read as `M_c^gen` reads its arrows (`CaseArrow`,
  R_c-admissible members) and, equivalently by IC6, as VDT's repair R7 does (exhaustive
  R_c-admissible arrows). With Gate 0's `RcAdmissible` alone it is proved to be the copy law
  (`equivC_rcAdmissible_iff`), not equivalent to the other arms. Gate 0's definitions are unchanged.
- *IC6 on R_c-shaped arrows was restated*, its proof IC6's word for word, rather than IC6 changed.
  Since the signature generalisation (the review of #509, items 3 and 6 (ii)) there is one proof,
  `arrowSequent_iff_exhaustiveAt_at`, over any sort signature with a value of each sort, of which
  IC6 and `arrowSequent_iff_exhaustiveAt` are instances, with their statements unchanged. Its
  parameter is a value of each sort, as IC6's general form takes, not a sort oracle: the proof reads
  values only, and a sort oracle gives values only at inhabited sorts.
- *`R_f` a total function* is a definition of support (`ArrowRelTotalFunction`), the conjunction of
  totality and functionality. It was stated over a sort signature from the start, and is unchanged.
- *The general arms keep the hypotheses of the arms at the generated types*, the candidate's star
  (`hne`) among them, and add only the signature's data. The classifier enters them as one exact
  hypothesis (`hu`, an iff), since the arms use both its soundness (the relation is kept) and its
  completeness (no fresh output variable is left); their statements do not mention it, except
  `caseArrow_freshNormalAt`, which names the witness.
- *`caseArrow_freshNormalAt` asks no star*: an R_c-shaped arrow at the arrows' placement has one
  (`exists_occurs_of_rcShaped`).

**Choice.** IC6's machinery (`typeMembers_holds`, `copoints_holds`, F2's `~E` transfer, F3's tree
lemma) uses `Classical.choice`, and so does `arrowSequent_iff_exhaustiveAt`; D1-b
(`equivC_iff_arrowRel`), IC6 and `copyLaw_holds` use it, and so do `equivC_rcAdmissible_iff`,
`equivC_caseArrow_iff`, `equivC_exhaustiveAdmissible_iff`, `copyDiscard_iff_totalFunction`,
`copyLaw_tfae`, `equivC_caseArrow_iff_member` and `equivC_caseArrow_iff_member_copyLaw`, with their
general forms `…_at` and `caseArrow_freshNormalAt`. `ArrowRelTotalFunction`,
`freshOutputsOneValue_of_determinate`, `functional_of_rcAdmissible`,
`totalFunction_iff_exhaustive_freshOutputs`, `caseArrow_functional` and their general forms use
none.

**Ledger** (plan §4). Scope: base. Generated here: `arrowSequent_iff_exhaustiveAt` (G0.exhaustive,
given S0.*); `totalFunction_iff_exhaustive_freshOutputs`, `equivC_rcAdmissible_iff`,
`equivC_caseArrow_iff`, `equivC_exhaustiveAdmissible_iff`, `caseArrow_functional` and
`equivC_caseArrow_iff_member`, with their general forms `…_at` and `caseArrow_freshNormalAt` (G1.D4,
given S0.*); `copyDiscard_iff_totalFunction`, `copyLaw_tfae` and
`equivC_caseArrow_iff_member_copyLaw`, with their general forms `…_at` (G1.D4, given S0.*,
S1.syntax, S1.wire and L.hMGU). Support: `ArrowRelTotalFunction`,
`freshOutputsOneValue_of_determinate` and `functional_of_rcAdmissible`, with the general forms of
the last two (S0.sequent). Supplied here: nothing.

**Imports.** `CaseTyped.FreshNormalisation`, for `f°` over a sort signature
(`rcAdmissible_freshNormal_at`, `equivC_freshNormal_at`, `arrowRel_freshNormal_iff_at`) and the
generated types' exact classifier (`unitLike`, `oneValueSort_iff_unitLike`); through it
`CaseTyped.FreshVariables` (the criterion), `CaseTyped.CopyLaw` (`copy_law`, `discard_law`,
`copyLaw_holds`), `CaseTyped.ChainExecutions` (`SortCode`), D-2's `CaseTyped.ArrowRelations`
(`equivC_iff_arrowRel`, `exhaustiveAt_iff_arrowRel`) and IC6's `CaseTyped.InternalCompleteness`
(`memberIffExhaustive_at`, `exists_occurs_of_rcShaped`, and IC6 on R_c-shaped arrows over any
signature, `arrowSequent_iff_exhaustiveAt_at`, instantiated with `CaseTyped.CoPoints`' `genValue`).
No naturals module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## IC6 on R_c-shaped arrows -/

section Shaped

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **IC6 on R_c-shaped arrows: member iff exhaustive** (generated; ledger G0.exhaustive, given
S0.*; TFa record 7230024791 §1; the review of #487, which noted that IC6's proof uses the shape
only): `memberIffExhaustive_holds` with `RcShaped` for `RcAdmissible`, at the generated types. IC6's
proof reads of the arrow only its shape, typing, support and splits, never determinacy. It was
restated here, word for word, with the shaped hypothesis; after the review of #509 (item 3) it is
stated once, for R_c-shaped arrows over any sort signature with a value of each sort, beside IC6
(`arrowSequent_iff_exhaustiveAt_at`, in `CaseTyped.InternalCompleteness`), and this is its
instance with the generated types' values, `genValue`. IC6's own statement stays on its
`RcAdmissible` domain. -/
theorem arrowSequent_iff_exhaustiveAt (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) :
    arrowSequent κ a b f ↔ ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f :=
  arrowSequent_iff_exhaustiveAt_at isValue_genValue ha hb hf

end Shaped

/-! ## The arms of DT's four-way statement, over a sort signature

Over any sort signature `S`: the arms that read only the arrow's shape take no further datum; those
that read the criterion's necessity a sort oracle `O`; those that normalise, also a value `d s` of
each sort and an exact singleton-sort classifier `u` (`hu : ∀ τ, OneValueSort S τ ↔ u τ = true`);
and the copy and discard laws, principal unifiers with a code of the sorts `K`. Their statements at
the generated types follow, as instances. -/

section ArmsAt

variable (S : SortSignature) in
/-- **`R_f` is a total function on `V_A`** (support; ledger S0.sequent; DT report §0, l. 72, "R_f is
a total function"): every closed value of `A` is related to exactly one output. -/
def ArrowRelTotalFunction (L : Location S) (i o : StableSite) (A : CaseSort S.Base)
    (f : RawConstellation signature) : Prop :=
  (∀ x, IsValue S A x → ∃ y, ArrowRel S L i o f x y) ∧
    ∀ x y y', ArrowRel S L i o f x y → ArrowRel S L i o f x y' → y = y'

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f g : RawConstellation signature} {u : CaseSort S.Base → Bool}
  {d : CaseSort S.Base → Term signature}

/-- **A determinate arrow has no fresh output variable, over any sort signature** (support; ledger
S0.sequent; B19): a variable of its output payload occurs in an input payload, and the arrow has
one input ray in each star. `freshOutputsOneValue_of_determinate` is its instance at the generated
types. -/
theorem freshOutputsOneValue_of_determinate_at (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hdet : Determinate (arrowLocation κ a b) (arrowPlacement a b) f) :
    FreshOutputsOneValue S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f := by
  intro k s hs Γ hΓ p π q t hp hq x τ hxt hxπ hxτ
  exfalso
  obtain ⟨p', ℓ, t', hℓ, hp', hx'⟩ :=
    hdet k s hs Γ hΓ x τ q hxτ (by rw [hq]; exact hasVar_siteRay hxt)
  obtain rfl := inputSite_arrow_iff.mp hℓ
  have e : p'.val = p.val := (arrowShape_of_rcShaped ha hb hf).uniq (k := k) (u := t') (u' := π)
    (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp']) (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp])
  obtain rfl : p' = p := Fin.ext e
  rw [hp] at hp'
  rw [← (LocalisedStellar.siteRay_inj hp').2.2] at hx'
  exact hxπ hx'

/-- **The relation of an R_c-admissible arrow is functional, over any sort signature** (support;
ledger S0.sequent): it has no fresh output variable (`freshOutputsOneValue_of_determinate_at`), so
the criterion's sufficiency applies (`functional_of_freshOutputsOneValue`).
`functional_of_rcAdmissible` is its instance at the generated types. -/
theorem functional_of_rcAdmissible_at (ha : κ a = some A) (hb : κ b = some B)
    (hg : RcAdmissible κ (arrowPlacement a b) g) :
    ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y →
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y' → y = y' :=
  functional_of_freshOutputsOneValue (arrowLocation_isCaseTyped ha hb).1
    (arrowLocation_isCaseTyped ha hb).2 (arrowShape_of_rcShaped ha hb hg.toRcShaped) hg.splits
    (freshOutputsOneValue_of_determinate_at ha hb hg.toRcShaped hg.determinate)

/-- **Arms (3) and (4), over any sort signature with a sort oracle: `R_f` is a total function iff
`f` is exhaustive with one-value fresh outputs** (generated; ledger G1.D4, given S0.*; DT report §0,
ll. 72–73): exhaustive iff total (`exhaustiveAt_iff_arrowRel`), and functional iff the
fresh-variable criterion (`arrowRel_functional_iff`). `totalFunction_iff_exhaustive_freshOutputs`
is its instance at the generated types. -/
theorem totalFunction_iff_exhaustive_freshOutputs_at (O : SortOracle S) (ha : κ a = some A)
    (hb : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f) :
    ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f ↔
      ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f ∧
        FreshOutputsOneValue S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f := by
  have hshape := arrowShape_of_rcShaped ha hb hf
  exact and_congr (exhaustiveAt_iff_arrowRel hshape).symm
    (arrowRel_functional_iff O (arrowLocation_isCaseTyped ha hb).1
      (arrowLocation_isCaseTyped ha hb).2 hshape hf.splits)

/-- **Semantic determinacy, with its witness named: the normal form of an exhaustive R_c-shaped
arrow with a functional relation is a case-defined arrow with the same relation, `≃_c` to it, over
any sort signature with a sort oracle, a value `d s` of each sort and an exact singleton-sort
classifier** (generated; ledger G1.D4, given S0.*; DT report §1.10, ll. 324–328, "The admissible
partner: f° = f with every one-value fresh variable replaced by its value … Then R_{f°} = R_f, so
f ≃_c f° by D1-b"; the review of #506, issuecomment-7339544419, its P1: "functional exhaustive
RcShaped → freshNormal CaseArrow, same relation and EquivC"; the review of #509, item 6 (i)). In
that order: `f°` keeps the relation (`arrowRel_freshNormal_iff_at`); the criterion holds, `R_f`
being functional (`freshOutputsOneValue_of_functional`), so `f°` is R_c-admissible, with no fresh
output variable (`rcAdmissible_freshNormal_at`); it is exhaustive, its relation being `R_f`, total,
so a member (IC6, `memberIffExhaustive_at`); and `f ≃_c f°` (`equivC_freshNormal_at`). An R_c-shaped
arrow at the arrows' placement has a star (`exists_occurs_of_rcShaped`). It is
`equivC_caseArrow_iff_at`'s (⇐), and at N the proof of `semanticDeterminacyNat`
(`CaseTyped.Naturals.Normalisation`). -/
theorem caseArrow_freshNormalAt (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hex : ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f)
    (hfun : ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') :
    CaseArrow κ a b (freshNormalAt O u d (rootSite 1) B f) ∧
      (∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          (freshNormalAt O u d (rootSite 1) B f) x y ↔
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y) ∧
      EquivC (arrowLocation κ a b) f (freshNormalAt O u d (rootSite 1) B f) := by
  have hne : ∃ k, (f k).isSome := exists_occurs_of_rcShaped hf
  have hrel : ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1)
      (freshNormalAt O u d (rootSite 1) B f) x y ↔
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y := fun _ _ =>
    arrowRel_freshNormal_iff_at O hd (fun τ h => (hu τ).mpr h)
      (arrowLocation_sortAt_output.trans hb) hf.typed
  have hadm := rcAdmissible_freshNormal_at (B := B) O hd (fun τ h => (hu τ).mp h) ha hb hf hne
    (freshOutputsOneValue_of_functional O hfun)
  have hex' : ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A
      (freshNormalAt O u d (rootSite 1) B f) :=
    (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hadm.toRcShaped)).mpr fun x hx => by
      obtain ⟨y, hy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)).mp hex x hx
      exact ⟨y, (hrel x y).mpr hy⟩
  exact ⟨⟨hadm, (memberIffExhaustive_at S hd κ a b A B ha hb _ hadm).mpr hex'⟩, hrel,
    equivC_freshNormal_at O hd (fun τ h => (hu τ).mpr h) ha hb hf hne⟩

/-- **Arm (2) with Gate 0's `RcAdmissible`, which leaves out exhaustiveness, is the copy law alone,
over any sort signature with a sort oracle, a value `d s` of each sort and an exact singleton-sort
classifier** (generated; ledger G1.D4, given S0.*; DT report §1.10, ll. 324–328; VDT report l. 11
and repair R7): `f` is `≃_c` to an R_c-admissible arrow iff every fibre of `R_f` has at most one
element. (⇒) `≃_c` arrows have one relation (`equivC_iff_arrowRel`), and an admissible arrow's
relation is functional. (⇐) The criterion holds (`freshOutputsOneValue_of_functional`), so `f°` is
admissible, and `f ≃_c f°`. `equivC_rcAdmissible_iff` is its instance at the generated types. -/
theorem equivC_rcAdmissible_iff_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, RcAdmissible κ (arrowPlacement a b) g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' := by
  constructor
  · rintro ⟨g, hg, hfg⟩ x y y' hy hy'
    have hrel := (equivC_iff_arrowRel O ha hb hf hg.toRcShaped hne
      (exists_occurs_of_rcShaped hg.toRcShaped)).mp hfg
    exact functional_of_rcAdmissible_at ha hb hg x y y' ((hrel x y).mp hy) ((hrel x y').mp hy')
  · intro hfun
    exact ⟨_, rcAdmissible_freshNormal_at O hd (fun τ h => (hu τ).mp h) ha hb hf hne
      (freshOutputsOneValue_of_functional O hfun),
      equivC_freshNormal_at O hd (fun τ h => (hu τ).mpr h) ha hb hf hne⟩

/-- **Arm (2), as the arrows read it, over any sort signature with a sort oracle, a value `d s` of
each sort and an exact singleton-sort classifier: `f` is `≃_c` to a case-defined arrow iff `R_f` is
a total function** (generated; ledger G1.D4, given S0.*; DT report §1.10, ll. 320–328): a
case-defined arrow (`CaseArrow`) is an R_c-admissible member of `⊢ A^⊥, B`. (⇒) Its relation is
total, a member being exhaustive (IC6, `memberIffExhaustive_at`), and functional; `≃_c` keeps the
relation. (⇐) `f°` is one, with `f ≃_c f°` (`caseArrow_freshNormalAt`). `equivC_caseArrow_iff` is
its instance at the generated types. -/
theorem equivC_caseArrow_iff_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f := by
  constructor
  · rintro ⟨g, ⟨hg, hgm⟩, hfg⟩
    have hrel := (equivC_iff_arrowRel O ha hb hf hg.toRcShaped hne
      (exists_occurs_of_rcShaped hg.toRcShaped)).mp hfg
    have hgex := (memberIffExhaustive_at S hd κ a b A B ha hb g hg).mp hgm
    have hgtot := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hg.toRcShaped)).mp hgex
    refine ⟨fun x hx => ?_, fun x y y' hy hy' => functional_of_rcAdmissible_at ha hb hg x y y'
      ((hrel x y).mp hy) ((hrel x y').mp hy')⟩
    obtain ⟨y, hy⟩ := hgtot x hx
    exact ⟨y, (hrel x y).mpr hy⟩
  · rintro ⟨htot, hfun⟩
    obtain ⟨hcase, -, hequiv⟩ := caseArrow_freshNormalAt (B := B) O hd hu ha hb hf
      ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)).mpr htot) hfun
    exact ⟨_, hcase, hequiv⟩

/-- **Arm (2) with VDT's repair R7, over any sort signature with a sort oracle, a value `d s` of
each sort and an exact singleton-sort classifier: `f` is `≃_c` to an exhaustive R_c-admissible
arrow iff `R_f` is a total function** (generated; ledger G1.D4, given S0.*; VDT report l. 11,
"Adm(A, B): the exhaustive determinate admissible arrows", and repair R7, "Define Adm(A, B) as the
exhaustive admissible arrows"): by IC6, an R_c-admissible arrow is exhaustive iff it is a
case-defined arrow (`equivC_caseArrow_iff_at`). `equivC_exhaustiveAdmissible_iff` is its instance
at the generated types. -/
theorem equivC_exhaustiveAdmissible_iff_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, RcAdmissible κ (arrowPlacement a b) g ∧
        ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A g ∧
        EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f := by
  refine Iff.trans ⟨fun ⟨g, hg, hgex, hfg⟩ => ⟨g, ⟨hg, (memberIffExhaustive_at S hd κ a b A B ha
    hb g hg).mpr hgex⟩, hfg⟩, fun ⟨g, ⟨hg, hgm⟩, hfg⟩ => ⟨g, hg, (memberIffExhaustive_at S hd κ a
    b A B ha hb g hg).mp hgm, hfg⟩⟩ (equivC_caseArrow_iff_at O hd hu ha hb hf hne)

/-- **Arm (1), over any sort signature with a sort oracle, a code of the sorts and inhabited sorts:
copy and discard, with principal unifiers, iff `R_f` is a total function** (generated; ledger G1.D4,
given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §1.10, l. 326: "(copy ∧ discard) ⇒ fibres of
exactly one element, by D2(c) and D3"): `copy_law` (fibres of at most one element) and
`discard_law` (exhaustive, so total by `exhaustiveAt_iff_arrowRel`), which hold for every such
signature. The copy law in its `⅋` form, at `copyLaw`'s locations and relocations.
`copyDiscard_iff_totalFunction` is its instance at the generated types. -/
theorem copyDiscard_iff_totalFunction_at (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂) ∧
      (∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
        EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0)))) ↔
      ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f := by
  have hcopy := copy_law hMGU O K hinh ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o
  have hdiscard := discard_law hMGU O K hinh ha hb hf hne
  rw [hcopy, hdiscard, exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)]
  exact And.comm

/-- **DT's D4, the four-way equivalence, with its second arm as VDT repairs it, over any sort
signature with a sort oracle, a code of the sorts, a value `d s` of each sort and an exact
singleton-sort classifier** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU; DT
report §0, ll. 69–73, and §1.10, ll. 323–328; DT/GC record 7236434619 §1, "The theorem (D4)"; VDT
report claim 4 (e) and repair R7; IK report §1.3, ll. 216–229, "DT's D4 equivalences hold up to
≃_c … the one-value sorts are still the products of 1"): with principal unifiers, for a non-empty
R_c-shaped `f : A → B`, at the arrows' placement, each of (1) copy, in `⅋` form, and discard, (2)
`f ≃_c` a case-defined arrow, and (4) `f` exhaustive with every fresh output variable of a one-value
sort, is equivalent to (3), `R_f` a total function. `copyLaw_tfae` is its instance at the generated
types, where the second arm's reading is discussed. -/
theorem copyLaw_tfae_at (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A)
    (hb : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome)
    {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂) ∧
      (∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
        EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0)))) ↔
      ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f) ∧
    ((∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f) ∧
    ((ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f ∧
        FreshOutputsOneValue S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) ↔
      ArrowRelTotalFunction S (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f) :=
  ⟨copyDiscard_iff_totalFunction_at hMGU O K (fun τ => ⟨d τ, hd τ⟩) ha hb hf hne hρ₀i hρ₀o hρ₁i
      hρ₁o,
    equivC_caseArrow_iff_at O hd hu ha hb hf hne,
    (totalFunction_iff_exhaustive_freshOutputs_at O ha hb hf).symm⟩

end ArmsAt

/-! ### The arms at the generated types

The base's statements, unchanged: the instances of the general forms above, with the generated
types' oracle `SortOracle.gen`, the code of their sorts `SortCode.gen`, their values `genValue` and
their exact classifier `unitLike` (`oneValueSort_iff_unitLike`). -/

section Arms

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **A determinate arrow has no fresh output variable** (support; ledger S0.sequent; B19): a
variable of its output payload occurs in an input payload, and the arrow has one input ray in each
star. -/
theorem freshOutputsOneValue_of_determinate (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f) :
    FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f :=
  freshOutputsOneValue_of_determinate_at ha hb hf hd

/-- **The relation of an R_c-admissible arrow is functional** (support; ledger S0.sequent): it has
no fresh output variable (`freshOutputsOneValue_of_determinate`), so the criterion's sufficiency
applies (`functional_of_freshOutputsOneValue`). -/
theorem functional_of_rcAdmissible (ha : κ a = some A) (hb : κ b = some B)
    (hg : RcAdmissible κ (arrowPlacement a b) g) :
    ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y' → y = y' :=
  functional_of_rcAdmissible_at ha hb hg

/-- **Arms (3) and (4): `R_f` is a total function iff `f` is exhaustive with one-value fresh
outputs** (generated; ledger G1.D4, given S0.*; DT report §0, ll. 72–73): exhaustive iff total
(`exhaustiveAt_iff_arrowRel`), and functional iff the fresh-variable criterion
(`arrowRel_functional_iff`). -/
theorem totalFunction_iff_exhaustive_freshOutputs (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) :
    ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f ↔
      ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f ∧
        FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f :=
  totalFunction_iff_exhaustive_freshOutputs_at SortOracle.gen ha hb hf

/-- **Arm (2) with Gate 0's `RcAdmissible`, which leaves out exhaustiveness, is the copy law alone**
(generated; ledger G1.D4, given S0.*; DT report §1.10, ll. 324–328; VDT report l. 11 and repair
R7): `f` is `≃_c` to an R_c-admissible arrow iff every fibre of `R_f` has at most one element. (⇒)
`≃_c` arrows have one relation (`equivC_iff_arrowRel`), and an admissible arrow's relation is
functional. (⇐) The criterion holds (`freshOutputsOneValue_of_functional`), so `f°` is admissible,
and `f ≃_c f°`. A partial admissible arrow is `≃_c` to itself and fails the discard law, so with
`RcAdmissible` the second arm is not equivalent to the other three. -/
theorem equivC_rcAdmissible_iff (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, RcAdmissible κ (arrowPlacement a b) g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' :=
  equivC_rcAdmissible_iff_at SortOracle.gen isValue_genValue oneValueSort_iff_unitLike ha hb hf hne

/-- **Arm (2), as `M_c^gen` reads it: `f` is `≃_c` to an arrow of `M_c^gen` iff `R_f` is a total
function** (generated; ledger G1.D4, given S0.*; DT report §1.10, ll. 320–328): an arrow of
`M_c^gen` (`CaseArrow`) is an R_c-admissible member of `⊢ A^⊥, B`. (⇒) Its relation is total, a
member being exhaustive (IC6, `memberIffExhaustive_holds`), and functional; `≃_c` keeps the
relation. (⇐) `f°` is R_c-admissible (the criterion holds), exhaustive (its relation is `R_f`,
total), so a member (IC6, on its `RcAdmissible` domain), and `f ≃_c f°`. -/
theorem equivC_caseArrow_iff (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f :=
  equivC_caseArrow_iff_at SortOracle.gen isValue_genValue oneValueSort_iff_unitLike ha hb hf hne

/-- **Arm (2) with VDT's repair R7: `f` is `≃_c` to an exhaustive R_c-admissible arrow iff `R_f` is
a total function** (generated; ledger G1.D4, given S0.*; VDT report l. 11, "Adm(A, B): the
exhaustive determinate admissible arrows", and repair R7, "Define Adm(A, B) as the exhaustive
admissible arrows"): by IC6, an R_c-admissible arrow is exhaustive iff it is an arrow of `M_c^gen`
(`equivC_caseArrow_iff`). -/
theorem equivC_exhaustiveAdmissible_iff (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, RcAdmissible κ (arrowPlacement a b) g ∧
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A g ∧
        EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f :=
  equivC_exhaustiveAdmissible_iff_at SortOracle.gen isValue_genValue oneValueSort_iff_unitLike ha
    hb hf hne

/-- **Arm (1): copy and discard, with principal unifiers, iff `R_f` is a total function**
(generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §1.10, l. 326:
"(copy ∧ discard) ⇒ fibres of exactly one element, by D2(c) and D3"): `copyLaw_holds`, its copy
clause (fibres of at most one element) and its discard clause (exhaustive, so total by
`exhaustiveAt_iff_arrowRel`). The copy law in its `⅋` form, at `copyLaw`'s locations and
relocations. -/
theorem copyDiscard_iff_totalFunction (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂) ∧
      (∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
        EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0)))) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f :=
  copyDiscard_iff_totalFunction_at hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne
    hρ₀i hρ₀o hρ₁i hρ₁o

/-- **DT's D4, the four-way equivalence, with its second arm as VDT repairs it** (generated; ledger
G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §0, ll. 69–73, and §1.10,
ll. 323–328; DT/GC record 7236434619 §1, "The theorem (D4)"; VDT report claim 4 (e) and repair
R7): with principal unifiers, for a non-empty R_c-shaped `f : A → B` between generated types, at
the arrows' placement, each of
- (1) copy, in `⅋` form, and discard (`copyLaw`'s two laws, for every execution);
- (2) `f ≃_c` an arrow of `M_c^gen` (an R_c-admissible member of `⊢ A^⊥, B`, `CaseArrow`);
  equivalently `f ≃_c` an exhaustive R_c-admissible arrow (`equivC_exhaustiveAdmissible_iff`);
- (4) `f` exhaustive, with every fresh output variable of a one-value type;

is equivalent to (3), `R_f` a total function (`ArrowRelTotalFunction`).

*The second arm's reading.* DT states it as "f ≃_c an admissible arrow". Gate 0's `RcAdmissible`
leaves out exhaustiveness (choice 4 of the review of #474), and with it the second arm is the copy
law alone (`equivC_rcAdmissible_iff`): a partial determinate arrow is R_c-admissible, `≃_c` to
itself, and fails the discard law. VDT's repair R7 reads DT's admissible arrows as exhaustive ones,
and so do `M_c^gen`'s arrows (IC6); this theorem takes that reading. The `×` form of the copy law
(D-5) is not part of the first arm here. -/
theorem copyLaw_tfae (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂) ∧
      (∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
        EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0)))) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f) ∧
    ((∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f) ∧
    ((ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f ∧
        FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f) :=
  copyLaw_tfae_at hMGU SortOracle.gen SortCode.gen isValue_genValue oneValueSort_iff_unitLike ha hb
    hf hne hρ₀i hρ₀o hρ₁i hρ₁o

end Arms

/-! ## The K3 analogue, over a sort signature

DT's K3 analogue (DT report §1.10, ll. 330–331) for non-empty R_c-shaped candidates, over any sort
signature `S`: that a case-defined arrow is an R_c-shaped member with a functional relation reads no
datum of `S`; the relational form reads arm (2) and IC6 over a signature, so a sort oracle, a value
`d s` of each sort and an exact singleton-sort classifier; and the form with the copy law reads
`copy_law`, so principal unifiers and a code of the sorts too. The statements at the generated
types follow, as instances. -/

section K3At

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f g : RawConstellation signature} {u : CaseSort S.Base → Bool}
  {d : CaseSort S.Base → Term signature}

/-- **A case-defined arrow is an R_c-shaped member whose relation is functional, over any sort
signature** (generated; ledger G1.D4, given S0.*; DT report §1.10, l. 331): R_c-admissible, so
R_c-shaped and functional (`functional_of_rcAdmissible_at`). No datum of the signature is read, and
no choice. `caseArrow_functional` is its instance at the generated types. -/
theorem caseArrow_functional_at (ha : κ a = some A) (hb : κ b = some B)
    (hg : CaseArrow κ a b g) :
    RcShaped κ (arrowPlacement a b) g ∧ arrowSequent κ a b g ∧
      ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y' → y = y' :=
  ⟨hg.1.toRcShaped, hg.2, functional_of_rcAdmissible_at ha hb hg.1⟩

/-- **The K3 analogue, relationally, over any sort signature with a sort oracle, a value `d s` of
each sort and an exact singleton-sort classifier** (generated; ledger G1.D4, given S0.*; DT report
§1.10, ll. 330–331: "M_c^gen(A,B) = (members satisfying the copy law)/≃_c"; IK report §1.3,
ll. 216–229, "DT's D4 equivalences hold up to ≃_c"; VIK report l. 138, "the K3 analogue … None
uses the size of a sort"): a non-empty R_c-shaped `f` is `≃_c` to a case-defined arrow iff it is a
member of `⊢ A^⊥, B` whose relation's fibres have at most one element. A member is exhaustive (IC6
on R_c-shaped arrows over a signature, `arrowSequent_iff_exhaustiveAt_at`), so total, and
`equivC_caseArrow_iff_at` applies. `equivC_caseArrow_iff_member` is its instance at the generated
types. -/
theorem equivC_caseArrow_iff_member_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' →
            y = y' := by
  rw [equivC_caseArrow_iff_at O hd hu ha hb hf hne, arrowSequent_iff_exhaustiveAt_at hd ha hb hf,
    exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)]
  rfl

/-- **The K3 analogue, with the copy law, over any sort signature with a sort oracle, a code of the
sorts, a value `d s` of each sort and an exact singleton-sort classifier** (generated; ledger G1.D4,
given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §1.10, ll. 330–331; DT/GC record 7236434619
§1, "So M_c^gen(A, B) = {members satisfying the copy law} / ≃_c"): with principal unifiers, a
non-empty R_c-shaped `f` is `≃_c` to a case-defined arrow iff it is a member of `⊢ A^⊥, B`
satisfying the copy law (`⅋` form, every execution), by `copy_law`, which holds for every such
signature. `equivC_caseArrow_iff_member_copyLaw` is its instance at the generated types. -/
theorem equivC_caseArrow_iff_member_copyLaw_at (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A)
    (hb : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome)
    {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          EquivC ((Location.single (rootSite 0) A).union
            ((Location.single (leafSite 3 .left) B).union
              (Location.single (leafSite 3 .right) B))) E₁ E₂ := by
  rw [equivC_caseArrow_iff_member_at O hd hu ha hb hf hne,
    copy_law hMGU O K (fun τ => ⟨d τ, hd τ⟩) ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o]

end K3At

/-! ### The K3 analogue at the generated types

The base's statements, unchanged: the instances of the general forms above, with the generated
types' oracle `SortOracle.gen`, the code of their sorts `SortCode.gen`, their values `genValue` and
their exact classifier `unitLike` (`oneValueSort_iff_unitLike`). -/

section K3

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **An arrow of `M_c^gen` is an R_c-shaped member whose relation is functional** (generated;
ledger G1.D4, given S0.*; DT report §1.10, l. 331): R_c-admissible, so R_c-shaped and functional
(`functional_of_rcAdmissible`). `caseArrow_functional_at` at the generated types. -/
theorem caseArrow_functional (ha : κ a = some A) (hb : κ b = some B) (hg : CaseArrow κ a b g) :
    RcShaped κ (arrowPlacement a b) g ∧ arrowSequent κ a b g ∧
      ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y' → y = y' :=
  caseArrow_functional_at ha hb hg

/-- **The K3 analogue, relationally** (generated; ledger G1.D4, given S0.*; DT report §1.10,
ll. 330–331: "M_c^gen(A,B) = (members satisfying the copy law)/≃_c"): a non-empty R_c-shaped `f` is
`≃_c` to an arrow of `M_c^gen` iff it is a member of `⊢ A^⊥, B` whose relation's fibres have at most
one element. A member is exhaustive (IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`), so
total, and `equivC_caseArrow_iff` applies. With `caseArrow_functional`, the `≃_c`-classes of the
arrows of `M_c^gen` are those of the R_c-shaped members whose relation is functional. Members that
are not R_c-shaped are not covered here: that every member is one is D1-a, proved in
`CaseTyped.Members`, which states this for every member. `equivC_caseArrow_iff_member_at` at the
generated types. -/
theorem equivC_caseArrow_iff_member (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' →
            y = y' :=
  equivC_caseArrow_iff_member_at SortOracle.gen isValue_genValue oneValueSort_iff_unitLike ha hb hf
    hne

/-- **The K3 analogue, with the copy law** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire
and L.hMGU; DT report §1.10, ll. 330–331; DT/GC record 7236434619 §1, "So M_c^gen(A, B) = {members
satisfying the copy law} / ≃_c"): with principal unifiers, a non-empty R_c-shaped `f` is `≃_c` to
an arrow of `M_c^gen` iff it is a member of `⊢ A^⊥, B` satisfying the copy law (`⅋` form, every
execution), by the copy law's copy clause. Every arrow of `M_c^gen` is such a member
(`caseArrow_functional`, with the same clause), so `M_c^gen(A, B)` is the set of `≃_c`-classes of
the R_c-shaped members of `⊢ A^⊥, B` satisfying the copy law.
`equivC_caseArrow_iff_member_copyLaw_at` at the generated types. -/
theorem equivC_caseArrow_iff_member_copyLaw (hMGU : HMGU) (ha : κ a = some A)
    (hb : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome)
    {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          EquivC ((Location.single (rootSite 0) A).union
            ((Location.single (leafSite 3 .left) B).union
              (Location.single (leafSite 3 .right) B))) E₁ E₂ :=
  equivC_caseArrow_iff_member_copyLaw_at hMGU SortOracle.gen SortCode.gen isValue_genValue
    oneValueSort_iff_unitLike ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o

end K3

end TranscendentalSyntax.MLL.CaseTyped
