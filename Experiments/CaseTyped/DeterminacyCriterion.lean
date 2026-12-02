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
proved yet."

**What it proves.**
- *IC6 on R_c-shaped arrows* (`arrowSequent_iff_exhaustiveAt`): an R_c-shaped arrow is a member of
  `⊢ A^⊥, B` iff it is exhaustive. IC6's proof reads no determinacy (the review of #487 noted that
  it uses the shape only); it was restated here with the shaped hypothesis. After the review of
  #509 (issuecomment-7342955052, item 3) it is stated once, over any sort signature with a value of
  each sort, beside IC6 (`arrowSequent_iff_exhaustiveAt_at`, in `CaseTyped.InternalCompleteness`),
  and `arrowSequent_iff_exhaustiveAt` is its instance at the generated types, its statement
  unchanged. IC6's target, `memberIffExhaustive`, stays on its `RcAdmissible` domain.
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
  that reading and the first in `⅋` form.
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

**What is not claimed.**
- The `×` form of the copy law in the first arm, VDT's literal form and DT's P (D-5); the literal
  and erasure laws.
- Members that are not R_c-shaped: that every member of `⊢ A^⊥, B` is, up to pads, an exhaustive
  R_c-shaped split is D1-a, proved in `CaseTyped.Members` (wave 4); the K3 analogue is stated here
  for R_c-shaped candidates, and there for every member.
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
  totality and functionality.

**Choice.** IC6's machinery (`typeMembers_holds`, `copoints_holds`, F2's `~E` transfer, F3's tree
lemma) uses `Classical.choice`, and so does `arrowSequent_iff_exhaustiveAt`; D1-b
(`equivC_iff_arrowRel`), IC6 and `copyLaw_holds` use it, and so do `equivC_rcAdmissible_iff`,
`equivC_caseArrow_iff`, `equivC_exhaustiveAdmissible_iff`, `copyDiscard_iff_totalFunction`,
`copyLaw_tfae`, `equivC_caseArrow_iff_member` and `equivC_caseArrow_iff_member_copyLaw`.
`ArrowRelTotalFunction`, `freshOutputsOneValue_of_determinate`, `functional_of_rcAdmissible`,
`totalFunction_iff_exhaustive_freshOutputs` and `caseArrow_functional` use none.

**Ledger** (plan §4). Scope: base. Generated here: `arrowSequent_iff_exhaustiveAt` (G0.exhaustive,
given S0.*); `totalFunction_iff_exhaustive_freshOutputs`, `equivC_rcAdmissible_iff`,
`equivC_caseArrow_iff`, `equivC_exhaustiveAdmissible_iff`, `caseArrow_functional` and
`equivC_caseArrow_iff_member` (G1.D4, given S0.*); `copyDiscard_iff_totalFunction`, `copyLaw_tfae`
and `equivC_caseArrow_iff_member_copyLaw` (G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU).
Support: `ArrowRelTotalFunction`, `freshOutputsOneValue_of_determinate` and
`functional_of_rcAdmissible` (S0.sequent). Supplied here: nothing.

**Imports.** `CaseTyped.FreshNormalisation`, for `f°` (`rcAdmissible_freshNormal`,
`equivC_freshNormal`, `arrowRel_freshNormal_iff`); through it `CaseTyped.FreshVariables` (the
criterion), `CaseTyped.CopyLaw` (`copyLaw_holds`), D-2's `CaseTyped.ArrowRelations`
(`equivC_iff_arrowRel`, `exhaustiveAt_iff_arrowRel`) and IC6's `CaseTyped.InternalCompleteness`
(`memberIffExhaustive_holds`, and IC6 on R_c-shaped arrows over any signature,
`arrowSequent_iff_exhaustiveAt_at`, instantiated with `CaseTyped.CoPoints`' `genValue`).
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

/-! ## The arms of DT's four-way statement -/

section Arms

variable (S : SortSignature) in
/-- **`R_f` is a total function on `V_A`** (support; ledger S0.sequent; DT report §0, l. 72, "R_f is
a total function"): every closed value of `A` is related to exactly one output. -/
def ArrowRelTotalFunction (L : Location S) (i o : StableSite) (A : CaseSort S.Base)
    (f : RawConstellation signature) : Prop :=
  (∀ x, IsValue S A x → ∃ y, ArrowRel S L i o f x y) ∧
    ∀ x y y', ArrowRel S L i o f x y → ArrowRel S L i o f x y' → y = y'

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **A determinate arrow has no fresh output variable** (support; ledger S0.sequent; B19): a
variable of its output payload occurs in an input payload, and the arrow has one input ray in each
star. -/
theorem freshOutputsOneValue_of_determinate (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f) :
    FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f := by
  intro k s hs Γ hΓ p π q t hp hq x τ hxt hxπ hxτ
  exfalso
  obtain ⟨p', ℓ, t', hℓ, hp', hx'⟩ :=
    hd k s hs Γ hΓ x τ q hxτ (by rw [hq]; exact hasVar_siteRay hxt)
  obtain rfl := inputSite_arrow_iff.mp hℓ
  have e : p'.val = p.val := (arrowShape_of_rcShaped ha hb hf).uniq (k := k) (u := t') (u' := π)
    (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp']) (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp])
  obtain rfl : p' = p := Fin.ext e
  rw [hp] at hp'
  rw [← (LocalisedStellar.siteRay_inj hp').2.2] at hx'
  exact hxπ hx'

/-- **The relation of an R_c-admissible arrow is functional** (support; ledger S0.sequent): it has
no fresh output variable (`freshOutputsOneValue_of_determinate`), so the criterion's sufficiency
applies (`functional_of_freshOutputsOneValue`). -/
theorem functional_of_rcAdmissible (ha : κ a = some A) (hb : κ b = some B)
    (hg : RcAdmissible κ (arrowPlacement a b) g) :
    ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y' → y = y' :=
  functional_of_freshOutputsOneValue (arrowLocation_isCaseTyped ha hb).1
    (arrowLocation_isCaseTyped ha hb).2 (arrowShape_of_rcShaped ha hb hg.toRcShaped) hg.splits
    (freshOutputsOneValue_of_determinate ha hb hg.toRcShaped hg.determinate)

/-- **Arms (3) and (4): `R_f` is a total function iff `f` is exhaustive with one-value fresh
outputs** (generated; ledger G1.D4, given S0.*; DT report §0, ll. 72–73): exhaustive iff total
(`exhaustiveAt_iff_arrowRel`), and functional iff the fresh-variable criterion
(`arrowRel_functional_iff`). -/
theorem totalFunction_iff_exhaustive_freshOutputs (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) :
    ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f ↔
      ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f ∧
        FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f := by
  have hshape := arrowShape_of_rcShaped ha hb hf
  exact and_congr (exhaustiveAt_iff_arrowRel hshape).symm
    (arrowRel_functional_iff SortOracle.gen (arrowLocation_isCaseTyped ha hb).1
      (arrowLocation_isCaseTyped ha hb).2 hshape hf.splits)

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
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' := by
  constructor
  · rintro ⟨g, hg, hfg⟩ x y y' hy hy'
    have hrel := (equivC_iff_arrowRel SortOracle.gen ha hb hf hg.toRcShaped hne
      (exists_occurs_of_rcShaped hg.toRcShaped)).mp hfg
    exact functional_of_rcAdmissible ha hb hg x y y' ((hrel x y).mp hy) ((hrel x y').mp hy')
  · intro hfun
    exact ⟨_, rcAdmissible_freshNormal ha hb hf hne (freshOutputsOneValue_of_functional
      SortOracle.gen hfun), equivC_freshNormal ha hb hf hne⟩

/-- **Arm (2), as `M_c^gen` reads it: `f` is `≃_c` to an arrow of `M_c^gen` iff `R_f` is a total
function** (generated; ledger G1.D4, given S0.*; DT report §1.10, ll. 320–328): an arrow of
`M_c^gen` (`CaseArrow`) is an R_c-admissible member of `⊢ A^⊥, B`. (⇒) Its relation is total, a
member being exhaustive (IC6, `memberIffExhaustive_holds`), and functional; `≃_c` keeps the
relation. (⇐) `f°` is R_c-admissible (the criterion holds), exhaustive (its relation is `R_f`,
total), so a member (IC6, on its `RcAdmissible` domain), and `f ≃_c f°`. -/
theorem equivC_caseArrow_iff (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f := by
  constructor
  · rintro ⟨g, ⟨hg, hgm⟩, hfg⟩
    have hrel := (equivC_iff_arrowRel SortOracle.gen ha hb hf hg.toRcShaped hne
      (exists_occurs_of_rcShaped hg.toRcShaped)).mp hfg
    have hgex := (memberIffExhaustive_holds κ a b A B ha hb g hg).mp hgm
    have hgtot := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hg.toRcShaped)).mp hgex
    refine ⟨fun x hx => ?_, fun x y y' hy hy' => functional_of_rcAdmissible ha hb hg x y y'
      ((hrel x y).mp hy) ((hrel x y').mp hy')⟩
    obtain ⟨y, hy⟩ := hgtot x hx
    exact ⟨y, (hrel x y).mpr hy⟩
  · rintro ⟨htot, hfun⟩
    have hadm := rcAdmissible_freshNormal ha hb hf hne
      (freshOutputsOneValue_of_functional SortOracle.gen hfun)
    have hex : ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A
        (freshNormal (rootSite 1) B f) :=
      (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hadm.toRcShaped)).mpr fun x hx => by
        obtain ⟨y, hy⟩ := htot x hx
        exact ⟨y, (arrowRel_freshNormal_iff (arrowLocation_sortAt_output.trans hb) hf.typed).mpr hy⟩
    exact ⟨_, ⟨hadm, (memberIffExhaustive_holds κ a b A B ha hb _ hadm).mpr hex⟩,
      equivC_freshNormal ha hb hf hne⟩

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
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f := by
  refine Iff.trans ⟨fun ⟨g, hg, hgex, hfg⟩ => ⟨g, ⟨hg, (memberIffExhaustive_holds κ a b A B ha hb g
    hg).mpr hgex⟩, hfg⟩, fun ⟨g, ⟨hg, hgm⟩, hfg⟩ => ⟨g, hg, (memberIffExhaustive_holds κ a b A B ha
    hb g hg).mp hgm, hfg⟩⟩ (equivC_caseArrow_iff ha hb hf hne)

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
      ArrowRelTotalFunction genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) A f := by
  obtain ⟨hcopy, hdiscard⟩ := copyLaw_holds hMGU κ a b A B ha hb f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  rw [hcopy, hdiscard, exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)]
  exact And.comm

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
  ⟨copyDiscard_iff_totalFunction hMGU ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o,
    equivC_caseArrow_iff ha hb hf hne, (totalFunction_iff_exhaustive_freshOutputs ha hb hf).symm⟩

end Arms

/-! ## The K3 analogue -/

section K3

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **An arrow of `M_c^gen` is an R_c-shaped member whose relation is functional** (generated;
ledger G1.D4, given S0.*; DT report §1.10, l. 331): R_c-admissible, so R_c-shaped and functional
(`functional_of_rcAdmissible`). -/
theorem caseArrow_functional (ha : κ a = some A) (hb : κ b = some B) (hg : CaseArrow κ a b g) :
    RcShaped κ (arrowPlacement a b) g ∧ arrowSequent κ a b g ∧
      ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y' → y = y' :=
  ⟨hg.1.toRcShaped, hg.2, functional_of_rcAdmissible ha hb hg.1⟩

/-- **The K3 analogue, relationally** (generated; ledger G1.D4, given S0.*; DT report §1.10,
ll. 330–331: "M_c^gen(A,B) = (members satisfying the copy law)/≃_c"): a non-empty R_c-shaped `f` is
`≃_c` to an arrow of `M_c^gen` iff it is a member of `⊢ A^⊥, B` whose relation's fibres have at most
one element. A member is exhaustive (IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`), so
total, and `equivC_caseArrow_iff` applies. With `caseArrow_functional`, the `≃_c`-classes of the
arrows of `M_c^gen` are those of the R_c-shaped members whose relation is functional. Members that
are not R_c-shaped are not covered here: that every member is one is D1-a, proved in
`CaseTyped.Members`, which states this for every member. -/
theorem equivC_caseArrow_iff_member (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' →
            y = y' := by
  rw [equivC_caseArrow_iff ha hb hf hne, arrowSequent_iff_exhaustiveAt ha hb hf,
    exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)]
  rfl

/-- **The K3 analogue, with the copy law** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire
and L.hMGU; DT report §1.10, ll. 330–331; DT/GC record 7236434619 §1, "So M_c^gen(A, B) = {members
satisfying the copy law} / ≃_c"): with principal unifiers, a non-empty R_c-shaped `f` is `≃_c` to
an arrow of `M_c^gen` iff it is a member of `⊢ A^⊥, B` satisfying the copy law (`⅋` form, every
execution), by `copyLaw_holds`' copy clause. Every arrow of `M_c^gen` is such a member
(`caseArrow_functional`, with the same clause), so `M_c^gen(A, B)` is the set of `≃_c`-classes of
the R_c-shaped members of `⊢ A^⊥, B` satisfying the copy law. -/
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
              (Location.single (leafSite 3 .right) B))) E₁ E₂ := by
  rw [equivC_caseArrow_iff_member ha hb hf hne,
    (copyLaw_holds hMGU κ a b A B ha hb f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o).1]

end K3

end TranscendentalSyntax.MLL.CaseTyped
