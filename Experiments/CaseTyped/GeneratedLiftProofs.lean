import Experiments.CaseTyped.GeneratedLift
import Experiments.CaseTyped.Grounding

/-!
# R_c⁺: conservativity on the generated types, over any sort signature

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves, for every sort signature `S`, the three
statements of `CaseTyped.GeneratedLift`: reading the generated types in `S` changes no pair verdict,
no `≃_c`, no member of `⊢ A^⊥, B` and no case-defined arrow at a location or an assignment of the
generated types and R00 sites. It is the proof layer of the base owner of the extension of the
generated sorts that the review of #542 asks (6171532939, item 7: "Move the generic lift, unlift and
conservativity infrastructure out of Naturals to an owner for generated-sort extension, then the
generic embedding spec/proofs can live below both instances"), and the review of #548 sets next
(6173764333, item 6).

**What it proves.**
- *The pole sees a location through two things only* (`LocationsAgree`): its case-typed sites and
  its typed constellations. Two locations, over two sort signatures, that agree on both have the
  same pair verdicts (`LocationsAgree.psh_iff`), the same tests and members (`testsOf_eq`,
  `membersOf_eq`) and the same `≃_c` (`equivC_iff`). The case-typed sites alone fix the typed
  duality, the splits, H3_c, the skeleton and the trace shadows (`dualC_eq_of_caseTyped`, …,
  `shadowClassCount_iff_of_caseTyped`); the diagrams are carried across by reading their links in
  the other duality (`relinkDiagram`), which keeps the graph, the stars and the edges.
- *A generated type read back* (`unliftGenSort`): the partial inverse of `liftGenSort`, `none` as
  soon as a base sort occurs (`unliftGenSort_liftGenSort`, `liftGenSort_of_unliftGenSort`); the
  values of a lifted type are the type's (`isValue_liftGenSort_iff`).
- *A generated location read in any signature agrees with itself*
  (`locationsAgree_liftGenLocation`): its case-typed sites are the same, and a constellation is
  typed there in `S` iff it is in the base. A sort context is carried both ways (`liftCtx`,
  `unliftCtx`): a variable at a position of a lifted type has a lifted type (`inT_unliftCtx`), and
  an R00 variable stays one.
- *The sequents of generated atoms are the base's* (`interpC_liftGenAtoms`, `placedC_liftGenAtoms`,
  `arrowSequent_liftGenAtoms`), and so are R_c-shapedness, determinacy and the case-defined arrows
  (`rcShaped_liftGenAtoms_iff`, `rcAdmissible_liftGenAtoms_iff`, `caseArrow_liftGenAtoms_iff`).
- *The three statements, for every sort signature* (`conservativeVerdicts_at`,
  `conservativeEquivC_at`, `conservativeArrows_at`).

**Where they were, and their old names.** Until the helpers' consolidation every declaration here
was `CaseTyped.Naturals.Conservativity`'s, in the namespace `Naturals`, with the same text. They are
proved here under the same names in the base namespace. `CaseTyped.Naturals.Conservativity` keeps
each old name at its type, as a thin wrapper of the declaration here, and P3's three targets for N
and lists over 2 (`Naturals.conservativeVerdicts_holds`, `Naturals.conservativeEquivC_holds`,
`Naturals.conservativeArrows_holds`), the instances of the three `_at` theorems. Two keep their own
text there, and are this module's by definition: the structure `Naturals.LocationsAgree`, which a
wrapper could not be without changing its kind and losing its constructor and fields, and
`Naturals.unliftGenSort` (that module's header says why).

**Source contract.** The P3 reports, read-only in the Gate 0 notes (reports/IF-final-report.md,
reports/IK-final-report.md, reports/VIF-final-report.md, reports/VIK-final-report.md):
- IF report §1.11, ll. 423–426: "With sorted constructors, a typed constellation at finite-type or
  R00 sites contains no N- or L2-position … So verdicts and ≃_c on the finite types are unchanged";
  l. 436: "Nothing changes in the pole, the duality, the universe or the conventions";
- IK report §1.9, ll. 443–445: "At {i: A, o: B} with A and B finite, typing and sorted constructors
  exclude N-sorted variables, 0 and s. So the constellations, tests and verdicts are those of R_c⁺,
  unchanged"; "M_c^gen is the full subcategory of M_c^N on the finite types, with the same hom-sets,
  ≃_c and composition";
- VIF report §1.8, ll. 241–244 ("no typed constellation at finite-type or R00 sites contains z, s,
  nil, cons or an N- or L2-sorted variable, pads included"), and VIK report l. 40 and ll. 230–232
  ("Definitional (sorted constructors)");
- the reviews of #542 (6171532939, item 7) and of #548 (6173764333, item 6), for the placement.

**How the Lean proof departs from the sources' argument.** The sources argue that no new symbol and
no new variable occurs at finite-type or R00 sites. In Lean the new codes may occur at R00 positions
and in pads (`NoGenCtor` keeps only the generated constructors out; #506's reading choice, "Pads"),
in both signatures alike: `R00Payload` reads no code. So the proof does not exclude them; it shows
that both signatures type the same constellations, and that the pole reads nothing else of the
signature. What happens where the new codes stand at N is pinned by
`CaseTyped.Naturals.ConservativityCalibration`.

**What is not claimed.** Anything at a location with a site of a sort outside the generated types:
there the signatures differ, as they should. Nothing about executions or composition, which no
signature enters (`CompositeExecution` does not mention one). Conservativity over R00 (plan §1.2
(f)), a base target to come, is a different statement: it compares R_c⁺ with R00, not two
signatures of R_c⁺. Nothing about N or lists over 2: their targets are
`CaseTyped.Naturals.Targets`'.

**Choices made here.**
- *The unlift of a sort context keeps the lifted sorts and drops the others* (`unliftCtx`): a
  variable of a sort with a base sort occurs at no position of a generated location, so dropping
  its sort changes no typing.
- *The diagrams are carried by relinking* (`LinkDiagram.relink`) rather than by casting along the
  equality of the two dualities, so that the shadows' labels can be compared field by field.
- *The names are the extension's, in the base namespace*, so that each proof moved here keeps its
  text, and each old name in `Naturals` is a wrapper of the declaration of the same name here.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Generated here: `conservativeVerdicts_at` and
`conservativeEquivC_at` (G3.IC, given S0.*), and `conservativeArrows_at` (G3.PM, given S0.*).
Support, proved: the rest (`LocationsAgree` and its lemmas, the relinking of diagrams, the unlift,
the lifts of contexts and locations), G3.IC, but `arrowSequent_liftGenAtoms`,
`determinate_liftGenLocation_iff`, `rcShaped_liftGenAtoms_iff`, `rcAdmissible_liftGenAtoms_iff`
and `caseArrow_liftGenAtoms_iff`, G3.PM. Each row is the old name's, with this module and the base
scope. Supplied here: nothing.

**Imports.** `CaseTyped.GeneratedLift`, for the lifts (`liftGenSort`, `liftGenLocation`,
`liftGenAtoms`) and the three statements, and through it `CaseTyped.Targets` and the base's
definitions; `CaseTyped.Grounding`, for `InTWith.exists_of_hasVar`. No module of an extension and
no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The generated types inside a signature -/

section Lift

variable {S : SortSignature}

/-- **A sort of `S` read back as a generated type** (support; ledger G3.IC): `1`, sums and products
of generated types; `none` as soon as a base sort occurs. The partial inverse of `liftGenSort`. -/
def unliftGenSort (S : SortSignature) : CaseSort S.Base → Option (CaseSort genSignature.Base)
  | .one => some .one
  | .sum a b => (unliftGenSort S a).bind fun a' => (unliftGenSort S b).map fun b' => .sum a' b'
  | .prod a b => (unliftGenSort S a).bind fun a' => (unliftGenSort S b).map fun b' => .prod a' b'
  | .base _ => none

/-- (support; ledger G3.IC) -/
theorem unliftGenSort_liftGenSort :
    ∀ σ : CaseSort genSignature.Base, unliftGenSort S (liftGenSort S σ) = some σ
  | .one => rfl
  | .sum a b => by
      show (unliftGenSort S (liftGenSort S a)).bind _ = _
      rw [unliftGenSort_liftGenSort a, unliftGenSort_liftGenSort b]
      rfl
  | .prod a b => by
      show (unliftGenSort S (liftGenSort S a)).bind _ = _
      rw [unliftGenSort_liftGenSort a, unliftGenSort_liftGenSort b]
      rfl
  | .base b => nomatch (b : Empty)

/-- (support; ledger G3.IC) -/
theorem liftGenSort_of_unliftGenSort :
    ∀ {τ : CaseSort S.Base} {σ : CaseSort genSignature.Base},
      unliftGenSort S τ = some σ → liftGenSort S σ = τ
  | .one, _, h => by cases h; rfl
  | .sum a b, _, h => by
      cases ha : unliftGenSort S a with
      | none => simp [unliftGenSort, ha] at h
      | some a' =>
          cases hb : unliftGenSort S b with
          | none => simp [unliftGenSort, ha, hb] at h
          | some b' =>
              simp only [unliftGenSort, ha, hb, Option.bind_some, Option.map_some,
                Option.some.injEq] at h
              subst h
              show CaseSort.sum (liftGenSort S a') (liftGenSort S b') = _
              rw [liftGenSort_of_unliftGenSort ha, liftGenSort_of_unliftGenSort hb]
  | .prod a b, _, h => by
      cases ha : unliftGenSort S a with
      | none => simp [unliftGenSort, ha] at h
      | some a' =>
          cases hb : unliftGenSort S b with
          | none => simp [unliftGenSort, ha, hb] at h
          | some b' =>
              simp only [unliftGenSort, ha, hb, Option.bind_some, Option.map_some,
                Option.some.injEq] at h
              subst h
              show CaseSort.prod (liftGenSort S a') (liftGenSort S b') = _
              rw [liftGenSort_of_unliftGenSort ha, liftGenSort_of_unliftGenSort hb]
  | .base _, _, h => by cases h

/-- **A term of a generated type stays one, read in `S`** (support; ledger G3.IC), for conditions on
variables that correspond. -/
theorem inTWith_liftGenSort {V : Nat → CaseSort S.Base → Prop}
    {V' : Nat → CaseSort genSignature.Base → Prop} (hV : ∀ x σ, V' x σ → V x (liftGenSort S σ))
    {σ : CaseSort genSignature.Base} {t : Term signature} (h : InTWith genSignature V' σ t) :
    InTWith S V (liftGenSort S σ) t := by
  induction h with
  | var hv => exact .var (hV _ _ hv)
  | unit => exact .unit
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | @base c => exact nomatch (c : Empty)

/-- **A term of `S` at a lifted generated type is a term of that type** (support; ledger G3.IC): no
base constructor builds a lifted type. -/
theorem inTWith_of_liftGenSort {V : Nat → CaseSort S.Base → Prop}
    {V' : Nat → CaseSort genSignature.Base → Prop} (hV : ∀ x σ, V x (liftGenSort S σ) → V' x σ)
    {σ : CaseSort genSignature.Base} {t : Term signature}
    (h : InTWith S V (liftGenSort S σ) t) : InTWith genSignature V' σ t := by
  generalize hτ : liftGenSort S σ = τ at h
  induction h generalizing σ with
  | var hv =>
      subst hτ
      exact .var (hV _ _ hv)
  | unit =>
      cases σ with
      | one => exact .unit
      | sum _ _ => cases hτ
      | prod _ _ => cases hτ
      | base b => exact nomatch (b : Empty)
  | inl _ ih =>
      cases σ with
      | sum a b =>
          injection hτ with ha _
          exact .inl (ih ha)
      | one => cases hτ
      | prod _ _ => cases hτ
      | base b => exact nomatch (b : Empty)
  | inr _ ih =>
      cases σ with
      | sum a b =>
          injection hτ with _ hb
          exact .inr (ih hb)
      | one => cases hτ
      | prod _ _ => cases hτ
      | base b => exact nomatch (b : Empty)
  | pair _ _ ih₁ ih₂ =>
      cases σ with
      | prod a b =>
          injection hτ with ha hb
          exact .pair (ih₁ ha) (ih₂ hb)
      | one => cases hτ
      | sum _ _ => cases hτ
      | base b => exact nomatch (b : Empty)
  | base _ _ =>
      cases σ with
      | one => cases hτ
      | sum _ _ => cases hτ
      | prod _ _ => cases hτ
      | base b => exact nomatch (b : Empty)

/-- **The values of a lifted generated type are its values** (support; ledger G3.IC). -/
theorem isValue_liftGenSort_iff {σ : CaseSort genSignature.Base} {v : Term signature} :
    IsValue S (liftGenSort S σ) v ↔ IsValue genSignature σ v :=
  ⟨inTWith_of_liftGenSort (V := fun _ _ => False) (V' := fun _ _ => False) fun _ _ h => h,
    inTWith_liftGenSort (V := fun _ _ => False) (V' := fun _ _ => False) fun _ _ h => h⟩

/-- **A lifted generated type is inhabited** (support; ledger G3.IC). -/
theorem sortInhabited_liftGenSort (σ : CaseSort genSignature.Base) :
    SortInhabited S (liftGenSort S σ) :=
  let ⟨v, hv⟩ := sortInhabited_gen σ
  ⟨v, isValue_liftGenSort_iff.mpr hv⟩

/-- **A sort context of the generated types, read in `S`** (support; ledger G3.IC). -/
def liftCtx (S : SortSignature) (Γ : SortCtx genSignature) : SortCtx S :=
  fun x => (Γ x).map (liftGenSort S)

/-- **A sort context of `S`, cut down to the generated types** (support; ledger G3.IC): the
variables of a lifted generated type keep it, and the others become R00 variables. -/
def unliftCtx (Γ : SortCtx S) : SortCtx genSignature := fun x => (Γ x).bind (unliftGenSort S)

/-- (support; ledger G3.IC) -/
theorem inT_liftCtx {Γ : SortCtx genSignature} {σ : CaseSort genSignature.Base}
    {t : Term signature} (h : InT genSignature Γ σ t) : InT S (liftCtx S Γ) (liftGenSort S σ) t :=
  inTWith_liftGenSort (fun x s hx => ⟨show (Γ x).map _ = _ by rw [hx.1]; rfl,
    sortInhabited_liftGenSort s⟩) h

/-- (support; ledger G3.IC) -/
theorem inT_unliftCtx {Γ : SortCtx S} {σ : CaseSort genSignature.Base} {t : Term signature}
    (h : InT S Γ (liftGenSort S σ) t) : InT genSignature (unliftCtx Γ) σ t :=
  inTWith_of_liftGenSort (fun x s hx => ⟨show (Γ x).bind _ = _ by
    rw [hx.1, Option.bind_some, unliftGenSort_liftGenSort], sortInhabited_gen s⟩) h

/-- (support; ledger G3.IC) -/
theorem r00Payload_liftCtx {Γ : SortCtx genSignature} {t : Term signature}
    (h : R00Payload genSignature Γ t) : R00Payload S (liftCtx S Γ) t :=
  ⟨h.1, fun x hx => show (Γ x).map _ = none by rw [h.2.1 x hx]; rfl, h.2.2⟩

/-- (support; ledger G3.IC) -/
theorem r00Payload_unliftCtx {Γ : SortCtx S} {t : Term signature} (h : R00Payload S Γ t) :
    R00Payload genSignature (unliftCtx Γ) t :=
  ⟨h.1, fun x hx => show (Γ x).bind _ = none by rw [h.2.1 x hx]; rfl, h.2.2⟩

end Lift

/-! ## Generated locations, read in a signature -/

section Locations

variable {S : SortSignature}

/-- **The case-typed sites of a lifted location are its own** (support; ledger G3.IC). -/
theorem isCaseTyped_liftGenLocation {L : Location genSignature} {ℓ : StableSite} :
    (liftGenLocation S L).IsCaseTyped ℓ ↔ L.IsCaseTyped ℓ := by
  constructor
  · rintro ⟨τ, hℓ, hτ⟩
    obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.mp hτ
    exact ⟨σ, hℓ, hσ⟩
  · rintro ⟨σ, hℓ, hσ⟩
    exact ⟨liftGenSort S σ, hℓ, show (L.sortAt ℓ).map _ = _ by rw [hσ]; rfl⟩

/-- (support; ledger G3.IC) -/
theorem rayTyped_liftGenLocation {L : Location genSignature} {Γ : SortCtx genSignature}
    {r : Term signature} (h : RayTyped genSignature L Γ r) :
    RayTyped S (liftGenLocation S L) (liftCtx S Γ) r := by
  rcases h with ⟨b, ℓ, t, rfl, hℓ, ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩⟩ | hpad
  · exact .inl ⟨b, ℓ, t, rfl, hℓ, .inl ⟨liftGenSort S τ,
      show (L.sortAt ℓ).map _ = _ by rw [hτ]; rfl, inT_liftCtx ht⟩⟩
  · exact .inl ⟨b, ℓ, t, rfl, hℓ, .inr ⟨show (L.sortAt ℓ).map _ = _ by rw [hτ]; rfl,
      r00Payload_liftCtx ht⟩⟩
  · exact .inr (r00Payload_liftCtx hpad)

/-- (support; ledger G3.IC) -/
theorem rayTyped_unliftCtx {L : Location genSignature} {Γ : SortCtx S} {r : Term signature}
    (h : RayTyped S (liftGenLocation S L) Γ r) : RayTyped genSignature L (unliftCtx Γ) r := by
  rcases h with ⟨b, ℓ, t, rfl, hℓ, ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩⟩ | hpad
  · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hτ
    exact .inl ⟨b, ℓ, t, rfl, hℓ, .inl ⟨σ, hσ, inT_unliftCtx ht⟩⟩
  · exact .inl ⟨b, ℓ, t, rfl, hℓ, .inr ⟨Option.map_eq_none_iff.mp hτ, r00Payload_unliftCtx ht⟩⟩
  · exact .inr (r00Payload_unliftCtx hpad)

/-- **A sorted variable of a ray typed at a lifted location has a lifted type** (support; ledger
G3.IC): at a case-typed site it sits at a position of a lifted generated type, and an R00 position
holds no sorted variable. -/
theorem unliftCtx_of_rayTyped {L : Location genSignature} {Γ : SortCtx S} {r : Term signature}
    (h : RayTyped S (liftGenLocation S L) Γ r) {x : Nat} (hx : r.HasVar x) {τ : CaseSort S.Base}
    (hτx : Γ x = some τ) : ∃ σ, unliftCtx Γ x = some σ := by
  rcases h with ⟨b, ℓ, t, rfl, -, ⟨τ', hτ', ht⟩ | ⟨-, ht⟩⟩ | hpad
  · obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.mp hτ'
    obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar (inT_unliftCtx ht) (let ⟨_, h⟩ := hx; h)
    exact ⟨s, hs.1⟩
  · rw [ht.2.1 x (let ⟨_, h⟩ := hx; h)] at hτx
    cases hτx
  · rw [hpad.2.1 x hx] at hτx
    cases hτx

/-- **A constellation is typed at a lifted location iff it is at the location** (support; ledger
G3.IC). -/
theorem typed_liftGenLocation_iff {L : Location genSignature} {Φ : RawConstellation signature} :
    Typed S (liftGenLocation S L) Φ ↔ Typed genSignature L Φ :=
  ⟨fun h k s hs => let ⟨Γ, hΓ⟩ := h k s hs; ⟨unliftCtx Γ, fun i => rayTyped_unliftCtx (hΓ i)⟩,
    fun h k s hs => let ⟨Γ, hΓ⟩ := h k s hs
      ⟨liftCtx S Γ, fun i => rayTyped_liftGenLocation (hΓ i)⟩⟩

/-- **The union of lifted locations is the lifted union** (support; ledger G3.IC). -/
theorem liftGenLocation_union (L₁ L₂ : Location genSignature) :
    liftGenLocation S (L₁.union L₂) = (liftGenLocation S L₁).union (liftGenLocation S L₂) := by
  show Location.mk _ _ = Location.mk _ _
  congr 1
  funext ℓ
  show ((L₁.sortAt ℓ).or (L₂.sortAt ℓ)).map _ = ((L₁.sortAt ℓ).map _).or ((L₂.sortAt ℓ).map _)
  cases L₁.sortAt ℓ <;> rfl

/-- (support; ledger G3.IC) -/
theorem liftGenLocation_single (ℓ : StableSite) (τ : CaseSort genSignature.Base) :
    liftGenLocation S (Location.single ℓ τ) = Location.single ℓ (liftGenSort S τ) := by
  show Location.mk _ _ = Location.mk _ _
  congr 1
  funext ℓ'
  show (if ℓ' = ℓ then some τ else none).map _ = if ℓ' = ℓ then some _ else none
  split <;> rfl

/-- (support; ledger G3.IC) -/
theorem liftGenLocation_empty : liftGenLocation S (Location.empty : Location genSignature) =
    Location.empty :=
  rfl

end Locations

/-! ## The atoms: literals, formulas and placements -/

section Atoms

variable {S : SortSignature} (κ : Nat → Option (CaseSort genSignature.Base))

/-- (support; ledger G3.IC) -/
theorem literalLocation_liftGenAtoms (i : Nat) (ℓ : StableSite) :
    literalLocation (liftGenAtoms S κ) i ℓ = liftGenLocation S (literalLocation κ i ℓ) := by
  show Location.mk _ _ = Location.mk _ _
  congr 1
  funext ℓ'
  show (if ℓ' = ℓ then (κ i).map _ else none) = (if ℓ' = ℓ then κ i else none).map _
  split <;> rfl

/-- (support; ledger G3.IC) -/
theorem formulaLocation_liftGenAtoms : ∀ (C : Formula) (w : SequentVertex),
    formulaLocation (liftGenAtoms S κ) C w = liftGenLocation S (formulaLocation κ C w)
  | .atom i, w => by
      show Location.mk _ _ = Location.mk _ _
      congr 1
      funext ℓ'
      show (if ℓ' = .address w then (κ i).map _ else none) =
        (if ℓ' = .address w then κ i else none).map _
      split <;> rfl
  | .negAtom i, w => by
      show Location.mk _ _ = Location.mk _ _
      congr 1
      funext ℓ'
      show (if ℓ' = .address w then (κ i).map _ else none) =
        (if ℓ' = .address w then κ i else none).map _
      split <;> rfl
  | .tensor a b, w => by
      show (formulaLocation _ a _).union (formulaLocation _ b _) = _
      rw [formulaLocation_liftGenAtoms a, formulaLocation_liftGenAtoms b, ← liftGenLocation_union]
      rfl
  | .par a b, w => by
      show (formulaLocation _ a _).union (formulaLocation _ b _) = _
      rw [formulaLocation_liftGenAtoms a, formulaLocation_liftGenAtoms b, ← liftGenLocation_union]
      rfl

/-- (support; ledger G3.IC) -/
theorem placedLocation_liftGenAtoms : ∀ Θ : Placement,
    placedLocation (liftGenAtoms S κ) Θ = liftGenLocation S (placedLocation κ Θ)
  | [] => rfl
  | (C, w) :: Θ => by
      show (formulaLocation _ C w).union (placedLocation _ Θ) = _
      rw [formulaLocation_liftGenAtoms, placedLocation_liftGenAtoms Θ, ← liftGenLocation_union]
      rfl

/-- (support; ledger G3.IC) -/
theorem arrowLocation_liftGenAtoms (a b : Nat) :
    arrowLocation (liftGenAtoms S κ) a b = liftGenLocation S (arrowLocation κ a b) :=
  placedLocation_liftGenAtoms κ _

end Atoms

/-! ## What the pole reads of a location

The typed duality, the splits, H3_c, the skeleton and the trace shadows read a location through its
case-typed sites only; the universe reads its typing. Two locations, over two signatures, that agree
on both have the same verdicts. -/

section Congruence

variable {S₁ S₂ : SortSignature} {L₁ : Location S₁} {L₂ : Location S₂}

/-- **Two locations, possibly over two sort signatures, that the pole does not tell apart**
(support; ledger G3.IC): the same case-typed sites, and the same typed constellations. -/
structure LocationsAgree (L₁ : Location S₁) (L₂ : Location S₂) : Prop where
  /-- The same case-typed sites. -/
  caseTyped : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ
  /-- The same typed constellations. -/
  typed : ∀ Φ, Typed S₁ L₁ Φ ↔ Typed S₂ L₂ Φ

/-- **The typed duality reads only the case-typed sites** (support; ledger G3.IC). -/
theorem dualC_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    DualC L₁ = DualC L₂ := by
  funext x y
  apply propext
  constructor
  · rintro ⟨b, ℓ, t, u, hx, hy, ht, hu, hc⟩
    exact ⟨b, ℓ, t, u, hx, hy, ht, hu, hc.imp_left (hct ℓ).mp⟩
  · rintro ⟨b, ℓ, t, u, hx, hy, ht, hu, hc⟩
    exact ⟨b, ℓ, t, u, hx, hy, ht, hu, hc.imp_left (hct ℓ).mpr⟩

/-- **The alternatives read only the case-typed sites** (support; ledger G3.IC). -/
theorem isAlternative_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    IsAlternative L₁ = IsAlternative L₂ := by
  funext Φ k d
  apply propext
  unfold IsAlternative
  rw [hct d]

/-- (support; ledger G3.IC) -/
theorem splitsWellShaped_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {Φ : RawConstellation signature} : SplitsWellShaped L₁ Φ ↔ SplitsWellShaped L₂ Φ := by
  have e := isAlternative_eq_of_caseTyped hct
  constructor
  · intro h
    exact ⟨by rw [← e]; exact h.oneGuard, by rw [← e]; exact h.disjoint,
      by rw [← e]; exact h.oneSplit, by rw [← e]; exact h.even⟩
  · intro h
    exact ⟨by rw [e]; exact h.oneGuard, by rw [e]; exact h.disjoint,
      by rw [e]; exact h.oneSplit, by rw [e]; exact h.even⟩

/-- (support; ledger G3.IC) -/
theorem altIn_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    AltIn L₁ = AltIn L₂ := by
  funext M T k d
  unfold AltIn
  rw [isAlternative_eq_of_caseTyped hct]

/-- (support; ledger G3.IC) -/
theorem skelOf_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    SkelOf L₁ = SkelOf L₂ := by
  funext M T k p K
  unfold SkelOf
  rw [altIn_eq_of_caseTyped hct]

/-- (support; ledger G3.IC) -/
theorem partnerC_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    PartnerC L₁ = PartnerC L₂ := by
  funext X k p j q
  unfold PartnerC
  rw [dualC_eq_of_caseTyped hct]

/-- **H3_c reads only the case-typed sites** (support; ledger G3.IC). -/
theorem h3c_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {M T : RawConstellation signature} : H3c L₁ M T ↔ H3c L₂ M T := by
  have hs := fun {Φ} => splitsWellShaped_iff_of_caseTyped (Φ := Φ) hct
  have e₁ := skelOf_eq_of_caseTyped hct
  have e₂ := partnerC_eq_of_caseTyped hct
  constructor
  · intro h
    exact ⟨hs.mp h.splitsMember, hs.mp h.splitsTest, by rw [← e₁, ← e₂]; exact h.skeleton,
      by rw [← e₂]; exact h.oneRayPerStar⟩
  · intro h
    exact ⟨hs.mpr h.splitsMember, hs.mpr h.splitsTest, by rw [e₁, e₂]; exact h.skeleton,
      by rw [e₂]; exact h.oneRayPerStar⟩

/-- (support; ledger G3.IC) -/
theorem isBranch_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {Φ B : RawConstellation signature} : IsBranch L₁ Φ B ↔ IsBranch L₂ Φ B := by
  unfold IsBranch
  rw [isAlternative_eq_of_caseTyped hct]

/-- (support; ledger G3.IC) -/
theorem noInternalLinks_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {T : RawConstellation signature} : NoInternalLinks L₁ T ↔ NoInternalLinks L₂ T := by
  unfold NoInternalLinks
  rw [dualC_eq_of_caseTyped hct]

/-- (support; ledger G3.IC) -/
theorem vertexLabelOf_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    VertexLabelOf L₁ = VertexLabelOf L₂ := by
  funext M T k lab
  unfold VertexLabelOf
  rw [altIn_eq_of_caseTyped hct]

/-- (support; ledger G3.IC) -/
theorem endLabelOf_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    EndLabelOf L₁ = EndLabelOf L₂ := by
  funext M T k p lab
  unfold EndLabelOf
  rw [altIn_eq_of_caseTyped hct]

/-! ### Diagrams, read over another link relation -/

/-- **A diagram over `R`, read over `R'`** (support; ledger G3.IC), along `R ⊆ R'`: the same graph,
the same stars and the same edges, each edge's link read in `R'`. -/
def relinkDiagram {X : RawConstellation signature} {R R' : LinkRelation}
    (h : ∀ x y, R x y → R' x y) (δ : LinkDiagram X R) : LinkDiagram X R' where
  graph := δ.graph
  map :=
    { vertex := δ.map.vertex
      vertexDefined := δ.map.vertexDefined
      edge := fun e =>
        { source := (δ.map.edge e).source
          target := (δ.map.edge e).target
          left := (δ.map.edge e).left
          right := (δ.map.edge e).right
          link := h _ _ (δ.map.edge e).link }
      preservesSource := δ.map.preservesSource
      preservesTarget := δ.map.preservesTarget }
  connected := δ.connected
  rayInjective e f b c hbc := δ.rayInjective e f b c (by cases b <;> cases c <;> exact hbc)

section Relink

variable {X : RawConstellation signature} {R R' : LinkRelation}

/-- (support; ledger G3.IC) -/
theorem relinkDiagram_endPort (h : ∀ x y, R x y → R' x y) (δ : LinkDiagram X R)
    (e : Fin δ.graph.edgeCount) (b : Bool) :
    (relinkDiagram h δ).map.endPort e b = δ.map.endPort e b := by
  cases b <;> rfl

/-- **Relinking back gives the diagram** (support; ledger G3.IC): links are proofs. -/
theorem relinkDiagram_relinkDiagram (h : ∀ x y, R x y → R' x y) (h' : ∀ x y, R' x y → R x y)
    (δ : LinkDiagram X R) : relinkDiagram h' (relinkDiagram h δ) = δ :=
  rfl

/-- **Relinking keeps correctness and saturation**, for the same links both ways (support; ledger
G3.IC). -/
theorem relinkDiagram_correctSaturated (h : ∀ x y, R x y → R' x y)
    (h' : ∀ x y, R' x y → R x y) (δ : LinkDiagram X R) :
    (relinkDiagram h δ).CorrectSaturated ↔ δ.CorrectSaturated := by
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs p hp => ?_⟩
  · obtain ⟨out, d, h₁, h₂⟩ := hp
    obtain ⟨e, b, he⟩ := hs p ⟨out, ⟨d.source, d.target, d.left, d.right, h _ _ d.link⟩, h₁, h₂⟩
    exact ⟨e, b, (relinkDiagram_endPort h δ e b).symm.trans he⟩
  · obtain ⟨out, d, h₁, h₂⟩ := hp
    obtain ⟨e, b, he⟩ := hs p ⟨out, ⟨d.source, d.target, d.left, d.right, h' _ _ d.link⟩, h₁, h₂⟩
    exact ⟨e, b, (relinkDiagram_endPort h δ e b).trans he⟩

end Relink

/-- **A shadow isomorphism, at a location with the same case-typed sites** (support; ledger
G3.IC): the same bijections, between the relinked diagrams. -/
def shadowIsoRelink (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    (hD : ∀ x y, DualC L₁ x y → DualC L₂ x y) {M T : RawConstellation signature}
    {δ ε : PairDiagram L₁ M T} (i : ShadowIso L₁ M T δ ε) :
    ShadowIso L₂ M T (relinkDiagram hD δ) (relinkDiagram hD ε) where
  vertex := i.vertex
  edge := i.edge
  vertexLabel v lab := by
    rw [← vertexLabelOf_eq_of_caseTyped hct]
    exact i.vertexLabel v lab
  edgeEnds e := by
    have hE : ∀ k p lab, EndLabelOf L₂ M T k p lab ↔ EndLabelOf L₁ M T k p lab :=
      fun k p lab => by rw [endLabelOf_eq_of_caseTyped hct]
    obtain ⟨c, hc⟩ := i.edgeEnds e
    exact ⟨c, fun b => ⟨(hc b).1, fun lab =>
      (hE _ _ lab).trans (((hc b).2 lab).trans (hE _ _ lab).symm)⟩⟩

/-- **The shadow classes read only the case-typed sites** (support; ledger G3.IC): relinking the
diagrams in the other location's duality carries the correct saturated diagrams and their trace
shadows both ways. -/
theorem shadowClassCount_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {M T : RawConstellation signature} {n : Nat} :
    ShadowClassCount L₁ M T n ↔ ShadowClassCount L₂ M T n := by
  have hD := dualC_eq_of_caseTyped hct
  have h₁₂ : ∀ x y, DualC L₁ x y → DualC L₂ x y := fun x y h => hD ▸ h
  have h₂₁ : ∀ x y, DualC L₂ x y → DualC L₁ x y := fun x y h => hD ▸ h
  have hct' : ∀ ℓ, L₂.IsCaseTyped ℓ ↔ L₁.IsCaseTyped ℓ := fun ℓ => (hct ℓ).symm
  constructor
  · exact ClassCount.transfer (relinkDiagram h₁₂) (relinkDiagram h₂₁)
      (fun δ hδ => (relinkDiagram_correctSaturated h₁₂ h₂₁ δ).mpr hδ)
      (fun δ hδ => (relinkDiagram_correctSaturated h₂₁ h₁₂ δ).mpr hδ)
      (fun _ _ ⟨i⟩ => ⟨shadowIsoRelink hct' h₂₁ i⟩) (fun _ _ ⟨i⟩ => ⟨shadowIsoRelink hct h₁₂ i⟩)
  · exact ClassCount.transfer (relinkDiagram h₂₁) (relinkDiagram h₁₂)
      (fun δ hδ => (relinkDiagram_correctSaturated h₂₁ h₁₂ δ).mpr hδ)
      (fun δ hδ => (relinkDiagram_correctSaturated h₁₂ h₂₁ δ).mpr hδ)
      (fun _ _ ⟨i⟩ => ⟨shadowIsoRelink hct h₁₂ i⟩) (fun _ _ ⟨i⟩ => ⟨shadowIsoRelink hct' h₂₁ i⟩)

namespace LocationsAgree

variable (h : LocationsAgree L₁ L₂)
include h

/-- (support; ledger G3.IC) -/
theorem universeOne_iff {Φ : RawConstellation signature} :
    UniverseOne L₁ Φ ↔ UniverseOne L₂ Φ :=
  and_congr (h.typed Φ) Iff.rfl

/-- (support; ledger G3.IC) -/
theorem pairUniverseCore_iff {M T : RawConstellation signature} :
    PairUniverseCore L₁ M T ↔ PairUniverseCore L₂ M T :=
  ⟨fun hU => ⟨h.universeOne_iff.mp hU.member, h.universeOne_iff.mp hU.test,
      (h3c_iff_of_caseTyped h.caseTyped).mp hU.h3c⟩,
    fun hU => ⟨h.universeOne_iff.mpr hU.member, h.universeOne_iff.mpr hU.test,
      (h3c_iff_of_caseTyped h.caseTyped).mpr hU.h3c⟩⟩

/-- (support; ledger G3.IC) -/
theorem pairUniverse_iff {M T : RawConstellation signature} :
    PairUniverse L₁ M T ↔ PairUniverse L₂ M T :=
  ⟨fun hU => ⟨h.pairUniverseCore_iff.mp hU.core,
      let ⟨n, hn⟩ := hU.finite; ⟨n, (shadowClassCount_iff_of_caseTyped h.caseTyped).mp hn⟩⟩,
    fun hU => ⟨h.pairUniverseCore_iff.mpr hU.core,
      let ⟨n, hn⟩ := hU.finite; ⟨n, (shadowClassCount_iff_of_caseTyped h.caseTyped).mpr hn⟩⟩⟩

/-- **Locations that agree have the same pair verdicts** (support; ledger G3.IC). -/
theorem psh_iff {M T : RawConstellation signature} : PSh L₁ M T ↔ PSh L₂ M T :=
  and_congr h.pairUniverse_iff (shadowClassCount_iff_of_caseTyped h.caseTyped)

/-- (support; ledger G3.IC) -/
theorem testUniverse_iff {T : RawConstellation signature} :
    TestUniverse L₁ T ↔ TestUniverse L₂ T :=
  and_congr h.universeOne_iff (noInternalLinks_iff_of_caseTyped h.caseTyped)

/-- **Locations that agree have the same `≃_c`** (support; ledger G3.IC): the same tests, with the
same verdicts. -/
theorem equivC_iff {f g : RawConstellation signature} : EquivC L₁ f g ↔ EquivC L₂ f g := by
  constructor
  · intro hfg T hT
    rw [← h.psh_iff, ← h.psh_iff]
    exact hfg T (h.testUniverse_iff.mpr hT)
  · intro hfg T hT
    rw [h.psh_iff, h.psh_iff]
    exact hfg T (h.testUniverse_iff.mp hT)

/-- **Locations that agree have the same tests of every set of members** (support; ledger G3.IC).
-/
theorem testsOf_eq : testsOf L₁ = testsOf L₂ := by
  funext A Φ
  apply propext
  exact and_congr h.testUniverse_iff (forall_congr' fun _ => imp_congr_right fun _ => h.psh_iff)

/-- **Locations that agree have the same members of every set of tests** (support; ledger G3.IC). -/
theorem membersOf_eq : membersOf L₁ = membersOf L₂ := by
  funext B Φ
  apply propext
  exact and_congr h.universeOne_iff (forall_congr' fun _ => imp_congr_right fun _ => h.psh_iff)

end LocationsAgree

end Congruence

/-! ## The generated fragment, read in a signature -/

section Generated

variable {S : SortSignature}

/-- **A generated location, read in any signature, agrees with itself** (support; ledger G3.IC): the
same case-typed sites, and the same typed constellations. -/
theorem locationsAgree_liftGenLocation (L : Location genSignature) :
    LocationsAgree (liftGenLocation S L) L :=
  ⟨fun _ => isCaseTyped_liftGenLocation, fun _ => typed_liftGenLocation_iff⟩

/-- (support; ledger G3.IC) -/
theorem psh_liftGenLocation_iff {L : Location genSignature} {M T : RawConstellation signature} :
    PSh (liftGenLocation S L) M T ↔ PSh L M T :=
  (locationsAgree_liftGenLocation L).psh_iff

/-- (support; ledger G3.IC) -/
theorem equivC_liftGenLocation_iff {L : Location genSignature} {f g : RawConstellation signature} :
    EquivC (liftGenLocation S L) f g ↔ EquivC L f g :=
  (locationsAgree_liftGenLocation L).equivC_iff

/-- (support; ledger G3.IC) -/
theorem testsOf_liftGenLocation (L : Location genSignature) :
    testsOf (liftGenLocation S L) = testsOf L :=
  (locationsAgree_liftGenLocation L).testsOf_eq

/-- (support; ledger G3.IC) -/
theorem membersOf_liftGenLocation (L : Location genSignature) :
    membersOf (liftGenLocation S L) = membersOf L :=
  (locationsAgree_liftGenLocation L).membersOf_eq

/-- (support; ledger G3.IC) -/
theorem basisPoints_liftGenSort (τ : CaseSort genSignature.Base) (ℓ : StableSite) :
    basisPoints S (liftGenSort S τ) ℓ = basisPoints genSignature τ ℓ := by
  funext Φ
  apply propext
  exact exists_congr fun _ => and_congr isValue_liftGenSort_iff Iff.rfl

/-- **The type of a lifted generated type is its type** (support; ledger G3.IC). -/
theorem caseType_liftGenSort (τ : CaseSort genSignature.Base) (ℓ : StableSite) :
    caseType (liftGenSort S τ) ℓ = caseType τ ℓ := by
  show membersOf (Location.single ℓ (liftGenSort S τ))
      (testsOf (Location.single ℓ (liftGenSort S τ)) (basisPoints S (liftGenSort S τ) ℓ)) =
    membersOf (Location.single ℓ τ) (testsOf (Location.single ℓ τ) (basisPoints genSignature τ ℓ))
  rw [← liftGenLocation_single, membersOf_liftGenLocation, testsOf_liftGenLocation,
    basisPoints_liftGenSort]

/-- (support; ledger G3.IC) -/
theorem tensorC_liftGenLocation (L₁ L₂ : Location genSignature) (A B : PreBehaviour signature) :
    tensorC (liftGenLocation S L₁) (liftGenLocation S L₂) A B = tensorC L₁ L₂ A B := by
  unfold tensorC
  rw [← liftGenLocation_union, membersOf_liftGenLocation, testsOf_liftGenLocation]

/-- (support; ledger G3.IC) -/
theorem parC_liftGenLocation (L₁ L₂ : Location genSignature) (A B : PreBehaviour signature) :
    parC (liftGenLocation S L₁) (liftGenLocation S L₂) A B = parC L₁ L₂ A B := by
  unfold parC
  rw [← liftGenLocation_union, membersOf_liftGenLocation, testsOf_liftGenLocation,
    testsOf_liftGenLocation, testsOf_liftGenLocation]

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- (support; ledger G3.IC) -/
theorem posLiteral_liftGenAtoms (i : Nat) (ℓ : StableSite) :
    posLiteral (liftGenAtoms S κ) i ℓ = posLiteral κ i ℓ := by
  unfold posLiteral
  rw [literalLocation_liftGenAtoms]
  cases h : κ i with
  | none =>
      have h' : liftGenAtoms S κ i = none := by
        show (κ i).map _ = none
        rw [h]
        rfl
      rw [h']
      dsimp only
      rw [membersOf_liftGenLocation, testsOf_liftGenLocation]
  | some τ =>
      have h' : liftGenAtoms S κ i = some (liftGenSort S τ) := by
        show (κ i).map _ = _
        rw [h]
        rfl
      rw [h']
      dsimp only
      rw [membersOf_liftGenLocation, caseType_liftGenSort]

/-- (support; ledger G3.IC) -/
theorem negLiteral_liftGenAtoms (i : Nat) (ℓ : StableSite) :
    negLiteral (liftGenAtoms S κ) i ℓ = negLiteral κ i ℓ := by
  unfold negLiteral
  cases h : κ i with
  | none =>
      have h' : liftGenAtoms S κ i = none := by
        show (κ i).map _ = none
        rw [h]
        rfl
      rw [h']
      dsimp only
      rw [literalLocation_liftGenAtoms, membersOf_liftGenLocation, posLiteral_liftGenAtoms]
  | some τ =>
      have h' : liftGenAtoms S κ i = some (liftGenSort S τ) := by
        show (κ i).map _ = _
        rw [h]
        rfl
      rw [h']
      dsimp only
      rw [caseType_liftGenSort]

/-- **The interpretation of a formula over generated atoms is the base's** (support; ledger
G3.IC). -/
theorem interpC_liftGenAtoms : ∀ (C : Formula) (w : SequentVertex),
    interpC (liftGenAtoms S κ) C w = interpC κ C w
  | .atom i, _ => posLiteral_liftGenAtoms κ i _
  | .negAtom i, _ => negLiteral_liftGenAtoms κ i _
  | .tensor a b, w => by
      rw [interpC, interpC, formulaLocation_liftGenAtoms, formulaLocation_liftGenAtoms,
        interpC_liftGenAtoms a, interpC_liftGenAtoms b, tensorC_liftGenLocation]
  | .par a b, w => by
      rw [interpC, interpC, formulaLocation_liftGenAtoms, formulaLocation_liftGenAtoms,
        interpC_liftGenAtoms a, interpC_liftGenAtoms b, parC_liftGenLocation]

/-- (support; ledger G3.IC) -/
theorem testsC_liftGenAtoms (C : Formula) (w : SequentVertex) :
    testsC (liftGenAtoms S κ) C w = testsC κ C w := by
  unfold testsC
  rw [formulaLocation_liftGenAtoms, interpC_liftGenAtoms, testsOf_liftGenLocation]

/-- (support; ledger G3.IC) -/
theorem placedTestsC_liftGenAtoms : ∀ Θ : Placement,
    placedTestsC (liftGenAtoms S κ) Θ = placedTestsC κ Θ
  | [] => rfl
  | (C, w) :: Θ => by
      rw [placedTestsC, placedTestsC, testsC_liftGenAtoms, placedTestsC_liftGenAtoms Θ]

/-- **The members of a placement of generated atoms are the base's** (support; ledger G3.IC). -/
theorem placedC_liftGenAtoms (Θ : Placement) : placedC (liftGenAtoms S κ) Θ = placedC κ Θ := by
  unfold placedC
  rw [placedLocation_liftGenAtoms, placedTestsC_liftGenAtoms, membersOf_liftGenLocation]

/-- **The members of `⊢ A^⊥, B` between generated types are the base's** (support; ledger G3.PM). -/
theorem arrowSequent_liftGenAtoms (a b : Nat) :
    arrowSequent (liftGenAtoms S κ) a b = arrowSequent κ a b :=
  placedC_liftGenAtoms κ _

variable {κ}

/-- **Determinacy at a lifted location** (support; ledger G3.PM): a sorted variable of a typed star
has a lifted type, so the two readings quantify over the same variables. -/
theorem determinate_liftGenLocation_iff {L : Location genSignature} {Θ : Placement}
    {Φ : RawConstellation signature} :
    Determinate (liftGenLocation S L) Θ Φ ↔ Determinate L Θ Φ := by
  constructor
  · intro h k s hs Γ hΓ x τ i hx hv
    exact h k s hs (liftCtx S Γ) (fun j => rayTyped_liftGenLocation (hΓ j)) x (liftGenSort S τ) i
      (show (Γ x).map _ = _ by rw [hx]; rfl) hv
  · intro h k s hs Γ hΓ x τ i hx hv
    obtain ⟨σ, hσ⟩ := unliftCtx_of_rayTyped (hΓ i) hv hx
    exact h k s hs (unliftCtx Γ) (fun j => rayTyped_unliftCtx (hΓ j)) x σ i hσ hv

/-- **R_c-shapedness over generated atoms is the base's** (support; ledger G3.PM). -/
theorem rcShaped_liftGenAtoms_iff {Θ : Placement} {Φ : RawConstellation signature} :
    RcShaped (liftGenAtoms S κ) Θ Φ ↔ RcShaped κ Θ Φ := by
  have hL := placedLocation_liftGenAtoms (S := S) κ Θ
  have hct : ∀ ℓ, (placedLocation (liftGenAtoms S κ) Θ).IsCaseTyped ℓ ↔
      (placedLocation κ Θ).IsCaseTyped ℓ := fun ℓ => by
    rw [hL]
    exact isCaseTyped_liftGenLocation
  have hT : Typed S (placedLocation (liftGenAtoms S κ) Θ) Φ ↔
      Typed genSignature (placedLocation κ Θ) Φ := by
    rw [hL]
    exact typed_liftGenLocation_iff
  have e := isAlternative_eq_of_caseTyped hct
  constructor
  · intro h
    exact ⟨h.support, hT.mp h.typed, (splitsWellShaped_iff_of_caseTyped hct).mp h.splits,
      h.oneInput, by rw [← e]; exact h.splitsAtInputs,
      fun B hB => h.branches B ((isBranch_iff_of_caseTyped hct).mpr hB)⟩
  · intro h
    exact ⟨h.support, hT.mpr h.typed, (splitsWellShaped_iff_of_caseTyped hct).mpr h.splits,
      h.oneInput, by rw [e]; exact h.splitsAtInputs,
      fun B hB => h.branches B ((isBranch_iff_of_caseTyped hct).mp hB)⟩

/-- **R_c-admissibility over generated atoms is the base's** (support; ledger G3.PM). -/
theorem rcAdmissible_liftGenAtoms_iff {Θ : Placement} {Φ : RawConstellation signature} :
    RcAdmissible (liftGenAtoms S κ) Θ Φ ↔ RcAdmissible κ Θ Φ := by
  have hL := placedLocation_liftGenAtoms (S := S) κ Θ
  constructor
  · intro h
    refine ⟨rcShaped_liftGenAtoms_iff.mp h.toRcShaped, ?_⟩
    have hd := h.determinate
    rw [hL] at hd
    exact determinate_liftGenLocation_iff.mp hd
  · intro h
    refine ⟨rcShaped_liftGenAtoms_iff.mpr h.toRcShaped, ?_⟩
    show Determinate (placedLocation (liftGenAtoms S κ) Θ) Θ Φ
    rw [hL]
    exact determinate_liftGenLocation_iff.mpr h.determinate

/-- **The case-defined arrows between generated types are the base's** (support; ledger G3.PM). -/
theorem caseArrow_liftGenAtoms_iff {a b : Nat} {f : RawConstellation signature} :
    CaseArrow (liftGenAtoms S κ) a b f ↔ CaseArrow κ a b f := by
  unfold CaseArrow
  rw [arrowSequent_liftGenAtoms]
  exact and_congr rcAdmissible_liftGenAtoms_iff Iff.rfl

end Generated

/-! ## The three statements, for every sort signature -/

/-- **Conservativity of the verdicts, for every sort signature** (generated; ledger G3.IC, given
S0.*; IF report §1.11, ll. 423–426; IK report §1.9, ll. 443–444): a generated location, read in `S`,
gives every pair the base's verdict. `Naturals.conservativeVerdicts_at` is this, under its old
name, and P3's `Naturals.conservativeVerdicts_holds` its instance at N and at lists over 2. -/
theorem conservativeVerdicts_at (S : SortSignature) : ConservativeVerdicts S :=
  fun _ _ _ => psh_liftGenLocation_iff

/-- **Conservativity of `≃_c`, for every sort signature** (generated; ledger G3.IC, given S0.*; IF
report ll. 425–426; IK report l. 112). `Naturals.conservativeEquivC_at` is this, under its old
name. -/
theorem conservativeEquivC_at (S : SortSignature) : ConservativeEquivC S :=
  fun _ _ _ => equivC_liftGenLocation_iff

/-- **Conservativity of the members and of the case-defined arrows, for every sort signature**
(generated; ledger G3.PM, given S0.*; IK report l. 445; IF report l. 426).
`Naturals.conservativeArrows_at` is this, under its old name. -/
theorem conservativeArrows_at (S : SortSignature) : ConservativeArrows S :=
  fun κ a b f => ⟨by rw [arrowSequent_liftGenAtoms], caseArrow_liftGenAtoms_iff⟩

end TranscendentalSyntax.MLL.CaseTyped
