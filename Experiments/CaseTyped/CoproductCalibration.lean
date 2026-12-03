import Experiments.CaseTyped.Coproducts
import Experiments.CaseTyped.CompositionCalibration

/-!
# R_c⁺: calibration of the copairing

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds the fixtures of `CaseTyped.Coproducts`, the
copairing by tagged guards that item 9 of the review of #519 (6156069189) asks for: "sum coproduct
with supplied injections/copairing … explicitly tag guard branches, preserve scope and pads as
appropriate". Each fixture states existence apart from its clauses about every copairing and every
execution: a copairing exists with no hypothesis, the composites exist under `HMGU`, and the
clauses that quantify over them take no `HMGU`. Nothing imports this module.

**What it proves.**
- *Summands of different sorts* (`calCopairing_heterogeneous`): `[id_2, ι₂] : 2 + 1 → 2`, the
  identity of `2` beside the injection `1 → 1 + 1`. The summands `2` and `1` differ. Every
  copairing is a case-defined arrow with exactly two occurrences, relating `inl u` to `u` and
  `inr ⋆` to `inr ⋆` and nothing else; every composite of `ι₁` with it is `≃_c` to `id_2`, and of
  `ι₂` to the injection.
- *Two arrows with different numbers of branches* (`calCopairing_branches`): `[η_2, id_2] :
  2 + 2 → 2`, the identity of `2` presented with two closed branches (`calEtaTwo`) beside the
  identity presented with one generic branch. Every copairing has exactly three occurrences, is a
  case-defined arrow, has the codiagonal as its relation, and is `≃_c` to every copairing of
  `id_2` with itself, which has two occurrences: the class of a copairing does not see the number
  of branches of its operands.
- *Two arrows with the same variable names* (`calCopairing_sameVariables`): `[id_2, id_2] :
  2 + 2 → 2`, both operands the one constellation `[+i(x), −o(x)]`. The written-out copairing's
  stars are literally `[+i(inl x), −o(x)]` and `[+i(inr x), −o(x)]`, the name `x` kept in both
  (`calCodiagonal_stars`); every copairing is a case-defined arrow with exactly two occurrences,
  and its relation is exactly the codiagonal, `(inl y, y)` and `(inr y, y)` for the values `y` of
  `2`; so `inl (inl ⋆)` goes to `inl ⋆` through one star while `inr (inr ⋆)` goes to `inr ⋆`
  through the other: the two stars' variables are scoped apart.
- *η outside the case-defined arrows* (`calCopairing_etaAtMember`): `h = [+i(x), −o(y)]`
  (`calFreshOutput`) at `B + C → A`, a member of `⊢ (B + C)^⊥, A` that is no case-defined arrow,
  its output being a fresh variable. Every copairing of every composite of `ι₁` with `h` and
  every composite of `ι₂` with `h` is a member, is `≃_c` to `h`, and has `h`'s relation, every
  value to every value. So the coproduct's η does not fail at a member that is no function, where
  the product's does (`CaseTyped.PairingCalibration`'s `calPairing_etaFails`).
- Support: counting through a bijection (`exists_two_of_bijection`,
  `exists_three_of_bijection`), the occurrences of the operands (`occurrence_idArrow_eq`,
  `occurrence_twoRayStar_eq`, `calEtaTwo_occurrences`), their membership and relations
  (`calEtaTwo_caseArrow`, `arrowRel_calEtaTwo`, `arrowRel_idArrow_arrowTyping`), and the
  codiagonal (`codiagonalRel`, `arrowRel_codiagonal`).

**Source contract.** The review of #519 (6156069189), item 9, quoted above, and its item 1: "Use
independently scoped variables even when the operands' external site labels and local variable
names coincide". The brief of this step asks for these three fixtures: "summands of different
sorts; two arrows with different numbers of branches; a copairing whose two arrows use the same
variable names, with its relation exact". TFb's record 7230026267 §2, l. 64, "[f, g]∘inl ~ps f",
for β, here up to `≃_c`. `calEtaTwo` and `calFreshOutput` are #497's fixtures
(`CaseTyped.CompositionCalibration`).

**What is not claimed.** Nothing beyond `CaseTyped.Coproducts`: no initial object, nothing about
empty types, no coproduct among members (the η fixture is a law of the construction at one
member, not a universal property there), no distributivity, naturality, associator or symmetry.
That a shared scope would change a copairing's relation is not claimed either: in this regime a
star's variables are its own, and the fixture records that the copairing keeps it so.

**Choices made here.**
- *The operands are existing constellations*: `Fixtures.idArrow`, `injArrow`, and #497's
  `calEtaTwo` and `calFreshOutput`; no new operand is defined.
- *Counts are stated on occurrences*, as `CaseTyped.PairingCalibration` states them: two or three
  distinct occurrences that are all of them.
- *The codiagonal is a relation on terms* (`codiagonalRel`), so that two fixtures share its
  statement.
- *The η fixture is at every `A`, `B` and `C`*: `calFreshOutput`'s lemmas are.

**Choice.** `Classical.choice` enters through `CaseTyped.Coproducts`' closure and laws (IC6, D1-b,
`CompositeExecution`). Its users here: `calEtaTwo_caseArrow`, `arrowRel_calEtaTwo`,
`calCopairing_heterogeneous`, `calCopairing_branches`, `calCopairing_sameVariables` and
`calCopairing_etaAtMember`. Choice-free: `exists_two_of_bijection`, `exists_three_of_bijection`,
`occurrence_idArrow_eq`, `occurrence_twoRayStar_eq`, `calEtaTwo_occurrences`,
`arrowRel_idArrow_arrowTyping`, `codiagonalRel`, `arrowRel_codiagonal` and
`calCodiagonal_stars`.

**Ledger** (plan §4). Scope: base. Calibration: `calCopairing_heterogeneous`,
`calCopairing_branches`, `calCopairing_sameVariables` and `calCopairing_etaAtMember` (G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; proved); `calCodiagonal_stars` (G1.comp, given S0.* and
S1.syntax; proved); `calEtaTwo_caseArrow` and `arrowRel_calEtaTwo` (G1.comp, given S0.*; proved);
the data `codiagonalRel`. Support, proved:
`exists_two_of_bijection` and `exists_three_of_bijection` (no item); `occurrence_idArrow_eq`,
`occurrence_twoRayStar_eq`, `calEtaTwo_occurrences`, `arrowRel_idArrow_arrowTyping` and
`arrowRel_codiagonal` (S0.sequent). Supplied here: nothing.

**Imports.** `CaseTyped.Coproducts`, for the copairing and its laws; through it
`CaseTyped.TerminalObject` and `CaseTyped.ArrowCategory` (`caseArrow_groundSplit_values`,
`units_arrowTyping`, `arrowRel_identity`). `CaseTyped.CompositionCalibration`, for #497's operands
`calEtaTwo` and `calFreshOutput` with their lemmas. `LocalisedStellar.mapRays_listStar`. Nothing
imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Counting through a bijection -/

section Counting

variable {α β γ : Type}

/-- **A type in bijection with the sum of two one-element types has exactly two elements**
(support): the two images, distinct, and every element one of them. No choice. -/
theorem exists_two_of_bijection (key : IndexBijection α (β ⊕ γ)) {b₀ : β} (hb : ∀ b, b = b₀)
    {c₀ : γ} (hc : ∀ c, c = c₀) : ∃ x y : α, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨key.backward (.inl b₀), key.backward (.inr c₀), fun h => ?_, fun z => ?_⟩
  · have e := congrArg key.forward h
    rw [key.rightInv, key.rightInv] at e
    cases e
  · rcases hz : key.forward z with b | c
    · exact .inl ((key.leftInv z).symm.trans (by rw [hz, hb b]))
    · exact .inr ((key.leftInv z).symm.trans (by rw [hz, hc c]))

/-- **A type in bijection with the sum of a two-element type and a one-element type has exactly
three elements** (support). No choice. -/
theorem exists_three_of_bijection (key : IndexBijection α (β ⊕ γ)) {b₀ b₁ : β} (hne : b₀ ≠ b₁)
    (hb : ∀ b, b = b₀ ∨ b = b₁) {c₀ : γ} (hc : ∀ c, c = c₀) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ w, w = x ∨ w = y ∨ w = z := by
  refine ⟨key.backward (.inl b₀), key.backward (.inl b₁), key.backward (.inr c₀), fun h => ?_,
    fun h => ?_, fun h => ?_, fun w => ?_⟩
  · have e := congrArg key.forward h
    rw [key.rightInv, key.rightInv] at e
    exact hne (Sum.inl.inj e)
  · have e := congrArg key.forward h
    rw [key.rightInv, key.rightInv] at e
    cases e
  · have e := congrArg key.forward h
    rw [key.rightInv, key.rightInv] at e
    cases e
  · rcases hw : key.forward w with b | c
    · rcases hb b with rfl | rfl
      · exact .inl ((key.leftInv w).symm.trans (by rw [hw]))
      · exact .inr (.inl ((key.leftInv w).symm.trans (by rw [hw])))
    · exact .inr (.inr ((key.leftInv w).symm.trans (by rw [hw, hc c])))

end Counting

/-! ## The operands -/

section Operands

/-- **The identity has one occurrence** (support; ledger S0.sequent), at `0`. No choice. -/
theorem occurrence_idArrow_eq (k : Fixtures.idArrow.Occurrence) : k = ⟨0, rfl⟩ :=
  Subtype.ext (idArrow_apply (Option.some_get k.property).symm).1

/-- **A one-star arrow has one occurrence** (support; ledger S0.sequent), at `0`. No choice. -/
theorem occurrence_twoRayStar_eq {a b : StableSite} {s t : Term signature}
    (k : (twoRayStar a s b t).Occurrence) : k = ⟨0, rfl⟩ :=
  Subtype.ext (twoRayStar_isSome k.property)

/-- **`η_2` has exactly two occurrences** (support; ledger S0.sequent), at `0` and `1`, its two
closed branches. No choice. -/
theorem calEtaTwo_occurrences (k : calEtaTwo.Occurrence) : k = ⟨0, rfl⟩ ∨ k = ⟨1, rfl⟩ := by
  rcases calEtaTwo_isSome k.property with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (Subtype.ext h)

/-- **`η_2` is a case-defined arrow `2 → 2`** (calibration; ledger G1.comp, given S0.*): the ground
split of the identity on the values of `2` (`caseArrow_groundSplit_values`). -/
theorem calEtaTwo_caseArrow : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 calEtaTwo :=
  (caseArrow_groundSplit_values (A := Fixtures.two) (B := Fixtures.two) (u := fun c => c)
    fun _ hx => hx).1

/-- **The relation of `η_2` is the identity of `V_2`** (calibration; ledger G1.comp, given S0.*). -/
theorem arrowRel_calEtaTwo (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0)
        (rootSite 1) calEtaTwo x y ↔ IsValue genSignature Fixtures.two x ∧ y = x :=
  (caseArrow_groundSplit_values (A := Fixtures.two) (B := Fixtures.two) (u := fun c => c)
    fun _ hx => hx).2 x y

/-- **The relation of the identity, at the fixed typing** (support; ledger S0.sequent):
`arrowRel_identity`, read as "a value, and its output is itself". No choice. -/
theorem arrowRel_idArrow_arrowTyping (A : CaseSort genSignature.Base) (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0) (rootSite 1)
        Fixtures.idArrow x y ↔ IsValue genSignature A x ∧ y = x :=
  (arrowRel_identity idArrow_eq_listStar A x y).trans
    ⟨fun ⟨e, h⟩ => ⟨h, e.symm⟩, fun ⟨h, e⟩ => ⟨e.symm, h⟩⟩

/-- **The codiagonal of `A`** (calibration, data; ledger G1.comp): the relation of `[id_A, id_A]`,
`(inl y, y)` and `(inr y, y)` for the closed values `y` of `A`. -/
def codiagonalRel (A : CaseSort genSignature.Base) (x y : Term signature) : Prop :=
  IsValue genSignature A y ∧ (x = inlTerm y ∨ x = inrTerm y)

/-- **A copairing of two arrows whose relations are the identity has the codiagonal as its
relation** (support; ledger S0.sequent): from the copairing's relation (`copairOf_caseArrow`). An
equality of relations. No choice. -/
theorem arrowRel_codiagonal {A : CaseSort genSignature.Base} {f g F : RawConstellation signature}
    (hf : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0)
      (rootSite 1) f x y ↔ IsValue genSignature A x ∧ y = x)
    (hg : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0)
      (rootSite 1) g x y ↔ IsValue genSignature A x ∧ y = x)
    (hF : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping (.sum A A) A) 0 1) (rootSite 0)
        (rootSite 1) F x y ↔
      (∃ u, x = inlTerm u ∧ ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1)
        (rootSite 0) (rootSite 1) f u y) ∨
      (∃ u, x = inrTerm u ∧ ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1)
        (rootSite 0) (rootSite 1) g u y))
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping (.sum A A) A) 0 1) (rootSite 0) (rootSite 1)
        F x y ↔ codiagonalRel A x y := by
  rw [hF]
  constructor
  · rintro (⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩)
    · obtain ⟨hv, rfl⟩ := (hf u y).mp hu
      exact ⟨hv, .inl rfl⟩
    · obtain ⟨hv, rfl⟩ := (hg u y).mp hu
      exact ⟨hv, .inr rfl⟩
  · rintro ⟨hy, rfl | rfl⟩
    · exact .inl ⟨y, rfl, (hf y y).mpr ⟨hy, rfl⟩⟩
    · exact .inr ⟨y, rfl, (hg y y).mpr ⟨hy, rfl⟩⟩

end Operands

/-! ## The fixtures -/

section Fixtures

/-- **Summands of different sorts: the copairing `[id_2, ι₂] : 2 + 1 → 2`** (calibration; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519, item 9), with
`f = [+i(x), −o(x)]`, the identity of `2` (`Fixtures.idArrow`), and `g = [+i(x), −o(inr x)]`, the
injection `1 → 1 + 1` (`injArrow true`). The summands' sorts `2` and `1` differ, and each star
keeps its own: `x : 2` in the first, `x : 1` in the second.
- *Existence*: a copairing exists, with no hypothesis (`exists_copairOf`); with principal
  unifiers, every copairing has a composite with each injection.
- *Every copairing*: a case-defined arrow `2 + 1 → 2` (`copairOf_caseArrow`), relating `inl u` to
  `u`, for the values `u` of `2`, and `inr ⋆` to `inr ⋆`, and nothing else; with exactly two
  occurrences, one for each operand's star.
- *Every composite*, by execution, of `ι₁` with it is `≃_c` to `id_2`, and of `ι₂` to the
  injection (`copairOf_beta`). -/
theorem calCopairing_heterogeneous :
    Fixtures.two ≠ (CaseSort.one : CaseSort genSignature.Base) ∧
      (∃ F, CopairOf (rootSite 0) Fixtures.idArrow (injArrow true) F) ∧
      (HMGU → ∀ F, CopairOf (rootSite 0) Fixtures.idArrow (injArrow true) F →
        (∃ E, CompositeExecution 1 (injArrow false) F E) ∧
          ∃ E, CompositeExecution 1 (injArrow true) F E) ∧
      ∀ F, CopairOf (rootSite 0) Fixtures.idArrow (injArrow true) F →
        CaseArrow (arrowTyping (.sum Fixtures.two .one) Fixtures.two) 0 1 F ∧
          (∀ x y, ArrowRel genSignature
              (arrowLocation (arrowTyping (.sum Fixtures.two .one) Fixtures.two) 0 1) (rootSite 0)
              (rootSite 1) F x y ↔
            (∃ u, x = inlTerm u ∧ IsValue genSignature Fixtures.two u ∧ y = u) ∨
              (x = inrTerm unitTerm ∧ y = inrTerm unitTerm)) ∧
          (∃ c₀ c₁ : F.Occurrence, c₀ ≠ c₁ ∧ ∀ c, c = c₀ ∨ c = c₁) ∧
          (∀ E, CompositeExecution 1 (injArrow false) F E →
            EquivC (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) E
              Fixtures.idArrow) ∧
          ∀ E, CompositeExecution 1 (injArrow true) F E →
            EquivC (arrowLocation (arrowTyping .one Fixtures.two) 0 1) E (injArrow true) := by
  have hf : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 Fixtures.idArrow :=
    (units_arrowTyping idArrow_eq_listStar Fixtures.two).1
  have hg : CaseArrow (arrowTyping .one Fixtures.two) 0 1 (injArrow true) :=
    caseArrow_injArrow_true (B := .one) (C := .one)
  refine ⟨(by intro h; cases h), exists_copairOf _ _ _, fun hMGU F hF => ?_, fun F hF => ?_⟩
  · have hFc := (copairOf_caseArrow hf hg hF).1
    exact ⟨exists_composite_arrowTyping hMGU caseArrow_injArrow_false hFc,
      exists_composite_arrowTyping hMGU caseArrow_injArrow_true hFc⟩
  · obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hf hg hF
    refine ⟨hFc, fun x y => ?_, ?_, (copairOf_beta hf hg hF).1, (copairOf_beta hf hg hF).2⟩
    · rw [hFrel]
      refine or_congr (exists_congr fun u => and_congr_right fun _ =>
        arrowRel_idArrow_arrowTyping Fixtures.two u y) ⟨?_, ?_⟩
      · rintro ⟨u, rfl, hu⟩
        obtain ⟨hv, rfl⟩ := (arrowRel_injArrow (B := .one) (C := .one) true u y).mp hu
        obtain rfl : u = unitTerm := eq_unitTerm_of_isValue_one hv
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨unitTerm, rfl,
          (arrowRel_injArrow (B := .one) (C := .one) true _ _).mpr ⟨.unit, rfl⟩⟩
    · obtain ⟨key, -⟩ := hF
      exact exists_two_of_bijection key occurrence_idArrow_eq occurrence_twoRayStar_eq

/-- **Two arrows with different numbers of branches: the copairing `[η_2, id_2] : 2 + 2 → 2`**
(calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519,
item 9), with `f = [+i(inl ⋆), −o(inl ⋆)] ⊎ [+i(inr ⋆), −o(inr ⋆)]`, the identity of `2` with two
closed branches (#497's `calEtaTwo`), and `g = [+i(x), −o(x)]`, the identity with one generic
branch (`Fixtures.idArrow`).
- *The operands*: `η_2` has exactly two occurrences and `id_2` one.
- *Existence*: a copairing exists, with no hypothesis; with principal unifiers, every copairing
  has a composite with each injection.
- *Every copairing*: a case-defined arrow `2 + 2 → 2`, with exactly three occurrences, two for
  `η_2`'s branches and one for `id_2`'s, and the codiagonal as its relation (`codiagonalRel`).
- *Witness independence, across numbers of branches*: it is `≃_c` to every copairing of `id_2`
  with itself (`copairOf_congr`, `η_2` and `id_2` having one relation), which has two
  occurrences (`calCopairing_sameVariables`). -/
theorem calCopairing_branches :
    ((∃ k₀ k₁ : calEtaTwo.Occurrence, k₀ ≠ k₁ ∧ ∀ k, k = k₀ ∨ k = k₁) ∧
        ∀ k : Fixtures.idArrow.Occurrence, k = ⟨0, rfl⟩) ∧
      (∃ F, CopairOf (rootSite 0) calEtaTwo Fixtures.idArrow F) ∧
      (HMGU → ∀ F, CopairOf (rootSite 0) calEtaTwo Fixtures.idArrow F →
        (∃ E, CompositeExecution 1 (injArrow false) F E) ∧
          ∃ E, CompositeExecution 1 (injArrow true) F E) ∧
      ∀ F, CopairOf (rootSite 0) calEtaTwo Fixtures.idArrow F →
        CaseArrow (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1 F ∧
          (∀ x y, ArrowRel genSignature
              (arrowLocation (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1)
              (rootSite 0) (rootSite 1) F x y ↔ codiagonalRel Fixtures.two x y) ∧
          (∃ c₀ c₁ c₂ : F.Occurrence, c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
            ∀ c, c = c₀ ∨ c = c₁ ∨ c = c₂) ∧
          ∀ F', CopairOf (rootSite 0) Fixtures.idArrow Fixtures.idArrow F' →
            EquivC (arrowLocation (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1)
              F F' := by
  have hf := calEtaTwo_caseArrow
  have hg : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 Fixtures.idArrow :=
    (units_arrowTyping idArrow_eq_listStar Fixtures.two).1
  have h01 : (⟨0, rfl⟩ : calEtaTwo.Occurrence) ≠ ⟨1, rfl⟩ := fun h =>
    absurd (congrArg Subtype.val h) (by decide)
  refine ⟨⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩, h01, calEtaTwo_occurrences⟩, occurrence_idArrow_eq⟩,
    exists_copairOf _ _ _, fun hMGU F hF => ?_, fun F hF => ?_⟩
  · have hFc := (copairOf_caseArrow hf hg hF).1
    exact ⟨exists_composite_arrowTyping hMGU caseArrow_injArrow_false hFc,
      exists_composite_arrowTyping hMGU caseArrow_injArrow_true hFc⟩
  · obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hf hg hF
    refine ⟨hFc, arrowRel_codiagonal arrowRel_calEtaTwo
      (arrowRel_idArrow_arrowTyping Fixtures.two) hFrel, ?_, fun F' hF' => ?_⟩
    · obtain ⟨key, -⟩ := hF
      exact exists_three_of_bijection key h01 calEtaTwo_occurrences occurrence_idArrow_eq
    · refine copairOf_congr hf hg hg hg ?_ (fun _ _ => Iff.rfl) hF hF'
      exact (equivC_iff_arrowRel_arrowTyping hf hg).mpr fun x y =>
        (arrowRel_calEtaTwo x y).trans (arrowRel_idArrow_arrowTyping Fixtures.two x y).symm

/-- **The written-out copairing of the identity with itself keeps the variable's name in both
stars** (calibration; ledger G1.comp, given S0.* and S1.syntax): its star at `0` is
`[+i(inl x), −o(x)]` and its
star at `1` is `[+i(inr x), −o(x)]`, with the one name `x` of the operand `[+i(x), −o(x)]` in both.
An equality of stars. No choice. -/
theorem calCodiagonal_stars :
    copairing (rootSite 0) Fixtures.idArrow Fixtures.idArrow 0 =
        some (listStar [LocalisedStellar.siteRay true (rootSite 0) (inlTerm X),
          LocalisedStellar.siteRay false (rootSite 1) X]) ∧
      copairing (rootSite 0) Fixtures.idArrow Fixtures.idArrow 1 =
        some (listStar [LocalisedStellar.siteRay true (rootSite 0) (inrTerm X),
          LocalisedStellar.siteRay false (rootSite 1) X]) := by
  constructor
  · show (Fixtures.idArrow 0).map (RawStar.mapRays (tagRay false (rootSite 0))) = _
    rw [idArrow_eq_listStar]
    show some (RawStar.mapRays (tagRay false (rootSite 0)) (listStar _)) = _
    rw [LocalisedStellar.mapRays_listStar]
    show some (listStar [tagRay false (rootSite 0) _, tagRay false (rootSite 0) _]) = _
    rw [tagRay_siteRay_true, tagRay_siteRay_false]
    rfl
  · show (Fixtures.idArrow 0).map (RawStar.mapRays (tagRay true (rootSite 0))) = _
    rw [idArrow_eq_listStar]
    show some (RawStar.mapRays (tagRay true (rootSite 0)) (listStar _)) = _
    rw [LocalisedStellar.mapRays_listStar]
    show some (listStar [tagRay true (rootSite 0) _, tagRay true (rootSite 0) _]) = _
    rw [tagRay_siteRay_true, tagRay_siteRay_false]
    rfl

/-- **Two arrows with the same variable names: the copairing `[id_2, id_2] : 2 + 2 → 2`**
(calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519,
item 1: "Use independently scoped variables even when the operands' external site labels and local
variable names coincide", and item 9), both operands the one constellation `[+i(x), −o(x)]`
(`Fixtures.idArrow`), so that their sites and their variable name coincide.
- *Existence*: a copairing exists, with no hypothesis; with principal unifiers, every copairing
  has a composite with each injection.
- *Every copairing*: a case-defined arrow `2 + 2 → 2` with exactly two occurrences, whose relation
  is exactly the codiagonal: `(inl y, y)` and `(inr y, y)` for the values `y` of `2`, and nothing
  else (`arrowRel_codiagonal`).
- *The scopes are apart*: it relates `inl (inl ⋆)` to `inl ⋆` and `inr (inr ⋆)` to `inr ⋆`: the
  name `x` (`calCodiagonal_stars`) is `inl ⋆` in one star and `inr ⋆` in the other.
- *Every composite*, by execution, of either injection with it is `≃_c` to `id_2`. -/
theorem calCopairing_sameVariables :
    (∃ F, CopairOf (rootSite 0) Fixtures.idArrow Fixtures.idArrow F) ∧
      (HMGU → ∀ F, CopairOf (rootSite 0) Fixtures.idArrow Fixtures.idArrow F →
        (∃ E, CompositeExecution 1 (injArrow false) F E) ∧
          ∃ E, CompositeExecution 1 (injArrow true) F E) ∧
      ∀ F, CopairOf (rootSite 0) Fixtures.idArrow Fixtures.idArrow F →
        CaseArrow (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1 F ∧
          (∀ x y, ArrowRel genSignature
              (arrowLocation (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1)
              (rootSite 0) (rootSite 1) F x y ↔ codiagonalRel Fixtures.two x y) ∧
          (ArrowRel genSignature
              (arrowLocation (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1)
              (rootSite 0) (rootSite 1) F (inlTerm (inlTerm unitTerm)) (inlTerm unitTerm) ∧
            ArrowRel genSignature
              (arrowLocation (arrowTyping (.sum Fixtures.two Fixtures.two) Fixtures.two) 0 1)
              (rootSite 0) (rootSite 1) F (inrTerm (inrTerm unitTerm)) (inrTerm unitTerm)) ∧
          (∃ c₀ c₁ : F.Occurrence, c₀ ≠ c₁ ∧ ∀ c, c = c₀ ∨ c = c₁) ∧
          (∀ E, CompositeExecution 1 (injArrow false) F E →
            EquivC (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) E
              Fixtures.idArrow) ∧
          ∀ E, CompositeExecution 1 (injArrow true) F E →
            EquivC (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) E
              Fixtures.idArrow := by
  have hf : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 Fixtures.idArrow :=
    (units_arrowTyping idArrow_eq_listStar Fixtures.two).1
  refine ⟨exists_copairOf _ _ _, fun hMGU F hF => ?_, fun F hF => ?_⟩
  · have hFc := (copairOf_caseArrow hf hf hF).1
    exact ⟨exists_composite_arrowTyping hMGU caseArrow_injArrow_false hFc,
      exists_composite_arrowTyping hMGU caseArrow_injArrow_true hFc⟩
  · obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hf hf hF
    have hrel := arrowRel_codiagonal (arrowRel_idArrow_arrowTyping Fixtures.two)
      (arrowRel_idArrow_arrowTyping Fixtures.two) hFrel
    refine ⟨hFc, hrel, ⟨(hrel _ _).mpr ⟨.inl .unit, .inl rfl⟩,
      (hrel _ _).mpr ⟨.inr .unit, .inr rfl⟩⟩, ?_, (copairOf_beta hf hf hF).1,
      (copairOf_beta hf hf hF).2⟩
    obtain ⟨key, -⟩ := hF
    exact exists_two_of_bijection key occurrence_idArrow_eq occurrence_idArrow_eq

/-- **η outside the case-defined arrows: the member `[+i(x), −o(y)] : B + C → A`** (calibration;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step: "State exactly
on which arrows it holds, and give a fixture outside that domain if it fails there"), #497's
`calFreshOutput`, whose output is a fresh variable.
- *It is outside the case-defined arrows*: a member of `⊢ (B + C)^⊥, A`
  (`calFreshOutput_arrowSequent`), and no case-defined arrow, being literally non-determinate
  (`not_caseArrow_calFreshOutput`); its relation relates every value to every value.
- *Existence*, with principal unifiers: it has a composite with each injection
  (`copairOfEta_member_executions`); a copairing of any two exists with no hypothesis.
- *η holds there*: for every composite `E₁` of `ι₁` with it and `E₂` of `ι₂` with it, every
  copairing of `E₁` and `E₂` is a member of `⊢ (B + C)^⊥, A`, is `≃_c` to it
  (`copairOf_eta_member`), and has its relation, every value of `B + C` to every value of `A`.
So the coproduct's η does not fail outside the case-defined arrows, at a member that is no
function when `A` has two values; the product's η fails at such a member
(`CaseTyped.PairingCalibration`'s `calPairing_etaFails`). -/
theorem calCopairing_etaAtMember (A B C : CaseSort genSignature.Base) :
    (arrowSequent (arrowTyping (.sum B C) A) 0 1 calFreshOutput ∧
        ¬ CaseArrow (arrowTyping (.sum B C) A) 0 1 calFreshOutput) ∧
      (HMGU → (∃ E₁, CompositeExecution 1 (injArrow false) calFreshOutput E₁) ∧
        ∃ E₂, CompositeExecution 1 (injArrow true) calFreshOutput E₂) ∧
      ∀ E₁ E₂ F, CompositeExecution 1 (injArrow false) calFreshOutput E₁ →
        CompositeExecution 1 (injArrow true) calFreshOutput E₂ →
        CopairOf (rootSite 0) E₁ E₂ F →
        arrowSequent (arrowTyping (.sum B C) A) 0 1 F ∧
          EquivC (arrowLocation (arrowTyping (.sum B C) A) 0 1) F calFreshOutput ∧
          ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) (rootSite 0)
              (rootSite 1) F x y ↔
            IsValue genSignature (.sum B C) x ∧ IsValue genSignature A y := by
  have hm : arrowSequent (arrowTyping (.sum B C) A) 0 1 calFreshOutput :=
    calFreshOutput_arrowSequent rfl rfl
  refine ⟨⟨hm, not_caseArrow_calFreshOutput rfl rfl⟩,
    fun hMGU => copairOfEta_member_executions hMGU hm, fun E₁ E₂ F h₁ h₂ hF => ?_⟩
  obtain ⟨hFs, hFm, hFe⟩ := copairOf_eta_member hm h₁ h₂ hF
  have hhs : RcShaped (arrowTyping (.sum B C) A) (arrowPlacement 0 1) calFreshOutput :=
    calFreshOutput_rcShaped rfl rfl
  refine ⟨hFm, hFe, fun x y => ?_⟩
  rw [(equivC_iff_arrowRel SortOracle.gen rfl rfl hFs hhs (exists_occurs_of_rcShaped hFs)
    (exists_occurs_of_rcShaped hhs)).mp hFe x y]
  exact calFreshOutput_arrowRel rfl rfl

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
