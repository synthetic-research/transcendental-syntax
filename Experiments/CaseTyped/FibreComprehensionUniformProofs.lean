import Experiments.CaseTyped.FibreComprehensionUniform
import Experiments.CaseTyped.FibreComprehensionProofs

/-!
# R_c⁺: TS's family, its pullbacks along every arrow of `M_c^gen`, stable comprehension, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.FibreComprehensionUniform` in `M_c^gen`: TS's Theorem 3 uniformly in `σ`, through
#562's criterion `pullbackByDecoder_of_values` and its `pieces`, and TS's Theorem 4, stable
comprehension, as far as its statements need.

**What it proves.**
- *Sums of lists of sorts*: the closed values of `sumSorts L` are the injections `injAt L k y` of
  the closed values `y` of its summands (`isValue_sumSorts_iff`), each from one position and one
  value (`injAt_inj`).
- *TS's rule on the full ground split*: the uniform apex's closed values are the pieces' instances'
  injections (`isValue_uniformApex_iff`), one to one (`piece_unique`, through `index_unique`, the
  values of a generated type being listed with no repetition); `p` relates `fibreInj b y` to the
  point `basePoint b`, and nothing else to it (`rel_display_fibreInj`, `fibreInj_of_rel_display`).
- *TS's key lemma, on the pullback set* (`cone_iff_piece`): where `c` presents `σ`, `p e = σ δ`
  exactly when `pair(δ, e)` is an instance of a piece, `e = ι_{σ δ}(y)` for the piece of `δ`.
- *The legs and the decoder are functions between closed values* (`valueFunction_fstRel`,
  `valueFunction_sndRel`, `valueFunction_decoderRel`), so classes with their relations exist, by
  the fullness of `M_c^gen` (`exists_class_of_valueFunction`, #498's
  `exists_caseArrow_of_valueFunction`, which realises a function by its ground split).
- *TS's Theorem 3, uniformly in `σ`*: classes with the rule's relations satisfy TS's key lemma on
  values (`apexValues_of_rels`), the decoder sends each pair of the pullback set to its value
  (`decoder_values`), so #562's criterion gives a pullback by the decoder and a pullback cone
  (`pullback_of_rels`): `uniformPullback_holds`.
- *Presentations* (`presentations_holds`): every class has one, chosen classically by deciding
  whether `σ δ = a` (`exists_presents`); `c` presents `σ` exactly when `σ` has the relation of the
  full ground split `[δ ↦ basePoint (c δ)]`, a case-defined arrow (`groundSplit_presents`); two
  presentations agree on the closed values (`presents_agree`), so they give one apex and one rule
  (`rule_congr`).
- *The pieces* (`uniformPieces_holds`): the joint relation of `σ × p` is a function, so a joint
  split exists (`valueFunction_jointRel`); #562's `pieces_holds` gives, for every execution of its
  cut against `D`, the relation of the cones' points, which `cone_iff_piece` reads as the apex's
  points through the legs.
- *Admitted* (`uniformAdmitted_holds`, `uniformAdmittedHMGU_holds`): the chosen apex along `σ` is
  the uniform apex of a presentation chosen classically, the chosen cone a pullback cone of
  `uniformPullback_holds`; #562's `carrable_of_admitted` and `d1Test_holds` give the rest.
- *#562's four pullbacks are instances* (`instancesAgree_holds`): the rule's relations at the
  one-value and two-value bases (`fstRel_one`, `sndRel_one`, `fstRel_two`, `sndRel_two`), and two
  pullback cones of one cospan are isomorphic over their legs, in any category given as data
  (`iso_of_isPullback`), which gives the kernel pair's isomorphism with #562's `kernelPair_holds`.
- *Stable comprehension* (`stableComprehension_holds`), in any category given as data: the
  comparison map along `τ` is the mediator, the only arrow making both squares commute
  (`reindexMap_spec`); stability by pasting (`reindexMap_isPullback`); and naturality, by
  uniqueness of mediators.
- *TS's natural model on `M_c^gen`* (`naturalModel_holds`): `1` terminal (#555's `eq_toUnit`); the
  closed types `a` and `b` (`point_cases`, through `rel_point_iff`, and `const_a_ne_const_b`), with
  apexes `1 + 1` and `1` (`uniformApex_point`); strict reindexing by the classes' laws; and
  reindexing on the nose on presentations (`presents_comp`), with the uniform admitted structure.

**Hypotheses.** Each theorem takes what its proof reads, as the targets do. At `genSignature` the
sort oracle, the code and the closed values are the generated types' (`SortOracle.gen`,
`SortCode.gen`, `isValue_genValue`), as #562's `pullbackByDecoder_of_values` and `pieces_holds`
take them. `HMGU` is taken by `uniformAdmittedHMGU_holds`, and by `uniformPieces_holds`'s
existence clause through #562's `pieces_holds`; by no law.

**Source contract.** `CaseTyped.FibreComprehensionUniform`'s, whose targets these prove: TS's
record (7229504670), §1, Theorem 3, its construction, key lemma and instances; VTs's record
(7230621504), §1 and §2, items 7 and 9. The lemmas used as they stand: #562's
(Experiments/CaseTyped/FibreComprehensionProofs.lean) `rel_total_class` (l. 149),
`rel_functional_class` (l. 157), `rel_isValue_class` (l. 165), `rel_const` (l. 172), `rel_inl`,
`rel_inr`, `rel_toUnit` (ll. 179–198), `carrable_of_admitted` (l. 266), `d1Test_holds` (l. 311),
`rel_display`, `rel_display_a`, `rel_display_b` (ll. 384–414), `pullbackByDecoder_of_values`
(l. 481), `isPullback_of_pullbackByDecoder` (l. 593), `kernelPair_holds` (l. 966) and
`pieces_holds` (l. 1160); #498's fullness (Experiments/CaseTyped/ArrowCategory.lean,
`caseArrow_groundSplit_values`, l. 607, and `exists_caseArrow_of_valueFunction`, l. 647); the
owner's (Experiments/CaseTyped/ArrowQuotientProofs.lean, `ArrowQuotientHom.rel_id`, l. 548,
`ArrowQuotientHom.rel_comp`, l. 556, `ArrowQuotientHom.rel_injective`, l. 538, and the statements'
proofs `arrowQuotientIdentity_at` to `arrowQuotientClassLaws_at`); #555's terminal object
(Experiments/CaseTyped/ArrowQuotientUniversalProofs.lean, `caseArrow_toUnitArrow`, l. 196, and
`eq_toUnit`, l. 240) and injections (`injections_at`, l. 394); the generated types' values
(Experiments/CaseTyped/PointBiorthogonals.lean, `mem_genValues_iff`, l. 179, and
`genValues_nodup`, l. 209).

**What is not claimed.** What `CaseTyped.FibreComprehensionUniform` does not state: no category
with families, natural model or dependent type theory in general, only TS's natural model on
`M_c^gen` as far as Theorem 4 states it, and the comparison maps of one admitted family; not all
pullbacks of the category; nothing about a family with an empty fibre; nothing over an infinite
base sort such as N; not that the apex's summands are the occurrences of an execution; nothing
about HoTT, identity types or univalence; no closure of C3 or B1.5.

**Choices made here.**
- *Everything is read on relations*, which determine the classes (D1-b), as #562's proofs do; the
  legs and the decoder are any classes with the rule's relations, which the fullness of `M_c^gen`
  provides.
- *Presentations are chosen classically* where a class must give one (`exists_presents`,
  `uniformAdmitted_holds`): the library's terms have no decidable equality, and the rule's output
  does not depend on the choice (`rule_congr`).
- *The kernel pair's isomorphism is the mediator of #562's cone through the uniform one*, its
  inverse the converse mediator; both composites are identities by uniqueness
  (`iso_of_isPullback`).
- *Theorem 4's laws are proved for every admitted family in every category given as data*, from
  uniqueness of mediators and pasting; `M_c^gen` enters through `uniformAdmitted_holds`, the
  terminal object and the presentations.
- *Names*: every declaration is in the namespace `FibreComprehensionUniform`.

**Choice.** By the axiom probe, no `Classical.choice` in 26 of the 49: `isValue_sumSorts_iff`,
`injAt_inj`, `isValue_fibreInj`, `fibreInj_inj`, `isValue_basePoint`, `basePoint_inj`,
`genValues_ne_nil`, `index_unique`, `isValue_of_pieceInstance`, `isValue_uniformApex_iff`,
`piece_unique`, `presents_eq`, `valueFunction_fstRel`, `valueFunction_sndRel`, `presents_agree`,
`rule_congr`, `iso_of_isPullback`, `getElem?_one`, `getElem?_two`, `fstRel_one`, `sndRel_one`,
`fstRel_two`, `sndRel_two`, `uniformApex_point`, `rel_point_iff` and `const_a_ne_const_b`. The
other 23 use it: through D1-b and IC6 in #562's relation lemmas (`rel_display_fibreInj`,
`fibreInj_of_rel_display`, `cone_iff_piece`, `valueFunction_jointRel`, `apexValues_of_rels`,
`decoder_values`, `point_cases`), the case analysis of the decoder's relation
(`valueFunction_decoderRel`), IC6 and finite choice in #498's fullness
(`exists_class_of_valueFunction`, `groundSplit_presents`), the classical presentation
(`exists_presents`), the chosen comparison map (`reindexMap_spec`, `reindexMap_isPullback`), and
the owner's composition, #555's pairing or `CompositeExecution` (`pullback_of_rels`,
`presents_comp` and the eight targets' proofs).

**Ledger** (plan §4). Scope: base. Generated here: `uniformPullback_holds`, `instancesAgree_holds`,
`uniformAdmitted_holds`, `pullback_of_rels` and `naturalModel_holds` (G1.comp, given S0.*,
S1.syntax and S1.wire); `uniformPieces_holds` and `uniformAdmittedHMGU_holds` (G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU); `presentations_holds` (G1.cmor, given S0.* and S1.syntax);
`exists_presents` and `exists_class_of_valueFunction` (G1.cmor, given S0.*); `cone_iff_piece`,
`apexValues_of_rels` and `point_cases` (G1.comp, given S0.* and S1.syntax);
`stableComprehension_holds` and `reindexMap_isPullback` (G1.comp). Support, proved:
`isValue_sumSorts_iff`, `injAt_inj`, `isValue_fibreInj`, `fibreInj_inj`, `isValue_basePoint`,
`basePoint_inj`, `genValues_ne_nil`, `index_unique`, `isValue_of_pieceInstance`,
`isValue_uniformApex_iff`, `piece_unique`, `getElem?_one` and `getElem?_two` (S0.pres);
`rel_display_fibreInj`, `fibreInj_of_rel_display`, `presents_eq`, `presents_agree`,
`rel_point_iff` and `const_a_ne_const_b` (S0.sequent); `valueFunction_fstRel`,
`valueFunction_sndRel`, `valueFunction_decoderRel`, `valueFunction_jointRel` and
`groundSplit_presents` (G1.cmor); `decoder_values`, `rule_congr`, `iso_of_isPullback`,
`fstRel_one`, `sndRel_one`, `fstRel_two`, `sndRel_two`, `reindexMap_spec` and `uniformApex_point`
(G1.comp); `presents_comp` (G1.comp, given S0.* and S1.wire). Supplied here: nothing.

**Imports.** `CaseTyped.FibreComprehensionUniform`, for the statements; and
`CaseTyped.FibreComprehensionProofs`, for #562's lemmas and targets' proofs, and through it
#559's and #555's proofs, the owner's (`CaseTyped.ArrowQuotientProofs`), #498's fullness
(`CaseTyped.ArrowCategory`) and the generated types' values (`CaseTyped.PointBiorthogonals`). No
module of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (ToUnitAt InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)
open FibreComprehension

namespace FibreComprehensionUniform

/-! ## Sums of lists of sorts -/

section Sums

variable {S : SortSignature}

/-- **The closed values of a sum of sorts are its summands' values, injected** (support; ledger
S0.pres): for a nonempty list `L`, the closed values of `sumSorts L` are the terms `injAt L k y`
with `y` a closed value of the summand `L[k]`. By induction on `L`, through `isValue_sum_inv`. No
choice. -/
theorem isValue_sumSorts_iff : ∀ {L : List (CaseSort S.Base)}, L ≠ [] → ∀ {x : Term signature},
    IsValue S (sumSorts L) x ↔ ∃ k A y, L[k]? = some A ∧ IsValue S A y ∧ x = injAt L k y
  | [], h, _ => absurd rfl h
  | [A], _, x => by
      constructor
      · intro hx
        exact ⟨0, A, x, rfl, hx, rfl⟩
      · rintro ⟨k, A', y, hk, hy, rfl⟩
        cases k with
        | zero =>
            cases hk
            exact hy
        | succ k => simp at hk
  | A :: B :: L, _, x => by
      have ih := @isValue_sumSorts_iff (B :: L) (List.cons_ne_nil _ _)
      constructor
      · intro hx
        rcases isValue_sum_inv hx with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
        · exact ⟨0, A, u, rfl, hu, rfl⟩
        · obtain ⟨k, A', y, hk, hy, rfl⟩ := ih.mp hu
          exact ⟨k + 1, A', y, hk, hy, rfl⟩
      · rintro ⟨k, A', y, hk, hy, rfl⟩
        cases k with
        | zero =>
            cases hk
            exact .inl hy
        | succ k => exact .inr (ih.mpr ⟨k, A', y, hk, hy, rfl⟩)

/-- **The injections are injective, in the position and the value** (support; ledger S0.pres):
below `L`'s length, `injAt L k y = injAt L k' y'` gives `k = k'` and `y = y'` (`inlTerm_inj`,
`inrTerm_inj`, `inlTerm_ne_inrTerm`). No choice. -/
theorem injAt_inj : ∀ {L : List (CaseSort S.Base)} {k k' : Nat} {y y' : Term signature},
    k < L.length → k' < L.length → injAt L k y = injAt L k' y' → k = k' ∧ y = y'
  | [], _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | [_], k, k', _, _, hk, hk', h => by
      have h0 : k = 0 := by simp at hk; exact hk
      have h0' : k' = 0 := by simp at hk'; exact hk'
      subst h0 h0'
      exact ⟨rfl, h⟩
  | _ :: _ :: _, 0, 0, _, _, _, _, h => ⟨rfl, inlTerm_inj h⟩
  | _ :: _ :: _, 0, _ + 1, _, _, _, _, h => absurd h inlTerm_ne_inrTerm
  | _ :: _ :: _, _ + 1, 0, _, _, _, _, h => absurd h.symm inlTerm_ne_inrTerm
  | _ :: B :: L, _ + 1, _ + 1, _, _, hk, hk', h => by
      obtain ⟨rfl, rfl⟩ := injAt_inj (L := B :: L) (Nat.lt_of_succ_lt_succ hk)
        (Nat.lt_of_succ_lt_succ hk') (inrTerm_inj h)
      exact ⟨rfl, rfl⟩

end Sums

/-! ## TS's rule: values, pieces and the key lemma -/

section Rule

variable {Δ : CaseSort genSignature.Base} {c : Term signature → Bool}

/-- **The fibre's injection lands in `E`** (support; ledger S0.pres): a closed value of `A(b)` goes
to a closed value of `E = A(a) + A(b)`. No choice. -/
theorem isValue_fibreInj {b : Bool} {y : Term signature}
    (hy : IsValue genSignature (fibreSort genSignature b) y) :
    IsValue genSignature (totalSort genSignature) (fibreInj b y) := by
  cases b
  · exact .inr hy
  · exact .inl hy

/-- **The fibre's injection is injective** (support; ledger S0.pres). No choice. -/
theorem fibreInj_inj {b : Bool} {y y' : Term signature} (h : fibreInj b y = fibreInj b y') :
    y = y' := by
  cases b
  · exact inrTerm_inj h
  · exact inlTerm_inj h

/-- **The points are closed values of `1 + 1`** (support; ledger S0.pres). No choice. -/
theorem isValue_basePoint (b : Bool) :
    IsValue genSignature (twoSort genSignature) (basePoint b) := by
  cases b
  · exact .inr .unit
  · exact .inl .unit

/-- **The two points are distinct** (support; ledger S0.pres): `basePoint` is injective
(`inlTerm_ne_inrTerm`). No choice. -/
theorem basePoint_inj {b b' : Bool} (h : basePoint b = basePoint b') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h.symm inlTerm_ne_inrTerm
  · exact absurd h inlTerm_ne_inrTerm
  · rfl

/-- **A generated type has a closed value** (support; ledger S0.pres): `genValue Δ` is listed. No
choice. -/
theorem genValues_ne_nil (Δ : CaseSort genSignature.Base) : genValues Δ ≠ [] :=
  List.ne_nil_of_mem (mem_genValues_iff.mpr (isValue_genValue Δ))

/-- **A closed value of a generated type has one position** (support; ledger S0.pres): `genValues`
has no repetition (`genValues_nodup`). No choice. -/
theorem index_unique {k k' : Nat} {δ : Term signature} (h : (genValues Δ)[k]? = some δ)
    (h' : (genValues Δ)[k']? = some δ) : k = k' := by
  have hk : k < (genValues Δ).length := (List.getElem?_eq_some_iff.mp h).1
  exact ((List.Nodup.getElem?_inj hk (genValues_nodup Δ)).mp (h.trans h'.symm))

/-- **A piece's first component is a closed value of `Δ`** (support; ledger S0.pres):
`mem_genValues_iff`. No choice. -/
theorem isValue_of_pieceInstance {k : Nat} {δ y : Term signature}
    (h : PieceInstance Δ c k δ y) : IsValue genSignature Δ δ :=
  mem_genValues_iff.mp (List.mem_of_getElem? h.1)

/-- **The closed values of the uniform apex are the pieces' instances, injected** (support; ledger
S0.pres): `isValue_sumSorts_iff` at the pieces' sorts, which are the fibres of the closed values
of `Δ`, in order (`List.getElem?_map`). No choice. -/
theorem isValue_uniformApex_iff {x : Term signature} :
    IsValue genSignature (uniformApex Δ c) x ↔
      ∃ k δ y, PieceInstance Δ c k δ y ∧ x = injAt (pieceSorts Δ c) k y := by
  have hne : pieceSorts Δ c ≠ [] := by
    unfold pieceSorts
    exact fun h => genValues_ne_nil Δ (List.map_eq_nil_iff.mp h)
  unfold uniformApex
  rw [isValue_sumSorts_iff hne]
  constructor
  · rintro ⟨k, A, y, hk, hy, rfl⟩
    unfold pieceSorts at hk
    rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨δ, hδ, rfl⟩ := hk
    exact ⟨k, δ, y, ⟨hδ, hy⟩, rfl⟩
  · rintro ⟨k, δ, y, ⟨hδ, hy⟩, rfl⟩
    refine ⟨k, _, y, ?_, hy, rfl⟩
    unfold pieceSorts
    rw [List.getElem?_map, hδ]
    rfl

/-- **One value of the apex, one piece and one instance** (support; ledger S0.pres; TS record
7229504670, §1, "and then of a unique piece, with a unique instance"): two pieces' instances with
the same injection are the same position, the same closed value of `Δ` and the same value
(`injAt_inj`). No choice. -/
theorem piece_unique {k k' : Nat} {δ δ' y y' : Term signature} (h : PieceInstance Δ c k δ y)
    (h' : PieceInstance Δ c k' δ' y')
    (he : injAt (pieceSorts Δ c) k y = injAt (pieceSorts Δ c) k' y') :
    k = k' ∧ δ = δ' ∧ y = y' := by
  have hk : k < (pieceSorts Δ c).length := by
    unfold pieceSorts
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp h.1).1
  have hk' : k' < (pieceSorts Δ c).length := by
    unfold pieceSorts
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp h'.1).1
  obtain ⟨rfl, rfl⟩ := injAt_inj hk hk' he
  refine ⟨rfl, ?_, rfl⟩
  have := h.1.symm.trans h'.1
  exact Option.some_inj.mp this

/-- **`p` relates the fibre's injection to its point** (support; ledger S0.sequent): `inl y ↦ a`
for `y : 1 + 1` and `inr ⋆ ↦ b` (#562's `rel_display_a`, `rel_display_b`). -/
theorem rel_display_fibreInj (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) {b : Bool} {y : Term signature}
    (hy : IsValue genSignature (fibreSort genSignature b) y) :
    ArrowQuotientHom.rel hs (display hp) (fibreInj b y) (basePoint b) := by
  cases b
  · show ArrowQuotientHom.rel hs (display hp) (inrTerm y) (inrTerm unitTerm)
    rw [eq_unitTerm_of_isValue_one hy]
    exact (rel_display_b isValue_genValue hs hp _).mpr rfl
  · exact (rel_display_a isValue_genValue hs hp _).mpr ⟨y, hy, rfl⟩

/-- **The fibre of `p` over a point is the fibre's injection** (support; ledger S0.sequent): what
`p` relates to `basePoint b` is `fibreInj b y` for a closed value `y` of `A(b)` (#562's
`rel_display_a`, `rel_display_b`). -/
theorem fibreInj_of_rel_display (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) {b : Bool} {e : Term signature}
    (h : ArrowQuotientHom.rel hs (display hp) e (basePoint b)) :
    ∃ y, IsValue genSignature (fibreSort genSignature b) y ∧ e = fibreInj b y := by
  cases b
  · exact ⟨unitTerm, .unit, (rel_display_b isValue_genValue hs hp e).mp h⟩
  · obtain ⟨u, hu, rfl⟩ := (rel_display_a isValue_genValue hs hp e).mp h
    exact ⟨u, hu, rfl⟩

/-- **A presented class sends `δ` to `basePoint (c δ)` only** (support; ledger S0.sequent): the
relation of a class is functional (#562's `rel_functional_class`). No choice. -/
theorem presents_eq {hs : arrowQuotientSeparationAt genSignature}
    {σ : ArrowQuotientHom Δ (twoSort genSignature)} (hσ : Presents hs σ c) {δ z : Term signature}
    (h : ArrowQuotientHom.rel hs σ δ z) : z = basePoint (c δ) :=
  rel_functional_class hs σ h (hσ δ (rel_isValue_class hs σ h).1)

/-- **TS's key lemma, on the pullback set** (generated; ledger G1.comp, given S0.* and S1.syntax;
TS record 7229504670, §1, "For closed d, x: σ̄(d) = q̄(x) iff pair(d, x) is an instance of a
piece"): where `c` presents `σ`, `p e` and `σ δ` are one closed value exactly when `e` is the
fibre's injection of a closed value `y` of `A(σ δ)`, the piece of `δ` at its position `k`
(`presents_eq`, `fibreInj_of_rel_display`, `rel_display_fibreInj`). -/
theorem cone_iff_piece (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) {σ : ArrowQuotientHom Δ (twoSort genSignature)}
    (hσ : Presents hs σ c) {δ e : Term signature} :
    (∃ z, ArrowQuotientHom.rel hs (display hp) e z ∧ ArrowQuotientHom.rel hs σ δ z) ↔
      ∃ k y, PieceInstance Δ c k δ y ∧ e = fibreInj (c δ) y := by
  constructor
  · rintro ⟨z, hpz, hσz⟩
    have hδ := (rel_isValue_class hs σ hσz).1
    obtain rfl := presents_eq hσ hσz
    obtain ⟨y, hy, rfl⟩ := fibreInj_of_rel_display hs hp hpz
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_genValues_iff.mpr hδ)
    exact ⟨k, y, ⟨hk, hy⟩, rfl⟩
  · rintro ⟨k, y, hpi, rfl⟩
    exact ⟨basePoint (c δ), rel_display_fibreInj hs hp hpi.2, hσ δ (isValue_of_pieceInstance hpi)⟩

variable (Δ c) in
/-- **The leg `P_σ → E` is a function between closed values** (support; ledger G1.cmor): its pairs
are values (`isValue_uniformApex_iff`, `isValue_fibreInj`), it is total on the apex's values, and
functional (`piece_unique`). No choice. -/
theorem valueFunction_fstRel :
    ValueFunction (uniformApex Δ c) (totalSort genSignature) (fstRel Δ c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x e ⟨k, δ, y, hpi, rfl, rfl⟩
    exact ⟨isValue_uniformApex_iff.mpr ⟨k, δ, y, hpi, rfl⟩, isValue_fibreInj hpi.2⟩
  · intro x hx
    obtain ⟨k, δ, y, hpi, rfl⟩ := isValue_uniformApex_iff.mp hx
    exact ⟨_, k, δ, y, hpi, rfl, rfl⟩
  · rintro x e e' ⟨k, δ, y, hpi, rfl, rfl⟩ ⟨k', δ', y', hpi', hx, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := piece_unique hpi hpi' hx
    rfl

variable (Δ c) in
/-- **The leg `P_σ → Δ` is a function between closed values** (support; ledger G1.cmor): as
`valueFunction_fstRel`, with the pieces' first components. No choice. -/
theorem valueFunction_sndRel : ValueFunction (uniformApex Δ c) Δ (sndRel Δ c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x δ' ⟨k, δ, y, hpi, rfl, rfl⟩
    exact ⟨isValue_uniformApex_iff.mpr ⟨k, _, y, hpi, rfl⟩, isValue_of_pieceInstance hpi⟩
  · intro x hx
    obtain ⟨k, δ, y, hpi, rfl⟩ := isValue_uniformApex_iff.mp hx
    exact ⟨_, k, δ, y, hpi, rfl, rfl⟩
  · rintro x e e' ⟨k, δ, y, hpi, rfl, rfl⟩ ⟨k', δ', y', hpi', hx, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := piece_unique hpi hpi' hx
    rfl

variable (Δ c) in
/-- **The decoder `Δ × E → P_σ` is a function between closed values** (support; ledger G1.cmor):
a closed value of `Δ × E` is an instance of a piece or not, decided classically, and goes to the
piece's value or to `genValue P_σ`; two pieces' instances that agree are the same
(`pairTerm_inj`, `fibreInj_inj`, `index_unique`). -/
theorem valueFunction_decoderRel :
    ValueFunction (.prod Δ (totalSort genSignature)) (uniformApex Δ c) (decoderRel Δ c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z x (⟨k, δ, y, hpi, rfl, rfl⟩ | ⟨hz, -, rfl⟩)
    · exact ⟨.pair (isValue_of_pieceInstance hpi) (isValue_fibreInj hpi.2),
        isValue_uniformApex_iff.mpr ⟨k, δ, y, hpi, rfl⟩⟩
    · exact ⟨hz, isValue_genValue _⟩
  · intro z hz
    by_cases h : ∃ k δ y, PieceInstance Δ c k δ y ∧ z = pairTerm δ (fibreInj (c δ) y)
    · obtain ⟨k, δ, y, hpi, rfl⟩ := h
      exact ⟨_, .inl ⟨k, δ, y, hpi, rfl, rfl⟩⟩
    · exact ⟨_, .inr ⟨hz, fun k δ y hpi he => h ⟨k, δ, y, hpi, he⟩, rfl⟩⟩
  · rintro z x x' (⟨k, δ, y, hpi, rfl, rfl⟩ | ⟨hz, hno, rfl⟩)
      (⟨k', δ', y', hpi', he, rfl⟩ | ⟨hz', hno', rfl⟩)
    · obtain ⟨rfl, he₂⟩ := pairTerm_inj he
      obtain rfl := fibreInj_inj he₂
      obtain rfl := index_unique hpi.1 hpi'.1
      rfl
    · exact absurd rfl (hno' k δ y hpi)
    · exact absurd he (hno k' δ' y' hpi')
    · rfl

/-- **Fullness on the classes: every function between closed values is the relation of a class**
(generated; ledger G1.cmor, given S0.*; TS record 7229504670, §3, "full (by full splits)"): #498's
`exists_caseArrow_of_valueFunction`, whose ground split is a representative at the owner's fixed
typing, `arrowTyping` being `arrowQuotientTyping` at `genSignature` by definition. Where Result S
holds. -/
theorem exists_class_of_valueFunction (hs : arrowQuotientSeparationAt genSignature)
    {A B : CaseSort genSignature.Base} {R : Term signature → Term signature → Prop}
    (hR : ValueFunction A B R) :
    ∃ f : ArrowQuotientHom A B, ∀ x y, ArrowQuotientHom.rel hs f x y ↔ R x y := by
  obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_valueFunction hR
  exact ⟨ArrowQuotientHom.ofRep ⟨f, hf⟩, hfR⟩

/-- **TS's key lemma on the apex's values, for classes with the rule's relations** (generated;
ledger G1.comp, given S0.* and S1.syntax; TS record 7229504670, §1, the key lemma): where `c`
presents `σ`, the legs send each closed value of the apex to a pair of the pullback set
(`cone_iff_piece`), every pair is reached, and by one value only (`piece_unique`,
`index_unique`, `fibreInj_inj`). Equalities of relations. No choice in the reasoning; the
relation lemmas of `p` bring it in. -/
theorem apexValues_of_rels (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) {σ : ArrowQuotientHom Δ (twoSort genSignature)}
    (hσ : Presents hs σ c) {f₁ : ArrowQuotientHom (uniformApex Δ c) (totalSort genSignature)}
    {f₂ : ArrowQuotientHom (uniformApex Δ c) Δ}
    (hf₁ : ∀ x e, ArrowQuotientHom.rel hs f₁ x e ↔ fstRel Δ c x e)
    (hf₂ : ∀ x δ, ArrowQuotientHom.rel hs f₂ x δ ↔ sndRel Δ c x δ) :
    ApexValues hs (display hp) σ f₁ f₂ := by
  refine ⟨fun x e δ h₁ h₂ => ?_, fun e δ z h₁ h₂ => ?_, fun x x' e δ h₁ h₂ h₁' h₂' => ?_⟩
  · obtain ⟨k, δ₀, y, hpi, rfl, rfl⟩ := (hf₁ x e).mp h₁
    obtain ⟨k', δ₁, y', hpi', hx, rfl⟩ := (hf₂ _ δ).mp h₂
    obtain ⟨rfl, rfl, rfl⟩ := piece_unique hpi hpi' hx
    exact (cone_iff_piece hs hp hσ).mpr ⟨k, y, hpi, rfl⟩
  · obtain ⟨k, y, hpi, rfl⟩ := (cone_iff_piece hs hp hσ).mp ⟨z, h₁, h₂⟩
    exact ⟨injAt (pieceSorts Δ c) k y, (hf₁ _ _).mpr ⟨k, δ, y, hpi, rfl, rfl⟩,
      (hf₂ _ _).mpr ⟨k, δ, y, hpi, rfl, rfl⟩⟩
  · obtain ⟨k, δ₀, y, hpi, rfl, rfl⟩ := (hf₁ x e).mp h₁
    obtain ⟨k₁, δ₁, y₁, hpi₁, hx₁, rfl⟩ := (hf₂ _ δ).mp h₂
    obtain ⟨rfl, rfl, rfl⟩ := piece_unique hpi hpi₁ hx₁
    obtain ⟨k', δ', y', hpi', rfl, he⟩ := (hf₁ x' _).mp h₁'
    obtain ⟨k₂, δ₂, y₂, hpi₂, hx₂, hδ⟩ := (hf₂ _ _).mp h₂'
    obtain ⟨rfl, rfl, rfl⟩ := piece_unique hpi' hpi₂ hx₂
    subst hδ
    obtain rfl := index_unique hpi.1 hpi'.1
    obtain rfl := fibreInj_inj he
    rfl

/-- **The decoder sends each pair of the pullback set to its value of the apex** (support; ledger
G1.comp, given S0.* and S1.syntax; TS record 7229504670, §1, "The mediator is the executed
r°∘⟨τ, u⟩"): the hypothesis of #562's `pullbackByDecoder_of_values`, from `cone_iff_piece` and
the decoder's first case. -/
theorem decoder_values (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) {σ : ArrowQuotientHom Δ (twoSort genSignature)}
    (hσ : Presents hs σ c) {f₁ : ArrowQuotientHom (uniformApex Δ c) (totalSort genSignature)}
    {f₂ : ArrowQuotientHom (uniformApex Δ c) Δ}
    {r : ArrowQuotientHom (.prod Δ (totalSort genSignature)) (uniformApex Δ c)}
    (hf₁ : ∀ x e, ArrowQuotientHom.rel hs f₁ x e ↔ fstRel Δ c x e)
    (hf₂ : ∀ x δ, ArrowQuotientHom.rel hs f₂ x δ ↔ sndRel Δ c x δ)
    (hr : ∀ z x, ArrowQuotientHom.rel hs r z x ↔ decoderRel Δ c z x) (e δ z : Term signature)
    (h₁ : ArrowQuotientHom.rel hs (display hp) e z) (h₂ : ArrowQuotientHom.rel hs σ δ z) :
    ∃ x, ArrowQuotientHom.rel hs r (pairTerm δ e) x ∧ ArrowQuotientHom.rel hs f₁ x e ∧
      ArrowQuotientHom.rel hs f₂ x δ := by
  obtain ⟨k, y, hpi, rfl⟩ := (cone_iff_piece hs hp hσ).mp ⟨z, h₁, h₂⟩
  exact ⟨injAt (pieceSorts Δ c) k y, (hr _ _).mpr (.inl ⟨k, δ, y, hpi, rfl, rfl⟩),
    (hf₁ _ _).mpr ⟨k, δ, y, hpi, rfl, rfl⟩, (hf₂ _ _).mpr ⟨k, δ, y, hpi, rfl, rfl⟩⟩

/-- **Classes with the rule's relations are a pullback of `p` along `σ`** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; TS record 7229504670, §1, Theorem 3): for any legs
with the rule's relations, a decoder with `decoderRel` exists (`exists_class_of_valueFunction`);
TS's key lemma (`apexValues_of_rels`) and the decoder's values (`decoder_values`) give a pullback
by the decoder (#562's `pullbackByDecoder_of_values`) and a pullback cone in the owner's category,
relative to every object (#562's `isPullback_of_pullbackByDecoder`), at every proof of the
statements that the operations read. -/
theorem pullback_of_rels (hs : arrowQuotientSeparationAt genSignature)
    (hι : arrowQuotientIdentityAt genSignature) (hex : arrowQuotientExecutionsAt genSignature)
    (hA : arrowQuotientLemmaAAt genSignature) (hc : arrowQuotientCongrAt genSignature)
    (hl : arrowQuotientClassLawsAt hι hex hA hc) (hpc : PairingClassesAt genSignature)
    (hpk : PairingClosureAt genSignature) (hp : DisplayAt genSignature)
    {σ : ArrowQuotientHom Δ (twoSort genSignature)} (hσ : Presents hs σ c)
    {f₁ : ArrowQuotientHom (uniformApex Δ c) (totalSort genSignature)}
    {f₂ : ArrowQuotientHom (uniformApex Δ c) Δ}
    (hf₁ : ∀ x e, ArrowQuotientHom.rel hs f₁ x e ↔ fstRel Δ c x e)
    (hf₂ : ∀ x δ, ArrowQuotientHom.rel hs f₂ x δ ↔ sndRel Δ c x δ) :
    ∃ r : ArrowQuotientHom (.prod Δ (totalSort genSignature)) (uniformApex Δ c),
      (∀ z x, ArrowQuotientHom.rel hs r z x ↔ decoderRel Δ c z x) ∧
      ApexValues hs (display hp) σ f₁ f₂ ∧
      PullbackByDecoder hex hA hc hpc hpk (display hp) σ f₁ f₂ r ∧
      ∃ cn : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp) σ (uniformApex Δ c),
        cn.fst = f₁ ∧ cn.snd = f₂ ∧
          (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) cn := by
  obtain ⟨r, hr⟩ := exists_class_of_valueFunction hs (valueFunction_decoderRel Δ c)
  have hv := apexValues_of_rels hs hp hσ hf₁ hf₂
  have hpb := pullbackByDecoder_of_values SortOracle.gen SortCode.gen isValue_genValue hs hex hA
    hc hpc hpk hv (decoder_values hs hp hσ hf₁ hf₂ hr)
  exact ⟨r, hr, hv, hpb, isPullback_of_pullbackByDecoder hι hex hA hc hl hpc hpk hpb⟩

end Rule

/-! ## TS's Theorem 3, uniformly in `σ` -/

/-- **`uniformPullback`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
the legs exist with the rule's relations (`valueFunction_fstRel`, `valueFunction_sndRel`,
`exists_class_of_valueFunction`), and are a pullback by a decoder with `decoderRel`, and a pullback
cone (`pullback_of_rels`). -/
theorem uniformPullback_holds : uniformPullback := by
  intro hs hι hex hA hc hl hpc hpk hp Δ σ c hσ
  obtain ⟨f₁, hf₁⟩ := exists_class_of_valueFunction hs (valueFunction_fstRel Δ c)
  obtain ⟨f₂, hf₂⟩ := exists_class_of_valueFunction hs (valueFunction_sndRel Δ c)
  obtain ⟨r, hr, hv, hpb, hcn⟩ := pullback_of_rels hs hι hex hA hc hl hpc hpk hp hσ hf₁ hf₂
  exact ⟨f₁, f₂, r, hf₁, hf₂, hr, hv, hpb, hcn⟩

/-! ## Presentations -/

section Presentations

variable {Δ : CaseSort genSignature.Base}

/-- **Every class `Δ → 1 + 1` has a presentation** (generated; ledger G1.cmor, given S0.*): `c δ`
decides, classically, whether `σ δ = a`; a class's relation is total on the closed values and lands
in `{a, b}` (#562's `rel_total_class`, `rel_isValue_class`), and is functional. -/
theorem exists_presents (hs : arrowQuotientSeparationAt genSignature)
    (σ : ArrowQuotientHom Δ (twoSort genSignature)) : ∃ c, Presents hs σ c := by
  classical
  refine ⟨fun δ => decide (ArrowQuotientHom.rel hs σ δ (inlTerm unitTerm)), fun δ hδ => ?_⟩
  show ArrowQuotientHom.rel hs σ δ
    (basePoint (decide (ArrowQuotientHom.rel hs σ δ (inlTerm unitTerm))))
  obtain ⟨z, hz⟩ := rel_total_class isValue_genValue hs σ hδ
  rcases isValue_sum_inv (rel_isValue_class hs σ hz).2 with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · rw [eq_unitTerm_of_isValue_one hu] at hz
    rw [decide_eq_true hz]
    exact hz
  · rw [eq_unitTerm_of_isValue_one hu] at hz
    have hna : ¬ ArrowQuotientHom.rel hs σ δ (inlTerm unitTerm) := fun h =>
      inlTerm_ne_inrTerm (rel_functional_class hs σ h hz)
    rw [decide_eq_false hna]
    exact hz

/-- **The full ground split of a presentation is a case-defined arrow, with its relation**
(support; ledger G1.cmor): #498's `caseArrow_groundSplit_values` at the outputs `basePoint (c δ)`,
which are closed values of `1 + 1`. No choice. -/
theorem groundSplit_presents (c : Term signature → Bool) :
    CaseArrow (arrowQuotientTyping Δ (twoSort genSignature)) 0 1
        (groundSplit (genValues Δ) fun δ => basePoint (c δ)) ∧
      ∀ x y, arrowQuotientRel Δ (twoSort genSignature)
          (groundSplit (genValues Δ) fun δ => basePoint (c δ)) x y ↔
        IsValue genSignature Δ x ∧ y = basePoint (c x) :=
  caseArrow_groundSplit_values (A := Δ) (B := twoSort genSignature) fun x _ =>
    isValue_basePoint (c x)

/-- **Two presentations of a class agree on the closed values** (support; ledger S0.sequent): the
relation is functional, and the points are distinct (`basePoint_inj`). No choice. -/
theorem presents_agree {hs : arrowQuotientSeparationAt genSignature}
    {σ : ArrowQuotientHom Δ (twoSort genSignature)} {c c' : Term signature → Bool}
    (hc : Presents hs σ c) (hc' : Presents hs σ c') {δ : Term signature}
    (hδ : IsValue genSignature Δ δ) : c δ = c' δ :=
  basePoint_inj (rel_functional_class hs σ (hc δ hδ) (hc' δ hδ))

/-- **The rule reads a presentation on the closed values only** (support; ledger G1.comp): if `c`
and `c'` agree on the closed values of `Δ`, they give the same apex, an equality of sorts, and the
same relations of the legs and of the decoder, equalities of predicates. No choice. -/
theorem rule_congr {c c' : Term signature → Bool}
    (h : ∀ δ, IsValue genSignature Δ δ → c δ = c' δ) :
    uniformApex Δ c = uniformApex Δ c' ∧ fstRel Δ c = fstRel Δ c' ∧ sndRel Δ c = sndRel Δ c' ∧
      decoderRel Δ c = decoderRel Δ c' := by
  have hps : pieceSorts Δ c = pieceSorts Δ c' :=
    List.map_congr_left fun δ hm => by rw [h δ (mem_genValues_iff.mp hm)]
  have hcc : ∀ k δ y, PieceInstance Δ c k δ y → c δ = c' δ := fun _ δ _ hp =>
    h δ (isValue_of_pieceInstance hp)
  have hpi : ∀ k δ y, PieceInstance Δ c k δ y ↔ PieceInstance Δ c' k δ y := by
    intro k δ y
    have hδ : (genValues Δ)[k]? = some δ → c δ = c' δ := fun hk =>
      h δ (mem_genValues_iff.mp (List.mem_of_getElem? hk))
    constructor
    · rintro ⟨hk, hy⟩
      exact ⟨hk, hδ hk ▸ hy⟩
    · rintro ⟨hk, hy⟩
      exact ⟨hk, (hδ hk).symm ▸ hy⟩
  have hapex : uniformApex Δ c = uniformApex Δ c' := by
    unfold uniformApex
    rw [hps]
  refine ⟨hapex, ?_, ?_, ?_⟩
  · funext x e
    apply propext
    unfold fstRel
    rw [hps]
    constructor
    · rintro ⟨k, δ, y, hp, h₁, h₂⟩
      exact ⟨k, δ, y, (hpi k δ y).mp hp, h₁, hcc k δ y hp ▸ h₂⟩
    · rintro ⟨k, δ, y, hp, h₁, h₂⟩
      exact ⟨k, δ, y, (hpi k δ y).mpr hp, h₁, (hcc k δ y ((hpi k δ y).mpr hp)).symm ▸ h₂⟩
  · funext x δ'
    apply propext
    unfold sndRel
    rw [hps]
    exact ⟨fun ⟨k, δ, y, hp, h₁, h₂⟩ => ⟨k, δ, y, (hpi k δ y).mp hp, h₁, h₂⟩,
      fun ⟨k, δ, y, hp, h₁, h₂⟩ => ⟨k, δ, y, (hpi k δ y).mpr hp, h₁, h₂⟩⟩
  · funext z x
    apply propext
    unfold decoderRel
    rw [hps, hapex]
    constructor
    · rintro (⟨k, δ, y, hp, h₁, h₂⟩ | ⟨hz, hno, h₂⟩)
      · exact .inl ⟨k, δ, y, (hpi k δ y).mp hp, hcc k δ y hp ▸ h₁, h₂⟩
      · refine .inr ⟨hz, fun k δ y hp he => hno k δ y ((hpi k δ y).mpr hp) ?_, h₂⟩
        exact (hcc k δ y ((hpi k δ y).mpr hp)).symm ▸ he
    · rintro (⟨k, δ, y, hp, h₁, h₂⟩ | ⟨hz, hno, h₂⟩)
      · exact .inl ⟨k, δ, y, (hpi k δ y).mpr hp,
          (hcc k δ y ((hpi k δ y).mpr hp)).symm ▸ h₁, h₂⟩
      · refine .inr ⟨hz, fun k δ y hp he => hno k δ y ((hpi k δ y).mp hp) ?_, h₂⟩
        exact hcc k δ y hp ▸ he

end Presentations

/-- **`presentations`, proved** (generated; ledger G1.cmor, given S0.* and S1.syntax): existence
(`exists_presents`); the full ground split and its relation (`groundSplit_presents`), which `σ`
has exactly when `c` presents it (`presents_eq`); and independence (`presents_agree`,
`rule_congr`). -/
theorem presentations_holds : presentations := by
  intro hs Δ σ
  refine ⟨exists_presents hs σ, fun c => ⟨(groundSplit_presents c).1, ?_⟩,
    fun c c' hc hc' => rule_congr fun δ hδ => presents_agree hc hc' hδ⟩
  constructor
  · intro hσ x y
    rw [(groundSplit_presents (Δ := Δ) c).2 x y]
    constructor
    · intro h
      exact ⟨(rel_isValue_class hs σ h).1, presents_eq hσ h⟩
    · rintro ⟨hx, rfl⟩
      exact hσ x hx
  · intro h δ hδ
    exact (h δ _).mpr (((groundSplit_presents (Δ := Δ) c).2 δ _).mpr ⟨hδ, rfl⟩)

/-! ## The pieces of `D ∘ (σ × p)` -/

/-- **The joint relation of `σ × p` is a function between closed values** (support; ledger
G1.cmor): `pair(δ, e) ↦ pair(σ δ, p e)`, total and functional, the relations of `σ` and `p` being
so (#562's `rel_total_class`, `rel_functional_class`, `rel_isValue_class`). -/
theorem valueFunction_jointRel (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) {Δ : CaseSort genSignature.Base}
    (σ : ArrowQuotientHom Δ (twoSort genSignature)) :
    ValueFunction (.prod Δ (totalSort genSignature))
      (.prod (twoSort genSignature) (twoSort genSignature))
      (FibreComprehension.JointRel hs σ (display hp)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y z ⟨δ, x, w, w', rfl, rfl, hσ, hq⟩
    exact ⟨.pair (rel_isValue_class hs σ hσ).1 (rel_isValue_class hs _ hq).1,
      .pair (rel_isValue_class hs σ hσ).2 (rel_isValue_class hs _ hq).2⟩
  · intro y hy
    obtain ⟨δ, x, rfl, hδ, hx⟩ := isValue_prod_inv hy
    obtain ⟨w, hw⟩ := rel_total_class isValue_genValue hs σ hδ
    obtain ⟨w', hw'⟩ := rel_total_class isValue_genValue hs (display hp) hx
    exact ⟨_, δ, x, w, w', rfl, rfl, hw, hw'⟩
  · rintro y z z' ⟨δ, x, w, w', rfl, rfl, hσ, hq⟩ ⟨δ', x', v, v', he, rfl, hσ', hq'⟩
    obtain ⟨rfl, rfl⟩ := pairTerm_inj he
    rw [rel_functional_class hs σ hσ hσ', rel_functional_class hs _ hq hq']

/-- **`uniformPieces`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU): a joint split exists by fullness (`valueFunction_jointRel`,
`exists_caseArrow_of_valueFunction`); for every representative with the joint relation, #562's
`pieces_holds` gives the existence of an execution with `HMGU`, and the relation of every
execution, which relates `pair(δ, e)` to `⋆` exactly when `σ δ = p e`; through the legs, those are
the apex's points (`piece_unique`, `cone_iff_piece`). -/
theorem uniformPieces_holds : uniformPieces := by
  intro hs hp Δ σ c hσ
  refine ⟨?_, fun J hJ => ?_⟩
  · obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_valueFunction (valueFunction_jointRel hs hp σ)
    exact ⟨⟨f, hf⟩, hfR⟩
  · obtain ⟨-, hall⟩ := pieces_holds genSignature SortOracle.gen SortCode.gen genValue
      isValue_genValue hs Δ (totalSort genSignature) (twoSort genSignature) σ (display hp)
    obtain ⟨hexists, hE⟩ := hall J hJ
    refine ⟨hexists, fun E hEx δ e => ?_⟩
    obtain ⟨-, hrel, -⟩ := hE E hEx
    rw [hrel]
    constructor
    · rintro ⟨x, ⟨k, δ₀, y, hpi, rfl, rfl⟩, ⟨k', δ₁, y', hpi', hx, rfl⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := piece_unique hpi hpi' hx
      obtain ⟨z, hpz, hσz⟩ := (cone_iff_piece hs hp hσ).mpr ⟨k, y, hpi, rfl⟩
      exact ⟨_, _, z, rfl, hσz, hpz, rfl⟩
    · rintro ⟨δ', e', w, he, hσw, hpw, -⟩
      obtain ⟨rfl, rfl⟩ := pairTerm_inj he
      obtain ⟨k, y, hpi, rfl⟩ := (cone_iff_piece hs hp hσ).mp ⟨w, hpw, hσw⟩
      exact ⟨injAt (pieceSorts Δ c) k y, ⟨k, _, y, hpi, rfl, rfl⟩, ⟨k, _, y, hpi, rfl, rfl⟩⟩

/-! ## `p` admitted -/

/-- **`uniformAdmitted`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
the admitted family structure whose apex along `σ` is the uniform apex of a presentation chosen
classically (`exists_presents`), and whose cone is a pullback cone of `uniformPullback_holds`
there, chosen; its apex is every presentation's (`presents_agree`, `rule_congr`). Carrable by
#562's `carrable_of_admitted`; `ι₁` not carrable by #562's `d1Test_holds`. -/
theorem uniformAdmitted_holds : uniformAdmitted := by
  intro hs hι hex hA hc hl hpc hpk hj hp
  have hcone : ∀ {Δ : CaseSort genSignature.Base} (σ : ArrowQuotientHom Δ (twoSort genSignature))
      (c : Term signature → Bool), Presents hs σ c →
      ∃ cn : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp) σ (uniformApex Δ c),
        (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) cn := by
    intro Δ σ c hσ
    obtain ⟨-, -, -, -, -, -, -, -, cn, -, -, hcn⟩ :=
      uniformPullback_holds hs hι hex hA hc hl hpc hpk hp Δ σ c hσ
    exact ⟨cn, hcn⟩
  let pres : ∀ {Δ : CaseSort genSignature.Base}, ArrowQuotientHom Δ (twoSort genSignature) →
      Term signature → Bool := fun σ => Classical.choose (exists_presents hs σ)
  have hpres : ∀ {Δ : CaseSort genSignature.Base} (σ : ArrowQuotientHom Δ (twoSort genSignature)),
      Presents hs σ (pres σ) := fun σ => Classical.choose_spec (exists_presents hs σ)
  let h : Admitted (arrowQuotientCategoryOf hι hex hA hc hl) (display hp) :=
    { apex := fun {Δ} σ => uniformApex Δ (pres σ)
      cone := fun σ => Classical.choose (hcone σ (pres σ) (hpres σ))
      isPullback := fun σ => Classical.choose_spec (hcone σ (pres σ) (hpres σ)) }
  refine ⟨⟨h, fun Δ σ c hσ => (rule_congr fun δ hδ => presents_agree (hpres σ) hσ hδ).1⟩,
    carrable_of_admitted _ h, ?_⟩
  exact (d1Test_holds genSignature genValue isValue_genValue hs hj hι hex hA hc hl).2.2.2.1

/-- **`uniformAdmittedHMGU`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU): `caseArrowCategory hMGU` is the owner's category at the owner's proofs, by definition;
`uniformAdmitted_holds` there, the pairings on the classes from `HMGU` (#555's
`pairingClasses_of_pairings`, `pairings_at`). -/
theorem uniformAdmittedHMGU_holds : uniformAdmittedHMGU := fun hMGU hs hj hp =>
  uniformAdmitted_holds hs (arrowQuotientIdentity_at isValue_genValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientClassLaws_at _ _ _ _
      (arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue)
      (arrowQuotientAssoc_at SortOracle.gen SortCode.gen isValue_genValue))
    (ArrowQuotientUniversal.pairingClasses_of_pairings
      (ArrowQuotientUniversal.pairings_at hMGU SortOracle.gen SortCode.gen isValue_genValue))
    (ArrowQuotientUniversal.pairingClosure_at SortOracle.gen SortCode.gen isValue_genValue) hj hp

/-! ## #562's four pullbacks, as instances -/

/-- **Two pullback cones of one cospan are isomorphic over their legs, in any category given as
data** (support; ledger G1.comp): the mediator `φ` of the second through the first and the
converse mediator `ψ` compose to mediators of each cone through itself, so to identities, by
uniqueness. No choice. -/
theorem iso_of_isPullback (𝒞 : LocalisedStellar.CategoryData) {E Γ Δ P Q : 𝒞.Obj}
    {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} (c₁ : 𝒞.Cone p σ P) (c₂ : 𝒞.Cone p σ Q)
    (h₁ : 𝒞.IsPullback (fun _ => True) c₁) (h₂ : 𝒞.IsPullback (fun _ => True) c₂) :
    ∃ φ : 𝒞.Hom Q P, 𝒞.IsIso φ ∧ 𝒞.comp c₁.fst φ = c₂.fst ∧ 𝒞.comp c₁.snd φ = c₂.snd := by
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ := h₁ Q trivial c₂
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := h₂ P trivial c₁
  obtain ⟨m, -, hm⟩ := h₁ P trivial c₁
  obtain ⟨m', -, hm'⟩ := h₂ Q trivial c₂
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, hφ₁, hφ₂⟩
  · have e₁ : 𝒞.comp φ ψ = m :=
      hm _ (by rw [← 𝒞.assoc, hφ₁, hψ₁]) (by rw [← 𝒞.assoc, hφ₂, hψ₂])
    exact e₁.trans (hm _ (𝒞.comp_id _) (𝒞.comp_id _)).symm
  · have e₁ : 𝒞.comp ψ φ = m' :=
      hm' _ (by rw [← 𝒞.assoc, hψ₁, hφ₁]) (by rw [← 𝒞.assoc, hψ₂, hφ₂])
    exact e₁.trans (hm' _ (𝒞.comp_id _) (𝒞.comp_id _)).symm

section Small

variable {c : Term signature → Bool}

/-- **The one closed value of `1`, at position `0`** (support; ledger S0.pres): `genValues 1` is
`[⋆]`. No choice. -/
theorem getElem?_one {k : Nat} {δ : Term signature}
    (h : (genValues (.one : CaseSort genSignature.Base))[k]? = some δ) :
    k = 0 ∧ δ = unitTerm := by
  cases k with
  | zero => exact ⟨rfl, (Option.some_inj.mp h).symm⟩
  | succ k => simp [genValues] at h

/-- **The rule's leg into `E` at the base `1`** (support; ledger G1.comp): one piece, the fibre
itself, `y ↦ ι_{c ⋆}(y)` (`getElem?_one`). No choice. -/
theorem fstRel_one {x e : Term signature} :
    fstRel .one c x e ↔ IsValue genSignature (fibreSort genSignature (c unitTerm)) x ∧
      e = fibreInj (c unitTerm) x := by
  constructor
  · rintro ⟨k, δ, y, ⟨hk, hy⟩, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := getElem?_one hk
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨0, unitTerm, x, ⟨rfl, hx⟩, rfl, rfl⟩

/-- **The rule's leg into `Δ` at the base `1`** (support; ledger G1.comp): every value goes to `⋆`.
No choice. -/
theorem sndRel_one {x δ : Term signature} :
    sndRel .one c x δ ↔ IsValue genSignature (fibreSort genSignature (c unitTerm)) x ∧
      δ = unitTerm := by
  constructor
  · rintro ⟨k, δ, y, ⟨hk, hy⟩, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := getElem?_one hk
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨0, unitTerm, x, ⟨rfl, hx⟩, rfl, rfl⟩

/-- **The two closed values of `1 + 1`, at positions `0` and `1`** (support; ledger S0.pres):
`genValues (1 + 1)` is `[inl ⋆, inr ⋆]`. No choice. -/
theorem getElem?_two {k : Nat} {δ : Term signature}
    (h : (genValues (twoSort genSignature))[k]? = some δ) :
    (k = 0 ∧ δ = inlTerm unitTerm) ∨ (k = 1 ∧ δ = inrTerm unitTerm) := by
  match k, h with
  | 0, h => exact .inl ⟨rfl, (Option.some_inj.mp h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some_inj.mp h).symm⟩
  | _ + 2, h => simp [genValues] at h

/-- **The rule's leg into `E` at the base `1 + 1`** (support; ledger G1.comp): two pieces, the
first injected by `inl` and the second by `inr` (`getElem?_two`). No choice. -/
theorem fstRel_two {x e : Term signature} :
    fstRel (twoSort genSignature) c x e ↔
      (∃ y, IsValue genSignature (fibreSort genSignature (c (inlTerm unitTerm))) y ∧
          x = inlTerm y ∧ e = fibreInj (c (inlTerm unitTerm)) y) ∨
        ∃ y, IsValue genSignature (fibreSort genSignature (c (inrTerm unitTerm))) y ∧
          x = inrTerm y ∧ e = fibreInj (c (inrTerm unitTerm)) y := by
  constructor
  · rintro ⟨k, δ, y, ⟨hk, hy⟩, rfl, rfl⟩
    rcases getElem?_two hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨y, hy, rfl, rfl⟩
    · exact .inr ⟨y, hy, rfl, rfl⟩
  · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
    · exact ⟨0, inlTerm unitTerm, y, ⟨rfl, hy⟩, rfl, rfl⟩
    · exact ⟨1, inrTerm unitTerm, y, ⟨rfl, hy⟩, rfl, rfl⟩

/-- **The rule's leg into `Δ` at the base `1 + 1`** (support; ledger G1.comp): the first piece's
values go to `inl ⋆`, the second's to `inr ⋆`. No choice. -/
theorem sndRel_two {x δ : Term signature} :
    sndRel (twoSort genSignature) c x δ ↔
      (∃ y, IsValue genSignature (fibreSort genSignature (c (inlTerm unitTerm))) y ∧
          x = inlTerm y ∧ δ = inlTerm unitTerm) ∨
        ∃ y, IsValue genSignature (fibreSort genSignature (c (inrTerm unitTerm))) y ∧
          x = inrTerm y ∧ δ = inrTerm unitTerm := by
  constructor
  · rintro ⟨k, δ, y, ⟨hk, hy⟩, rfl, rfl⟩
    rcases getElem?_two hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨y, hy, rfl, rfl⟩
    · exact .inr ⟨y, hy, rfl, rfl⟩
  · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
    · exact ⟨0, inlTerm unitTerm, y, ⟨rfl, hy⟩, rfl, rfl⟩
    · exact ⟨1, inrTerm unitTerm, y, ⟨rfl, hy⟩, rfl, rfl⟩

end Small

/-- **`instancesAgree`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
- along the identity, `c (inl ⋆)` and `c (inr ⋆)` are `true` and `false` (`ArrowQuotientHom.rel_id`,
  `basePoint_inj`), so the apex is `(1 + 1) + 1`, and the rule's legs relate as `1_E` and as `p`
  (`fstRel_two`, `sndRel_two`, #562's `rel_display`);
- along `a` and `b`, `c ⋆` is `true` or `false` (#562's `rel_const`), so the apex is `1 + 1` or
  `1`, and the legs relate as `ι₁` or `ι₂` and as the arrow into `1` (`fstRel_one`, `sndRel_one`,
  #562's `rel_inl`, `rel_inr`, `rel_toUnit`);
- along `p`, the uniform cone (`pullback_of_rels`) and #562's kernel pair (`kernelPair_holds`) are
  pullback cones of one cospan, so isomorphic over their legs (`iso_of_isPullback`). -/
theorem instancesAgree_holds : instancesAgree := by
  intro hs hι hex hA hc hl hT hj hk hkc hπ hpc hpk hp ha hb c
  refine ⟨fun hσ => ?_, fun hσ => ?_, fun hσ => ?_, fun hσ f₁ f₂ hf₁ hf₂ => ?_⟩
  · -- along the identity of `1 + 1`
    have hca : c (inlTerm unitTerm) = true := basePoint_inj
      ((ArrowQuotientHom.rel_id hs hι _ _ _).mp (hσ _ (.inl .unit))).1.symm
    have hcb : c (inrTerm unitTerm) = false := basePoint_inj
      ((ArrowQuotientHom.rel_id hs hι _ _ _).mp (hσ _ (.inr .unit))).1.symm
    refine ⟨?_, fun x e => ?_, fun x δ => ?_⟩
    · show sumSorts [fibreSort genSignature (c (inlTerm unitTerm)),
        fibreSort genSignature (c (inrTerm unitTerm))] = _
      rw [hca, hcb]
      rfl
    · rw [fstRel_two, hca, hcb, ArrowQuotientHom.rel_id]
      constructor
      · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
        · exact ⟨rfl, .inl hy⟩
        · exact ⟨rfl, .inr hy⟩
      · rintro ⟨rfl, hx⟩
        rcases isValue_sum_inv hx with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
        · exact .inl ⟨u, hu, rfl, rfl⟩
        · exact .inr ⟨u, hu, rfl, rfl⟩
    · rw [sndRel_two, hca, hcb, rel_display isValue_genValue hs hp]
      constructor
      · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
        · exact .inl ⟨y, hy, rfl, rfl⟩
        · rw [eq_unitTerm_of_isValue_one hy]
          exact .inr ⟨rfl, rfl⟩
      · rintro (⟨u, hu, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl ⟨u, hu, rfl, rfl⟩
        · exact .inr ⟨unitTerm, .unit, rfl, rfl⟩
  · -- along the point `a`
    have hc1 : c unitTerm = true := basePoint_inj
      ((rel_const isValue_genValue hs ha (.inl .unit) _ _).mp (hσ _ .unit)).2
    refine ⟨?_, fun x e => ?_, fun x δ => ?_⟩
    · show fibreSort genSignature (c unitTerm) = _
      rw [hc1]
      rfl
    · rw [fstRel_one, hc1, rel_inl isValue_genValue hs hj]
      rfl
    · rw [sndRel_one, hc1, rel_toUnit isValue_genValue hs hT]
      rfl
  · -- along the point `b`
    have hc1 : c unitTerm = false := basePoint_inj
      ((rel_const isValue_genValue hs hb (.inr .unit) _ _).mp (hσ _ .unit)).2
    refine ⟨?_, fun x e => ?_, fun x δ => ?_⟩
    · show fibreSort genSignature (c unitTerm) = _
      rw [hc1]
      rfl
    · rw [fstRel_one, hc1, rel_inr isValue_genValue hs hj]
      rfl
    · rw [sndRel_one, hc1, rel_toUnit isValue_genValue hs hT]
      rfl
  · -- along `p` itself: the kernel pair, up to an isomorphism over the legs
    obtain ⟨-, -, -, -, cn₁, hfst₁, hsnd₁, hpb₁⟩ :=
      pullback_of_rels hs hι hex hA hc hl hpc hpk hp hσ hf₁ hf₂
    obtain ⟨-, -, cn₂, hfst₂, hsnd₂, hpb₂⟩ :=
      kernelPair_holds genSignature SortOracle.gen SortCode.gen genValue isValue_genValue hs hι
        hex hA hc hl hj hk hkc hπ hpc hpk (ArrowQuotientDistributive.undist_at isValue_genValue)
        hp ha
        (CoproductContexts.caseArrow_constArrow_at isValue_genValue rfl rfl
          (.inr (.pair .unit .unit)))
    obtain ⟨φ, hiso, h₁, h₂⟩ := iso_of_isPullback _ cn₁ cn₂ hpb₁ hpb₂
    refine ⟨φ, hiso, ?_, ?_⟩
    · rw [← hfst₁, ← hfst₂]
      exact h₁
    · rw [← hsnd₁, ← hsnd₂]
      exact h₂

/-! ## TS's Theorem 4: stable comprehension -/

section Stable

variable {𝒞 : LocalisedStellar.CategoryData} {E Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ} (h : Admitted 𝒞 p)

/-- **The comparison map is the mediator** (support; ledger G1.comp): it makes both squares
commute, `fst σ ∘ q = fst σ'` and `snd σ ∘ q = τ ∘ snd σ'`, and it is the only arrow that does,
by the chosen pullback's universal property (`Classical.choose_spec`). -/
theorem reindexMap_spec {Δ Δ' : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ) (τ : 𝒞.Hom Δ' Δ) {σ' : 𝒞.Hom Δ' Γ}
    (hτ : 𝒞.comp σ τ = σ') :
    (𝒞.comp (h.cone σ).fst (reindexMap h σ τ hτ) = (h.cone σ').fst ∧
      𝒞.comp (h.cone σ).snd (reindexMap h σ τ hτ) = 𝒞.comp τ (h.cone σ').snd) ∧
    ∀ m : 𝒞.Hom (h.apex σ') (h.apex σ), 𝒞.comp (h.cone σ).fst m = (h.cone σ').fst →
      𝒞.comp (h.cone σ).snd m = 𝒞.comp τ (h.cone σ').snd → m = reindexMap h σ τ hτ := by
  unfold reindexMap
  exact Classical.choose_spec (h.isPullback σ (h.apex σ') trivial _)

/-- **Stability, by pasting** (generated; ledger G1.comp; TS record 7229504670, §1, Theorem 4,
"Stability holds by pasting"), in any category given as data: the comparison map along `τ` and the
chosen display map along `σ'` are a pullback of the display map along `σ` along `τ`, relative to
every object. A cone `(e₁, e₂)` over `snd σ` and `τ` gives the cone `(fst σ ∘ e₁, e₂)` over `p` and
`σ'`, whose mediator `n` through the chosen pullback along `σ'` is the one asked: `q ∘ n = e₁`, both
mediating `(fst σ ∘ e₁, snd σ ∘ e₁)` through the chosen pullback along `σ`, and uniqueness by the
pullback along `σ'`. -/
theorem reindexMap_isPullback {Δ Δ' : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ) (τ : 𝒞.Hom Δ' Δ)
    {σ' : 𝒞.Hom Δ' Γ} (hτ : 𝒞.comp σ τ = σ') :
    ∃ cn : 𝒞.Cone (h.cone σ).snd τ (h.apex σ'),
      cn.fst = reindexMap h σ τ hτ ∧ cn.snd = (h.cone σ').snd ∧
        𝒞.IsPullback (fun _ => True) cn := by
  obtain ⟨⟨hm₁, hm₂⟩, -⟩ := reindexMap_spec h σ τ hτ
  refine ⟨⟨reindexMap h σ τ hτ, (h.cone σ').snd, hm₂⟩, rfl, rfl, fun D _ e => ?_⟩
  have hcomm : 𝒞.comp p (𝒞.comp (h.cone σ).fst e.fst) = 𝒞.comp σ' e.snd := by
    rw [← 𝒞.assoc, (h.cone σ).comm, 𝒞.assoc, e.comm, ← 𝒞.assoc, hτ]
  obtain ⟨n, ⟨hn₁, hn₂⟩, hnu⟩ :=
    h.isPullback σ' D trivial ⟨𝒞.comp (h.cone σ).fst e.fst, e.snd, hcomm⟩
  have hn₁' : 𝒞.comp (h.cone σ').fst n = 𝒞.comp (h.cone σ).fst e.fst := hn₁
  have hn₂' : 𝒞.comp (h.cone σ').snd n = e.snd := hn₂
  have hcomm₀ : 𝒞.comp p (𝒞.comp (h.cone σ).fst e.fst) =
      𝒞.comp σ (𝒞.comp (h.cone σ).snd e.fst) := by
    rw [← 𝒞.assoc, (h.cone σ).comm, 𝒞.assoc]
  obtain ⟨k, -, hku⟩ := h.isPullback σ D trivial
    ⟨𝒞.comp (h.cone σ).fst e.fst, 𝒞.comp (h.cone σ).snd e.fst, hcomm₀⟩
  have hmn : 𝒞.comp (reindexMap h σ τ hτ) n = e.fst := by
    have e₁ : 𝒞.comp (reindexMap h σ τ hτ) n = k := by
      refine hku _ ?_ ?_
      · show 𝒞.comp (h.cone σ).fst (𝒞.comp (reindexMap h σ τ hτ) n) =
          𝒞.comp (h.cone σ).fst e.fst
        rw [← 𝒞.assoc, hm₁, hn₁']
      · show 𝒞.comp (h.cone σ).snd (𝒞.comp (reindexMap h σ τ hτ) n) =
          𝒞.comp (h.cone σ).snd e.fst
        rw [← 𝒞.assoc, hm₂, 𝒞.assoc, hn₂', e.comm]
    exact e₁.trans (hku e.fst rfl rfl).symm
  refine ⟨n, ⟨hmn, hn₂'⟩, fun n' h₁ h₂ => hnu n' ?_ h₂⟩
  show 𝒞.comp (h.cone σ').fst n' = 𝒞.comp (h.cone σ).fst e.fst
  rw [← hm₁, 𝒞.assoc, h₁]

end Stable

/-- **`stableComprehension`, proved** (generated; ledger G1.comp): the squares
(`reindexMap_spec`); stability by pasting (`reindexMap_isPullback`); and naturality by uniqueness
of mediators: the identity mediates the cone of `σ` through itself, and the composite of the
comparison maps along `τ` and `τ'` mediates the cone that defines the comparison map along
`τ ∘ τ'`, by associativity. Equalities of arrows. No choice beyond the comparison maps'. -/
theorem stableComprehension_holds : stableComprehension := by
  intro 𝒞 E Γ p h
  refine ⟨fun σ τ σ' hτ => ⟨(reindexMap_spec h σ τ hτ).1, reindexMap_isPullback h σ τ hτ⟩,
    fun σ => ?_, fun σ τ τ' σ' σ'' hτ hτ' h₃ => ?_⟩
  · exact ((reindexMap_spec h σ (𝒞.id _) (𝒞.comp_id σ)).2 (𝒞.id _) (𝒞.comp_id _)
      (by rw [𝒞.comp_id, 𝒞.id_comp])).symm
  · obtain ⟨⟨h₁₁, h₁₂⟩, -⟩ := reindexMap_spec h σ τ hτ
    obtain ⟨⟨h₂₁, h₂₂⟩, -⟩ := reindexMap_spec h σ' τ' hτ'
    refine ((reindexMap_spec h σ (𝒞.comp τ τ') h₃).2 _ ?_ ?_).symm
    · rw [← 𝒞.assoc, h₁₁, h₂₁]
    · rw [← 𝒞.assoc, h₁₂, 𝒞.assoc, h₂₂, ← 𝒞.assoc]

section NaturalModel

variable {Δ Δ' : CaseSort genSignature.Base}

/-- **Reindexing on the nose on presentations** (support; ledger G1.comp, given S0.* and S1.wire;
TS record 7229504670, §1, Theorem 4, "on the nose on canonical presentations"): if `c` presents
`σ` and `t` gives `τ`'s values, then `c ∘ t` presents `σ ∘ τ`, by the relation of a composite
(`ArrowQuotientHom.rel_comp`). -/
theorem presents_comp {hs : arrowQuotientSeparationAt genSignature}
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) {σ : ArrowQuotientHom Δ (twoSort genSignature)}
    {τ : ArrowQuotientHom Δ' Δ} {c : Term signature → Bool} {t : Term signature → Term signature}
    (hσ : Presents hs σ c)
    (ht : ∀ δ', IsValue genSignature Δ' δ' → ArrowQuotientHom.rel hs τ δ' (t δ')) :
    Presents hs (ArrowQuotientHom.comp hex hA hc τ σ) (fun δ' => c (t δ')) :=
  fun δ' hδ' => (ArrowQuotientHom.rel_comp hs hex hA hc τ σ δ' _).mpr
    ⟨t δ', ht δ' hδ', hσ (t δ') (rel_isValue_class hs τ (ht δ' hδ')).2⟩

/-- **The uniform apex along a point** (support; ledger G1.comp): along a class `1 → 1 + 1` that
relates `⋆` to `basePoint b`, the apex of every presentation is the fibre `A(b)`. No choice. -/
theorem uniformApex_point {hs : arrowQuotientSeparationAt genSignature}
    {σ : ArrowQuotientHom .one (twoSort genSignature)} {c : Term signature → Bool} {b : Bool}
    (hσ : Presents hs σ c) (hb : ArrowQuotientHom.rel hs σ unitTerm (basePoint b)) :
    uniformApex .one c = fibreSort genSignature b := by
  have hcb : c unitTerm = b := basePoint_inj (rel_functional_class hs σ (hσ _ .unit) hb)
  show fibreSort genSignature (c unitTerm) = _
  rw [hcb]

/-- **The relation of a class out of `1`** (support; ledger S0.sequent): `⋆ ↦ w`, and nothing else,
for the value `w` that it relates `⋆` to. No choice. -/
theorem rel_point_iff {hs : arrowQuotientSeparationAt genSignature}
    {σ : ArrowQuotientHom .one (twoSort genSignature)} {w : Term signature}
    (hw : ArrowQuotientHom.rel hs σ unitTerm w) (x y : Term signature) :
    ArrowQuotientHom.rel hs σ x y ↔ IsValue genSignature .one x ∧ y = w := by
  constructor
  · intro hxy
    have hx := (rel_isValue_class hs σ hxy).1
    rw [eq_unitTerm_of_isValue_one hx] at hxy
    exact ⟨hx, rel_functional_class hs σ hxy hw⟩
  · rintro ⟨hx, rfl⟩
    rw [eq_unitTerm_of_isValue_one hx]
    exact hw

/-- **The closed types are `a` and `b`** (generated; ledger G1.comp, given S0.* and S1.syntax; TS
record 7229504670, §1, Theorem 4, "The closed types are a and b"): every class `1 → 1 + 1` is the
constant class at `a` or at `b`, its relation being that of one of them (`rel_point_iff`, #562's
`rel_const`), and the relation of a class determining it (D1-b). -/
theorem point_cases (hs : arrowQuotientSeparationAt genSignature)
    (ha : ConstAt genSignature .one (twoSort genSignature) (inlTerm unitTerm))
    (hb : ConstAt genSignature .one (twoSort genSignature) (inrTerm unitTerm))
    (σ : ArrowQuotientHom .one (twoSort genSignature)) : σ = const ha ∨ σ = const hb := by
  obtain ⟨z, hz⟩ := rel_total_class isValue_genValue hs σ
    (InTWith.unit : IsValue genSignature .one unitTerm)
  rcases isValue_sum_inv (rel_isValue_class hs σ hz).2 with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · rw [eq_unitTerm_of_isValue_one hu] at hz
    exact .inl (ArrowQuotientHom.rel_injective hs (funext fun x => funext fun y => propext
      ((rel_point_iff hz x y).trans (rel_const isValue_genValue hs ha (.inl .unit) x y).symm)))
  · rw [eq_unitTerm_of_isValue_one hu] at hz
    exact .inr (ArrowQuotientHom.rel_injective hs (funext fun x => funext fun y => propext
      ((rel_point_iff hz x y).trans (rel_const isValue_genValue hs hb (.inr .unit) x y).symm)))

/-- **The two closed types differ** (support; ledger S0.sequent): the constant class at `a` relates
`⋆` to `a`, the one at `b` only to `b` (#562's `rel_const`). -/
theorem const_a_ne_const_b (hs : arrowQuotientSeparationAt genSignature)
    (ha : ConstAt genSignature .one (twoSort genSignature) (inlTerm unitTerm))
    (hb : ConstAt genSignature .one (twoSort genSignature) (inrTerm unitTerm)) :
    const ha ≠ const hb := by
  intro hab
  have h := (rel_const isValue_genValue hs ha (.inl .unit) unitTerm (inlTerm unitTerm)).mpr
    ⟨.unit, rfl⟩
  rw [hab] at h
  exact inlTerm_ne_inrTerm ((rel_const isValue_genValue hs hb (.inr .unit) _ _).mp h).2

end NaturalModel

/-- **`naturalModel`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): `1`
terminal by #555's `eq_toUnit`; the closed types (`point_cases`, `const_a_ne_const_b`) and their
apexes (`uniformApex_point`); strict reindexing by the classes' unit and associativity laws (`hl`);
representability with the uniform apexes (`uniformAdmitted_holds`), and reindexing on the nose on
presentations (`presents_comp`). -/
theorem naturalModel_holds : naturalModel := by
  intro hs hι hex hA hc hl hpc hpk hp ha hb
  have hT : ToUnitAt genSignature := ArrowQuotientUniversal.caseArrow_toUnitArrow isValue_genValue
  obtain ⟨⟨h, hapex⟩, -, -⟩ := uniformAdmitted_holds hs hι hex hA hc hl hpc hpk
    (ArrowQuotientUniversal.injections_at isValue_genValue) hp
  refine ⟨fun D f g => ?_, point_cases hs ha hb, const_a_ne_const_b hs ha hb,
    fun c hσ => uniformApex_point (b := true) hσ
      ((rel_const isValue_genValue hs ha (.inl .unit) _ _).mpr ⟨.unit, rfl⟩),
    fun c hσ => uniformApex_point (b := false) hσ
      ((rel_const isValue_genValue hs hb (.inr .unit) _ _).mpr ⟨.unit, rfl⟩),
    fun Δ Δ' Δ'' σ τ τ' => ⟨(hl.1 Δ _ σ).1, (hl.2 Δ'' Δ' Δ _ τ' τ σ).symm⟩,
    fun Δ Δ' σ τ u hu => ?_, h, hapex, fun Δ Δ' σ τ c t hσ ht =>
      ⟨presents_comp hex hA hc hσ ht, hapex _ _ _ (presents_comp hex hA hc hσ ht)⟩⟩
  · exact (ArrowQuotientUniversal.eq_toUnit SortOracle.gen isValue_genValue hT f).trans
      (ArrowQuotientUniversal.eq_toUnit SortOracle.gen isValue_genValue hT g).symm
  · rw [hl.2 Δ' Δ _ _ τ u (display hp), hu]

end FibreComprehensionUniform

end TranscendentalSyntax.MLL.CaseTyped
