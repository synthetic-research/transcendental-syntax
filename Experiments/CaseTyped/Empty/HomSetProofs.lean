import Experiments.CaseTyped.Empty.Targets
import Experiments.CaseTyped.Examples

/-!
# R_c⁰: the arrows at `0`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves targets of `CaseTyped.Empty.Targets` about
the arrows at an uninhabited type, the second step of the review of #577's proof order (§4, item 2:
"Prove the empty-type/no-test/RA hom classification and strictness; make the vacuity of membership
explicit"). It is a proofs module, apart from the specification, which was committed before it.

**Where membership is vacuous, and what carries each result.** At an uninhabited input the sequent
`⊢ A^⊥, B` has no test, so membership asks nothing: every located constellation of the universe is
a member (`noTestOutOfEmpty`). The results that single out `∅` there are RA's (S2), not
membership's: RA admits `∅` and no R_c-shaped arrow at an uninhabited type, since Z2 (S1) types no
payload there. Membership does work only at an inhabited input, where a point of the input is a
test.

**What it proves.**
- *`zeroTypeEmpty`* (`zeroTypeEmpty_holds`): `inhabited` decides `SortInhabited`, by induction on
  the type, the base sort having no constructor; `T_τ` is nonempty iff `τ` is inhabited (Z2,
  `sortInhabited_of_inTWith`); and at an uninhabited `τ` the basis is empty, so every interface test
  is a test of the basis and a member of `⟦τ⟧` would pass both `∅` and `[]`, which no constellation
  does (`not_pSh_empty_and_blank`, from `not_pSh_both_of_blank`: a blank star that one test has and
  another lacks adds a shadow class).
- *`noTestOutOfEmpty`* (`noTestOutOfEmpty_holds`): at an uninhabited input the positive literal is
  the whole members' universe, which no test passes (`not_pSh_members_empty_and_blank`), so the
  sequent's pre-tensor of tests is empty and its members are the members' universe at its
  location, `∅` among them (`noTest_of_uninhabited`); RA at an uninhabited input or output is `∅`
  alone, since no R_c-shaped arrow types a payload there (`not_rcShaped_of_uninhabited`).

**Source contract.** The targets', in `CaseTyped.Empty.Targets`: ET's record
(issuecomment-7237443079), ll. 30–38 and 72–75; ET's report (evidence/judgment-P1/ET), §1.1,
Lemma 0, ll. 98–103, §1.2, R1, ll. 113–123, §1.5, R8, ll. 262–267; VET's report, §1.3 (b),
ll. 193–202, and §1.4, ll. 233–240. H3b's negative results (record 7327009857, §§1–2), proved in
`CaseTyped.EmptyTypeCalibration`, which no module may import: the bottom lemma
(`Fixtures.noCommonTestEmptyBlank_holds`), the empty type (`Fixtures.caseTypeUninhabitedEmpty_holds`),
the vacuous sequent (`Fixtures.arrowSequentEmptyInputEqUniverse_holds`) and the absence of an
R_c-shaped arrow (`Fixtures.noCaseArrowEmptySource_holds`, `not_forall_not_occurs_of_rcShaped`),
ll. 540–698 and 1224–1407; their proofs are copied here, generalised where noted.

**What is not claimed.** No resolution of the closure principle at `0`, no congruence of `≃_in`,
no closure of any gate, and nothing about identity types.

**Choices made here.**
- *The private helpers copy, since calibration modules cannot be imported*: from
  `CaseTyped.EmptyTypeCalibration`, the widening of a diagram to a union with more blank stars
  (`widenEdge`, `widenDiagram`, `widenDiagram_correctSaturated`, its `LinkEdge.widen`,
  `LinkDiagram.widen` and `LinkDiagram.widen_correctSaturated`), `blanks_testUniverse` (its
  `testUniverse_blanks`) and `not_forall_not_occurs` (its `not_forall_not_occurs_of_rcShaped`).
- *The bottom lemma is generalised* (`not_pSh_both_of_blank`): from `∅` against `[]` to any two
  tests that differ by one blank star, so that strictness's two point tests are an instance.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: empty. Generated, proved: `zeroTypeEmpty_holds` (G2.T0, given S0.*
and S2.zero) and `noTestOutOfEmpty_holds` (G2.notest, given S0.*, S2.zero and S2.RA), so those
targets are proved. Support, proved: `not_sortInhabited_base` and `inhabited_iff_sortInhabited`
(S0.sorts); `not_pSh_both_of_blank`, `not_pSh_empty_and_blank`, `not_pSh_members_empty_and_blank`
and `caseType_empty_of_not_inhabited` (S0.psh); `noTest_of_uninhabited` and
`not_rcShaped_of_uninhabited` (S0.sequent). The private helpers have no rows. Supplied here: nothing.

**Imports.** `CaseTyped.Empty.Targets`, for the targets, and through it the base: `CaseTyped.Roles`
(`literalLocation_eq`, `formulaLocation_literal`), `CaseTyped.Symmetry` (`pshSymm_holds`,
`relabelRay`), `CaseTyped.InternalCompleteness` (`testUniverse_empty`), `CaseTyped.ArrowPlacement`
(`holdsPlusAt_input`, `arrow_output_exists`, `placedSites_arrow`) and `CaseTyped.Grounding`
(`sortInhabited_of_inTWith`, `sortInhabited_prod`); `CaseTyped.Examples`, for the blank star's
lemmas (`not_indexedRay_of_blank`, `not_altIn_of_blank`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## Inhabited types -/

/-- **The base sort of `emptyBaseSignature` has no value** (support; ledger S0.sorts): a closed term
of a base sort is a base constructor, and there is none. No choice. -/
theorem not_sortInhabited_base (u : Unit) : ¬ SortInhabited emptyBaseSignature (.base u) := by
  rintro ⟨v, hv⟩
  generalize hs : (CaseSort.base u : ZeroSort) = s at hv
  cases hv with
  | var h => exact h
  | unit => cases hs
  | inl _ => cases hs
  | inr _ => cases hs
  | pair _ _ => cases hs
  | @base c _ _ => exact nomatch c

/-- **`inhabited` decides `SortInhabited`** (support; ledger S0.sorts), by induction on the type: a
value of a sum is a value of a summand under `inl` or `inr`, a value of a product a pair of values.
No choice. -/
theorem inhabited_iff_sortInhabited :
    ∀ τ : ZeroSort, inhabited τ = true ↔ SortInhabited emptyBaseSignature τ
  | .one => ⟨fun _ => ⟨_, InTWith.unit⟩, fun _ => rfl⟩
  | .sum a b => by
      have ha := inhabited_iff_sortInhabited a
      have hb := inhabited_iff_sortInhabited b
      show (inhabited a || inhabited b) = true ↔ _
      rw [Bool.or_eq_true, ha, hb]
      constructor
      · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · exact ⟨_, InTWith.inl hv⟩
        · exact ⟨_, InTWith.inr hv⟩
      · rintro ⟨v, hv⟩
        generalize hs : CaseSort.sum a b = s at hv
        cases hv with
        | var h => exact h.elim
        | unit => cases hs
        | inl hu => cases hs; exact .inl ⟨_, hu⟩
        | inr hu => cases hs; exact .inr ⟨_, hu⟩
        | pair _ _ => cases hs
        | base _ => cases hs
  | .prod a b => by
      have ha := inhabited_iff_sortInhabited a
      have hb := inhabited_iff_sortInhabited b
      show (inhabited a && inhabited b) = true ↔ _
      rw [Bool.and_eq_true, ha, hb]
      exact ⟨fun ⟨⟨_, hv⟩, ⟨_, hw⟩⟩ => ⟨_, InTWith.pair hv hw⟩, sortInhabited_prod⟩
  | .base u => ⟨fun h => by simp [inhabited] at h, fun h => absurd h (not_sortInhabited_base u)⟩

/-! ## Blank stars, and the bottom lemma -/

section Blank

variable {S : SortSignature}

/-- **Blank stars are interface tests** (copy of `CaseTyped.EmptyTypeCalibration`'s
`testUniverse_blanks`). -/
private theorem blanks_testUniverse (L : Location S) (k : Nat) : TestUniverse L (blanks k) := by
  refine ⟨⟨typed_blanks k, k, fun j hj => occurs_blanks.mp hj⟩, fun j p _ _ x _ hx _ => ?_⟩
  rw [rayRef_blanks] at hx
  cases hx

variable {X Y : RawConstellation signature} {R : LinkRelation}

/-- **A link of `X` read in `Y`, which has the stars of `X`** (copy of
`CaseTyped.EmptyTypeCalibration`'s `LinkEdge.widen`). -/
private def widenEdge (hXY : ∀ k s, X k = some s → Y k = some s) (d : LinkEdge X R) :
    LinkEdge Y R where
  source := d.source
  target := d.target
  left := relabelRay ((hXY _ _ d.left.found).trans d.left.found.symm) d.left
  right := relabelRay ((hXY _ _ d.right.found).trans d.right.found.symm) d.right
  link := d.link

/-- **A diagram of `X` read in `Y`, which has the stars of `X`** (copy of
`CaseTyped.EmptyTypeCalibration`'s `LinkDiagram.widen`). -/
private def widenDiagram (hXY : ∀ k s, X k = some s → Y k = some s) (δ : LinkDiagram X R) :
    LinkDiagram Y R where
  graph := δ.graph
  map :=
    { vertex := δ.map.vertex
      vertexDefined := fun v => by
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (δ.map.vertexDefined v)
        show (Y (δ.map.vertex v)).isSome = true
        rw [hXY _ _ hs]
        rfl
      edge := fun e => widenEdge hXY (δ.map.edge e)
      preservesSource := δ.map.preservesSource
      preservesTarget := δ.map.preservesTarget }
  connected := δ.connected
  rayInjective := δ.rayInjective

/-- **Read in a union with more stars with no ray, a correct saturated diagram stays so** (copy of
`CaseTyped.EmptyTypeCalibration`'s `LinkDiagram.widen_correctSaturated`). -/
private theorem widenDiagram_correctSaturated (hXY : ∀ k s, X k = some s → Y k = some s)
    (hYX : ∀ k s, Y k = some s → 0 < s.1 → X k = some s) {δ : LinkDiagram X R}
    (h : δ.CorrectSaturated) : (widenDiagram hXY δ).CorrectSaturated := by
  refine ⟨h.1, ?_⟩
  rintro p ⟨out, d, hv, hpos⟩
  have hs : X d.source = Y d.source :=
    (hYX _ _ d.left.found (Fin.pos d.left.index)).trans d.left.found.symm
  have ht : X d.target = Y d.target :=
    (hYX _ _ d.right.found (Fin.pos d.right.index)).trans d.right.found.symm
  exact h.2 p ⟨out, ⟨d.source, d.target, relabelRay hs d.left, relabelRay ht d.right, d.link⟩, hv,
    hpos⟩

/-- **A blank star that one test has and another lacks: no member passes both** (support; ledger
S0.psh; H3b record 7327009857, §1, generalised from `∅` against `[]`): if `T₂` has the stars of `T₁`
and, besides, only blank ones, one of them at an index where `T₁` has none, then the one
representative of `M ⊎ T₁`, read in `M ⊎ T₂`, stays correct and saturated beside the blank star
alone, and a shadow isomorphism would give the blank's label to a star of `M ⊎ T₁`. No choice. -/
theorem not_pSh_both_of_blank {L : Location S} {M T₁ T₂ : RawConstellation signature} {k : Nat}
    (h12 : ∀ j s, T₁ j = some s → T₂ j = some s)
    (h21 : ∀ j s, T₂ j = some s → 0 < s.1 → T₁ j = some s) (hk₁ : T₁ k = none)
    (hk₂ : T₂ k = some blankStar) : ¬ (PSh L M T₁ ∧ PSh L M T₂) := by
  rintro ⟨⟨-, rep₀, hrep₀, -, -⟩, ⟨-, rep₁, -, -, hcov₁⟩⟩
  have hXY : ∀ j s, pairUnion M T₁ j = some s → pairUnion M T₂ j = some s := by
    intro j s h
    change (if j % 2 = 0 then M (j / 2) else T₁ (j / 2)) = some s at h
    show (if j % 2 = 0 then M (j / 2) else T₂ (j / 2)) = some s
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj] at h ⊢
      exact h
    · rw [ite_eq_right hj] at h ⊢
      exact h12 _ _ h
  have hYX : ∀ j s, pairUnion M T₂ j = some s → 0 < s.1 → pairUnion M T₁ j = some s := by
    intro j s h hs
    change (if j % 2 = 0 then M (j / 2) else T₂ (j / 2)) = some s at h
    show (if j % 2 = 0 then M (j / 2) else T₁ (j / 2)) = some s
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj] at h ⊢
      exact h
    · rw [ite_eq_right hj] at h ⊢
      exact h21 _ _ h hs
  have hodd : (2 * k + 1) % 2 ≠ 0 ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega⟩
  have hbl : pairUnion M T₂ (2 * k + 1) = some blankStar := by
    show (if (2 * k + 1) % 2 = 0 then M ((2 * k + 1) / 2) else T₂ ((2 * k + 1) / 2)) = _
    rw [ite_eq_right hodd.1, hodd.2]
    exact hk₂
  have hnone : pairUnion M T₁ (2 * k + 1) = none := by
    show (if (2 * k + 1) % 2 = 0 then M ((2 * k + 1) / 2) else T₁ ((2 * k + 1) / 2)) = _
    rw [ite_eq_right hodd.1, hodd.2]
    exact hk₁
  have hocc : Occurs (pairUnion M T₂) (2 * k + 1) := by
    show (pairUnion M T₂ (2 * k + 1)).isSome = true
    rw [hbl]
    rfl
  let δ₀ := rep₀ ⟨0, Nat.one_pos⟩
  have hδ := widenDiagram_correctSaturated hXY hYX (hrep₀ ⟨0, Nat.one_pos⟩)
  have hβ : (LinkDiagram.single (pairUnion M T₂) (DualC L) (2 * k + 1) hocc).CorrectSaturated :=
    ⟨LinkDiagram.single_correct _ hocc, LinkDiagram.single_saturated hocc fun d =>
      ⟨fun hs => not_indexedRay_of_blank
          (show pairUnion M T₂ d.source = some blankStar by rw [hs]; exact hbl) d.left,
        fun ht => not_indexedRay_of_blank
          (show pairUnion M T₂ d.target = some blankStar by rw [ht]; exact hbl) d.right⟩⟩
  obtain ⟨i, hi⟩ := hcov₁ _ hδ
  obtain ⟨j, hj⟩ := hcov₁ _ hβ
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst hij
  obtain ⟨iso⟩ := hi.trans hj.symm
  let v₀ : Fin (widenDiagram hXY δ₀).graph.vertexCount := ⟨0, δ₀.connected.1⟩
  have hlab : VertexLabelOf L M T₂ ((widenDiagram hXY δ₀).map.vertex v₀) (.star (2 * k + 1)) :=
    (iso.vertexLabel v₀ (.star (2 * k + 1))).mpr
      (.inr ⟨fun ⟨d, hd⟩ => not_altIn_of_blank hbl d hd, rfl⟩)
  rcases hlab with ⟨d, -, hd⟩ | ⟨-, hd⟩
  · cases hd
  · injection hd with hkv
    have hv : Occurs (pairUnion M T₁) (δ₀.map.vertex v₀) := δ₀.map.vertexDefined v₀
    have hv' : (widenDiagram hXY δ₀).map.vertex v₀ = δ₀.map.vertex v₀ := rfl
    rw [← hv', ← hkv] at hv
    unfold Occurs at hv
    rw [hnone] at hv
    cases hv

/-- **No constellation passes both `∅` and `[]`** (support; ledger S0.psh; H3b §1, its
`no_common_test_empty_blank`): `not_pSh_both_of_blank` at `[]`'s blank star. No choice. -/
theorem not_pSh_empty_and_blank {L : Location S} (Φ : RawConstellation signature) :
    ¬ (PSh L Φ (emptyConstellation signature) ∧ PSh L Φ (blanks 1)) :=
  not_pSh_both_of_blank (k := 0) (fun _ _ h => by cases h)
    (fun j s h hs => by
      rw [blanks_apply] at h
      split at h
      · cases h
        exact absurd hs (Nat.lt_irrefl 0)
      · cases h)
    rfl rfl

/-- **No test is passed by both `∅` and `[]` as members** (support; ledger S0.psh; H3b §1): the
dual, by the symmetry of `P_sh` (`pshSymm_holds`). No choice. -/
theorem not_pSh_members_empty_and_blank {L : Location S} (T : RawConstellation signature) :
    ¬ (PSh L (emptyConstellation signature) T ∧ PSh L (blanks 1) T) := fun ⟨h₁, h₂⟩ =>
  not_pSh_empty_and_blank T ⟨(pshSymm_holds S L _ _).mp h₁, (pshSymm_holds S L _ _).mp h₂⟩

/-- **At an uninhabited sort the basis and the type are empty** (support; ledger S0.psh; H3b §1, its
`caseType_uninhabited_empty`): a closed point needs a value; so every interface test, `∅` and `[]`
among them, is a test of the basis, and a member of the type would pass both
(`not_pSh_empty_and_blank`). Membership is vacuous here only on the tests' side: the type is
empty because the pole leaves nothing that passes every test. No choice. -/
theorem caseType_empty_of_not_inhabited {τ : CaseSort S.Base} (hτ : ¬ SortInhabited S τ)
    (ℓ : StableSite) (Φ : RawConstellation signature) :
    ¬ basisPoints S τ ℓ Φ ∧ ¬ caseType τ ℓ Φ := by
  have hbas : ∀ Ψ, ¬ basisPoints S τ ℓ Ψ := fun _ ⟨v, hv, _⟩ => hτ ⟨v, hv⟩
  refine ⟨hbas Φ, fun h => not_pSh_empty_and_blank Φ ⟨h.2 _ ?_, h.2 _ ?_⟩⟩
  · exact ⟨testUniverse_empty, fun Ψ hΨ => (hbas Ψ hΨ).elim⟩
  · exact ⟨blanks_testUniverse _ 1, fun Ψ hΨ => (hbas Ψ hΨ).elim⟩

end Blank

/-! ## E6: `T_0 = ∅`, and no test out of an uninhabited type -/

/-- **`T_0 = ∅ = Bas_0^⊥⊥`, proved** (generated; ledger G2.T0, given S0.* and S2.zero; the target
`Empty.zeroTypeEmpty`; ET report §1.1, Lemma 0): `inhabited` decides `SortInhabited`
(`inhabited_iff_sortInhabited`); a term of `T_τ` makes `τ` inhabited, Z2 keeping every variable at
an inhabited sort, and a value of an inhabited `τ` is in `T_τ` under the empty context; and at an
uninhabited `τ` the basis and the type are empty (`caseType_empty_of_not_inhabited`). Supplied: S1
(the sort `0` with Z2). No choice. -/
theorem zeroTypeEmpty_holds : zeroTypeEmpty := by
  refine ⟨inhabited_iff_sortInhabited, fun τ => ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩,
    fun τ ℓ hτ Φ => caseType_empty_of_not_inhabited (fun h => ?_) ℓ Φ⟩
  · exact (inhabited_iff_sortInhabited τ).mpr (sortInhabited_of_inTWith (fun _ _ hx => hx.2) h)
  · obtain ⟨v, hv⟩ := (inhabited_iff_sortInhabited τ).mp h
    exact ⟨fun _ => none, v, isValue_iff_inT_none.mp hv⟩
  · rw [(inhabited_iff_sortInhabited τ).mpr h] at hτ
    cases hτ

/-- **At an uninhabited input the sequent has no test, and its members are the members' universe**
(support; ledger S0.sequent; H3b §2, its `arrowSequent_empty_input_eq_universe`, at every
signature): with `κ a = some A`, `A` uninhabited, the positive literal at the input is the members
orthogonal to the empty type, the whole members' universe; no test is passed by its members `∅` and
`[]` (`not_pSh_members_empty_and_blank`), so the input's tests are none and the sequent's pre-tensor
of tests is empty; members orthogonal to no test are the members' universe. Membership is vacuous
here. No choice. -/
theorem noTest_of_uninhabited {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    {A : CaseSort S.Base} (ha : κ a = some A) (hA : ¬ SortInhabited S A) :
    (∀ T, ¬ placedTestsC κ (arrowPlacement a b) T) ∧
      ∀ f, arrowSequent κ a b f ↔ MemberUniverse (arrowLocation κ a b) f := by
  have hpos : ∀ Φ, MemberUniverse (Location.single (rootSite 0) A) Φ →
      posLiteral κ a (rootSite 0) Φ := by
    intro Φ hΦ
    have e : posLiteral κ a (rootSite 0) =
        membersOf (Location.single (rootSite 0) A) (caseType A (rootSite 0)) := by
      unfold posLiteral
      rw [ha, literalLocation_eq ha]
    rw [e]
    exact ⟨hΦ, fun T hT => ((caseType_empty_of_not_inhabited hA _ T).2 hT).elim⟩
  have htests : ∀ T, ¬ testsC κ (.atom a) (0, []) T := by
    intro T h
    have h' : testsOf (Location.single (rootSite 0) A) (posLiteral κ a (rootSite 0)) T := by
      have e := (formulaLocation_literal ha (0, [])).1
      unfold testsC at h
      rw [e] at h
      exact h
    exact not_pSh_members_empty_and_blank T
      ⟨h'.2 _ (hpos _ testUniverse_empty.1), h'.2 _ (hpos _ (blanks_testUniverse _ 1).1)⟩
  have hplaced : ∀ T, ¬ placedTestsC κ (arrowPlacement a b) T := by
    rintro T ⟨Φ₁, -, h₁, -, -⟩
    exact htests Φ₁ h₁
  refine ⟨hplaced, fun f => ?_⟩
  show membersOf (arrowLocation κ a b) (placedTestsC κ (arrowPlacement a b)) f ↔ _
  exact ⟨fun h => h.1, fun h => ⟨h, fun T hT => (hplaced T hT).elim⟩⟩

/-- **An R_c-shaped arrow lacks no star** (copy of `CaseTyped.EmptyTypeCalibration`'s
`not_forall_not_occurs_of_rcShaped`, the choice-free core of `exists_occurs_of_rcShaped`). -/
private theorem not_forall_not_occurs {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {f : RawConstellation signature} (hf : RcShaped κ (arrowPlacement a b) f) :
    ¬ ∀ k, ¬ Occurs f k := by
  intro hno
  have hnoAlt : ∀ k d, ¬ IsAlternative (arrowLocation κ a b) f k d := fun k _ h => by
    obtain ⟨-, ⟨_, _, hp⟩, -⟩ := h
    exact hno k (RawConstellation.isSome_of_rayRef hp)
  have hB : IsBranch (arrowLocation κ a b) f f :=
    ⟨fun _ => .inl rfl, fun _ _ => rfl, fun k d h => (hnoAlt k d h).elim,
      fun k _ d h => (hnoAlt k d h).elim⟩
  obtain ⟨k, hk⟩ := (hf.branches f hB).cover (rootSite 0) (placedSites_arrow.mpr (.inl rfl))
  exact hno k (LocalisedStellar.holds_isSome hk)

/-- **No R_c-shaped arrow out of or into an uninhabited type** (support; ledger S0.sequent; H3b §2,
its `no_caseArrow_empty_source`, at every signature): an R_c-shaped arrow has a star
(`not_forall_not_occurs`), each star a typed `+` ray at the input (`holdsPlusAt_input`) and a typed
`−` ray at the output (`arrow_output_exists`), whose payloads are in `T_A` and `T_B`, empty at an
uninhabited sort (Z2). No choice. -/
theorem not_rcShaped_of_uninhabited {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A B : CaseSort S.Base} (ha : κ a = some A) (hb : κ b = some B)
    (h : ¬ SortInhabited S A ∨ ¬ SortInhabited S B) (f : RawConstellation signature) :
    ¬ RcShaped κ (arrowPlacement a b) f := by
  intro hf
  have hpay : ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}
      {Z : CaseSort S.Base}, ¬ SortInhabited S Z → (arrowLocation κ a b).sortAt ℓ = some Z →
      f.rayRef k p = some (LocalisedStellar.siteRay c ℓ t) → False := by
    intro k p c ℓ t Z hZ hℓ hp
    obtain ⟨Γ, hΓ⟩ := hf.typed.rayTyped hp
    exact hZ (sortInhabited_of_inTWith (fun _ _ hx => hx.2) (inT_of_rayTyped hℓ hΓ))
  refine not_forall_not_occurs hf fun k hk => ?_
  rcases h with hA | hB
  · obtain ⟨p, t, hp⟩ := holdsPlusAt_input hf hk
    exact hpay hA (arrowLocation_sortAt_input.trans ha) hp
  · obtain ⟨p, t, hp⟩ := arrow_output_exists ha hf hk
    exact hpay hB (arrowLocation_sortAt_output.trans hb) hp

/-- **No test out of an uninhabited type, and RA is `∅` there, proved** (generated; ledger
G2.notest, given S0.*, S2.zero and S2.RA; the target `Empty.noTestOutOfEmpty`; ET record l. 31; ET
report §1.2, R1 (a) and (c); VET report §1.3 (b)): at an uninhabited `A` the sequent has no test
and its members are the members' universe (`noTest_of_uninhabited`), so `∅`, which RA admits, is an
arrow of M⁰; and at an uninhabited input or output, RA is `∅` alone, R_c-admissibility being
excluded (`not_rcShaped_of_uninhabited`). **Membership is vacuous at an uninhabited input; the one
arrow there is RA's (S2), with Z2 (S1) excluding every R_c-shaped one.** No choice. -/
theorem noTestOutOfEmpty_holds : noTestOutOfEmpty := by
  have hinh : ∀ τ : ZeroSort, inhabited τ = false → ¬ SortInhabited emptyBaseSignature τ :=
    fun τ hτ h => by
      rw [(inhabited_iff_sortInhabited τ).mpr h] at hτ
      cases hτ
  refine ⟨fun A B hA => ?_, fun A B hAB f => ⟨fun h => ?_, fun h => .inr h⟩⟩
  · obtain ⟨hno, hseq⟩ := noTest_of_uninhabited (κ := arrowQuotientTyping A B) (a := 0) (b := 1)
      rfl (hinh A hA)
    exact ⟨hno, hseq, .inr fun _ => rfl, (hseq _).mpr testUniverse_empty.1⟩
  · rcases h with hrc | he
    · exact (not_rcShaped_of_uninhabited (κ := arrowQuotientTyping A B) (a := 0) (b := 1) rfl rfl
        (hAB.imp (hinh A) (hinh B)) f hrc.toRcShaped).elim
    · exact he

/-! ## Point tests, at inhabited inputs: strictness, and `∅` is no member -/

section PointTests

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base}

/-- **A closed point of an inhabited input beside a co-point of the output is a test of the
sequent** (support; ledger S0.sequent; B18's families at the two literals, `b18TestFamilies`, read
at one inhabited sort, with no `BasesInhabited`): the point is a member of `⟦A⟧` with no internal
link (`caseType_of_basisPoints`, `noInternalLinks_of_caseType`), so a test of the positive literal,
whose members are orthogonal to `⟦A⟧`; the co-point is a test of the negative literal
(`testsC_negAtom_iff`). No choice. -/
theorem placedTestsC_point_coPoint (ha : κ a = some A) (hb : κ b = some B)
    (hA : SortInhabited S A) {v : Term signature} (hv : IsValue S A v)
    {Q : RawConstellation signature} (hQ : coPoints B (rootSite 1) Q) :
    placedTestsC κ (arrowPlacement a b)
      ((point (rootSite 0) v).disjointUnion (Q.disjointUnion (emptyConstellation signature))) := by
  have hc : caseType A (rootSite 0) (point (rootSite 0) v) := caseType_of_basisPoints ⟨v, hv, rfl⟩
  have hP : testsC κ (.atom a) (0, []) (point (rootSite 0) v) := by
    have e : posLiteral κ a (rootSite 0) =
        membersOf (Location.single (rootSite 0) A) (caseType A (rootSite 0)) := by
      unfold posLiteral
      rw [ha, literalLocation_eq ha]
    show testsOf (formulaLocation κ (.atom a) (0, [])) (posLiteral κ a (rootSite 0)) _
    rw [(formulaLocation_literal ha (0, [])).1, e]
    exact ⟨⟨hc.1, noInternalLinks_of_caseType hA hc⟩, fun Φ hΦ => hΦ.2 _ hc⟩
  exact ⟨_, _, hP, ⟨Q, _, (testsC_negAtom_iff hb (1, []) Q).mpr hQ, rfl, rfl⟩, rfl⟩

/-- **Strictness, at every signature: no member out of an inhabited type into an uninhabited one**
(support; ledger S0.psh; ET record ll. 72–75; ET report §1.5, R8): the output has no point, so `∅`
and `[]` are both co-points of it; a closed point of the input beside each is a test of the
sequent (`placedTestsC_point_coPoint`), and the two tests differ by one blank star, so no
constellation passes both (`not_pSh_both_of_blank`). Membership is not vacuous here: the input's
points are tests. No choice. -/
theorem not_arrowSequent_of_target_uninhabited (ha : κ a = some A) (hb : κ b = some B)
    (hA : SortInhabited S A) (hB : ¬ SortInhabited S B) (f : RawConstellation signature) :
    ¬ arrowSequent κ a b f := by
  intro hmem
  obtain ⟨v, hv⟩ := hA
  have hQ : ∀ Q, TestUniverse (Location.single (rootSite 1) B) Q → coPoints B (rootSite 1) Q :=
    fun _ hQ => ⟨hQ, fun Φ hΦ => ((caseType_empty_of_not_inhabited hB _ Φ).2 hΦ).elim⟩
  have h₁ := hmem.2 _ (placedTestsC_point_coPoint ha hb ⟨v, hv⟩ hv (hQ _ testUniverse_empty))
  have h₂ := hmem.2 _ (placedTestsC_point_coPoint ha hb ⟨v, hv⟩ hv (hQ _ (blanks_testUniverse _ 1)))
  refine not_pSh_both_of_blank (k := 1) (fun j s h => ?_) (fun j s h hs => ?_) rfl rfl ⟨h₁, h₂⟩
  · change (if j % 2 = 0 then _ else _) = some s at h
    show (if j % 2 = 0 then _ else _) = some s
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj] at h ⊢
      exact h
    · rw [ite_eq_right hj] at h
      change (if j / 2 % 2 = 0 then none else none) = some s at h
      split at h <;> cases h
  · change (if j % 2 = 0 then _ else _) = some s at h
    show (if j % 2 = 0 then _ else _) = some s
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj] at h ⊢
      exact h
    · rw [ite_eq_right hj] at h
      change (if j / 2 % 2 = 0 then blanks 1 (j / 2 / 2) else none) = some s at h
      split at h
      · rw [blanks_apply] at h
        split at h
        · cases h
          exact absurd hs (Nat.lt_irrefl 0)
        · cases h
      · cases h

/-- **`∅` is no member out of an inhabited type into an inhabited one** (support; ledger S0.psh;
ET record l. 33: "At an inhabited domain, ∅ fails [−p(c)] ⊎ ε"; ET report §1.2, R1 (c), l. 117):
`∅` would pass `[−i(v)] ⊎ ∅` and `[−i(v)] ⊎ ε` (`placedTestsC_point_coPoint`, `∅` and `ε` being
co-points), and a constellation that passes both has a `+` ray at the input (DT's step 1,
`hasPlusInput_of_pSh_at`, which reads no value of any sort). No choice. -/
theorem not_arrowSequent_empty_of_inhabited (ha : κ a = some A) (hb : κ b = some B)
    (hA : SortInhabited S A) (hB : SortInhabited S B) :
    ¬ arrowSequent κ a b (emptyConstellation signature) := by
  intro hmem
  obtain ⟨v, hv⟩ := hA
  have hemp : PSh (arrowLocation κ a b) (emptyConstellation signature)
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S)) := by
    have h := hmem.2 _ (placedTestsC_point_coPoint ha hb ⟨v, hv⟩ hv
      (coPoints_of_shape_at testUniverse_empty (.inl (LocalisedStellar.ErasedEquivalent.refl _))))
    rw [disjointUnion_empty_empty, ← familyConsumers_nil (S := S) (rootSite 1)] at h
    exact h
  have hε : PSh (arrowLocation κ a b) (emptyConstellation signature)
      (pointConsumers (rootSite 0) (rootSite 1) v [((fun _ => none : SortCtx S), X)]) := by
    have h := hmem.2 _ (placedTestsC_point_coPoint ha hb ⟨v, hv⟩ hv (discardStar_coPoints hB))
    rw [discardStar_disjointUnion_empty] at h
    exact h
  obtain ⟨N, hN⟩ := (testUniverse_empty (L := arrowLocation κ a b)).1.2
  obtain ⟨k, p, t, h⟩ := hasPlusInput_of_pSh_at ha hb typed_empty hN rfl
    (fun g hg => by
      rw [List.mem_singleton] at hg
      subst hg
      exact plainTerm_X) hemp hε
  exact Bool.false_ne_true (RawConstellation.isSome_of_rayRef h)

end PointTests

/-! ## E9, strictness, and M⁰'s hom-sets -/

/-- **Strictness, proved** (generated; ledger G2.strict, given S0.* and S2.zero; the target
`Empty.strictness`; ET record ll. 72–75; ET report §1.5, R8; VET report §1.4): at an inhabited `A`
and an uninhabited `B`, `⊢ A^⊥, B` has no member (`not_arrowSequent_of_target_uninhabited`), RA or
not: membership itself excludes them, a point of `A` beside `∅` and beside `[]` being two tests that
nothing passes together. Supplied: S1 (the sort `0` with Z2); RA plays no part. No choice. -/
theorem strictness_holds : strictness := fun A B hA hB f =>
  not_arrowSequent_of_target_uninhabited (κ := arrowQuotientTyping A B) (a := 0) (b := 1) rfl rfl
    ((inhabited_iff_sortInhabited A).mp hA)
    (fun h => by rw [(inhabited_iff_sortInhabited B).mpr h] at hB; cases hB) f

/-- **M⁰'s hom-sets, proved** (generated; ledger G2.notest, given S0.*, S2.zero and S2.RA; the
target `Empty.homSets`; ET record ll. 35–38; ET report §1.2, R1 (d), and §1.3, R2):
1. at an inhabited `A`, an arrow of M⁰ is R_c-admissible, `∅` being no member there
   (`not_arrowSequent_empty_of_inhabited` at an inhabited `B`, strictness at an uninhabited one):
   here membership does the work, against the input's points;
2. at an uninhabited `A`, RA is `∅` alone and `∅` is a member (`noTestOutOfEmpty_holds`): here
   membership is vacuous, and the one arrow is RA's (S2), with Z2 (S1) excluding every R_c-shaped
   one;
3. at an inhabited `A` and an uninhabited `B` there is no member (`strictness_holds`).
No choice. -/
theorem homSets_holds : homSets := by
  have hinh : ∀ τ : ZeroSort, inhabited τ = false → ¬ SortInhabited emptyBaseSignature τ :=
    fun τ hτ h => by
      rw [(inhabited_iff_sortInhabited τ).mpr h] at hτ
      cases hτ
  refine ⟨fun A B hA f => ⟨fun ⟨hra, hmem⟩ => ?_, fun h => ⟨.inl h.1, h.2⟩⟩,
    fun A B hA f => ⟨fun h => (noTestOutOfEmpty_holds.2 A B (.inl hA) f).mp h.1, fun h => ?_⟩,
    fun A B hA hB f h => strictness_holds A B hA hB f h.2⟩
  · rcases hra with hrc | he
    · exact ⟨hrc, hmem⟩
    · have hf : f = emptyConstellation signature := funext he
      subst hf
      exfalso
      cases hB : inhabited B
      · exact strictness_holds A B hA hB _ hmem
      · exact not_arrowSequent_empty_of_inhabited (κ := arrowQuotientTyping A B) (a := 0) (b := 1)
          rfl rfl ((inhabited_iff_sortInhabited A).mp hA) ((inhabited_iff_sortInhabited B).mp hB)
          hmem
  · have hf : f = emptyConstellation signature := funext h
    subst hf
    exact (noTestOutOfEmpty_holds.1 A B hA).2.2

end TranscendentalSyntax.MLL.CaseTyped.Empty
