import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.Examples

/-!
# R_c⁺: the empty type, calibrated (the H-track's negative results)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean the H-track's negative results about
an uninhabited sort, H3b §§1–2 (record 7327009857), each stated before its proof, as H3c's first exit
target asks (record 7327471280). No Gate 0 definition changes, and no target is added.

(Interim docstring: the incomplete-cut fixtures of H3b §3 and the full module contract follow.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Fixtures

/-! ## The statements (H3b §§1–2) -/

/-- **`T_τ` is empty at an uninhabited sort: H3b's `inT_sortInhabited`** (calibration statement,
proved below: `inTSortInhabited_holds`; ledger S0.sorts; H3b §1, record 7327009857: "By induction
on InTWith, InT S Γ τ t implies SortInhabited S τ … This proof does not use ClosedSorted Γ (which may
contain unused uninhabited assignments). Thus Z has no well-sorted payload or closed value"): a term
of `T_τ` under any sort context makes `τ` inhabited, with no global `BasesInhabited`; and the empty
base sort of `emptyBaseSignature` has no term of its sort under any context. -/
def inTSortInhabited : Prop :=
  (∀ (S : SortSignature) (Γ : SortCtx S) (τ : CaseSort S.Base) (t : Term signature),
    InT S Γ τ t → SortInhabited S τ) ∧
  ∀ (Γ : SortCtx emptyBaseSignature) (t : Term signature), ¬ InT emptyBaseSignature Γ (.base ()) t

/-- **No member passes both `∅` and `[]`, and no test is passed by both: H3b's
`no_common_test_empty_blank`** (calibration statement, proved below: `noCommonTestEmptyBlank_holds`;
ledger S0.psh; H3b §1: "If PSh L M ∅, take its one correct saturated representative. In
pairUnion M (blanks 1), the original even occurrence indices … remain unchanged … The new odd blank
gives another correct saturated singleton diagram. No ShadowIso can match it to the old
representative because its ordinary .star label is absent from the even occurrences … For the dual
assertion … use the proved pshSymm"): at every location `L`, against every constellation `Φ`, the
empty test `∅` and the singleton blank test `[]` (`blanks 1`) are never both passed, and `∅` and
`[]` as members never both pass `Φ`. -/
def noCommonTestEmptyBlank : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Φ : RawConstellation signature),
    ¬ (PSh L Φ (emptyConstellation signature) ∧ PSh L Φ (blanks 1)) ∧
      ¬ (PSh L (emptyConstellation signature) Φ ∧ PSh L (blanks 1) Φ)

/-- **The polar of the whole test universe is empty, and dually: H3b's `top_polar_empty`**
(calibration statement, proved below: `topPolarEmpty_holds`; ledger S0.psh; H3b §1, "membersOf L
(TestUniverse L) = empty predicate, and dually testsOf L (MemberUniverse L) = empty predicate"): at
every location, no member passes every interface test, and no interface test is passed by every
member, since `∅` and `[]` are in both universes. -/
def topPolarEmpty : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Φ : RawConstellation signature),
    ¬ membersOf L (TestUniverse L) Φ ∧ ¬ testsOf L (MemberUniverse L) Φ

/-- **The empty predicate is closed, and its polar is the whole opposite universe: H3b's
`bottom_closed`** (calibration statement, proved below: `bottomClosed_holds`; ledger S0.psh; H3b §1:
"Thus the empty predicate is biorthogonally closed and its polar is the entire opposite universe"):
at every location, the tests of no member are the interface tests, the members of no test are the
members' universe, and both biorthogonals of the empty predicate are empty. -/
def bottomClosed : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Φ : RawConstellation signature),
    (testsOf L (fun _ => False) Φ ↔ TestUniverse L Φ) ∧
      (membersOf L (fun _ => False) Φ ↔ MemberUniverse L Φ) ∧
      ¬ membersOf L (testsOf L (fun _ => False)) Φ ∧ ¬ testsOf L (membersOf L (fun _ => False)) Φ

/-- **At an uninhabited sort, the basis and the type are the empty predicate: H3b's
`caseType_uninhabited_empty`** (calibration statement, proved below: `caseTypeUninhabitedEmpty_holds`;
ledger S0.psh; H3b §1: "Its basisPoints is the empty predicate … The zero behaviour caseType Z =
empty predicate follows. This is an actual pole-derived bottom, not merely an externally defined empty
set. It is not a theorem about an initial object"): for every sort `Z` with no closed value and every
site `ℓ`, `Bas_Z` at `ℓ` and `⟦Z⟧` at `ℓ` have no member; and so at the base sort of
`emptyBaseSignature`. -/
def caseTypeUninhabitedEmpty : Prop :=
  (∀ (S : SortSignature) (Z : CaseSort S.Base) (ℓ : StableSite), ¬ SortInhabited S Z →
    ∀ Φ, ¬ basisPoints S Z ℓ Φ ∧ ¬ caseType Z ℓ Φ) ∧
  ∀ (ℓ : StableSite) (Φ : RawConstellation signature),
    ¬ caseType (S := emptyBaseSignature) (.base ()) ℓ Φ

/-- **At an uninhabited input sort, the arrows' sequent is the members' universe: H3b's
`arrowSequent_empty_input_eq_universe`** (calibration statement, proved below:
`arrowSequentEmptyInputEqUniverse_holds`; ledger S0.sequent; H3b §2: "with κ a = some Z, the
existing posLiteral at the input is membersOf L (caseType Z) = MemberUniverse L. Its testsC is empty
by the bottom/top lemma above. Hence placedTestsC of the arrow placement is empty (pretensor with an
empty predicate), and arrowSequent κ a b = MemberUniverse (arrowLocation κ a b). This follows
directly from the definitions"): with `κ a = some Z`, `Z` uninhabited, and any `b`, the positive
literal at the input is the members' universe at `{(0, []) : Z}`, its tests are none, the sequent's
tests are none, and the members of `⊢ Z^⊥, B` are the members' universe at its location. -/
def arrowSequentEmptyInputEqUniverse : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (Z : CaseSort S.Base),
    κ a = some Z → ¬ SortInhabited S Z →
      (∀ Φ, posLiteral κ a (rootSite 0) Φ ↔ MemberUniverse (Location.single (rootSite 0) Z) Φ) ∧
      (∀ T, ¬ testsC κ (.atom a) (0, []) T) ∧
      (∀ T, ¬ placedTestsC κ (arrowPlacement a b) T) ∧
      ∀ Φ, arrowSequent κ a b Φ ↔ MemberUniverse (arrowLocation κ a b) Φ

/-- **`∅` and `[]` are both members of `⊢ Z^⊥, B`, and not `≃_c`: H3b's
`empty_blank_arrow_members_distinct`** (calibration statement, proved below:
`emptyBlankArrowMembersDistinct_holds`; ledger S0.sequent; H3b §2: "both the empty constellation and
a singleton blank are arrow-sequent members at Z→B. They are observationally distinct: the empty
interface test gives counts 0 and 1 respectively. So raw sequent membership at empty input is
vacuous, not an initial-hom characterization"): with `κ a = some Z`, `Z` uninhabited, both are
members; against the empty test, `∅` has no shadow class and `[]` one; so they are not `≃_c` at the
arrows' location. -/
def emptyBlankArrowMembersDistinct : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (Z : CaseSort S.Base),
    κ a = some Z → ¬ SortInhabited S Z →
      arrowSequent κ a b (emptyConstellation signature) ∧ arrowSequent κ a b (blanks 1) ∧
      ShadowClassCount (arrowLocation κ a b) (emptyConstellation signature)
        (emptyConstellation signature) 0 ∧
      ShadowClassCount (arrowLocation κ a b) (blanks 1) (emptyConstellation signature) 1 ∧
      ¬ EquivC (arrowLocation κ a b) (emptyConstellation signature) (blanks 1)

/-- **No R_c-shaped arrow has an empty source, and none an empty target: H3b's
`no_caseArrow_empty_source`** (calibration statement, proved below: `noCaseArrowEmptySource_holds`;
ledger S0.sequent; H3b §2: "RcShaped at a single-leaf arrow placement forces a nonempty occurrence
(the empty constellation is its own branch and fails leaf coverage); oneInput and typed shape would
give a well-sorted input guard at Z, impossible by §1. Thus there is no CaseArrow with empty source
in the present regime … A zero target and nonempty source likewise have no shaped arrow because each
arrow star needs a typed output"): with `Z` uninhabited, at `⊢ Z^⊥, B` no constellation is
R_c-shaped, so none is a case-defined arrow; and at `⊢ A^⊥, Z`, `A` any sort, none is R_c-shaped. -/
def noCaseArrowEmptySource : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (Z : CaseSort S.Base),
    ¬ SortInhabited S Z →
      (κ a = some Z → ∀ f, ¬ RcShaped κ (arrowPlacement a b) f ∧ ¬ CaseArrow κ a b f) ∧
      ∀ A, κ a = some A → κ b = some Z → ∀ f, ¬ RcShaped κ (arrowPlacement a b) f

end Fixtures

/-! ## Support: an uninhabited base sort, blank tests, and diagrams in a larger union -/

section Support

variable {S : SortSignature}

/-- **A base sort that no constructor builds has no value** (support; ledger S0.sorts): a closed
term of `T_b` is a base constructor of result `b`. The general form of
`CaseTyped.EmptySortCalibration`'s `emptyBase_not_inhabited`, which no module may import. -/
theorem not_sortInhabited_base_of_noCtor {b : S.Base} (h : ∀ c : S.Ctor, S.result c ≠ b) :
    ¬ SortInhabited S (.base b) := by
  rintro ⟨v, hv⟩
  generalize hs : (CaseSort.base b : CaseSort S.Base) = s at hv
  cases hv with
  | var h' => exact h'
  | unit => cases hs
  | inl _ => cases hs
  | inr _ => cases hs
  | pair _ _ => cases hs
  | @base c _ _ =>
      injection hs with hb
      exact h c hb.symm

/-- **Blank stars are interface tests, at every location** (support; ledger S0.interface): typed,
with finite support, and with no ray to link. -/
theorem testUniverse_blanks (L : Location S) (k : Nat) : TestUniverse L (blanks k) := by
  refine ⟨⟨typed_blanks k, k, fun j hj => occurs_blanks.mp hj⟩, fun j p _ _ x _ hx _ => ?_⟩
  rw [rayRef_blanks] at hx
  cases hx

end Support

/-! ### Diagrams in a union with more blank stars -/

section Widen

variable {X Y : RawConstellation signature} {R : LinkRelation}

/-- **A link of `X`, read in a constellation `Y` with the stars of `X`** (support; ledger S0.psh):
the same stars and rays, each read in `Y` (`relabelRay`). -/
def LinkEdge.widen (hXY : ∀ k s, X k = some s → Y k = some s) (d : LinkEdge X R) : LinkEdge Y R where
  source := d.source
  target := d.target
  left := relabelRay ((hXY _ _ d.left.found).trans d.left.found.symm) d.left
  right := relabelRay ((hXY _ _ d.right.found).trans d.right.found.symm) d.right
  link := d.link

/-- **A diagram of `X`, read in a constellation `Y` with the stars of `X`** (support; ledger
S0.psh): the same graph, stars and links. Its ports, their positions and its equations are the
diagram's. -/
def LinkDiagram.widen (hXY : ∀ k s, X k = some s → Y k = some s) (δ : LinkDiagram X R) :
    LinkDiagram Y R where
  graph := δ.graph
  map :=
    { vertex := δ.map.vertex
      vertexDefined := fun v => by
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (δ.map.vertexDefined v)
        show (Y (δ.map.vertex v)).isSome = true
        rw [hXY _ _ hs]
        rfl
      edge := fun e => (δ.map.edge e).widen hXY
      preservesSource := δ.map.preservesSource
      preservesTarget := δ.map.preservesTarget }
  connected := δ.connected
  rayInjective := δ.rayInjective

/-- **Read in a union with more stars with no ray, a correct saturated diagram stays so** (support;
ledger S0.psh): its equations are unchanged, and a link of `Y` joins two rays, so two stars with a
ray, which are stars of `X`: a port linkable in `Y` is linkable in `X`. -/
theorem LinkDiagram.widen_correctSaturated (hXY : ∀ k s, X k = some s → Y k = some s)
    (hYX : ∀ k s, Y k = some s → 0 < s.1 → X k = some s) {δ : LinkDiagram X R}
    (h : δ.CorrectSaturated) : (δ.widen hXY).CorrectSaturated := by
  refine ⟨h.1, ?_⟩
  rintro p ⟨out, d, hv, hpos⟩
  have hs : X d.source = Y d.source :=
    (hYX _ _ d.left.found (Fin.pos d.left.index)).trans d.left.found.symm
  have ht : X d.target = Y d.target :=
    (hYX _ _ d.right.found (Fin.pos d.right.index)).trans d.right.found.symm
  exact h.2 p ⟨out, ⟨d.source, d.target, relabelRay hs d.left, relabelRay ht d.right, d.link⟩, hv,
    hpos⟩

end Widen

/-! ### `[]` against `∅` -/

section BlankEmpty

variable {S : SortSignature} {L : Location S}

/-- **`[] ⊎ ∅` has no ray** (support; ledger S0.pres). -/
theorem rayRef_blankOne_empty (k p : Nat) :
    (pairUnion (blanks 1) (emptyConstellation signature)).rayRef k p = none := by
  rw [rayRef_pairUnion]
  split
  · exact rayRef_blanks 1 _ p
  · rfl

/-- **`[] ⊎ ∅` has one star, the blank, at index `0`** (support; ledger S0.pres). -/
theorem occurs_blankOne_empty {k : Nat}
    (h : Occurs (pairUnion (blanks 1) (emptyConstellation signature)) k) : k = 0 := by
  rcases occurs_pairUnion_cases h with ⟨h2, h0⟩ | ⟨-, h1⟩
  · have := occurs_blanks.mp h0
    omega
  · cases h1

/-- **`[]` passes `∅`, with one shadow class** (support; ledger S0.psh): `[] ⊎ ∅` is the blank star
alone, with no ray to link, so its one-star diagram is correct and saturated and every diagram is
it. The same as `CaseTyped.ErasureCalibration`'s `psh_blank_empty`, which no module may import. -/
theorem shadowClassCount_blankOne_empty :
    ShadowClassCount L (blanks 1) (emptyConstellation signature) 1 ∧
      PSh L (blanks 1) (emptyConstellation signature) := by
  have hR : LinkEdge (pairUnion (blanks 1) (emptyConstellation signature)) (DualC L) → False :=
    fun d => by
      have h := d.left.rayRef_eq
      rw [rayRef_blankOne_empty] at h
      cases h
  have h0 : Occurs (pairUnion (blanks 1) (emptyConstellation signature)) 0 := rfl
  have hone : ShadowClassCount L (blanks 1) (emptyConstellation signature) 1 :=
    ⟨fun _ => LinkDiagram.single _ _ 0 h0, fun _ => LinkDiagram.single_correctSaturated hR 0 h0,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ _ => ⟨⟨0, Nat.one_pos⟩, ⟨shadowIsoSingle hR δ ⟨0, δ.connected.1⟩ 0 h0
        (occurs_blankOne_empty (δ.map.vertexDefined _))⟩⟩⟩
  have hnoAlt : ∀ (Φ : RawConstellation signature), (∀ k p, Φ.rayRef k p = none) →
      ∀ k d, ¬ IsAlternative L Φ k d := fun Φ hΦ k d ⟨_, ⟨p, t, hp⟩, _⟩ => by
    rw [hΦ] at hp
    cases hp
  have hnp : ∀ k p j q, ¬ PartnerC L (pairUnion (blanks 1) (emptyConstellation signature)) k p j q :=
    fun k p _ _ ⟨_, _, hx, _, _⟩ => by
      rw [rayRef_blankOne_empty] at hx
      cases hx
  refine ⟨hone, ⟨⟨(testUniverse_blanks L 1).1, testUniverse_empty.1, h3c_of_noPartner
    (splitsWellShaped_of_noAlt (hnoAlt _ (rayRef_blanks 1)))
    (splitsWellShaped_of_noAlt (hnoAlt _ fun _ _ => rfl)) hnp⟩, 1, hone⟩, hone⟩

/-- **`∅ ⊎ ∅` has no shadow class** (support; ledger S0.psh): it has no star, so no diagram. -/
theorem shadowClassCount_empty_empty :
    ShadowClassCount L (emptyConstellation signature) (emptyConstellation signature) 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun δ _ => ?_⟩
  have h := δ.map.vertexDefined ⟨0, δ.connected.1⟩
  unfold Occurs pairUnion RawConstellation.disjointUnion emptyConstellation at h
  split at h <;> cases h

end BlankEmpty

/-! ### Every R_c-shaped arrow has a star, without choice -/

section ArrowStar

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {f : RawConstellation signature}

/-- **An R_c-shaped arrow does not lack stars** (support; ledger S0.sequent): with no star it would
be its own branch, admissible-shaped, and its input leaf would be held by none of its stars
(`AdmissibleShaped.cover`). The choice-free core of `CaseTyped.InternalCompleteness`'
`exists_occurs_of_rcShaped`, which concludes a star by contradiction. -/
theorem not_forall_not_occurs_of_rcShaped (hf : RcShaped κ (arrowPlacement a b) f) :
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

end ArrowStar

/-! ## The proofs (H3b §§1–2) -/

namespace Fixtures

/-- **H3b's `inT_sortInhabited`, proved** (calibration; ledger S0.sorts): F1's
`sortInhabited_of_inTWith`, whose condition on variables Z2 gives (`Z2Var` asks an inhabited sort);
and at `emptyBaseSignature`, whose base sort no constructor builds. -/
theorem inTSortInhabited_holds : inTSortInhabited :=
  ⟨fun _ _ _ _ h => sortInhabited_of_inTWith (fun _ _ hx => hx.2) h,
    fun _ _ h => not_sortInhabited_base_of_noCtor (S := emptyBaseSignature) (fun c => nomatch c)
      (sortInhabited_of_inTWith (fun _ _ hx => hx.2) h)⟩

/-- **No member passes `∅` and `[]`, proved** (calibration; ledger S0.psh): the one representative
of `Φ ⊎ ∅`, read in `Φ ⊎ []` (`LinkDiagram.widen`), stays correct and saturated, beside the blank
alone at index `1`; a shadow isomorphism would give the blank's label `star 1` to a star of `Φ ⊎ ∅`,
which has no star at `1`. The dual by the symmetry of `P_sh` (`pshSymm_holds`). -/
theorem noCommonTestEmptyBlank_holds : noCommonTestEmptyBlank := by
  have key : ∀ (S : SortSignature) (L : Location S) (M : RawConstellation signature),
      ¬ (PSh L M (emptyConstellation signature) ∧ PSh L M (blanks 1)) := by
    rintro S L M ⟨⟨-, rep₀, hrep₀, -, -⟩, ⟨-, rep₁, -, -, hcov₁⟩⟩
    have hXY : ∀ k s, pairUnion M (emptyConstellation signature) k = some s →
        pairUnion M (blanks 1) k = some s := by
      intro k s h
      by_cases hk : k % 2 = 0
      · have h' : M (k / 2) = some s := by
          have e : pairUnion M (emptyConstellation signature) k = M (k / 2) := ite_eq_left hk
          rw [← e]
          exact h
        show (if k % 2 = 0 then M (k / 2) else blanks 1 (k / 2)) = some s
        rw [ite_eq_left hk]
        exact h'
      · have e : pairUnion M (emptyConstellation signature) k = none := ite_eq_right hk
        rw [e] at h
        cases h
    have hYX : ∀ k s, pairUnion M (blanks 1) k = some s → 0 < s.1 →
        pairUnion M (emptyConstellation signature) k = some s := by
      intro k s h hs
      by_cases hk : k % 2 = 0
      · have e : pairUnion M (blanks 1) k = M (k / 2) := ite_eq_left hk
        rw [e] at h
        show (if k % 2 = 0 then M (k / 2) else (emptyConstellation signature) (k / 2)) = some s
        rw [ite_eq_left hk]
        exact h
      · have e : pairUnion M (blanks 1) k = blanks 1 (k / 2) := ite_eq_right hk
        rw [e, blanks_apply] at h
        split at h
        · cases h
          exact absurd hs (Nat.lt_irrefl 0)
        · cases h
    let δ₀ := rep₀ ⟨0, Nat.one_pos⟩
    have hδ := LinkDiagram.widen_correctSaturated hXY hYX (hrep₀ ⟨0, Nat.one_pos⟩)
    have h1 : pairUnion M (blanks 1) 1 = some blankStar := rfl
    have hocc : Occurs (pairUnion M (blanks 1)) 1 := by
      show (pairUnion M (blanks 1) 1).isSome = true
      rw [h1]
      rfl
    have hβ : (LinkDiagram.single (pairUnion M (blanks 1)) (DualC L) 1 hocc).CorrectSaturated :=
      ⟨LinkDiagram.single_correct 1 hocc, LinkDiagram.single_saturated hocc fun d =>
        ⟨fun hs => not_indexedRay_of_blank
            (show pairUnion M (blanks 1) d.source = some blankStar by rw [hs]; exact h1) d.left,
          fun ht => not_indexedRay_of_blank
            (show pairUnion M (blanks 1) d.target = some blankStar by rw [ht]; exact h1) d.right⟩⟩
    obtain ⟨i, hi⟩ := hcov₁ _ hδ
    obtain ⟨j, hj⟩ := hcov₁ _ hβ
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hij
    obtain ⟨iso⟩ := hi.trans hj.symm
    let v₀ : Fin (δ₀.widen hXY).graph.vertexCount := ⟨0, δ₀.connected.1⟩
    have hlab : VertexLabelOf L M (blanks 1) ((δ₀.widen hXY).map.vertex v₀) (.star 1) :=
      (iso.vertexLabel v₀ (.star 1)).mpr (.inr ⟨fun ⟨d, hd⟩ => not_altIn_of_blank h1 d hd, rfl⟩)
    rcases hlab with ⟨d, -, hd⟩ | ⟨-, hd⟩
    · cases hd
    · injection hd with hk
      have hv : Occurs (pairUnion M (emptyConstellation signature)) (δ₀.map.vertex v₀) :=
        δ₀.map.vertexDefined v₀
      have hv' : (δ₀.widen hXY).map.vertex v₀ = δ₀.map.vertex v₀ := rfl
      rw [← hv', ← hk] at hv
      exact absurd hv (by
        show ¬ (pairUnion M (emptyConstellation signature) 1).isSome = true
        rw [show pairUnion M (emptyConstellation signature) 1 = none from rfl]
        decide)
  intro S L Φ
  exact ⟨key S L Φ, fun ⟨h₁, h₂⟩ =>
    key S L Φ ⟨(pshSymm_holds S L _ _).mp h₁, (pshSymm_holds S L _ _).mp h₂⟩⟩

/-- **The polar of the whole test universe is empty, proved** (calibration; ledger S0.psh): a member
of it passes `∅` and `[]`, which are interface tests (`testUniverse_empty`, `testUniverse_blanks`);
a test of the whole members' universe is passed by `∅` and `[]`, which are members. -/
theorem topPolarEmpty_holds : topPolarEmpty := fun S L Φ =>
  ⟨fun h => (noCommonTestEmptyBlank_holds S L Φ).1
      ⟨h.2 _ testUniverse_empty, h.2 _ (testUniverse_blanks L 1)⟩,
    fun h => (noCommonTestEmptyBlank_holds S L Φ).2
      ⟨h.2 _ testUniverse_empty.1, h.2 _ (testUniverse_blanks L 1).1⟩⟩

/-- **The empty predicate is closed, proved** (calibration; ledger S0.psh): every interface test is
a test of the empty predicate, and every member a member of it; so its biorthogonals are the polars
of whole universes, empty by `topPolarEmpty_holds`. -/
theorem bottomClosed_holds : bottomClosed := by
  intro S L Φ
  have hT : ∀ T, testsOf L (fun _ => False) T ↔ TestUniverse L T :=
    fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ h' => h'.elim⟩⟩
  have hM : ∀ M, membersOf L (fun _ => False) M ↔ MemberUniverse L M :=
    fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ h' => h'.elim⟩⟩
  refine ⟨hT Φ, hM Φ, fun h => (topPolarEmpty_holds S L Φ).1 ⟨h.1, fun T hT' => h.2 T
    ((hT T).mpr hT')⟩, fun h => (topPolarEmpty_holds S L Φ).2 ⟨h.1, fun M hM' => h.2 M
    ((hM M).mpr hM')⟩⟩

/-- **At an uninhabited sort, the basis and the type are empty, proved** (calibration; ledger
S0.psh): a closed point needs a closed value; so every interface test, `∅` and `[]` among them, is a
test of the basis, and a member of the type would pass both (`noCommonTestEmptyBlank_holds`). At
`emptyBaseSignature`, its base sort has no value (`not_sortInhabited_base_of_noCtor`). -/
theorem caseTypeUninhabitedEmpty_holds : caseTypeUninhabitedEmpty := by
  have gen : ∀ (S : SortSignature) (Z : CaseSort S.Base) (ℓ : StableSite), ¬ SortInhabited S Z →
      ∀ Φ, ¬ basisPoints S Z ℓ Φ ∧ ¬ caseType Z ℓ Φ := by
    intro S Z ℓ hZ Φ
    have hbas : ∀ Ψ, ¬ basisPoints S Z ℓ Ψ := fun _ ⟨v, hv, _⟩ => hZ ⟨v, hv⟩
    refine ⟨hbas Φ, fun h => (noCommonTestEmptyBlank_holds S _ Φ).1 ⟨h.2 _ ?_, h.2 _ ?_⟩⟩
    · exact ⟨testUniverse_empty, fun Ψ hΨ => (hbas Ψ hΨ).elim⟩
    · exact ⟨testUniverse_blanks _ 1, fun Ψ hΨ => (hbas Ψ hΨ).elim⟩
  exact ⟨gen, fun ℓ Φ => (gen emptyBaseSignature (.base ()) ℓ
    (not_sortInhabited_base_of_noCtor fun c => nomatch c) Φ).2⟩

/-- **At an uninhabited input sort, the arrows' sequent is the members' universe, proved**
(calibration; ledger S0.sequent): by the definitions. The positive literal at the input is the
members orthogonal to the empty type (`caseTypeUninhabitedEmpty_holds`), the whole members' universe
at `{(0, []) : Z}`; its tests are then none (`topPolarEmpty_holds`); the sequent's tests are a
pre-tensor with them, so none; and members orthogonal to no test are the members' universe. -/
theorem arrowSequentEmptyInputEqUniverse_holds : arrowSequentEmptyInputEqUniverse := by
  intro S κ a b Z ha hZ
  have hpos : ∀ Φ, posLiteral κ a (rootSite 0) Φ ↔
      MemberUniverse (Location.single (rootSite 0) Z) Φ := by
    intro Φ
    have e : posLiteral κ a (rootSite 0) =
        membersOf (Location.single (rootSite 0) Z) (caseType Z (rootSite 0)) := by
      unfold posLiteral
      rw [ha, literalLocation_eq ha]
    rw [e]
    exact ⟨fun h => h.1, fun h => ⟨h, fun T hT =>
      ((caseTypeUninhabitedEmpty_holds.1 S Z (rootSite 0) hZ T).2 hT).elim⟩⟩
  have htests : ∀ T, ¬ testsC κ (.atom a) (0, []) T := by
    intro T h
    have h' : testsOf (Location.single (rootSite 0) Z) (posLiteral κ a (rootSite 0)) T := by
      have e := (formulaLocation_literal ha (0, [])).1
      unfold testsC at h
      rw [e] at h
      exact h
    exact (topPolarEmpty_holds S _ T).2 ⟨h'.1, fun M hM => h'.2 M ((hpos M).mpr hM)⟩
  have hplaced : ∀ T, ¬ placedTestsC κ (arrowPlacement a b) T := by
    rintro T ⟨Φ₁, -, h₁, -, -⟩
    exact htests Φ₁ h₁
  refine ⟨hpos, htests, hplaced, fun Φ => ?_⟩
  show membersOf (arrowLocation κ a b) (placedTestsC κ (arrowPlacement a b)) Φ ↔ _
  exact ⟨fun h => h.1, fun h => ⟨h, fun T hT => (hplaced T hT).elim⟩⟩

/-- **`∅` and `[]` are members of `⊢ Z^⊥, B`, not `≃_c`, proved** (calibration; ledger
S0.sequent): both are in the members' universe, which is the sequent
(`arrowSequentEmptyInputEqUniverse_holds`); `∅ ⊎ ∅` has no star and `[] ⊎ ∅` one blank star
(`shadowClassCount_empty_empty`, `shadowClassCount_blankOne_empty`), and `∅` is an interface test, so
it separates them. -/
theorem emptyBlankArrowMembersDistinct_holds : emptyBlankArrowMembersDistinct := by
  intro S κ a b Z ha hZ
  have hseq := (arrowSequentEmptyInputEqUniverse_holds S κ a b Z ha hZ).2.2.2
  exact ⟨(hseq _).mpr testUniverse_empty.1, (hseq _).mpr (testUniverse_blanks _ 1).1,
    shadowClassCount_empty_empty, shadowClassCount_blankOne_empty.1,
    fun h => not_pSh_empty_empty ((h _ testUniverse_empty).mpr shadowClassCount_blankOne_empty.2)⟩

/-- **No R_c-shaped arrow with an empty source or target, proved** (calibration; ledger
S0.sequent): a star of an R_c-shaped arrow holds a `+` ray at the input (`holdsPlusAt_input`) and a
`−` ray at the output (`arrow_output_exists`), typed at the location, whose sorts are `κ a` and
`κ b` (`arrowLocation_sortAt_input`, `arrowLocation_sortAt_output`): a payload in `T_Z`, which is
empty (`inTSortInhabited_holds`). So the arrow has no star, which an R_c-shaped arrow cannot lack
(`not_forall_not_occurs_of_rcShaped`). No choice. -/
theorem noCaseArrowEmptySource_holds : noCaseArrowEmptySource := by
  intro S κ a b Z hZ
  have hpay : ∀ {f : RawConstellation signature} {k p : Nat} {c : Bool} {ℓ : StableSite}
      {t : Term signature}, RcShaped κ (arrowPlacement a b) f →
      (arrowLocation κ a b).sortAt ℓ = some Z →
      f.rayRef k p = some (LocalisedStellar.siteRay c ℓ t) → False := by
    intro f k p c ℓ t hf hℓ hp
    obtain ⟨Γ, hΓ⟩ := hf.typed.rayTyped hp
    exact hZ (inTSortInhabited_holds.1 S Γ Z t (inT_of_rayTyped hℓ hΓ))
  refine ⟨fun ha f => ?_, fun A ha hb f hf => ?_⟩
  · have hno : ¬ RcShaped κ (arrowPlacement a b) f := fun hf =>
      not_forall_not_occurs_of_rcShaped hf fun k hk => by
        obtain ⟨p, t, hp⟩ := holdsPlusAt_input hf hk
        exact hpay hf (arrowLocation_sortAt_input.trans ha) hp
    exact ⟨hno, fun h => hno h.1.toRcShaped⟩
  · exact not_forall_not_occurs_of_rcShaped hf fun k hk => by
      obtain ⟨p, t, hp⟩ := arrow_output_exists ha hf hk
      exact hpay hf (arrowLocation_sortAt_output.trans hb) hp

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
