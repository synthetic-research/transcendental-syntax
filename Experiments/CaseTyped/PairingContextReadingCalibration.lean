import Experiments.CaseTyped.PairingContextCalibration
import Experiments.CaseTyped.PairingContextReadingProofs

/-!
# R_c⁺: the reading context with closed endpoints, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds the regressions that the review of #537
(review 6169025961) asks for in its item 9: "Add explicit regressions for nested grammar,
empty/incompatible pairing, mixed sorts with repeated variables and the doubled closed-endpoint
separator." Each is the general theory of `CaseTyped.PairingContextReading`, proved in
`CaseTyped.PairingContextReadingProofs`, at concrete arrows, at one typing that has no atom of
sort `1`. No module imports this one but `CaseTyped.CoproductJointContextCalibration`, a
calibration module.

**What it proves.** Every theorem states existence apart, under `HMGU`, from its clauses about
every execution.
- *The typing* (`calReadingTyping`, `calReadingTyping_noUnitAtom`): atoms of the sorts `2`,
  `2 × 2`, `(2 × 2) × 2` and `((2 × 2) × 2) × (2 × 2)`, and none of sort `1`.
- *A nested context* (`calReadingNested`, `calReadingNested_sends`,
  `calReadingNested_separates`, with `PairingContextReading.jointHits_pairingLeft`): the context
  of depth four `⟨⟨□, id⟩, id⟩` between the point `l` and the guard `pair(pair(x, x), x)`, a
  pairing inside a pairing. At the pair of the product-context note, every result of one arrow
  has exactly one star and every result of the other has two and fails every test; no result of
  one is `≃_c` to a result of the other; two results of one arrow are `≃_c`. The outer three
  formers read the pattern `pair(x, pair(x, x))`, which repeats the input, so they read the
  diagonal of the arrow in the hole.
- *A pairing with a factor that has no star* (`calReadingEmptyFactor`,
  `calReadingEmptyFactor_absorbs`): every selected pairing with the empty constellation is the
  empty constellation; the context `⟨□, ∅⟩` sends every constellation to it, so the pair of the
  product-context note, which the grammar separates, has equal results there; and the reading
  context at the arrow with no star has the empty constellation for its only result.
- *A pairing whose guards never meet* (`calReadingConstL`, `calReadingConstR`,
  `calReadingIncompatiblePairing`): the arrows `l ↦ l` and `r ↦ r` have a star each and every
  selected pairing of the two is the empty constellation; so the context `⟨□, r ↦ r⟩` does not
  tell `l ↦ l` from the arrow with no star, which do not have the same capped hitting function.
- *Mixed sorts with a repeated variable* (`calReadingOne`, `calReadingTwo`, `calReadingOutside`,
  `calReadingMixed_hits`, `calReadingMixed_read`): at `2 × 2 → (2 × 2) × 2`, the joint pattern
  `pair(z, pair(z, x))`, `z` of sort `2 × 2` and `x` of sort `2`, is hit by one star, by two and
  by none of three arrows, and (R1) reads it: exactly one star, two stars that fail every test,
  the empty constellation.
- *The two-copy separator* (`calReadingDoubled_separates`): the arrow with one star inside that
  pattern and the arrow with none differ on "some star hits" and agree on "two distinct stars
  hit". With two copies of the point their results are an ill-split arrow and the empty
  constellation, which are not `≃_c`; with one copy they are an R_c-shaped arrow with one star
  and the empty constellation, of which nothing is said.
- *Both orders of the pairing* (`calReadingDiagonal_bothOrders`): at the pair of the
  product-context note and the diagonal, the reading contexts with the hole on the left and on
  the right both stand at the atom of sort `2 × 2`, and each separates the pair.

**Source contract.**
- The review of #537 (review 6169025961), item 9, quoted above; item 7: "The doubled-copy
  observation amplifies one hit to two, separating zero from nonzero. This does not claim that
  empty and a shaped singleton are directly distinguishable at arbitrary endpoint sorts" and
  "Also support the opposite-order product atom A×B".
- The brief of this step (porter C3, wave 6 of #58's C3 programme), item 3: "a context of depth
  at least three with a pairing inside a pairing; a pairing with a factor that has no star, and
  a pairing whose two factors' guards never meet; a joint pattern at mixed sorts with a repeated
  variable, read by (R1); the two-copy context separating an arrow that hits a pattern once from
  one that does not hit it", and "Each states existence apart from its clauses about every
  execution, and says which equality it proves."
- The pair of the product-context note, #58 record 7357204609, ll. 25–34: `calIdentityLR` and
  `calThreePoints` (`CaseTyped.ContextualCongruenceLawsCalibration`), with their hits at the
  diagonal (`Fixtures.fixtureJointHittingStrict_holds`, `CaseTyped.PairingContextCalibration`).
- The general statements used: (R1), (R2) and (R3), closure, totality and witness independence
  (`CaseTyped.PairingContextReadingProofs`); #537's keyed pairing
  (`CaseTyped.PairingContextProofs`); #532's absorption (`selectedPairingExecution_eq_empty`,
  `CaseTyped.ProductPairing`).

**What is not claimed.**
- A general statement: every theorem here is about named arrows at one typing. The general
  statements are `CaseTyped.PairingContextReading`'s.
- Anything about the case-defined arrows. The pair of the product-context note is ill-split, and
  neither of its arrows is a member.
- That the pole tells the empty constellation from an R_c-shaped arrow with a star, at these
  sorts: `calReadingDoubled_separates` states the two verdicts with one copy and nothing of
  `≃_c` between them.
- A count of shadow classes: "fails every test" is the universe's split condition, two stars at
  one input.
- A category, a quotient type or an identity type, anything about univalence or coproducts, a
  context with more than one hole, or anything at N.

**Choices made here.**
- *One typing for all the regressions*, with no atom of sort `1`: the closed endpoints are
  values of the arrows' own sorts, `l`, `pair(l, l)` and `pair(pair(l, l), l)`.
- *The nested context is written by its constructors*, so that what it sends an arrow to is read
  by definition. Its inner pairing is with the identity, for which the reading around it is
  computed by one lemma (`PairingContextReading.jointHits_pairingLeft`).
- *"Exactly one star"* is "a star, and no two distinct stars", on the indices of the result.
- *The empty factor is on the right of the context* `⟨□, ∅⟩`; absorption is stated for both
  sides.
- *The mixed pattern's arrows* are the star whose relation is the pattern's window, that star
  twice, and one closed star outside it; the contexts of the pattern and of the star are #537's
  `genericPairCtx`.
- *The two-copy regression restates the one-copy verdicts* of `calReadingMixed_read`, to say in
  one place what each number of copies gives.

**Choice.** Seven of the seventeen public declarations use `Classical.choice`:
`calReadingNested_sends`, `calReadingNested_separates`, `calReadingEmptyFactor_absorbs`,
`calReadingIncompatiblePairing`, `calReadingMixed_read`, `calReadingDoubled_separates` and
`calReadingDiagonal_bothOrders`, through the selected executions, whose definitions depend on it,
and through the theorems they apply. The two contexts, the five tables and `calReadingMixed_hits`
use `propext` and `Quot.sound` at most; `calReadingTyping` and `calReadingTyping_noUnitAtom` use no
axiom.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing.
Calibration, proved:
`calReadingTyping_noUnitAtom` and `calReadingMixed_hits` (G1.comp, given S0.*);
`calReadingNested_sends` (G1.comp, given S0.*, S1.syntax and S1.wire);
`calReadingNested_separates`, `calReadingEmptyFactor_absorbs`, `calReadingIncompatiblePairing`,
`calReadingMixed_read`, `calReadingDoubled_separates` and `calReadingDiagonal_bothOrders`
(G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU); with the data `calReadingTyping`,
`calReadingNested`, `calReadingEmptyFactor`, `calReadingConstL`, `calReadingConstR`,
`calReadingOne`, `calReadingTwo` and `calReadingOutside` (G1.comp).

**Imports.** `CaseTyped.PairingContextCalibration`, for the hits of the pair of the
product-context note at the diagonal (`Fixtures.fixtureJointHittingStrict_holds`); through it
`CaseTyped.ContextualCongruenceLawsCalibration` (`calIdentityLR`, `calThreePoints`,
`perStarArrow_calIdentityLR`, `perStarArrow_calThreePoints`) and
`CaseTyped.ContextualCongruenceLaws` (`perStarArrow_rowTable_of_typed`,
`starRelates_rowTable_iff`, `starRelates_rowTable_value_iff`).
`CaseTyped.PairingContextReadingProofs`, for the general statements and
`PairingContextReading.jointHits_pairingLeft`; through it `CaseTyped.PairingContextProofs`
(`keyedPairing_of_selected`, `genericPairCtx`, `instanceSet_pair_iff`). The first is a
calibration module, and this is one; no module imports it but the calibration
`CaseTyped.CoproductJointContextCalibration`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts PairingContextReading

/-! ## The typing, with no atom of sort `1` -/

/-- **The calibration's typing** (calibration; ledger G1.comp): the atom `0` of sort `2`, the atom
`1` of sort `2 × 2`, the atom `2` of sort `(2 × 2) × 2`, and the atom `3` of sort
`((2 × 2) × 2) × (2 × 2)`. No atom has the sort `1`: every regression below is at closed
endpoints of the arrows' own sorts. -/
def calReadingTyping : Nat → Option (CaseSort genSignature.Base)
  | 0 => some Fixtures.two
  | 1 => some (.prod Fixtures.two Fixtures.two)
  | 2 => some (.prod (.prod Fixtures.two Fixtures.two) Fixtures.two)
  | 3 => some (.prod (.prod (.prod Fixtures.two Fixtures.two) Fixtures.two)
      (.prod Fixtures.two Fixtures.two))
  | _ => none

/-- **The calibration's typing has no atom of sort `1`** (calibration; ledger G1.comp, given
S0.*). -/
theorem calReadingTyping_noUnitAtom (u : Nat) : calReadingTyping u ≠ some .one := by
  intro h
  match u, h with
  | 0, h => cases h
  | 1, h => cases h
  | 2, h => cases h
  | 3, h => cases h
  | _ + 4, h => cases h

/-! ## A context of depth four, with a pairing inside a pairing -/

section Nested

/-- **The nested context** (calibration; ledger G1.comp): at `calReadingTyping`, from the atoms
`(0, 0)`, where an arrow `2 → 2` stands, to `(0, 1)`: the pairing `⟨□, id⟩`, at the atom `1`;
around it the pairing `⟨□, id⟩` again, at the atom `2`; around it the point with the closed
input `l`, once, in front; and around it the guard `[+i(pair(pair(x, x), x)), −o(pair(l, l))]`
behind. A context of #537's grammar of depth four, with one hole and a pairing inside a pairing.
Its three outer formers are the reading context of (R1), with the hole on the left, for arrows
`2 → 2 × 2`, at the joint pattern `pair(x, pair(x, x))`. -/
def calReadingNested : Context calReadingTyping 0 0 0 1 :=
  .compRight 1 (.prod Fixtures.two Fixtures.two)
    (oneStarArrow (pairTerm (pairTerm X X) X) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)))
    rfl
    (perStarArrow_closedGuard (κ := calReadingTyping) (d := 2) (b := 1)
      (Γ := genericCtx Fixtures.two) rfl rfl
      (.pair (.pair (inT_genericPoint (sortInhabited_gen _))
        (inT_genericPoint (sortInhabited_gen _))) (inT_genericPoint (sortInhabited_gen _)))
      (.pair (.inl .unit) (.inl .unit)))
    (.compLeft 0 Fixtures.two (closedPoint 1 (inlTerm unitTerm)) rfl
      (perStarArrow_closedPoint (κ := calReadingTyping) (a := 0) rfl (.inl .unit) 1)
      (.pairLeft 0 2 (.prod Fixtures.two Fixtures.two) Fixtures.two (oneStarArrow X X) rfl rfl
        rfl (perStarArrow_identity (κ := calReadingTyping) (a := 0) rfl)
        (.pairLeft 0 1 Fixtures.two Fixtures.two (oneStarArrow X X) rfl rfl rfl
          (perStarArrow_identity (κ := calReadingTyping) (a := 0) rfl) .hole)))

/-- **What the nested context sends an arrow to** (calibration; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): the results of the reading context with the hole on the left, at the joint
pattern `pair(x, pair(x, x))`, with one copy of the point `l` and the closed output `pair(l, l)`,
read at a selected pairing of the arrow with the identity. By definition of `Context.Sends`, former
by former. -/
theorem calReadingNested_sends (F E : RawConstellation signature) :
    calReadingNested.Sends F E ↔
      ∃ P₀, SelectedPairingExecution 0 F (oneStarArrow X X) P₀ ∧
        ReadsLeft 0 2 1 (inlTerm unitTerm) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) X
          (pairTerm X X) P₀ E := by
  constructor
  · rintro ⟨Q₁, ⟨P₁, ⟨P₀, ⟨F₀, hF₀, hP₀⟩, hP₁⟩, hQ₁⟩, hE⟩
    obtain rfl : F₀ = F := hF₀
    exact ⟨P₀, hP₀, P₁, Q₁, hP₁, hQ₁, hE⟩
  · rintro ⟨P₀, hP₀, P₁, Q₁, hP₁, hQ₁, hE⟩
    exact ⟨Q₁, ⟨P₁, ⟨P₀, ⟨F, rfl, hP₀⟩, hP₁⟩, hQ₁⟩, hE⟩

/-- **A nested context separates the pair of the product-context note, for every execution**
(calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #537, item
9: "Add explicit regressions for nested grammar"; the brief of this step, item 3: "a context of
depth at least three with a pairing inside a pairing"): at `calReadingTyping`, which has no atom
of sort `1`, for `F` the identity star with the star `l ↦ r` (`calIdentityLR`) and `F′` the three
stars `l ↦ l`, `l ↦ r` and `r ↦ r` (`calThreePoints`), arrows `2 → 2` at the atom `0`, and the
context `calReadingNested`, of depth four:
1. *every execution, at `F`*: every result is a per-star arrow `2 → 2 × 2` with exactly one
   star, and is R_c-shaped;
2. *every execution, at `F′`*: every result is a per-star arrow `2 → 2 × 2` with two distinct
   stars, and fails every test;
3. *so, for every execution of each side*, a result of `F` and a result of `F′` are not `≃_c`;
4. *witness independence*: two results of `F` are `≃_c`, and two results of `F′` are;
5. *existence, apart, under `HMGU`*: a result of each exists; so `F` and `F′` are not equivalent
   in the one-hole contexts with pairing.

The inner pairing with the identity sends a star `x ↦ e` to `x ↦ pair(e, x)`; the reading context
around it reads the pattern `pair(x, pair(x, x))`, which repeats the input, so it reads the
diagonal `pair(x, x)` of `F` (`PairingContextReading.jointHits_pairingLeft`): one star of `F` is
inside it and two of `F′` (`Fixtures.fixtureJointHittingStrict_holds`). The relation proved
between results is `≃_c`, and its failure; the stars are counted by their indices. The verdicts
are (R1)'s, the separation (R2)'s, at the arrows `⟨F, id⟩` and `⟨F′, id⟩`; closure, witness
independence and totality are the typed contexts'. Both arrows are ill-split, and neither is a
member: nothing follows for the case-defined arrows. -/
theorem calReadingNested_separates :
    (∀ E, calReadingNested.Sends calIdentityLR E →
      PerStarArrow calReadingTyping 0 1 E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ∧
        RcShaped calReadingTyping (arrowPlacement 0 1) E) ∧
    (∀ E', calReadingNested.Sends calThreePoints E' →
      PerStarArrow calReadingTyping 0 1 E' ∧ (∃ o o', o ≠ o' ∧ Occurs E' o ∧ Occurs E' o') ∧
        ∀ T, ¬ PSh (arrowLocation calReadingTyping 0 1) E' T) ∧
    (∀ E E', calReadingNested.Sends calIdentityLR E → calReadingNested.Sends calThreePoints E' →
      ¬ EquivC (arrowLocation calReadingTyping 0 1) E E') ∧
    ((∀ E₁ E₂, calReadingNested.Sends calIdentityLR E₁ → calReadingNested.Sends calIdentityLR E₂ →
        EquivC (arrowLocation calReadingTyping 0 1) E₁ E₂) ∧
      ∀ E₁ E₂, calReadingNested.Sends calThreePoints E₁ →
        calReadingNested.Sends calThreePoints E₂ →
        EquivC (arrowLocation calReadingTyping 0 1) E₁ E₂) ∧
    (HMGU → (∃ E, calReadingNested.Sends calIdentityLR E) ∧
      (∃ E', calReadingNested.Sends calThreePoints E') ∧
      ¬ PairingContextEquiv calReadingTyping 0 0 calIdentityLR calThreePoints) := by
  have hF := perStarArrow_calIdentityLR (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
  have hF' := perStarArrow_calThreePoints (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
  have hX : InT genSignature (genericCtx Fixtures.two) Fixtures.two X :=
    inT_genericPoint (sortInhabited_gen _)
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hll : IsValue genSignature (.prod Fixtures.two Fixtures.two)
      (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) := .pair hl hl
  -- the two arrows at the diagonal
  obtain ⟨-, -, h1, -, hno, h2', -⟩ :=
    Fixtures.fixtureJointHittingStrict_holds calReadingTyping 0 0 rfl rfl
  -- what a result reads, at any per-star arrow `2 → 2`
  have hread : ∀ {G E : RawConstellation signature}, PerStarArrow calReadingTyping 0 0 G →
      calReadingNested.Sends G E → ∃ P₀, PerStarArrow calReadingTyping 0 1 P₀ ∧
        (JointWindowHit calReadingTyping 0 1 P₀ (genericCtx Fixtures.two)
            (pairTerm X (pairTerm X X)) ↔
          JointWindowHit calReadingTyping 0 0 G (genericCtx Fixtures.two) (pairTerm X X)) ∧
        (JointWindowHitTwice calReadingTyping 0 1 P₀ (genericCtx Fixtures.two)
            (pairTerm X (pairTerm X X)) ↔
          JointWindowHitTwice calReadingTyping 0 0 G (genericCtx Fixtures.two) (pairTerm X X)) ∧
        ReadsLeft 0 2 1 (inlTerm unitTerm) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) X
          (pairTerm X X) P₀ E ∧
        ReadsJointWindow calReadingTyping 0 1 P₀ (genericCtx Fixtures.two) X (pairTerm X X)
          (inlTerm unitTerm) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) 1 E := by
    intro G E hG hE
    obtain ⟨P₀, hP₀, hR⟩ := (calReadingNested_sends G E).mp hE
    obtain ⟨hP₀p, j₁, j₂⟩ := jointHits_pairingLeft (κ := calReadingTyping) (d := 1) (Q := X) rfl
      rfl rfl hG hX hP₀
    exact ⟨P₀, hP₀p, j₁, j₂, hR,
      (jointWindowReadClosedEndpoints_holds calReadingTyping 0 1 2 Fixtures.two
        (.prod Fixtures.two Fixtures.two) rfl rfl rfl P₀ hP₀p (genericCtx Fixtures.two) X
        (pairTerm X X) _ _ hX (.pair hX hX) hl hll).2.2.2.1 1 E Nat.one_pos hR⟩
  have hone : ∀ E, calReadingNested.Sends calIdentityLR E →
      PerStarArrow calReadingTyping 0 1 E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ∧
        RcShaped calReadingTyping (arrowPlacement 0 1) E := by
    intro E hE
    obtain ⟨P₀, -, j₁, j₂, -, hEp, -, r₃, r₄, -, -, r₇, -⟩ := hread hF hE
    exact ⟨hEp, r₃.mpr (j₁.mpr h1), fun h => hno (j₂.mp ((r₄ rfl).mp h)),
      (r₇ rfl (j₁.mpr h1) fun h => hno (j₂.mp h)).1⟩
  have htwo : ∀ E', calReadingNested.Sends calThreePoints E' →
      PerStarArrow calReadingTyping 0 1 E' ∧ (∃ o o', o ≠ o' ∧ Occurs E' o ∧ Occurs E' o') ∧
        ∀ T, ¬ PSh (arrowLocation calReadingTyping 0 1) E' T := by
    intro E' hE'
    obtain ⟨P₀, -, -, j₂, -, hEp, -, -, r₄, -, -, -, r₈⟩ := hread hF' hE'
    exact ⟨hEp, (r₄ rfl).mpr (j₂.mpr h2'), r₈ ((r₄ rfl).mpr (j₂.mpr h2'))⟩
  have hsep : ∀ E E', calReadingNested.Sends calIdentityLR E →
      calReadingNested.Sends calThreePoints E' →
      ¬ EquivC (arrowLocation calReadingTyping 0 1) E E' := by
    intro E E' hE hE' heq
    obtain ⟨P₀, hP₀p, -, j₂, hR, -⟩ := hread hF hE
    obtain ⟨P₀', hP₀p', -, j₂', hR', -⟩ := hread hF' hE'
    have h := ((jointHittingSeparationClosedEndpoints_holds calReadingTyping 0 1 2 Fixtures.two
      (.prod Fixtures.two Fixtures.two) rfl rfl rfl P₀ P₀' hP₀p hP₀p').1
      (genericCtx Fixtures.two) X (pairTerm X X) _ _ hX (.pair hX hX) hl hll).1 E E' hR hR' heq
    exact hno (j₂.mp (h.mpr (j₂'.mpr h2')))
  refine ⟨hone, htwo, hsep,
    ⟨fun E₁ E₂ h₁ h₂ => pairingContextWitnessIndependence_holds calReadingTyping 0 0 Fixtures.two
        Fixtures.two rfl rfl _ hF 0 1 calReadingNested E₁ E₂ h₁ h₂,
      fun E₁ E₂ h₁ h₂ => pairingContextWitnessIndependence_holds calReadingTyping 0 0
        Fixtures.two Fixtures.two rfl rfl _ hF' 0 1 calReadingNested E₁ E₂ h₁ h₂⟩,
    fun hMGU => ?_⟩
  obtain ⟨E, hE⟩ := pairingContextTotality_holds hMGU calReadingTyping 0 0 Fixtures.two
    Fixtures.two rfl rfl _ hF 0 1 calReadingNested
  obtain ⟨E', hE'⟩ := pairingContextTotality_holds hMGU calReadingTyping 0 0 Fixtures.two
    Fixtures.two rfl rfl _ hF' 0 1 calReadingNested
  exact ⟨⟨E, hE⟩, ⟨E', hE'⟩, fun h => hsep E E' hE hE' (h 0 1 calReadingNested E E' hE hE')⟩

end Nested

/-! ## A pairing with a factor that has no star, and a pairing whose guards never meet -/

section EmptyAndIncompatible

/-- **The context `⟨□, ∅⟩`** (calibration; ledger G1.comp): at `calReadingTyping`, the pairing of
the hole with the per-star arrow `2 → 2` that has no star, the empty constellation, landing at the
atom `1` of sort `2 × 2`. A context of depth one of #537's grammar. -/
def calReadingEmptyFactor : Context calReadingTyping 0 0 0 1 :=
  .pairLeft 0 1 Fixtures.two Fixtures.two (emptyConstellation signature) rfl rfl rfl
    (perStarArrow_emptyConstellation (κ := calReadingTyping) (a := 0) (b := 0)) .hole

/-- **A pairing with a factor that has no star is the empty constellation, and sees nothing**
(calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #537, item
9: "Add explicit regressions for … empty/incompatible pairing"; the brief of this step, item 3:
"a pairing with a factor that has no star"): at `calReadingTyping`,
1. the empty constellation is a per-star arrow `2 → 2`;
2. *every execution*: every selected pairing of any constellation with the empty constellation,
   the hole on either side, is the empty constellation;
3. so the context `⟨□, ∅⟩` (`calReadingEmptyFactor`) sends every constellation to the empty
   constellation alone;
4. the pair of the product-context note, which does not have the same capped hitting function on
   joint patterns, has equal results in that context: an equality of constellations, hence `≃_c`;
5. the reading context of (R1) at the empty arrow, at any joint pattern, any closed endpoints and
   any number `n ≥ 1` of copies, has the empty constellation for its only result;
6. *existence, apart, under `HMGU`*: the context has a result at each arrow of the pair.

So one context of the grammar identifies two arrows that the grammar separates: equivalence in
every context is not equivalence in one. Clauses 2, 3 and 4 prove an equality of constellations,
by the selection's absorption (`selectedPairingExecution_eq_empty`); no count is taken. `HMGU`
is a hypothesis of clause 6 only: with the other factor nonempty, its projection's cut must have
an execution. -/
theorem calReadingEmptyFactor_absorbs :
    PerStarArrow calReadingTyping 0 0 (emptyConstellation signature) ∧
    ((∀ F P, SelectedPairingExecution 0 F (emptyConstellation signature) P →
        P = emptyConstellation signature) ∧
      ∀ F P, SelectedPairingExecution 0 (emptyConstellation signature) F P →
        P = emptyConstellation signature) ∧
    (∀ F E, calReadingEmptyFactor.Sends F E → E = emptyConstellation signature) ∧
    (¬ SameJointHitting calReadingTyping 0 0 calIdentityLR calThreePoints ∧
      ∀ E E', calReadingEmptyFactor.Sends calIdentityLR E →
        calReadingEmptyFactor.Sends calThreePoints E' →
        E = E' ∧ EquivC (arrowLocation calReadingTyping 0 1) E E') ∧
    (∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature) (n : Nat)
      (E : RawConstellation signature), InT genSignature Γ Fixtures.two P →
      InT genSignature Γ Fixtures.two Q → IsValue genSignature Fixtures.two c →
      IsValue genSignature Fixtures.two c' → 0 < n →
      ReadsLeft 0 1 n c c' P Q (emptyConstellation signature) E →
        E = emptyConstellation signature) ∧
    (HMGU → (∃ E, calReadingEmptyFactor.Sends calIdentityLR E) ∧
      ∃ E', calReadingEmptyFactor.Sends calThreePoints E') := by
  have hemp : PerStarArrow calReadingTyping 0 0 (emptyConstellation signature) :=
    perStarArrow_emptyConstellation
  have hF := perStarArrow_calIdentityLR (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
  have hF' := perStarArrow_calThreePoints (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
  have hsend : ∀ F E, calReadingEmptyFactor.Sends F E → E = emptyConstellation signature := by
    rintro F E ⟨F₀, -, hP⟩
    exact selectedPairingExecution_eq_empty (.inr (not_occurs_empty signature)) hP
  refine ⟨hemp,
    ⟨fun F P hP => selectedPairingExecution_eq_empty (.inr (not_occurs_empty signature)) hP,
      fun F P hP => selectedPairingExecution_eq_empty (.inl (not_occurs_empty signature)) hP⟩,
    hsend,
    ⟨(Fixtures.fixtureJointHittingStrict_holds calReadingTyping 0 0 rfl rfl).2.2.2.2.2.2,
      fun E E' hE hE' => ?_⟩, fun Γ P Q c c' n E hP hQ hc hc' hn hE => ?_, fun hMGU => ?_⟩
  · obtain rfl := hsend _ E hE
    obtain rfl := hsend _ E' hE'
    exact ⟨rfl, fun _ _ => Iff.rfl⟩
  · exact ((jointWindowReadClosedEndpoints_holds calReadingTyping 0 0 1 Fixtures.two Fixtures.two
      rfl rfl rfl _ hemp Γ P Q c c' hP hQ hc hc').2.2.2.1 n E hn hE).2.2.2.2.2.1
      fun ⟨k, _, _, _, hr⟩ => not_occurs_empty signature k hr.occurs
  · exact ⟨pairingContextTotality_holds hMGU calReadingTyping 0 0 Fixtures.two Fixtures.two rfl
      rfl _ hF 0 1 calReadingEmptyFactor,
      pairingContextTotality_holds hMGU calReadingTyping 0 0 Fixtures.two Fixtures.two rfl rfl _
        hF' 0 1 calReadingEmptyFactor⟩

/-- **The arrow `l ↦ l`** (calibration; ledger G1.comp): the table of the closed row `(l, l)`, at
`2 → 2`, one star whose guard is `inl ⋆`. -/
def calReadingConstL : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, inlTerm unitTerm)]

/-- **The arrow `r ↦ r`** (calibration; ledger G1.comp): the table of the closed row `(r, r)`, at
`2 → 2`, one star whose guard is `inr ⋆`. -/
def calReadingConstR : RawConstellation signature :=
  rowTable [(inrTerm unitTerm, inrTerm unitTerm)]

/-- **A pairing of two arrows whose guards never meet is the empty constellation, though each has
a star** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of
#537, item 9: "empty/incompatible pairing"; the brief of this step, item 3: "a pairing whose two
factors' guards never meet"): at `calReadingTyping`, for `l ↦ l` (`calReadingConstL`) and `r ↦ r`
(`calReadingConstR`), arrows `2 → 2`,
1. each is a per-star arrow with a star;
2. no input is related to anything by a star of each: their guards, `inl ⋆` and `inr ⋆`, have no
   common instance;
3. *every execution*: every selected pairing of the two, in either order, is the empty
   constellation;
4. so the context `⟨□, r ↦ r⟩` does not tell `l ↦ l` from the arrow with no star: their
   pairings with `r ↦ r` are equal, though a star of one hits the generic pair and no star of
   the other does, so they do not have the same capped hitting function on joint patterns;
5. *existence, apart, under `HMGU`*: a selected pairing of the two exists.

Clause 3 is an equality of constellations: a selected pairing is keyed by the pairs of stars that
share an input (`PairingContexts.keyedPairing_of_selected`), there is none, and each star of a
per-star arrow between generated types relates some pair (`exists_starRelates_of_occurs`). It
is #533's incompatible join (`calIncompatibleJoin`), for a pairing. `HMGU` is a hypothesis of
clause 5 only. -/
theorem calReadingIncompatiblePairing :
    (PerStarArrow calReadingTyping 0 0 calReadingConstL ∧ Occurs calReadingConstL 0) ∧
    (PerStarArrow calReadingTyping 0 0 calReadingConstR ∧ Occurs calReadingConstR 0) ∧
    (∀ k l x e₁ e₂, StarRelates calReadingTyping 0 0 calReadingConstL k x e₁ →
      ¬ StarRelates calReadingTyping 0 0 calReadingConstR l x e₂) ∧
    ((∀ P, SelectedPairingExecution 0 calReadingConstL calReadingConstR P →
        P = emptyConstellation signature) ∧
      ∀ P, SelectedPairingExecution 0 calReadingConstR calReadingConstL P →
        P = emptyConstellation signature) ∧
    (¬ SameJointHitting calReadingTyping 0 0 calReadingConstL (emptyConstellation signature) ∧
      ∀ P P', SelectedPairingExecution 0 calReadingConstL calReadingConstR P →
        SelectedPairingExecution 0 (emptyConstellation signature) calReadingConstR P' →
        P = P') ∧
    (HMGU → ∃ P, SelectedPairingExecution 0 calReadingConstL calReadingConstR P) := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hL : PerStarArrow calReadingTyping 0 0 calReadingConstL :=
    perStarArrow_rowTable_of_typed (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
      fun r hr' => by
        rw [List.mem_singleton.mp hr']
        exact ⟨fun _ => none, isValue_iff_inT_none.mp hl, isValue_iff_inT_none.mp hl⟩
  have hR : PerStarArrow calReadingTyping 0 0 calReadingConstR :=
    perStarArrow_rowTable_of_typed (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
      fun r hr' => by
        rw [List.mem_singleton.mp hr']
        exact ⟨fun _ => none, isValue_iff_inT_none.mp hr, isValue_iff_inT_none.mp hr⟩
  have hLrel : ∀ k x z, StarRelates calReadingTyping 0 0 calReadingConstL k x z ↔
      k = 0 ∧ x = inlTerm unitTerm ∧ z = inlTerm unitTerm := by
    intro k x z
    constructor
    · intro h
      have hk : k < 1 := occurs_rowTable.mp h.occurs
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      exact ⟨rfl, (starRelates_rowTable_value_iff rfl rfl hL
        (r := (inlTerm unitTerm, inlTerm unitTerm)) rfl hl hl x z).mp h⟩
    · rintro ⟨rfl, h⟩
      exact (starRelates_rowTable_value_iff rfl rfl hL
        (r := (inlTerm unitTerm, inlTerm unitTerm)) rfl hl hl x z).mpr h
  have hRrel : ∀ k x z, StarRelates calReadingTyping 0 0 calReadingConstR k x z →
      x = inrTerm unitTerm := by
    intro k x z h
    have hk : k < 1 := occurs_rowTable.mp h.occurs
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact ((starRelates_rowTable_value_iff rfl rfl hR
      (r := (inrTerm unitTerm, inrTerm unitTerm)) rfl hr hr x z).mp h).1
  have hdisj : ∀ k l x e₁ e₂, StarRelates calReadingTyping 0 0 calReadingConstL k x e₁ →
      ¬ StarRelates calReadingTyping 0 0 calReadingConstR l x e₂ := fun k l x e₁ e₂ h₁ h₂ =>
    inlTerm_ne_inrTerm (((hLrel k x e₁).mp h₁).2.1.symm.trans (hRrel l x e₂ h₂))
  have hLR : ∀ P, SelectedPairingExecution 0 calReadingConstL calReadingConstR P →
      P = emptyConstellation signature := by
    intro P hP
    obtain ⟨hPp, key, hk⟩ := keyedPairing_of_selected (κ := calReadingTyping) (a := 0) (b := 0)
      (c := 0) (d := 1) rfl rfl rfl rfl hL hR hP
    refine eq_emptyConstellation_of_forall_not_occurs fun o ho => ?_
    obtain ⟨x, w, hw⟩ := exists_starRelates_of_occurs hPp ho
    obtain ⟨e₁, e₂, -, h₁, h₂⟩ := (hk.1 o ho x w).mp hw
    exact hdisj _ _ x e₁ e₂ h₁ h₂
  have hRL : ∀ P, SelectedPairingExecution 0 calReadingConstR calReadingConstL P →
      P = emptyConstellation signature := by
    intro P hP
    obtain ⟨hPp, key, hk⟩ := keyedPairing_of_selected (κ := calReadingTyping) (a := 0) (b := 0)
      (c := 0) (d := 1) rfl rfl rfl rfl hR hL hP
    refine eq_emptyConstellation_of_forall_not_occurs fun o ho => ?_
    obtain ⟨x, w, hw⟩ := exists_starRelates_of_occurs hPp ho
    obtain ⟨e₁, e₂, -, h₁, h₂⟩ := (hk.1 o ho x w).mp hw
    exact hdisj _ _ x e₂ e₁ h₂ h₁
  refine ⟨⟨hL, rfl⟩, ⟨hR, rfl⟩, hdisj, ⟨hLR, hRL⟩, ⟨fun hSJ => ?_, fun P P' hP hP' => ?_⟩,
    fun hMGU => (selectedPairingsExist_holds calReadingTyping 0 0 0 1 Fixtures.two Fixtures.two
      Fixtures.two rfl rfl rfl rfl _ _ hL hR).1 hMGU⟩
  · -- the generic pair is hit by the star of `l ↦ l`, and by no star of the empty arrow
    obtain ⟨k, _, _, _, hk⟩ := (hSJ Fixtures.two Fixtures.two rfl rfl
      (genericPairCtx Fixtures.two Fixtures.two) (pairTerm (.var 0) (.var 1))
      (.pair (inT_genericPair _ _).1 (inT_genericPair _ _).2)).1.mp
      ⟨0, inlTerm unitTerm, inlTerm unitTerm, (jointWindow_genericPair_iff _ _).mpr ⟨hl, hl⟩,
        (hLrel 0 _ _).mpr ⟨rfl, rfl, rfl⟩⟩
    exact not_occurs_empty signature k hk.occurs
  · rw [hLR P hP, selectedPairingExecution_eq_empty (.inl (not_occurs_empty signature)) hP']

end EmptyAndIncompatible

/-! ## A joint pattern at mixed sorts with a repeated variable, and the two-copy separator -/

section MixedSorts

/-- **The star `z ↦ pair(z, x)`** (calibration; ledger G1.comp): the table of the one row
`(z, pair(z, x))`, at `2 × 2 → (2 × 2) × 2`, with `z` the variable `0`, of sort `2 × 2`, and `x`
the variable `1`, of sort `2`. Its one star relates each value `z` of `2 × 2` to `pair(z, x)` for
every value `x` of `2`. -/
def calReadingOne : RawConstellation signature :=
  rowTable [(.var 0, pairTerm (.var 0) (.var 1))]

/-- **The star `z ↦ pair(z, x)`, twice** (calibration; ledger G1.comp): the table of that row
twice, two stars with one relation. -/
def calReadingTwo : RawConstellation signature :=
  rowTable [(.var 0, pairTerm (.var 0) (.var 1)), (.var 0, pairTerm (.var 0) (.var 1))]

/-- **A star outside the pattern** (calibration; ledger G1.comp): the table of the closed row
`(pair(l, l), pair(pair(r, r), l))`, at `2 × 2 → (2 × 2) × 2`: its one star relates `pair(l, l)`
to a pair whose first component is not `pair(l, l)`. -/
def calReadingOutside : RawConstellation signature :=
  rowTable [(pairTerm (inlTerm unitTerm) (inlTerm unitTerm),
    pairTerm (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) (inlTerm unitTerm))]

/-- **The three arrows at the pattern `pair(z, pair(z, x))`** (calibration; ledger G1.comp, given
S0.*): at `calReadingTyping`, at the atoms `1`, of sort `2 × 2`, and `2`, of sort `(2 × 2) × 2`,
with `z` of sort `2 × 2` and `x` of sort `2` under one sort context (`genericPairCtx`),
- `pair(z, pair(z, x))` is a typed pattern of `(2 × 2) × ((2 × 2) × 2)`: two variables of two
  sorts, one of them in both components;
- the three tables are per-star arrows `2 × 2 → (2 × 2) × 2`;
- one star of `calReadingOne` hits the pattern, and no two distinct stars do;
- two distinct stars of `calReadingTwo` hit it;
- no star of `calReadingOutside` hits it.

The relation of the star `z ↦ pair(z, x)` is the pattern's window
(`starRelates_rowTable_iff`, `PairingContexts.instanceSet_pair_iff`); the closed row relates one
pair, which is outside. No execution enters, and no choice. -/
theorem calReadingMixed_hits :
    InT genSignature (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
      (.prod (.prod Fixtures.two Fixtures.two) (.prod (.prod Fixtures.two Fixtures.two)
        Fixtures.two)) (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) ∧
    (PerStarArrow calReadingTyping 1 2 calReadingOne ∧
      PerStarArrow calReadingTyping 1 2 calReadingTwo ∧
      PerStarArrow calReadingTyping 1 2 calReadingOutside) ∧
    (JointWindowHit calReadingTyping 1 2 calReadingOne
        (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
        (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) ∧
      ¬ JointWindowHitTwice calReadingTyping 1 2 calReadingOne
        (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
        (pairTerm (.var 0) (pairTerm (.var 0) (.var 1)))) ∧
    JointWindowHitTwice calReadingTyping 1 2 calReadingTwo
      (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
      (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) ∧
    ¬ JointWindowHit calReadingTyping 1 2 calReadingOutside
      (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
      (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) := by
  have hz := (inT_genericPair (.prod Fixtures.two Fixtures.two) Fixtures.two).1
  have hx := (inT_genericPair (.prod Fixtures.two Fixtures.two) Fixtures.two).2
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hrow : ∃ Γ : SortCtx genSignature,
      InT genSignature Γ (.prod Fixtures.two Fixtures.two) (.var 0) ∧
      InT genSignature Γ (.prod (.prod Fixtures.two Fixtures.two) Fixtures.two)
        (pairTerm (.var 0) (.var 1)) := ⟨_, hz, .pair hz hx⟩
  have hOne : PerStarArrow calReadingTyping 1 2 calReadingOne :=
    perStarArrow_rowTable_of_typed (κ := calReadingTyping) (a := 1) (b := 2) rfl rfl
      fun r hr' => by
        rw [List.mem_singleton.mp hr']
        exact hrow
  have hTwo : PerStarArrow calReadingTyping 1 2 calReadingTwo :=
    perStarArrow_rowTable_of_typed (κ := calReadingTyping) (a := 1) (b := 2) rfl rfl
      fun r hr' => by
        rcases List.mem_cons.mp hr' with h | h
        · rw [h]
          exact hrow
        · rw [List.mem_singleton.mp h]
          exact hrow
  have hOut : PerStarArrow calReadingTyping 1 2 calReadingOutside :=
    perStarArrow_rowTable_of_typed (κ := calReadingTyping) (a := 1) (b := 2) rfl rfl
      fun r hr' => by
        rw [List.mem_singleton.mp hr']
        exact ⟨fun _ => none, isValue_iff_inT_none.mp (.pair hl hl),
          isValue_iff_inT_none.mp (.pair (.pair hr hr) hl)⟩
  -- a star `z ↦ pair(z, x)` relates exactly the pairs inside the pattern
  have hstar : ∀ {rows : List (Term signature × Term signature)} {k : Nat},
      PerStarArrow calReadingTyping 1 2 (rowTable rows) →
      rows[k]? = some (.var 0, pairTerm (.var 0) (.var 1)) → ∀ x w,
      StarRelates calReadingTyping 1 2 (rowTable rows) k x w ↔
        jointWindow (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
          (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) x w := fun hT hk x w =>
    (starRelates_rowTable_iff (κ := calReadingTyping) (a := 1) (b := 2) rfl rfl hT hk hz
      (.pair hz hx) x w).trans instanceSet_pair_iff.symm
  have hhit : ∀ {rows : List (Term signature × Term signature)} {k : Nat},
      PerStarArrow calReadingTyping 1 2 (rowTable rows) →
      rows[k]? = some (.var 0, pairTerm (.var 0) (.var 1)) →
      StarHitsJointWindow calReadingTyping 1 2 (rowTable rows)
        (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
        (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) k := fun {rows k} hT hk => by
    have hocc : Occurs (rowTable rows) k :=
      occurs_rowTable.mpr (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨x, w, hw⟩ := exists_starRelates_of_occurs hT hocc
    exact ⟨x, w, (hstar hT hk x w).mp hw, hw⟩
  refine ⟨.pair hz (.pair hz hx), ⟨hOne, hTwo, hOut⟩, ⟨⟨0, hhit hOne rfl⟩, ?_⟩,
    ⟨0, 1, by decide, hhit hTwo rfl, hhit hTwo rfl⟩, ?_⟩
  · rintro ⟨k, k', hkk, ⟨_, _, _, hk⟩, ⟨_, _, _, hk'⟩⟩
    have h₁ : k < 1 := occurs_rowTable.mp hk.occurs
    have h₂ : k' < 1 := occurs_rowTable.mp hk'.occurs
    exact hkk ((Nat.lt_one_iff.mp h₁).trans (Nat.lt_one_iff.mp h₂).symm)
  · rintro ⟨k, x, w, hin, hk⟩
    have h₁ : k < 1 := occurs_rowTable.mp hk.occurs
    obtain rfl : k = 0 := Nat.lt_one_iff.mp h₁
    obtain ⟨rfl, rfl⟩ := (starRelates_rowTable_value_iff rfl rfl hOut
      (r := (pairTerm (inlTerm unitTerm) (inlTerm unitTerm),
        pairTerm (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) (inlTerm unitTerm))) rfl
      (.pair hl hl) (.pair (.pair hr hr) hl) x w).mp hk
    obtain ⟨σ, -, h1, h2⟩ := instanceSet_pair_iff.mp hin
    rw [subst_pairTerm] at h2
    exact inlTerm_ne_inrTerm (pairTerm_inj (h1.symm.trans (pairTerm_inj h2).1)).1

/-- **(R1) at a joint pattern of mixed sorts with a repeated variable** (calibration; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #537, item 9: "mixed sorts with
repeated variables"; the brief of this step, item 3: "a joint pattern at mixed sorts with a
repeated variable, read by (R1)"): at `calReadingTyping`, for the three arrows
`2 × 2 → (2 × 2) × 2` of `calReadingMixed_hits`, the joint pattern `pair(z, pair(z, x))`, `z` of
sort `2 × 2` and `x` of sort `2`, the closed endpoints `pair(l, l)` and `pair(pair(l, l), l)`,
and the reading context with the hole on the left, at the atom `3` of sort
`((2 × 2) × 2) × (2 × 2)`, with one copy of the point:
1. *every execution, one star inside the pattern*: every result at `calReadingOne` is a per-star
   arrow with exactly one star, and is R_c-shaped;
2. *every execution, two*: every result at `calReadingTwo` has two distinct stars and fails every
   test;
3. *every execution, none*: every result at `calReadingOutside` is the empty constellation;
4. *existence, apart, under `HMGU`*: a result exists at each of the three.

The guard of the context is `pair(pair(z, x), z)`, at `((2 × 2) × 2) × (2 × 2)`: the repeated
variable `z` is shared between the two components of the pairing's output, at one sort. The stars
are counted by their indices; clause 3 is an equality of constellations. The typing has no atom
of sort `1`. -/
theorem calReadingMixed_read :
    (∀ E, ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOne E →
      PerStarArrow calReadingTyping 1 2 E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ∧
        RcShaped calReadingTyping (arrowPlacement 1 2) E) ∧
    (∀ E, ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingTwo E →
      (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ∧
        ∀ T, ¬ PSh (arrowLocation calReadingTyping 1 2) E T) ∧
    (∀ E, ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOutside E → E = emptyConstellation signature) ∧
    (HMGU → (∃ E, ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOne E) ∧
      (∃ E, ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingTwo E) ∧
      ∃ E, ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOutside E) := by
  obtain ⟨-, ⟨hOne, hTwo, hOut⟩, ⟨h1, hno⟩, h2, h0⟩ := calReadingMixed_hits
  have hz := (inT_genericPair (.prod Fixtures.two Fixtures.two) Fixtures.two).1
  have hx := (inT_genericPair (.prod Fixtures.two Fixtures.two) Fixtures.two).2
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hR1 := fun (G : RawConstellation signature) (hG : PerStarArrow calReadingTyping 1 2 G) =>
    (jointWindowReadClosedEndpoints_holds calReadingTyping 1 2 3 (.prod Fixtures.two Fixtures.two)
      (.prod (.prod Fixtures.two Fixtures.two) Fixtures.two) rfl rfl rfl G hG
      (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two) (.var 0)
      (pairTerm (.var 0) (.var 1)) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
      (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) hz
      (.pair hz hx) (.pair hl hl) (.pair (.pair hl hl) hl)).2.2.2
  refine ⟨fun E hE => ?_, fun E hE => ?_, fun E hE => ?_, fun hMGU =>
    ⟨(hR1 _ hOne).2 hMGU 1, (hR1 _ hTwo).2 hMGU 1, (hR1 _ hOut).2 hMGU 1⟩⟩
  · obtain ⟨hEp, -, r₃, r₄, -, -, r₇, -⟩ := (hR1 _ hOne).1 1 E Nat.one_pos hE
    exact ⟨hEp, r₃.mpr h1, fun h => hno ((r₄ rfl).mp h), (r₇ rfl h1 hno).1⟩
  · obtain ⟨-, -, -, r₄, -, -, -, r₈⟩ := (hR1 _ hTwo).1 1 E Nat.one_pos hE
    exact ⟨(r₄ rfl).mpr h2, r₈ ((r₄ rfl).mpr h2)⟩
  · exact ((hR1 _ hOut).1 1 E Nat.one_pos hE).2.2.2.2.2.1 h0

/-- **The two-copy context separates "one star inside" from "none", where the one-copy context
is not asked to** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #537, item 9: "the doubled closed-endpoint separator"; the brief of this step, item 3:
"the two-copy context separating an arrow that hits a pattern once from one that does not hit
it"): at `calReadingTyping`, for `calReadingOne`, one star of which hits the joint pattern
`pair(z, pair(z, x))`, and `calReadingOutside`, no star of which does,
1. they do not have the same capped hitting function on joint patterns, and they agree on "two
   distinct stars hit the pattern": neither has two;
2. *every execution, two copies of the point*: a result at `calReadingOne` has two distinct stars
   and fails every test; a result at `calReadingOutside` is the empty constellation; and the two
   are not `≃_c`;
3. *every execution, one copy*: a result at `calReadingOne` is R_c-shaped with exactly one star,
   and a result at `calReadingOutside` is the empty constellation. Nothing is said of `≃_c`
   between these two: the pole is not asked to tell the empty constellation from an R_c-shaped
   arrow with a star;
4. *existence, apart, under `HMGU`*: results with two copies exist at both.

So the amplifier is used where it is needed: the two arrows differ on "some star" and not on "two
distinct stars", and the point taken twice turns one star into two at one input. The relation
whose failure is proved is `≃_c`; the stars are counted by their indices. -/
theorem calReadingDoubled_separates :
    (¬ SameJointHitting calReadingTyping 1 2 calReadingOne calReadingOutside ∧
      ¬ JointWindowHitTwice calReadingTyping 1 2 calReadingOne
        (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
        (pairTerm (.var 0) (pairTerm (.var 0) (.var 1))) ∧
      ¬ JointWindowHitTwice calReadingTyping 1 2 calReadingOutside
        (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two)
        (pairTerm (.var 0) (pairTerm (.var 0) (.var 1)))) ∧
    (∀ E E', ReadsLeft 1 3 2 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOne E →
      ReadsLeft 1 3 2 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOutside E' →
      (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ∧
        (∀ T, ¬ PSh (arrowLocation calReadingTyping 1 2) E T) ∧
        E' = emptyConstellation signature ∧
        ¬ EquivC (arrowLocation calReadingTyping 1 2) E E') ∧
    (∀ E E', ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOne E →
      ReadsLeft 1 3 1 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOutside E' →
      (RcShaped calReadingTyping (arrowPlacement 1 2) E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o')) ∧
        E' = emptyConstellation signature) ∧
    (HMGU → ∃ E E', ReadsLeft 1 3 2 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOne E ∧
      ReadsLeft 1 3 2 (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) (.var 0)
        (pairTerm (.var 0) (.var 1)) calReadingOutside E') := by
  obtain ⟨hW, ⟨hOne, -, hOut⟩, ⟨h1, hno⟩, -, h0⟩ := calReadingMixed_hits
  obtain ⟨m₁, -, m₃, -⟩ := calReadingMixed_read
  have hz := (inT_genericPair (.prod Fixtures.two Fixtures.two) Fixtures.two).1
  have hx := (inT_genericPair (.prod Fixtures.two Fixtures.two) Fixtures.two).2
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hR1 := fun (G : RawConstellation signature) (hG : PerStarArrow calReadingTyping 1 2 G) =>
    (jointWindowReadClosedEndpoints_holds calReadingTyping 1 2 3 (.prod Fixtures.two Fixtures.two)
      (.prod (.prod Fixtures.two Fixtures.two) Fixtures.two) rfl rfl rfl G hG
      (genericPairCtx (.prod Fixtures.two Fixtures.two) Fixtures.two) (.var 0)
      (pairTerm (.var 0) (.var 1)) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
      (pairTerm (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) (inlTerm unitTerm)) hz
      (.pair hz hx) (.pair hl hl) (.pair (.pair hl hl) hl)).2.2.2
  refine ⟨⟨fun hSJ => h0 ((hSJ _ _ rfl rfl _ _ hW).1.mp h1), hno,
      fun ⟨k, _, _, hk, _⟩ => h0 ⟨k, hk⟩⟩, fun E E' hE hE' => ?_,
    fun E E' hE hE' => ⟨⟨(m₁ E hE).2.2.2, (m₁ E hE).2.1, (m₁ E hE).2.2.1⟩, m₃ E' hE'⟩,
    fun hMGU => ?_⟩
  · obtain ⟨-, -, -, -, r₅, -, -, r₈⟩ := (hR1 _ hOne).1 2 E Nat.two_pos hE
    refine ⟨r₅ (Nat.le_refl 2) h1, r₈ (r₅ (Nat.le_refl 2) h1),
      ((hR1 _ hOut).1 2 E' Nat.two_pos hE').2.2.2.2.2.1 h0, fun heq => ?_⟩
    exact h0 ((((jointHittingSeparationClosedEndpoints_holds calReadingTyping 1 2 3
      (.prod Fixtures.two Fixtures.two) (.prod (.prod Fixtures.two Fixtures.two) Fixtures.two)
      rfl rfl rfl _ _ hOne hOut).1 _ _ _ _ _ hz (.pair hz hx) (.pair hl hl)
      (.pair (.pair hl hl) hl)).2 E E' hE hE' heq).mp h1)
  · obtain ⟨E, hE⟩ := (hR1 _ hOne).2 hMGU 2
    obtain ⟨E', hE'⟩ := (hR1 _ hOut).2 hMGU 2
    exact ⟨E, E', hE, hE'⟩

end MixedSorts

/-! ## The pair of the product-context note, in both orders of the pairing -/

section BothOrders

/-- **The reading with closed endpoints separates the pair of the product-context note, in either
order of the pairing** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU;
the review of #537, item 7: "Also support the opposite-order product atom A×B"): at
`calReadingTyping`, for `F` the identity star with the star `l ↦ r` (`calIdentityLR`) and `F′`
the three stars `l ↦ l`, `l ↦ r` and `r ↦ r` (`calThreePoints`), arrows `2 → 2` at the atom `0`,
the diagonal `pair(x, x)`, the closed endpoints `l` and `l`, and one copy of the point: the atom
`1`, of sort `2 × 2`, is of sort `B × A` and of sort `A × B` at once, so both reading contexts
stand there.
1. *every execution, the hole on the left* (`⟨□, id⟩`): a result at `F` is R_c-shaped with exactly
   one star; a result at `F′` has two distinct stars and fails every test; the two are not `≃_c`;
2. *every execution, the hole on the right* (`⟨id, □⟩`): the same;
3. *existence, apart, under `HMGU`*: results exist at both arrows, in both orders.

This is the separation of #537's `calPairingContext_joined`, read at `2 → 2` with closed
endpoints instead of at `1 → 1`: the typing has no atom of sort `1`. The verdicts are (R1)'s and
(R3)'s at the hits of `Fixtures.fixtureJointHittingStrict_holds`, one star of `F` on the diagonal
and two of `F′`. The relation whose failure is proved is `≃_c`. Both arrows are ill-split:
nothing follows for the case-defined arrows. -/
theorem calReadingDiagonal_bothOrders :
    (∀ E E', ReadsLeft 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calIdentityLR E →
      ReadsLeft 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calThreePoints E' →
      (RcShaped calReadingTyping (arrowPlacement 0 0) E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o')) ∧
        ((∃ o o', o ≠ o' ∧ Occurs E' o ∧ Occurs E' o') ∧
          ∀ T, ¬ PSh (arrowLocation calReadingTyping 0 0) E' T) ∧
        ¬ EquivC (arrowLocation calReadingTyping 0 0) E E') ∧
    (∀ E E', ReadsRight 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calIdentityLR E →
      ReadsRight 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calThreePoints E' →
      (RcShaped calReadingTyping (arrowPlacement 0 0) E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o')) ∧
        ((∃ o o', o ≠ o' ∧ Occurs E' o ∧ Occurs E' o') ∧
          ∀ T, ¬ PSh (arrowLocation calReadingTyping 0 0) E' T) ∧
        ¬ EquivC (arrowLocation calReadingTyping 0 0) E E') ∧
    (HMGU → (∃ E E', ReadsLeft 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calIdentityLR E ∧
        ReadsLeft 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calThreePoints E') ∧
      ∃ E E', ReadsRight 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calIdentityLR E ∧
        ReadsRight 0 1 1 (inlTerm unitTerm) (inlTerm unitTerm) X X calThreePoints E') := by
  have hF := perStarArrow_calIdentityLR (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
  have hF' := perStarArrow_calThreePoints (κ := calReadingTyping) (a := 0) (b := 0) rfl rfl
  have hX : InT genSignature (genericCtx Fixtures.two) Fixtures.two X :=
    inT_genericPoint (sortInhabited_gen _)
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  obtain ⟨-, -, h1, -, hno, h2', -⟩ :=
    Fixtures.fixtureJointHittingStrict_holds calReadingTyping 0 0 rfl rfl
  have hL := fun (G : RawConstellation signature) (hG : PerStarArrow calReadingTyping 0 0 G) =>
    (jointWindowReadClosedEndpoints_holds calReadingTyping 0 0 1 Fixtures.two Fixtures.two rfl
      rfl rfl G hG (genericCtx Fixtures.two) X X _ _ hX hX hl hl).2.2.2
  have hR := fun (G : RawConstellation signature) (hG : PerStarArrow calReadingTyping 0 0 G) =>
    (jointWindowReadClosedEndpointsRight_holds calReadingTyping 0 0 1 Fixtures.two Fixtures.two
      rfl rfl rfl G hG (genericCtx Fixtures.two) X X _ _ hX hX hl hl).2.2.2
  -- the verdicts, from what a result reads
  have hver : ∀ {E E' : RawConstellation signature},
      ReadsJointWindow calReadingTyping 0 0 calIdentityLR (genericCtx Fixtures.two) X X
        (inlTerm unitTerm) (inlTerm unitTerm) 1 E →
      ReadsJointWindow calReadingTyping 0 0 calThreePoints (genericCtx Fixtures.two) X X
        (inlTerm unitTerm) (inlTerm unitTerm) 1 E' →
      (RcShaped calReadingTyping (arrowPlacement 0 0) E ∧ (∃ o, Occurs E o) ∧
        ¬ (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o')) ∧
        ((∃ o o', o ≠ o' ∧ Occurs E' o ∧ Occurs E' o') ∧
          ∀ T, ¬ PSh (arrowLocation calReadingTyping 0 0) E' T) := by
    rintro E E' ⟨-, -, r₃, r₄, -, -, r₇, -⟩ ⟨-, -, -, r₄', -, -, -, r₈'⟩
    exact ⟨⟨(r₇ rfl h1 hno).1, r₃.mpr h1, fun h => hno ((r₄ rfl).mp h)⟩, (r₄' rfl).mpr h2',
      r₈' ((r₄' rfl).mpr h2')⟩
  refine ⟨fun E E' hE hE' => ?_, fun E E' hE hE' => ?_, fun hMGU => ?_⟩
  · obtain ⟨v₁, v₂⟩ := hver ((hL _ hF).1 1 E Nat.one_pos hE) ((hL _ hF').1 1 E' Nat.one_pos hE')
    exact ⟨v₁, v₂, fun heq => hno ((((jointHittingSeparationClosedEndpoints_holds
      calReadingTyping 0 0 1 Fixtures.two Fixtures.two rfl rfl rfl _ _ hF hF').1 _ X X _ _ hX hX
      hl hl).1 E E' hE hE' heq).mpr h2')⟩
  · obtain ⟨v₁, v₂⟩ := hver ((hR _ hF).1 1 E Nat.one_pos hE) ((hR _ hF').1 1 E' Nat.one_pos hE')
    exact ⟨v₁, v₂, fun heq => hno ((((jointHittingSeparationClosedEndpointsRight_holds
      calReadingTyping 0 0 1 Fixtures.two Fixtures.two rfl rfl rfl _ _ hF hF').1 _ X X _ _ hX hX
      hl hl).1 E E' hE hE' heq).mpr h2')⟩
  · obtain ⟨E, hE⟩ := (hL _ hF).2 hMGU 1
    obtain ⟨E', hE'⟩ := (hL _ hF').2 hMGU 1
    obtain ⟨D, hD⟩ := (hR _ hF).2 hMGU 1
    obtain ⟨D', hD'⟩ := (hR _ hF').2 hMGU 1
    exact ⟨⟨E, E', hE, hE'⟩, D, D', hD, hD'⟩

end BothOrders

end TranscendentalSyntax.MLL.CaseTyped
