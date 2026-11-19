import TranscendentalSyntax.LinearLocated
import TranscendentalSyntax.ProofStructurePerCut
import TranscendentalSyntax.ProofStructureTestUnionCuts

/-!
# Colouring each address apart: from MLL tests to linear located universes

Step 3c of #58's plan for C3, its bridge part. #292 proves execution invariance for located pairs
(`Locations.LinearPair.entries_eq`, `Locations.LinearPair.execution_presentationEquivalent`)
under colour separation (`Locations.ColourSeparated`): one colour name per location. ES2022's
tests (Def 4.27) and the vehicle `+t.Φ^ax_S` they face (Defs 4.16–4.17) do not meet it: every
atom address `p_c(π·X)` (Def 4.9) carries the one colour `t`, and every position the one colour
`c`. This module starts from the library's translation of a well-formed **cut-free**
proof-structure (`ProofStructure.test?`, `ProofStructure.testVehicle?`), colours each address and
each position apart, and proves that the colouring keeps the links, their solutions and the
observations, and lands in #292's linear located universes. It is a reconstruction (#58's evidence
label 6), following Lemma 4.18's proof, which uses "a colouring ϕ depending on whether the ray is
related to a cut or not", and thesis §66.11, whose `µ` colours an address by the vertex symbol of
its conclusion when that is a premise of a cut. ES2022's tests use the one colour `t`; neither
source colours a test per address. `ProofStructurePerCut` is the precedent, colouring each cut
apart.

- **Address colours.** The signature's colours are `c`, `t` and the symbols `7 + 4k`
  (`cutColour`), which `ProofStructurePerCut` gives to cuts but which tests and vehicles do not
  use. No other symbol is a colour, so they are the spare ones. The `c`-rays at the position `v`
  take `7 + 8v` (`positionColour`), and the address rays of the atom `v` take `11 + 8v`
  (`addressColour`); `selectAddress` selects them all.
  - **A constraint for later use.** These colours come from the same pool as
    `ProofStructurePerCut`'s, and `selectAddress` selects every cut colour, so the two encodings
    must not be combined naively. They are also keyed by one structure's vertex numbers, not by
    addresses stable across structures: two structures both use vertex `0`, and relabelling the
    vertices changes the colours. So this is a recolouring of one structure's test and vehicle. A
    semantic location shared across structures, contexts and cut steps, with freshness and
    identification of sites, is not defined here; it is needed before these locations can carry an
    interpretation (ES2022 Def 6.1).
- **The address-coloured test and vehicle** (`ProofStructure.addressTest?`,
  `ProofStructure.addressVehicle?`): the same stars, with `−t.p_c(π·X)` for the atom `v` becoming
  `−t_v.p_c(π·X)`, `+t.p_c(π·X)` becoming `+t_v.p_c(π·X)`, `±c.p_w(g·X)` becoming
  `±c_w.p_w(g·X)`, and the conclusions' roots `p_w(X)` kept (`ProofStructure.RayAddressColoured`).
  They exist when the originals do (`ProofStructure.addressTest?_of_test?`,
  `ProofStructure.addressVehicle?_of_testVehicle?`).
- **The same links and solutions** (`ProofStructure.RayAddressColoured.dual_iff`,
  `ProofStructure.RayAddressColoured.solutions`), for `{±c} ∪ {±t}` on the originals and
  `selectAddress` on the coloured ones. This is where Def 4.1 is used: two `t`-rays linked in the
  original are at comparable addresses with one conclusion, which are one atom's
  (`ProofStructure.address?_comparable`), so they get one colour; two linked `c`-rays are at one
  position (`eq_of_located_unify`). Conversely one new colour is one atom or one position. Linked
  rays get one new colour at their heads, so their equations keep their solutions
  (`SameLinkSolutions.rename_head`).
- **A recolouring** (`ProofStructure.recolouring_addressColoured`, #205's
  `RawConstellation.Recolouring`). Every ray that changes has a colour, and every coloured ray of
  the union has a partner (`ProofStructure.test_vehicle_uniquePartners`).
- **The observations transported**, for the union of the test and the vehicle against that of the
  coloured ones: the executions are equivalent presentations, multiplicities included
  (`ProofStructure.executionRaw_addressColoured`), with the same set of entries
  (`ProofStructure.executionEntries_addressColoured`); classes correspond, so finitely many and
  one class are kept (`ProofStructure.finiteClasses_addressColoured_iff`,
  `ProofStructure.singleClass_addressColoured_iff`); `⊥^fin` and `⊥^1` on sets of entries are kept
  (`ProofStructure.orthogonalFin_addressColoured_iff`,
  `ProofStructure.orthogonalOne_addressColoured_iff`). The uncoloured rays, the conclusions'
  roots, are unchanged, so `Roots` is (`ProofStructure.AddressColoured.roots_eq`), and `⊥^R` is
  kept, on sets of entries and counting classes (`ProofStructure.orthogonalRoots_addressColoured_iff`,
  `ProofStructure.orthogonalRootsClasses_addressColoured_iff`).
- **The address-to-`Locations` bridge** (`ProofStructure.addressLocations`): a location for each
  atom, with the pattern `t_v(p_c(π·X))` for its address `(c, π)`, and one for each position `w`,
  with the pattern `c_w(p_w(g·X))`. Each pattern has the one variable `X`, and distinct locations'
  patterns have distinct heads, so no common instance (#290's fields). Each location has its own
  colour, so the system is colour-separated (`ProofStructure.addressLocations_colourSeparated`).
  The address colours are what makes the patterns apart here; that the addresses themselves are
  apart, by Def 4.1, is what makes the link correspondence hold.
- **Located, linear, and in `𝒰_L`.** The coloured test and vehicle are objective and located at
  every location (`ProofStructure.addressColoured_locatedAt`), and each of their rays has at most
  one partner, carried from the original's unique partners. So they are a colour-separated linear
  pair (`ProofStructure.addressColoured_linearPair`). When the switching graph is a forest, as
  for an MLL+MIX-correct structure, the union has finitely many classes
  (`ProofStructure.test_vehicle_forest_iff_finiteClasses_withCuts`), so it lies in #292's `𝒰_L`
  (`ProofStructure.addressColoured_linearAt`).
- **#292's invariance applies, and comes back** (`ProofStructure.addressColoured_entries_eq`,
  `ProofStructure.addressColoured_execution_presentationEquivalent`): executing the coloured test
  first, then with the coloured vehicle, gives the entries of the original union; counting
  classes, for a forest, an equivalent presentation of its execution. Through #204's instance of
  Lemma 5.2 for tests (`ProofStructure.test_vehicle_entries_withCuts`), these are also the entries
  of executing the original test first (`ProofStructure.addressColoured_entries_eq_testFirst`).

**With cuts, a conditional obstruction** (`Locations.not_locatedAt_of_dual`,
`not_locatedAt_of_cutRay`, `not_locatedAt_of_cut`). If a constellation contains a dual pair
`±f.p_u(X)` and `±g.p_u(g·X)`, it is located for no system of locations, whatever the colours `f`
and `g`: their colour-erased terms are not variants, and dual rays at locations are at one location
(#290's (a)) and variants there (its (b)). A cut star's ray `−c.p_u(X)` and the test's
`+c.p_u(g·X)` are such a pair (`dual_X_c`). That the union of a test and its vehicle contains
that pair at each premise of a cut is by hand, from `ProofStructure.union_dual_withCuts`, and is
not instantiated in Lean here. So no recolouring that keeps that link, with its rays' arguments,
is located; a change that drops the link is not ruled out, though it would not keep the
interaction. The bridge is stated for cut-free structures, and a structure with cuts would need
another cut star, such as `[−c.p_u(g·X), −c.p_w(g·X)]`, which is not Def 4.27's.

Readings: sets of entries under `hMGU`, and counting classes. Scope: the library's ray-injective
execution, for well-formed cut-free proof-structures whose test and vehicle are constructed. The
library's diagrams are ray-injective, which ES2022 Def 2.16 does not ask, so none of this is an
instance of a printed result: it says that #292's restricted invariance applies to a recolouring
of the reconstruction's tests, not that ES2022's tests satisfy its hypotheses (they are not
colour-separated). Not treated: freezing, closure of execution in the universe, the colouring of
a sequent's tests (Def 5.4), a basis of interpretation that satisfies Def 6.1, and Thm 6.7.
`ProofStructureAddressColourExamples` (`Calibration`) checks the bridge on `⊢ X⊥ ⅋ X`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-! ## Transport along a link correspondence -/

/-- **At most one partner is carried across a link-for-link correspondence**: the links of `R'`
are those of `R` at the same positions. -/
theorem RawConstellation.LinkCorrespondence.atMostOnePartner (h : R.LinkCorrespondence R' S S')
    (hone : R.AtMostOnePartner S) : R'.AtMostOnePartner S' := by
  intro i j j' r s s' hs hs'
  have h' := h.symm
  exact hone (r.across h'.shape) (s.across h'.shape) (s'.across h'.shape)
    ((h'.dual_iff r s _ _ rfl rfl).mp hs) ((h'.dual_iff r s' _ _ rfl rfl).mp hs')

/-- **Finitely many classes are carried across a link-for-link correspondence**: the classes
correspond one to one (`RayInjectiveCorrectSaturatedDiagram.acrossBijection`). -/
theorem RawConstellation.LinkCorrespondence.finiteClasses (h : R.LinkCorrespondence R' S S')
    (hf : R.FiniteClasses S) : R'.FiniteClasses S' := by
  obtain ⟨L, hL⟩ := hf
  let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection h
  refine ⟨L.map b.forward, fun d => ?_⟩
  rw [← b.rightInv d]
  exact List.mem_map_of_mem (hL _)

/-- **So is exactly one class.** -/
theorem RawConstellation.LinkCorrespondence.singleClass (h : R.LinkCorrespondence R' S S')
    (hs : R.SingleClass S) : R'.SingleClass S' := by
  obtain ⟨d, hd⟩ := hs
  let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection h
  refine ⟨b.forward d, fun d' => ?_⟩
  rw [← b.rightInv d', hd (b.backward d')]

/-- **A link between rays that are not variants rules out every system of locations**: dual rays
at locations are at one location (`Locations.not_dual_of_ne`), and rays at one location are
variants (`Locations.At.variant`). -/
theorem Locations.not_locatedAt_of_dual {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    {Φ : RawConstellation σ} {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j)
    (hd : Dual S r.value s.value)
    (hnv : ∀ π : VariablePermutation,
      Term.underlying s.value ≠ Term.rename π.forward (Term.underlying r.value)) :
    ¬ Λ.LocatedAt L S Φ := by
  intro hloc
  obtain ⟨ℓ, -, hr⟩ := hloc r hd.1
  obtain ⟨ℓ', -, hs⟩ := hloc s hd.2.1
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    obtain ⟨π, hπ⟩ := hr.variant hs
    exact hnv π hπ
  · exact Locations.not_dual_of_ne hr hs hℓ hd

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Address colours -/

/-- **The colour of the `c`-rays at the position `v`**: `7 + 8v`, a cut colour that tests do not
use. -/
def positionColour (v : Nat) : Nat := cutColour (2 * v)

/-- **The colour of the address rays of the atom `v`**: `11 + 8v`. -/
def addressColour (v : Nat) : Nat := cutColour (2 * v + 1)

theorem positionColour_colourable (v : Nat) : signature.colourable (positionColour v) :=
  cutColour_colourable _

theorem addressColour_colourable (v : Nat) : signature.colourable (addressColour v) :=
  cutColour_colourable _

theorem positionColour_injective {v w : Nat} (h : positionColour v = positionColour w) : v = w := by
  unfold positionColour cutColour at h
  omega

theorem addressColour_injective {v w : Nat} (h : addressColour v = addressColour w) : v = w := by
  unfold addressColour cutColour at h
  omega

/-- **Address colours and position colours differ.** -/
theorem addressColour_ne_positionColour (v w : Nat) : addressColour v ≠ positionColour w := by
  unfold addressColour positionColour cutColour
  omega

/-- **The address colours**: every cut colour, with either polarity. -/
def selectAddress : Bool → Nat → Prop := fun _ f => ∃ k, f = cutColour k

theorem selectAddress_opClosed : OpClosed selectAddress := fun _ _ h => h

/-- `±c_w.p_w(g·X)`, with the colour of the position `w`. -/
def positionRay (b : Bool) (w : Fin n) : Term signature :=
  colouredBy (positionColour w.val) (positionColour_colourable _) b (located w gX)

/-- `±t_v.p_c(π·X)`, with the colour of the atom `v`. -/
def addressRay (v : Fin n) (b : Bool) (c : Fin n) (π : List Branch) : Term signature :=
  colouredBy (addressColour v.val) (addressColour_colourable _) b (located c (pathTerm π))

/-- **Renaming the colour at the head of both rays keeps the link solutions.** -/
theorem sameLinkSolutions_colouredBy {f g : Nat} (hf : signature.colourable f)
    (hg : signature.colourable g) (b b' : Bool) (u u' : Term signature) :
    SameLinkSolutions (colouredBy f hf b u) (colouredBy f hf b' u') (colouredBy g hg b u)
      (colouredBy g hg b' u') :=
  SameLinkSolutions.rename_head ((arity_of_colourable hf).trans (arity_of_colourable hg).symm)
    rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- **Two pairs of unary coloured rays with the same arguments are linked alike** when equal
colours on one side give equal colours on the other, for unifiable arguments and opposite signs,
and both selections take all four colours. -/
theorem dual_colouredBy_recolour_iff {A A' : Bool → Nat → Prop} {f g f' g' : Nat}
    {hf : signature.colourable f} {hg : signature.colourable g} {hf' : signature.colourable f'}
    {hg' : signature.colourable g'} {b b' : Bool} {u u' : Term signature} (hu : PlainTerm u)
    (hu' : PlainTerm u') (hA : A b f) (hA' : A b' g) (hB : A' b f') (hB' : A' b' g')
    (hfwd : b = !b' → f = g → (∃ θ : Nat → Term signature,
        Term.subst θ (Term.rename (fun x => 2 * x) u) =
          Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) u'))) → f' = g')
    (hbwd : b = !b' → f' = g' → (∃ θ : Nat → Term signature,
        Term.subst θ (Term.rename (fun x => 2 * x) u) =
          Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) u'))) → f = g) :
    Dual A (colouredBy f hf b u) (colouredBy g hg b' u') ↔
      Dual A' (colouredBy f' hf' b u) (colouredBy g' hg' b' u') := by
  rw [dual_colouredBy_iff hu hu', dual_colouredBy_iff hu hu']
  constructor
  · rintro ⟨-, -, hb, hfg, hθ⟩
    exact ⟨hB, hB', hb, hfwd hb hfg hθ, hθ⟩
  · rintro ⟨-, -, hb, hfg, hθ⟩
    exact ⟨hA, hA', hb, hbwd hb hfg hθ, hθ⟩

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## The address-coloured test and vehicle -/

/-- **The star of an atom `v`, coloured by address**: `[−t_v.addr_S(v, X), +c_v.p_v(g·X)]`, when
`v` has an address. -/
def addressAtomTestStar? (p : ProofStructure n) (v : Fin n) : Option (RawStar signature) := do
  let (c, π) ← p.address? v
  pure (binaryStar (addressRay v false c π) (positionRay true v))

/-- **The star of a tensor link, coloured by position.** -/
def addressTensorTestStar (l : BinaryLink n) : RawStar signature :=
  ternaryStar (positionRay false l.left) (positionRay false l.right) (positionRay true l.principal)

/-- **The stars of a par link, coloured by position**, switched as in `parTestStars`. -/
def addressParTestStars (l : BinaryLink n) (right : Bool) : List (RawStar signature) :=
  if right then
    [unaryStar (positionRay false l.left), binaryStar (positionRay false l.right) (positionRay true l.principal)]
  else
    [binaryStar (positionRay false l.left) (positionRay true l.principal), unaryStar (positionRay false l.right)]

/-- **The star of a conclusion, coloured by position**: `[−c_v.p_v(g·X), p_v(X)]`. -/
def addressConclusionTestStar (v : Fin n) : RawStar signature :=
  binaryStar (positionRay false v) (located v X)

/-- **The test coloured by address**, for a cut-free structure: the stars of `test?`, in the same
order, each address ray with the colour of its atom and each `c`-ray with the colour of its
position. It has no cut stars; on a structure with cuts it is not the colouring of `test?`. -/
def addressTest? (p : ProofStructure n) (choices : List Bool) :
    Option (RawConstellation signature) :=
  if choices.length = p.pars.length then
    (p.axiomEnds.mapM p.addressAtomTestStar?).map fun atoms =>
      RawConstellation.ofList (atoms ++ p.tensors.map addressTensorTestStar ++
        (p.pars.zip choices).flatMap (fun lc => addressParTestStars lc.1 lc.2) ++
        p.conclusions.map addressConclusionTestStar)
  else none

/-- **The star of an axiom, coloured by address**: `[+t_{e⃖}.addr(e⃖), +t_{e⃗}.addr(e⃗)]`. -/
def addressAxiomStar? (p : ProofStructure n) (e : Edge n) : Option (RawStar signature) := do
  let (c₁, π₁) ← p.address? e.1
  let (c₂, π₂) ← p.address? e.2
  pure (binaryStar (addressRay e.1 true c₁ π₁) (addressRay e.2 true c₂ π₂))

/-- **The vehicle coloured by address.** -/
def addressVehicle? (p : ProofStructure n) : Option (RawConstellation signature) :=
  (p.axioms.mapM p.addressAxiomStar?).map RawConstellation.ofList

/-! ## Recolouring ray by ray -/

/-- **A ray of the test or the vehicle and its colouring by address**: an address ray of the atom
`v` and that ray with the colour `t_v`; a `c`-ray at `w` and that ray with the colour `c_w`; a
conclusion's root, unchanged. -/
inductive RayAddressColoured (p : ProofStructure n) : Term signature → Term signature → Prop
  | address (b : Bool) (v c : Fin n) (π : List Branch) (h : p.address? v = some (c, π)) :
      RayAddressColoured p (colouredWith .t b (located c (pathTerm π))) (addressRay v b c π)
  | position (b : Bool) (w : Fin n) :
      RayAddressColoured p (coloured b (located w gX)) (positionRay b w)
  | root (w : Fin n) : RayAddressColoured p (located w X) (located w X)

/-- Two stars, coloured ray by ray. -/
def StarAddressColoured (p : ProofStructure n) (s s' : RawStar signature) : Prop :=
  ∃ (m : Nat) (f f' : Fin m → Term signature), s = ⟨m, f⟩ ∧ s' = ⟨m, f'⟩ ∧
    ∀ k, p.RayAddressColoured (f k) (f' k)

/-- Two lists of stars, coloured star by star. -/
abbrev ListAddressColoured (p : ProofStructure n) (L L' : List (RawStar signature)) : Prop :=
  ∀ i : Nat, (L[i]? = none ∧ L'[i]? = none) ∨
    ∃ s s', L[i]? = some s ∧ L'[i]? = some s' ∧ p.StarAddressColoured s s'

/-- **Two constellations, coloured star by star**: absent at the same indices, and coloured stars
where present. -/
abbrev AddressColoured (p : ProofStructure n) (R R' : RawConstellation signature) : Prop :=
  ∀ i : Nat, (R i = none ∧ R' i = none) ∨
    ∃ s s', R i = some s ∧ R' i = some s' ∧ p.StarAddressColoured s s'

theorem starAddressColoured_unary {t t' : Term signature} (ht : p.RayAddressColoured t t') :
    p.StarAddressColoured (unaryStar t) (unaryStar t') :=
  ⟨1, _, _, rfl, rfl, fun _ => ht⟩

theorem starAddressColoured_binary {t t' u u' : Term signature} (ht : p.RayAddressColoured t t')
    (hu : p.RayAddressColoured u u') : p.StarAddressColoured (binaryStar t u) (binaryStar t' u') := by
  refine ⟨2, _, _, rfl, rfl, fun k => ?_⟩
  show p.RayAddressColoured (if k.val = 0 then t else u) (if k.val = 0 then t' else u')
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    exact ht
  · simp only [hk, ite_false]
    exact hu

theorem starAddressColoured_ternary {t t' u u' w w' : Term signature}
    (ht : p.RayAddressColoured t t') (hu : p.RayAddressColoured u u')
    (hw : p.RayAddressColoured w w') :
    p.StarAddressColoured (ternaryStar t u w) (ternaryStar t' u' w') := by
  refine ⟨3, _, _, rfl, rfl, fun k => ?_⟩
  show p.RayAddressColoured (if k.val = 0 then t else if k.val = 1 then u else w)
    (if k.val = 0 then t' else if k.val = 1 then u' else w')
  by_cases h0 : k.val = 0
  · simp only [h0, ite_true]
    exact ht
  · simp only [h0, ite_false]
    by_cases h1 : k.val = 1
    · simp only [h1, ite_true]
      exact hu
    · simp only [h1, ite_false]
      exact hw

namespace ListAddressColoured

theorem nil : p.ListAddressColoured [] [] := fun _ => Or.inl ⟨rfl, rfl⟩

theorem cons {s s' : RawStar signature} {L L' : List (RawStar signature)}
    (hs : p.StarAddressColoured s s') (h : p.ListAddressColoured L L') :
    p.ListAddressColoured (s :: L) (s' :: L') := by
  intro i
  cases i with
  | zero => exact Or.inr ⟨s, s', rfl, rfl, hs⟩
  | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact h i

theorem length_eq {L L' : List (RawStar signature)} (h : p.ListAddressColoured L L') :
    L.length = L'.length := by
  have key : ∀ {M M' : List (RawStar signature)}, p.ListAddressColoured M M' →
      ¬ M.length < M'.length := by
    intro M M' hM hlt
    rcases hM M.length with ⟨-, h2⟩ | ⟨s, s', h1, -, -⟩
    · rw [List.getElem?_eq_none_iff] at h2
      omega
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_refl _)] at h1
      cases h1
  have hsymm : p.ListAddressColoured L' L → ¬ L'.length < L.length := key
  have h' : ¬ L'.length < L.length := by
    intro hlt
    rcases h L'.length with ⟨h1, -⟩ | ⟨s, s', -, h2, -⟩
    · rw [List.getElem?_eq_none_iff] at h1
      omega
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_refl _)] at h2
      cases h2
  have := key h
  omega

theorem append {L L' M M' : List (RawStar signature)} (h₁ : p.ListAddressColoured L L')
    (h₂ : p.ListAddressColoured M M') : p.ListAddressColoured (L ++ M) (L' ++ M') := by
  intro i
  have hl := h₁.length_eq
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi)]
    exact h₁ i
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← hl]
    exact h₂ _

theorem map {α : Type} {f g : α → RawStar signature} (hfg : ∀ a, p.StarAddressColoured (f a) (g a)) :
    ∀ A : List α, p.ListAddressColoured (A.map f) (A.map g)
  | [] => nil
  | a :: A => cons (hfg a) (map hfg A)

theorem flatMap {α : Type} {f g : α → List (RawStar signature)}
    (hfg : ∀ a, p.ListAddressColoured (f a) (g a)) :
    ∀ A : List α, p.ListAddressColoured (A.flatMap f) (A.flatMap g)
  | [] => nil
  | a :: A => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (hfg a).append (flatMap hfg A)

end ListAddressColoured

/-- An atom's star and its colouring: both absent, or coloured. -/
theorem addressAtomTestStar?_related (p : ProofStructure n) (v : Fin n) :
    (p.atomTestStar? v = none ∧ p.addressAtomTestStar? v = none) ∨
      ∃ s s', p.atomTestStar? v = some s ∧ p.addressAtomTestStar? v = some s' ∧
        p.StarAddressColoured s s' := by
  cases h : p.address? v with
  | none => exact Or.inl ⟨by simp [atomTestStar?, h], by simp [addressAtomTestStar?, h]⟩
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      exact Or.inr ⟨_, _, by simp [atomTestStar?, h]; rfl, by simp [addressAtomTestStar?, h],
        starAddressColoured_binary (.address false v c π h) (.position true v)⟩

/-- An axiom's star and its colouring: both absent, or coloured. -/
theorem addressAxiomStar?_related (p : ProofStructure n) (e : Edge n) :
    (p.axiomStarWith? .t e = none ∧ p.addressAxiomStar? e = none) ∨
      ∃ s s', p.axiomStarWith? .t e = some s ∧ p.addressAxiomStar? e = some s' ∧
        p.StarAddressColoured s s' := by
  cases h₁ : p.address? e.1 with
  | none => exact Or.inl ⟨by simp [axiomStarWith?, h₁], by simp [addressAxiomStar?, h₁]⟩
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none =>
          exact Or.inl ⟨by simp [axiomStarWith?, h₁, h₂], by simp [addressAxiomStar?, h₁, h₂]⟩
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          exact Or.inr ⟨_, _, by simp [axiomStarWith?, h₁, h₂],
            by simp [addressAxiomStar?, h₁, h₂],
            starAddressColoured_binary (.address true e.1 c₁ π₁ h₁) (.address true e.2 c₂ π₂ h₂)⟩

theorem parTestStars_coloured (l : BinaryLink n) (right : Bool) :
    p.ListAddressColoured (parTestStars l right) (addressParTestStars l right) := by
  unfold parTestStars addressParTestStars
  cases right
  · exact .cons (starAddressColoured_binary (.position false _) (.position true _))
      (.cons (starAddressColoured_unary (.position false _)) .nil)
  · exact .cons (starAddressColoured_unary (.position false _))
      (.cons (starAddressColoured_binary (.position false _) (.position true _)) .nil)

/-- **The test coloured by address exists when the test does**, for a cut-free structure, and
the two are coloured star by star. -/
theorem addressTest?_of_test? (hcut : p.cuts = []) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ Φ', p.addressTest? choices = some Φ' ∧ p.AddressColoured Φ Φ' := by
  unfold test? at h
  unfold addressTest?
  split at h
  case isFalse => cases h
  case isTrue hlen =>
    rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)]
    rcases List.mapM_related (fun v => p.addressAtomTestStar?_related v) p.axiomEnds with
      ⟨hL, -⟩ | ⟨M, N, hM, hN, hMN⟩
    · rw [show (p.axioms.flatMap fun e => [e.1, e.2]) = p.axiomEnds from rfl, hL] at h
      cases h
    · rw [show (p.axioms.flatMap fun e => [e.1, e.2]) = p.axiomEnds from rfl, hM] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨_, by rw [hN]; rfl, ?_⟩
      rw [hcut, List.map_nil, List.append_nil]
      exact ListAddressColoured.append (ListAddressColoured.append (ListAddressColoured.append hMN
        (ListAddressColoured.map (fun l => starAddressColoured_ternary (.position false _)
          (.position false _) (.position true _)) p.tensors))
        (ListAddressColoured.flatMap (fun (lc : BinaryLink n × Bool) => parTestStars_coloured lc.1 lc.2) _))
        (ListAddressColoured.map (fun v => starAddressColoured_binary (.position false v) (.root v))
          p.conclusions)

/-- **The vehicle coloured by address exists when the vehicle does**, and the two are coloured
star by star. -/
theorem addressVehicle?_of_testVehicle? {Ψ : RawConstellation signature}
    (h : p.testVehicle? = some Ψ) : ∃ Ψ', p.addressVehicle? = some Ψ' ∧ p.AddressColoured Ψ Ψ' := by
  unfold testVehicle? vehicleWith? at h
  unfold addressVehicle?
  rcases List.mapM_related (fun e => p.addressAxiomStar?_related e) p.axioms with
    ⟨hL, -⟩ | ⟨M, N, hM, hN, hMN⟩
  · rw [hL] at h
    cases h
  · rw [hM] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨_, by rw [hN]; rfl, hMN⟩

/-- Disjoint unions of coloured constellations are coloured. -/
theorem AddressColoured.disjointUnion {Φ Φ' Ψ Ψ' : RawConstellation signature}
    (hΦ : p.AddressColoured Φ Φ') (hΨ : p.AddressColoured Ψ Ψ') :
    p.AddressColoured (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  intro k
  unfold RawConstellation.disjointUnion
  by_cases hk : k % 2 = 0
  · simp only [hk, ite_true]
    exact hΦ (k / 2)
  · simp only [hk, ite_false]
    exact hΨ (k / 2)

/-- **The union of the test and the vehicle, and of their colourings, are coloured star by
star**, for a cut-free structure. -/
theorem addressColoured_union (hcut : p.cuts = []) {choices : List Bool}
    {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.addressTest? choices = some Φ')
    (hΨ' : p.addressVehicle? = some Ψ') :
    p.AddressColoured Φ Φ' ∧ p.AddressColoured Ψ Ψ' ∧
      p.AddressColoured (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  obtain ⟨Φ₀, h₀, hΦ₀⟩ := addressTest?_of_test? hcut hΦ
  obtain ⟨Ψ₀, h₁, hΨ₀⟩ := addressVehicle?_of_testVehicle? hΨ
  rw [hΦ'] at h₀
  rw [hΨ'] at h₁
  cases h₀
  cases h₁
  exact ⟨hΦ₀, hΨ₀, hΦ₀.disjointUnion hΨ₀⟩

/-! ## Rays of coloured constellations -/

variable {R R' : RawConstellation signature}

/-- **In coloured constellations, the rays at the same position are coloured.** -/
theorem AddressColoured.ray (h : p.AddressColoured R R') {i : Nat} (r : IndexedRay R i)
    (r' : IndexedRay R' i) (hpos : r.index.val = r'.index.val) :
    p.RayAddressColoured r.value r'.value := by
  rcases h i with ⟨hR, -⟩ | ⟨s, s', hR, hR', m, f, f', rfl, rfl, hff⟩
  · exact absurd (hR.symm.trans r.found) (by simp)
  · obtain ⟨k, hk, hkv⟩ := IndexedRay.value_of_found r hR
    obtain ⟨k', hk', hkv'⟩ := IndexedRay.value_of_found r' hR'
    obtain rfl : k = k' := Fin.ext (by omega)
    rw [hk, hk']
    exact hff k

/-- **Every ray of the coloured constellation colours a ray.** -/
theorem AddressColoured.exists_left (h : p.AddressColoured R R') {i : Nat} (r' : IndexedRay R' i) :
    ∃ t, p.RayAddressColoured t r'.value := by
  rcases h i with ⟨-, hR'⟩ | ⟨s, s', -, hR', m, f, f', rfl, rfl, hff⟩
  · exact absurd (hR'.symm.trans r'.found) (by simp)
  · obtain ⟨k, hk, -⟩ := IndexedRay.value_of_found r' hR'
    exact ⟨f k, hk ▸ hff k⟩

/-- **The same occurrences, with the same number of rays.** -/
theorem AddressColoured.shape (h : p.AddressColoured R R') :
    ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst := by
  intro i
  rcases h i with ⟨hR, hR'⟩ | ⟨s, s', hR, hR', m, f, f', rfl, rfl, -⟩
  · rw [hR, hR']
  · rw [hR, hR']
    rfl

/-- **The same support.** -/
theorem AddressColoured.supportBelow_iff (h : p.AddressColoured R R') {N : Nat} :
    R.SupportBelow N ↔ R'.SupportBelow N := by
  have hs : ∀ i, (R i).isSome = (R' i).isSome := fun i => by
    rcases h i with ⟨hR, hR'⟩ | ⟨s, s', hR, hR', -⟩ <;> simp [hR, hR']
  exact ⟨fun hN i hi => hN i (by rw [hs]; exact hi), fun hN i hi => hN i (by rw [← hs]; exact hi)⟩

/-- A coloured ray that changes has its colour in `{±c} ∪ {±t}`. -/
theorem RayAddressColoured.selected_of_ne {r r' : Term signature} (h : p.RayAddressColoured r r')
    (hne : r ≠ r') : HasSelectedColour selectCT r := by
  cases h with
  | address b v c π _ => exact Or.inl (Or.inr rfl)
  | position b w => exact Or.inl (Or.inl rfl)
  | root w => exact absurd rfl hne

/-- **A coloured ray is objective.** -/
theorem RayAddressColoured.objective {r r' : Term signature} (h : p.RayAddressColoured r r') :
    ObjectiveRay r' := by
  cases h with
  | address b v c π _ =>
      exact Or.inr ⟨b, _, addressColour_colourable _, fun _ => _, rfl,
        fun _ => plainTerm_located c (plainTerm_pathTerm π)⟩
  | position b w =>
      exact Or.inr ⟨b, _, positionColour_colourable _, fun _ => _, rfl,
        fun _ => plainTerm_located w plainTerm_gX⟩
  | root w => exact Or.inl (plainTerm_located w plainTerm_X)

/-- **The coloured constellation is objective.** -/
theorem AddressColoured.objective (h : p.AddressColoured R R') : R'.Objective := fun r' =>
  let ⟨_, ht⟩ := h.exists_left r'
  ht.objective

/-! ## The same links -/

/-- **Coloured rays are linked exactly when the originals are**, for `{±c} ∪ {±t}` on the
originals and the address colours on the coloured rays, in a well-formed structure. Two linked
`t`-rays are at comparable addresses with one conclusion, so one atom's
(`address?_comparable`); two linked `c`-rays are at one position (`eq_of_located_unify`). -/
theorem RayAddressColoured.dual_iff (hwf : p.WellFormed = true) {r r' s s' : Term signature}
    (hr : p.RayAddressColoured r r') (hs : p.RayAddressColoured s s') :
    Dual selectCT r s ↔ Dual selectAddress r' s' := by
  have hroot : ∀ {A : Bool → Nat → Prop} {t : Term signature} (w : Fin n),
      ¬ Dual A (located w X) t ∧ ¬ Dual A t (located w X) := fun w =>
    ⟨fun h => PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X) h.1,
      fun h => PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X) h.2.1⟩
  cases hr with
  | root w => exact ⟨fun h => absurd h (hroot w).1, fun h => absurd h (hroot w).1⟩
  | address b v c π hv =>
      cases hs with
      | root w => exact ⟨fun h => absurd h (hroot w).2, fun h => absurd h (hroot w).2⟩
      | address b' v' c' π' hv' =>
          exact dual_colouredBy_recolour_iff (plainTerm_located c (plainTerm_pathTerm π))
            (plainTerm_located c' (plainTerm_pathTerm π')) (Or.inr rfl) (Or.inr rfl) ⟨_, rfl⟩
            ⟨_, rfl⟩
            (fun hb _ hθ => by
              have hd : Dual selectCT (colouredWith .t b (located c (pathTerm π)))
                  (colouredWith .t b' (located c' (pathTerm π'))) :=
                (dual_colouredBy_iff (plainTerm_located c (plainTerm_pathTerm π))
                  (plainTerm_located c' (plainTerm_pathTerm π'))).mpr
                  ⟨Or.inr rfl, Or.inr rfl, hb, rfl, hθ⟩
              obtain ⟨-, rfl, hcmp⟩ := dual_t_cases hd
              obtain ⟨rfl, rfl⟩ := address?_comparable hwf hv hv' hcmp
              rfl)
            (fun _ _ _ => rfl)
      | position b' w =>
          exact dual_colouredBy_recolour_iff (plainTerm_located c (plainTerm_pathTerm π))
            (plainTerm_located w plainTerm_gX) (Or.inr rfl) (Or.inl rfl) ⟨_, rfl⟩ ⟨_, rfl⟩
            (fun _ h _ => absurd h (by decide))
            (fun _ h _ => absurd h (addressColour_ne_positionColour _ _))
  | position b w =>
      cases hs with
      | root w' => exact ⟨fun h => absurd h (hroot w').2, fun h => absurd h (hroot w').2⟩
      | address b' v' c' π' hv' =>
          exact dual_colouredBy_recolour_iff (plainTerm_located w plainTerm_gX)
            (plainTerm_located c' (plainTerm_pathTerm π')) (Or.inl rfl) (Or.inr rfl) ⟨_, rfl⟩
            ⟨_, rfl⟩
            (fun _ h _ => absurd h (by decide))
            (fun _ h _ => absurd h.symm (addressColour_ne_positionColour _ _))
      | position b' w' =>
          exact dual_colouredBy_recolour_iff (plainTerm_located w plainTerm_gX)
            (plainTerm_located w' plainTerm_gX) (Or.inl rfl) (Or.inl rfl) ⟨_, rfl⟩ ⟨_, rfl⟩
            (fun _ _ ⟨θ, hθ⟩ => by
              obtain rfl := eq_of_located_unify hθ
              rfl)
            (fun _ _ _ => rfl)

/-- **Coloured links keep their solutions**: the two rays of a link get one new colour at their
heads (`SameLinkSolutions.rename_head`). -/
theorem RayAddressColoured.solutions (hwf : p.WellFormed = true) {r r' s s' : Term signature}
    (hr : p.RayAddressColoured r r') (hs : p.RayAddressColoured s s') (hd : Dual selectCT r s) :
    SameLinkSolutions r s r' s' := by
  cases hr with
  | root w => exact absurd hd.1 (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
  | address b v c π hv =>
      cases hs with
      | root w =>
          exact absurd hd.2.1 (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
      | address b' v' c' π' hv' =>
          obtain ⟨-, rfl, hcmp⟩ := dual_t_cases hd
          obtain ⟨rfl, rfl⟩ := address?_comparable hwf hv hv' hcmp
          exact sameLinkSolutions_colouredBy (Colour.colourable .t) (addressColour_colourable _)
            b b' _ _
      | position b' w => exact absurd (colouredWith_dual hd).2 (by decide)
  | position b w =>
      cases hs with
      | root w' =>
          exact absurd hd.2.1 (PlainTerm.not_hasSelectedColour (plainTerm_located w' plainTerm_X))
      | address b' v' c' π' hv' => exact absurd (colouredWith_dual hd).2 (by decide)
      | position b' w' =>
          obtain ⟨-, -, -, -, θ, hθ⟩ := (dual_colouredBy_iff (plainTerm_located w plainTerm_gX)
            (plainTerm_located w' plainTerm_gX)).mp hd
          obtain rfl := eq_of_located_unify hθ
          exact sameLinkSolutions_colouredBy (Colour.colourable .c) (positionColour_colourable _)
            b b' _ _

/-- **Coloured constellations correspond link for link**, for `{±c} ∪ {±t}` and the address
colours, in a well-formed structure. -/
theorem AddressColoured.linkCorrespondence (hwf : p.WellFormed = true)
    (h : p.AddressColoured R R') : R.LinkCorrespondence R' selectCT selectAddress where
  shape := h.shape
  dual_iff r s r' s' hr hs := (h.ray r r' hr).dual_iff hwf (h.ray s s' hs)
  solutions r s r' s' hr hs hd := (h.ray r r' hr).solutions hwf (h.ray s s' hs) hd

/-- **The colouring by address is a recolouring** (#205) of the union of the test and the
vehicle, for `{±c} ∪ {±t}` on the original and the address colours on the coloured union, in a
well-formed cut-free structure. A ray that changes has a colour, and every coloured ray of the
union has a partner (`test_vehicle_uniquePartners`). -/
theorem recolouring_addressColoured (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ Φ' Ψ' : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hΦ' : p.addressTest? choices = some Φ') (hΨ' : p.addressVehicle? = some Ψ') :
    (Φ.disjointUnion Ψ).Recolouring (Φ'.disjointUnion Ψ') selectCT selectAddress where
  toLinkCorrespondence := (addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.2.linkCorrespondence hwf
  linkable_of_ne r r' hpos hne := by
    have hsel := ((addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.2.ray r r' hpos).selected_of_ne hne
    obtain ⟨j, s, hd, -⟩ := test_vehicle_uniquePartners hwf hcut hΦ hΨ r hsel
    exact ⟨j, s, hd⟩

/-! ## The observations transported -/

section Observations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
  {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
  (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.addressTest? choices = some Φ')
  (hΨ' : p.addressVehicle? = some Ψ')
include hwf hcut hΦ hΨ hΦ' hΨ'

/-- **The executions agree**: the coloured union executes, with every address colour selected, to
an equivalent presentation of the execution of the original union for `{±c} ∪ {±t}`,
multiplicities included. -/
noncomputable def executionRaw_addressColoured :
    (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU (Φ'.disjointUnion Ψ') selectAddress) :=
  rayInjectiveExecutionRaw_recolour hMGU (recolouring_addressColoured hwf hcut hΦ hΨ hΦ' hΨ')

/-- **And they have the same set of entries.** -/
theorem executionEntries_addressColoured :
    rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ'.disjointUnion Ψ') selectAddress :=
  rayInjectiveExecutionEntries_recolour hMGU (recolouring_addressColoured hwf hcut hΦ hΨ hΦ' hΨ')

/-- **Finitely many classes, in one exactly when in the other.** -/
theorem finiteClasses_addressColoured_iff :
    (Φ.disjointUnion Ψ).FiniteClasses selectCT ↔
      (Φ'.disjointUnion Ψ').FiniteClasses selectAddress :=
  have h := (recolouring_addressColoured hwf hcut hΦ hΨ hΦ' hΨ').toLinkCorrespondence
  ⟨h.finiteClasses, h.symm.finiteClasses⟩

/-- **One class, in one exactly when in the other.** -/
theorem singleClass_addressColoured_iff :
    (Φ.disjointUnion Ψ).SingleClass selectCT ↔ (Φ'.disjointUnion Ψ').SingleClass selectAddress :=
  have h := (recolouring_addressColoured hwf hcut hΦ hΨ hΦ' hΨ').toLinkCorrespondence
  ⟨h.singleClass, h.symm.singleClass⟩

/-- **`⊥^fin` on sets of entries is kept.** -/
theorem orthogonalFin_addressColoured_iff :
    OrthogonalFin hMGU selectCT Φ Ψ ↔ OrthogonalFin hMGU selectAddress Φ' Ψ' := by
  unfold OrthogonalFin
  rw [executionEntries_addressColoured hMGU hwf hcut hΦ hΨ hΦ' hΨ']

/-- **`⊥^1` on sets of entries is kept.** -/
theorem orthogonalOne_addressColoured_iff :
    OrthogonalOne hMGU selectCT Φ Ψ ↔ OrthogonalOne hMGU selectAddress Φ' Ψ' := by
  unfold OrthogonalOne
  rw [executionEntries_addressColoured hMGU hwf hcut hΦ hΨ hΦ' hΨ']

end Observations

/-! ## The roots are unchanged -/

/-- **A coloured ray is coloured exactly when the original is**, and an uncoloured one is
unchanged. -/
theorem RayAddressColoured.hasColour {r r' : Term signature} (h : p.RayAddressColoured r r') :
    r.hasColour = r'.hasColour ∧ (r.hasColour = false → r = r') := by
  cases h with
  | address => exact ⟨rfl, fun h => absurd h (by show ¬ (true = false); decide)⟩
  | position => exact ⟨rfl, fun h => absurd h (by show ¬ (true = false); decide)⟩
  | root => exact ⟨rfl, fun _ => rfl⟩

/-- The uncoloured rays of a star coloured ray by ray are those of the original. -/
theorem filter_starRays_addressColoured :
    ∀ {m : Nat} {f f' : Fin m → Term signature}, (∀ k, p.RayAddressColoured (f k) (f' k)) →
      (starRays m f).filter (fun t => !t.hasColour) = (starRays m f').filter (fun t => !t.hasColour)
  | 0, _, _, _ => rfl
  | m + 1, f, f', hff => by
      show (f 0 :: starRays m (fun i => f i.succ)).filter _ =
        (f' 0 :: starRays m (fun i => f' i.succ)).filter _
      have ih := filter_starRays_addressColoured (f := fun i => f i.succ)
        (f' := fun i => f' i.succ) (fun k => hff k.succ)
      obtain ⟨hc, heq⟩ := (hff 0).hasColour
      rw [List.filter_cons, List.filter_cons, ih, ← hc]
      cases h0 : (f 0).hasColour
      · rw [heq h0]
      · rfl

/-- **The uncoloured rays are unchanged.** -/
theorem AddressColoured.rootRays_eq (h : p.AddressColoured R R') (N : Nat) :
    R.rootRays N = R'.rootRays N := by
  unfold RawConstellation.rootRays
  congr 1
  funext i
  rcases h i with ⟨h1, h2⟩ | ⟨s, s', h1, h2, m, f, f', rfl, rfl, hff⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact filter_starRays_addressColoured hff

/-- **So the star of uncoloured rays is unchanged.** -/
theorem AddressColoured.roots_eq (h : p.AddressColoured R R') (N : Nat) :
    R.roots N = R'.roots N := by
  unfold RawConstellation.roots
  rw [h.rootRays_eq N]

section Roots

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
  {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
  (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.addressTest? choices = some Φ')
  (hΨ' : p.addressVehicle? = some Ψ')
include hwf hcut hΦ hΨ hΦ' hΨ'

/-- **`⊥^R` on sets of entries is kept**: the entries are the same, and so is `Roots`. -/
theorem orthogonalRoots_addressColoured_iff :
    OrthogonalRoots hMGU selectCT Φ Ψ ↔ OrthogonalRoots hMGU selectAddress Φ' Ψ' := by
  have h := (addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.2
  unfold OrthogonalRoots
  rw [executionEntries_addressColoured hMGU hwf hcut hΦ hΨ hΦ' hΨ']
  constructor
  · rintro ⟨N, hN, hE⟩
    exact ⟨N, h.supportBelow_iff.mp hN, fun s => by rw [hE s, h.roots_eq N]⟩
  · rintro ⟨N, hN, hE⟩
    exact ⟨N, h.supportBelow_iff.mpr hN, fun s => by rw [hE s, h.roots_eq N]⟩

/-- **`⊥^R` counting classes is kept**: classes correspond, with the same entries
(`rayInjectiveExecution_recolourClass`), and `Roots` is the same. -/
theorem orthogonalRootsClasses_addressColoured_iff :
    OrthogonalRootsClasses hMGU selectCT Φ Ψ ↔ OrthogonalRootsClasses hMGU selectAddress Φ' Ψ' := by
  have h := (addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.2
  have hrec := recolouring_addressColoured hwf hcut hΦ hΨ hΦ' hΨ'
  let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection hrec.toLinkCorrespondence
  constructor
  · rintro ⟨N, hN, d, hd, he⟩
    refine ⟨N, h.supportBelow_iff.mp hN, b.forward d, fun d' => ?_, ?_⟩
    · rw [← b.rightInv d', hd (b.backward d')]
    · rw [← h.roots_eq N, ← he]
      exact rayInjectiveExecution_recolourClass hMGU hrec d
  · rintro ⟨N, hN, d, hd, he⟩
    refine ⟨N, h.supportBelow_iff.mpr hN, b.backward d, fun d' => ?_, ?_⟩
    · rw [← b.leftInv d', hd (b.forward d')]
    · rw [h.roots_eq N, ← he]
      exact rayInjectiveExecution_recolourClass hMGU hrec.symm d

end Roots

/-! ## Locations from addresses -/

end ProofStructure

/-- **A location of a test and its vehicle**: the address of an atom, or a position, where the
`c`-rays are. -/
inductive AddressSite (n : Nat) where
  | address (v : Fin n)
  | position (v : Fin n)

/-- **The colour of a location**: `t_v` at the address of the atom `v`, `c_w` at the position
`w`. -/
def AddressSite.colour : AddressSite n → Nat
  | .address v => addressColour v.val
  | .position w => positionColour w.val

/-- **Distinct locations have distinct colours.** -/
theorem AddressSite.colour_injective {ℓ ℓ' : AddressSite n} (h : ℓ.colour = ℓ'.colour) :
    ℓ = ℓ' := by
  cases ℓ with
  | address v =>
      cases ℓ' with
      | address v' => rw [Fin.ext (addressColour_injective h)]
      | position w' => exact absurd h (addressColour_ne_positionColour _ _)
  | position w =>
      cases ℓ' with
      | address v' => exact absurd h.symm (addressColour_ne_positionColour _ _)
      | position w' => rw [Fin.ext (positionColour_injective h)]

namespace ProofStructure

variable {p : ProofStructure n}

/-- **The argument of a location's pattern**: the address `p_c(π·X)` of the atom `v`, when it has
one (`p_v(X)` otherwise, a pattern that no ray uses), or `p_w(g·X)` at the position `w`. -/
def siteTerm (p : ProofStructure n) : AddressSite n → Term signature
  | .address v =>
      match p.address? v with
      | some (c, π) => located c (pathTerm π)
      | none => located v X
  | .position w => located w gX

/-- **The pattern of a location**: its argument under its colour's symbol, which colour erasure
keeps. -/
def sitePattern (p : ProofStructure n) (ℓ : AddressSite n) : Term signature :=
  .app (.plain ℓ.colour) (fun _ => p.siteTerm ℓ)

theorem onlyX_siteTerm (p : ProofStructure n) (ℓ : AddressSite n) : OnlyX (p.siteTerm ℓ) := by
  cases ℓ with
  | address v =>
      show OnlyX (match p.address? v with
        | some (c, π) => located c (pathTerm π)
        | none => located v X)
      cases p.address? v with
      | none => exact onlyX_located _ onlyX_X
      | some cπ => exact onlyX_located _ (onlyX_pathTerm _)
  | position w => exact onlyX_located _ onlyX_gX

/-- **The system of locations of a structure's addresses** (#290's `Locations`): a location for
each atom, with the pattern `t_v(p_c(π·X))` for its address `(c, π)`, and for each position `w`,
with the pattern `c_w(p_w(g·X))`. Each pattern has the one variable `X`; distinct locations'
patterns have distinct heads, so no common instance. -/
def addressLocations (p : ProofStructure n) : Locations signature (AddressSite n) where
  pattern := p.sitePattern
  pattern_hasVar_eq ℓ x y hx hy := by
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    rw [p.onlyX_siteTerm ℓ x hx, p.onlyX_siteTerm ℓ y hy]
  pattern_apart hne θ θ' h := hne (AddressSite.colour_injective (congrArg headSymbol h))

/-- **A ray at a location with a colour name has the location's colour.** -/
theorem colour_of_at {ℓ : AddressSite n} {r : Term signature} {f : Nat}
    (hr : p.addressLocations.At ℓ r) (hf : r.colourName = some f) : f = ℓ.colour := by
  obtain ⟨π, hπ⟩ := hr
  match r, hf, hπ with
  | .app (.colour _ g _) _, hf, hπ =>
      obtain rfl : g = f := Option.some.inj hf
      exact congrArg headSymbol hπ

/-- **The locations are colour-separated** (#292's `Locations.ColourSeparated`): each has its
own colour. -/
theorem addressLocations_colourSeparated (p : ProofStructure n) :
    p.addressLocations.ColourSeparated := fun hr hr' hf hf' =>
  AddressSite.colour_injective ((colour_of_at hr hf).symm.trans (colour_of_at hr' hf'))

/-- **A coloured ray with an address colour is at its location.** -/
theorem RayAddressColoured.at {r r' : Term signature} (h : p.RayAddressColoured r r')
    (hsel : HasSelectedColour selectAddress r') : ∃ ℓ, p.addressLocations.At ℓ r' := by
  cases h with
  | address b v c π hv =>
      refine ⟨.address v, VariablePermutation.identity, ?_⟩
      show Term.app (.plain (addressColour v.val))
          (fun _ => Term.underlying (located c (pathTerm π))) =
        Term.rename id (p.sitePattern (.address v))
      rw [Term.rename_id, PlainTerm.underlying_eq (plainTerm_located c (plainTerm_pathTerm π))]
      show _ = Term.app (.plain (addressColour v.val)) (fun _ =>
        match p.address? v with
        | some (c, π) => located c (pathTerm π)
        | none => located v X)
      rw [hv]
  | position b w =>
      refine ⟨.position w, VariablePermutation.identity, ?_⟩
      show Term.app (.plain (positionColour w.val)) (fun _ => Term.underlying (located w gX)) =
        Term.rename id (p.sitePattern (.position w))
      rw [Term.rename_id, PlainTerm.underlying_eq (plainTerm_located w plainTerm_gX)]
      rfl
  | root w => exact absurd hsel (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))

/-- **A coloured constellation is located at every location.** -/
theorem AddressColoured.locatedAt {R R' : RawConstellation signature} (h : p.AddressColoured R R') :
    p.addressLocations.LocatedAt (fun _ => True) selectAddress R' := fun r' hr' =>
  let ⟨_, ht⟩ := h.exists_left r'
  let ⟨ℓ, hℓ⟩ := ht.at hr'
  ⟨ℓ, trivial, hℓ⟩

/-! ## The coloured test and vehicle in #292's universes -/

section Linear

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
  {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
  (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.addressTest? choices = some Φ')
  (hΨ' : p.addressVehicle? = some Ψ')
include hcut hΦ hΨ hΦ' hΨ'

/-- **The coloured test and vehicle are located**, at every location. -/
theorem addressColoured_locatedAt :
    p.addressLocations.LocatedAt (fun _ => True) selectAddress (Φ'.disjointUnion Ψ') :=
  (addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.2.locatedAt

include hwf

/-- **Each ray of the coloured test and vehicle has at most one partner**, as the original's has
exactly one (`test_vehicle_uniquePartners`). -/
theorem addressColoured_atMostOnePartner :
    (Φ'.disjointUnion Ψ').AtMostOnePartner selectAddress :=
  (recolouring_addressColoured hwf hcut hΦ hΨ hΦ' hΨ').toLinkCorrespondence.atMostOnePartner
    (RawConstellation.UniquePartners.atMostOnePartner (test_vehicle_uniquePartners hwf hcut hΦ hΨ))

/-- **The coloured test and vehicle are a colour-separated linear pair** (#292's
`Locations.LinearPair`), for the address colours, in a well-formed cut-free structure. -/
theorem addressColoured_linearPair :
    p.addressLocations.LinearPair selectAddress (fun _ => True) Φ' Ψ' where
  opClosed := selectAddress_opClosed
  separated := p.addressLocations_colourSeparated
  objective_left := (addressColoured_union hcut hΦ hΨ hΦ' hΨ').1.objective
  objective_right := (addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.1.objective
  support :=
    let ⟨N, hN⟩ := test_vehicle_supportBelow hΦ hΨ
    ⟨N, (addressColoured_union hcut hΦ hΨ hΦ' hΨ').2.2.supportBelow_iff.mp hN⟩
  linear := addressColoured_atMostOnePartner hwf hcut hΦ hΨ hΦ' hΨ'
  located := addressColoured_locatedAt hcut hΦ hΨ hΦ' hΨ'

/-- **When the switching graph is a forest, the coloured union lies in #292's linear located
universe `𝒰_L`**, for every location: the original union has finitely many classes
(`test_vehicle_forest_iff_finiteClasses_withCuts`), and so has the coloured one. This holds for
every switching of an MLL+MIX-correct structure. -/
theorem addressColoured_linearAt (hforest : (p.switching choices).forest = true) :
    p.addressLocations.LinearAt selectAddress (fun _ => True) (Φ'.disjointUnion Ψ') :=
  have hpair := addressColoured_linearPair hwf hcut hΦ hΨ hΦ' hΨ'
  ⟨⟨hpair.support, hpair.linear,
      (finiteClasses_addressColoured_iff hwf hcut hΦ hΨ hΦ' hΨ').mp
        ((test_vehicle_forest_iff_finiteClasses_withCuts hwf hΦ hΨ).mp hforest)⟩,
    hpair.located⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **#292's invariance on the coloured pair, brought back, on sets of entries**: executing the
coloured test first, then with the coloured vehicle, gives the entries of the original union, for
`{±c} ∪ {±t}`. -/
theorem addressColoured_entries_eq :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ' selectAddress).disjointUnion Ψ') selectAddress =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT :=
  ((addressColoured_linearPair hwf hcut hΦ hΨ hΦ' hΨ').entries_eq hMGU).trans
    (executionEntries_addressColoured hMGU hwf hcut hΦ hΨ hΦ' hΨ').symm

/-- **And those of executing the original test first**, by #204's instance of Lemma 5.2 for tests
(`test_vehicle_entries_withCuts`). -/
theorem addressColoured_entries_eq_testFirst :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ' selectAddress).disjointUnion Ψ') selectAddress =
      rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT :=
  (addressColoured_entries_eq hwf hcut hΦ hΨ hΦ' hΨ' hMGU).trans
    (test_vehicle_entries_withCuts hMGU hwf hΦ hΨ).symm

/-- **#292's invariance on the coloured pair, brought back, counting classes**: when the switching
graph is a forest, executing the coloured test first, then with the coloured vehicle, gives an
equivalent presentation of the execution of the original union, multiplicities included. -/
theorem addressColoured_execution_presentationEquivalent
    (hforest : (p.switching choices).forest = true) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ' selectAddress).disjointUnion Ψ')
        selectAddress).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) := by
  obtain ⟨e⟩ := (addressColoured_linearPair hwf hcut hΦ hΨ hΦ' hΨ').execution_presentationEquivalent
    hMGU (addressColoured_linearAt hwf hcut hΦ hΨ hΦ' hΨ' hforest).1.2.2
  exact ⟨e.trans (executionRaw_addressColoured hMGU hwf hcut hΦ hΨ hΦ' hΨ').symm⟩

end Linear

end ProofStructure

/-! ## With cuts -/

/-- **A ray `±f.p_u(X)` linked to a ray `±g.p_u(g·X)` rules out every system of locations**,
whatever the colours `f` and `g`: their colour-erased terms are not variants. This is the link of a
cut star's ray to the test's ray above the cut's premise (`dual_X_c`), and any recolouring keeps
it, with its arguments. -/
theorem not_locatedAt_of_cutRay {Loc : Type} {Λ : Locations signature Loc} {L : Loc → Prop}
    {S : Bool → Nat → Prop} {Φ : RawConstellation signature} {i j : Nat} (r : IndexedRay Φ i)
    (s : IndexedRay Φ j) {f g : Nat} {hf : signature.colourable f} {hg : signature.colourable g}
    {b b' : Bool} {u : Fin n} (hr : r.value = colouredBy f hf b (located u X))
    (hs : s.value = colouredBy g hg b' (located u gX)) (hd : Dual S r.value s.value) :
    ¬ Λ.LocatedAt L S Φ := by
  refine Locations.not_locatedAt_of_dual r s hd fun π h => ?_
  rw [hr, hs] at h
  have e₁ : Term.underlying (colouredBy g hg b' (located u gX)) =
      .app (.plain g) (fun _ => located u gX) := by
    show Term.app (.plain g) (fun _ => Term.underlying (located u gX)) = _
    rw [PlainTerm.underlying_eq (plainTerm_located u plainTerm_gX)]
  have e₂ : Term.underlying (colouredBy f hf b (located u X)) =
      .app (.plain f) (fun _ => located u X) := by
    show Term.app (.plain f) (fun _ => Term.underlying (located u X)) = _
    rw [PlainTerm.underlying_eq (plainTerm_located u plainTerm_X)]
  rw [e₁, e₂] at h
  change Term.app (.plain g) (fun _ => located u gX) =
    Term.app (.plain f) (fun _ => located u (.var (π.forward 0))) at h
  injection h with hh ha
  injection hh with hgf
  subst hgf
  have h₀ := congrFun (eq_of_heq ha) ⟨0, by
    show 0 < signature.arity g
    rw [arity_of_colourable hg]
    exact Nat.one_pos⟩
  exact gX_ne_var _ (located_injective h₀).2

/-- **So the test's link at a cut is located for no system**: `−c.p_u(X)` and `+c.p_u(g·X)` are
linked for `{±c}` (`dual_X_c`), and any constellation with both is located nowhere for a selection
with `c`. -/
theorem not_locatedAt_of_cut {Loc : Type} {Λ : Locations signature Loc} {L : Loc → Prop}
    {S : Bool → Nat → Prop} (hS : ∀ b, S b Colour.c.symbol) {Φ : RawConstellation signature}
    {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j) {u : Fin n}
    (hr : r.value = coloured false (located u X)) (hs : s.value = coloured true (located u gX)) :
    ¬ Λ.LocatedAt L S Φ := by
  have hd : Dual S r.value s.value := by
    rw [hr, hs]
    exact ⟨Or.inl (hS false), Or.inl (hS true), (dual_X_c u).2.2⟩
  exact not_locatedAt_of_cutRay r s hr hs hd

end TranscendentalSyntax.MLL
