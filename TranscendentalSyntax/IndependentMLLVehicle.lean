import TranscendentalSyntax.IndependentMLLAddressRank

/-!
# Computational vehicle of an independent MLL proof structure

Track C2: a source-shaped, occurrence-indexed intermediate translation of
Eng--Seiller 2022 Definition 4.17.

The vehicle consists of a positive-coloured binary star for every axiom
link, with rays carrying the endpoint atoms' cut-free addresses.
The cut component consists of a negative-coloured binary star for every
cut link, using the two endpoint locations at path variable X.

This layer does NOT assert that these intermediate rays are terms of the
selected SourceStellar grammar, that the induced constellation is
executable, or any part of Theorems 4.18--4.19. Those are independent
translation/correctness obligations. Axioms and cuts remain indexed
*lists*: identical values do not collapse distinct link occurrences.
-/

namespace TranscendentalSyntax.IndependentMLL

variable {n : Nat}

/-- The single interaction family used for the source's computational
constellation: +c for vehicle rays, -c for cuts. -/
inductive ComputationalPolarity where
  | positive
  | negative
  deriving DecidableEq, Repr

/-- Binary source-shaped star. The polarity is shared by both rays. -/
structure ComputationalStar (n : Nat) where
  polarity : ComputationalPolarity
  first : LocatedPathTerm n
  second : LocatedPathTerm n
  deriving DecidableEq, Repr

namespace ProofStructure

/-- The unique source-shaped star for one axiom occurrence, when both
endpoint atoms have computed cut-free addresses. -/
def axiomStar? (p : ProofStructure n) (edge : Edge n) :
    Option (ComputationalStar n) := do
  let a ← p.atomAddress? edge.1
  let b ← p.atomAddress? edge.2
  pure { polarity := .positive
         first := a.encode
         second := b.encode }

/-- Occurrence-preserving vehicle. An unresolved atom address makes
the translation explicitly partial; it is not silently discarded. -/
def axiomVehicle? (p : ProofStructure n) :
    Option (List (ComputationalStar n)) :=
  let p0 := p.withoutCuts
  p0.axioms.mapM (p0.axiomStar?)

/-- Select a successful check for an actual occurrence of an axiom
link, not merely for a formula label with the same value. -/
private theorem axiom_all_member {α : Type} (xs : List α)
    (test : α → Bool) (x : α)
    (hx : x ∈ xs) (hall : xs.all test = true) :
    test x = true := by
  induction xs with
  | nil =>
      simp at hx
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.mem_cons] at hx
      rcases hx with heq | htail
      · subst x
        exact hall.1
      · exact ih htail hall.2

/-- Linear negation preserves atomicity. -/
private theorem isAtom_dual (f : Formula) :
    f.dual.isAtom = f.isAtom := by
  cases f <;> rfl

/-- Both endpoints of every well-formed axiom occurrence admit source
addresses. The proof uses the independent label check and the
index-independent address-totality theorem. -/
theorem axiomStar_exists_of_wellFormed
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (e : Edge n) (he : e ∈ p.axioms) :
    ∃ star, p.axiomStar? e = some star := by
  have hall : p.axioms.all (fun a =>
      decide (a.1 ∈ p.live ∧ a.2 ∈ p.live ∧
        (p.label a.1).isAtom = true ∧
        p.label a.2 = (p.label a.1).dual)) = true := by
    simp only [WellFormed, wellFormedB, Bool.and_eq_true] at hWF
    simp_all only
  have hprops := decide_eq_true_eq.mp
    (axiom_all_member p.axioms _ e he hall)
  have hl : e.1 ∈ p.live := hprops.1
  have hr : e.2 ∈ p.live := hprops.2.1
  have hatom : (p.label e.1).isAtom = true := hprops.2.2.1
  have hdual : p.label e.2 = (p.label e.1).dual := hprops.2.2.2
  have hatom' : (p.label e.2).isAtom = true := by
    rw [hdual, isAtom_dual]
    exact hatom
  obtain ⟨a, ha⟩ :=
    p.atomAddress_exists_of_wellFormed hWF e.1 hl hatom
  obtain ⟨b, hb⟩ :=
    p.atomAddress_exists_of_wellFormed hWF e.2 hr hatom'
  exact ⟨{ polarity := .positive
           first := a.encode
           second := b.encode }, by simp [axiomStar?, ha, hb]⟩

/-- The Lean core List.mapM implementation uses a tail-recursive
loop with a reversed accumulator. Totality is independent of the
accumulator value; no axiom occurrence can be discarded. -/
private theorem mapM_loop_some_of_each {α β : Type}
    (xs : List α) (f : α → Option β)
    (h : ∀ x, x ∈ xs → ∃ y, f x = some y) :
    ∀ acc : List β, ∃ ys, List.mapM.loop f xs acc = some ys := by
  induction xs with
  | nil =>
      intro acc
      exact ⟨acc.reverse, rfl⟩
  | cons x xs ih =>
      intro acc
      obtain ⟨y, hy⟩ := h x (by simp)
      obtain ⟨ys, hys⟩ := ih (by
        intro z hz
        exact h z (by simp [hz])) (y :: acc)
      exact ⟨ys, by simp [List.mapM.loop, hy, hys]⟩

private theorem mapM_some_of_each {α β : Type}
    (xs : List α) (f : α → Option β)
    (h : ∀ x, x ∈ xs → ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys := by
  simpa only [List.mapM] using
    (mapM_loop_some_of_each xs f h [])

/-- All axiom occurrences translate successfully for independently
well-formed MLL proof structures. No switching correctness,
topological occurrence ordering or stellar execution is assumed. -/
theorem axiomVehicle_exists_of_wellFormed
    (p : ProofStructure n) (hWF : p.WellFormed = true) :
    ∃ stars, p.axiomVehicle? = some stars := by
  have h : ∀ e, e ∈ p.axioms →
      ∃ star, p.withoutCuts.axiomStar? e = some star := by
    intro e he
    obtain ⟨star, hs⟩ := p.axiomStar_exists_of_wellFormed hWF e he
    have hcut : p.withoutCuts.axiomStar? e = p.axiomStar? e := by
      rfl
    exact ⟨star, hcut.trans hs⟩
  obtain ⟨stars, hstars⟩ :=
    mapM_some_of_each p.axioms (p.withoutCuts.axiomStar?) h
  exact ⟨stars, by simpa only [axiomVehicle?, withoutCuts] using hstars⟩

/-- Every successful mapM execution retains the number of input
link occurrences, even when distinct link occurrences have equal
formula or ray values. -/
private theorem mapM_loop_length {α β : Type}
    (xs : List α) (f : α → Option β) :
    ∀ (acc out : List β),
      List.mapM.loop f xs acc = some out →
      out.length = xs.length + acc.length := by
  induction xs with
  | nil =>
      intro acc out h
      simp [List.mapM.loop] at h
      subst out
      simp
  | cons x xs ih =>
      intro acc out h
      cases hf : f x with
      | none =>
          simp [List.mapM.loop, hf] at h
      | some y =>
          have htail :
              List.mapM.loop f xs (y :: acc) = some out := by
            simpa [List.mapM.loop, hf] using h
          have hlen := ih (y :: acc) out htail
          simp only [List.length_cons] at hlen ⊢
          omega

/-- Success of axiom-vehicle translation preserves axiom-occurrence
multiplicity, as indexed positions in the resulting list. -/
theorem axiomVehicle_length
    (p : ProofStructure n) (stars : List (ComputationalStar n))
    (h : p.axiomVehicle? = some stars) :
    stars.length = p.axioms.length := by
  have hloop :
      List.mapM.loop (p.withoutCuts.axiomStar?) p.withoutCuts.axioms [] =
        some stars := by
    simpa [axiomVehicle?, List.mapM] using h
  have hlen :=
    mapM_loop_length p.withoutCuts.axioms
      (p.withoutCuts.axiomStar?) [] stars hloop
  simpa only [withoutCuts] using hlen

/-- One -c star per cut occurrence, with bare location terms p_v(X). -/
def cutVehicle (p : ProofStructure n) :
    List (ComputationalStar n) :=
  p.cuts.map (fun edge =>
    { polarity := .negative
      first := ⟨edge.1, .root⟩
      second := ⟨edge.2, .root⟩ })

/-- A concrete symbolic version of Φ_comp = +c.Φ_ax ⊎ -c.Φ_cut
(ES2022 Definition 4.17). Stars remain indexed by their list
positions; this is not yet stellar execution. -/
def computationalContent? (p : ProofStructure n) :
    Option (List (ComputationalStar n)) := do
  let axiomStars ← p.axiomVehicle?
  pure (axiomStars ++ p.cutVehicle)

/-- Totality and precise star-count conservation of the complete
symbolic computational constellation. This is a source-shaped,
occurrence-indexed construction, not an execution simulation. -/
theorem computationalContent_complete_of_wellFormed
    (p : ProofStructure n) (hWF : p.WellFormed = true) :
    ∃ stars, p.computationalContent? = some stars ∧
      stars.length = p.axioms.length + p.cuts.length := by
  obtain ⟨ax, hax⟩ := p.axiomVehicle_exists_of_wellFormed hWF
  refine ⟨ax ++ p.cutVehicle, ?_, ?_⟩
  · simp [computationalContent?, hax]
  · have hlen := p.axiomVehicle_length ax hax
    simp [cutVehicle, hlen]

/-- The axiom vehicle does not change merely by adding/removing cut
links: its addresses are computed in the cut-free structure. -/
theorem axiomVehicle_ignoresCuts (p : ProofStructure n)
    (newCuts : List (Edge n)) :
    ({ p with cuts := newCuts }).axiomVehicle? =
      p.axiomVehicle? := by
  rfl

end ProofStructure

namespace ComputationalExamples

theorem tensor_vehicle_two :
    (Examples.tensorNet.axiomVehicle?).map List.length = some 2 := by
  decide

theorem disconnected_vehicle_two :
    (Examples.mixOnly.axiomVehicle?).map List.length = some 2 := by
  decide

theorem atomic_content_three :
    (Examples.axiomCut.computationalContent?).map List.length =
      some 3 := by decide

theorem atomic_reduct_content_one :
    (Examples.axiomCutReduced.computationalContent?).map List.length =
      some 1 := by decide

theorem multiplicative_content_five :
    (Examples.multiplicativeCut.computationalContent?).map List.length =
      some 5 := by decide

theorem multiplicative_reduct_content_six :
    (Examples.multiplicativeReduced.computationalContent?).map List.length =
      some 6 := by decide

/-- Cut endpoint orientation can reorder the two rays of a cut star,
but does not change the number of indexed component occurrences. -/
theorem reversed_atomic_content_three :
    (Examples.reversedAxiomCut.computationalContent?).map List.length =
      some 3 := by decide

end ComputationalExamples
end TranscendentalSyntax.IndependentMLL
