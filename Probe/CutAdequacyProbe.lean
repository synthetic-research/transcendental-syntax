import TranscendentalSyntax.ProofStructureCutElimination
import TranscendentalSyntax.ProofStructureReduction
import TranscendentalSyntax.SwitchingGraphWalks

/-!
# Probe: termination, progress and a conditional normal form for `CutStep`

A scoping probe for #58's C3 cut-adequacy study, not a library module. It checks how cheap the
syntactic half of "a correct structure has a cut-free normal form" is on main `2cd73b0`:

- **Termination** (`live_length_lt`): every step shortens `live`.
- **Every structure reaches an irreducible one** (`exists_irreducible_reduct`), by well-founded
  recursion on `live.length`, with no hypothesis.
- **Progress** (`exists_step_of_cut`): a well-formed structure with a cut and no vicious circle
  (`NoViciousCircle`: no cut joins the two ends of one axiom) has a step.
- **A normal form under any invariant** (`exists_cutFree_of_invariant`): if a predicate is kept by
  steps and gives well-formedness and no vicious circle, every structure satisfying it reduces to
  a cut-free one that satisfies it. With Thm 4.19 (`executionEntries_cutElimination_vehicle`)
  this discharges the reduction hypothesis (`cutElimination_vehicle_of_invariant`).
- **Calibration** (`doubleCut`): two axioms cut along both atoms, thesis §70.5's shape with
  `|Γ| = 2`, are well typed, not `CorrectMIX`, and reach no cut-free structure.

Not here: the invariant itself (`CorrectMIX` kept by `CutStep`, or acyclicity of the atom/cut
graph kept by `CutStep`), which is the open cost.
-/

namespace TranscendentalSyntax.MLL.CutAdequacyProbe

open SourceStellar ProofStructure

variable {n : Nat}

/-- An end of a link stored either way round is in `live`, for a well-formed structure. -/
theorem cut_end_live {p : ProofStructure n} (hwf : p.WellFormed = true) {x y : Fin n}
    (h : hasUndirectedEdge p.cuts x y = true) : x ∈ p.live := by
  obtain ⟨-, -, -, hcut, -⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨e, he, ho, -⟩ := eraseUndirectedEdge_spec h
  rcases ho with rfl | rfl
  · exact (hcut _ he).1
  · exact (hcut _ he).2.1

theorem length_erase_erase_lt {l : List (Fin n)} {x y : Fin n} (hx : x ∈ l) :
    ((l.erase x).erase y).length < l.length := by
  have h1 : (l.erase x).length = l.length - 1 := List.length_erase_of_mem hx
  have h2 : ((l.erase x).erase y).length ≤ (l.erase x).length := List.length_erase_le
  have h3 : 0 < l.length := List.length_pos_of_mem hx
  omega

/-- **Termination**: every cut step shortens the list of live positions. -/
theorem live_length_lt {p q : ProofStructure n} (h : CutStep p q) :
    q.live.length < p.live.length := by
  cases h with
  | axiomCut x u y v hwf _ _ hCut _ => exact length_erase_erase_lt (cut_end_live hwf hCut)
  | tensorPar t s hwf _ _ hCut => exact length_erase_erase_lt (cut_end_live hwf hCut)

/-- **Every structure reduces to an irreducible one**, with no hypothesis. -/
theorem exists_irreducible_reduct (p : ProofStructure n) :
    ∃ q, CutStep.Reduces p q ∧ ∀ r, ¬ CutStep q r := by
  by_cases h : ∃ r, CutStep p r
  · obtain ⟨r, hr⟩ := h
    have := live_length_lt hr
    obtain ⟨q, hq, hirr⟩ := exists_irreducible_reduct r
    exact ⟨q, .head hr hq, hirr⟩
  · exact ⟨p, .refl p, fun r hr => h ⟨r, hr⟩⟩
termination_by p.live.length

/-- **No vicious circle**: no cut joins the two ends of one axiom (the stuck shape of ES2022
Example 4.21's reduct). -/
def NoViciousCircle (p : ProofStructure n) : Prop :=
  ∀ x u y : Fin n, hasUndirectedEdge p.axioms x u = true → hasUndirectedEdge p.cuts x y = true →
    u ≠ y

/-- **Progress**: a well-formed structure with a cut and no vicious circle has a step. -/
theorem exists_step_of_cut {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hnv : NoViciousCircle p) {e : Edge n} (he : e ∈ p.cuts) : ∃ q, CutStep p q := by
  obtain ⟨-, -, -, hcut, -⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨-, -, hk⟩ := hcut e he
  rcases hk with ⟨hp, ht⟩ | ⟨ht, hp⟩ | ⟨ha, hb⟩
  · obtain ⟨q, hq, hq'⟩ := (isParConclusion_iff p _).mp hp
    obtain ⟨t, ht, ht'⟩ := (isTensorConclusion_iff p _).mp ht
    refine ⟨_, .tensorPar p t q hwf ht hq (hasUndirectedEdge_of_mem he (.inr ?_))⟩
    rw [ht', hq']
  · obtain ⟨q, hq, hq'⟩ := (isParConclusion_iff p _).mp hp
    obtain ⟨t, ht, ht'⟩ := (isTensorConclusion_iff p _).mp ht
    refine ⟨_, .tensorPar p t q hwf ht hq (hasUndirectedEdge_of_mem he (.inl ?_))⟩
    rw [ht', hq']
  · obtain ⟨a, ha, hae⟩ := (isAtom_iff p _).mp ha
    obtain ⟨b, hb, hbe⟩ := (isAtom_iff p _).mp hb
    -- `u` is the other end of the axiom at `e.1`, `v` that of the axiom at `e.2`.
    have hA : ∃ u, hasUndirectedEdge p.axioms e.1 u = true := by
      rcases hae with h | h
      · exact ⟨a.2, hasUndirectedEdge_of_mem ha (.inl (by rw [← h]))⟩
      · exact ⟨a.1, hasUndirectedEdge_of_mem ha (.inr (by rw [← h]))⟩
    have hB : ∃ v, hasUndirectedEdge p.axioms e.2 v = true := by
      rcases hbe with h | h
      · exact ⟨b.2, hasUndirectedEdge_of_mem hb (.inl (by rw [← h]))⟩
      · exact ⟨b.1, hasUndirectedEdge_of_mem hb (.inr (by rw [← h]))⟩
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ := hB
    have hc : hasUndirectedEdge p.cuts e.1 e.2 = true := hasUndirectedEdge_of_mem he (.inl rfl)
    exact ⟨_, .axiomCut p e.1 u e.2 v hwf hu hv hc (hnv _ _ _ hu hc)⟩

/-- **Irreducible, well formed and with no vicious circle means cut-free.** -/
theorem cuts_nil_of_irreducible {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hnv : NoViciousCircle p) (hirr : ∀ r, ¬ CutStep p r) : p.cuts = [] := by
  cases hc : p.cuts with
  | nil => rfl
  | cons e es =>
      obtain ⟨q, hq⟩ := exists_step_of_cut hwf hnv (e := e) (by rw [hc]; exact .head _)
      exact absurd hq (hirr q)

/-- An invariant kept along a reduction. -/
theorem reduces_invariant {I : ProofStructure n → Prop}
    (hpres : ∀ p q, I p → CutStep p q → I q) {p q : ProofStructure n}
    (h : CutStep.Reduces p q) (hp : I p) : I q := by
  induction h with
  | refl => exact hp
  | head hs _ ih => exact ih (hpres _ _ hp hs)

/-- **A cut-free normal form under any invariant** kept by steps that gives well-formedness and no
vicious circle. -/
theorem exists_cutFree_of_invariant {I : ProofStructure n → Prop}
    (hpres : ∀ p q, I p → CutStep p q → I q)
    (hgood : ∀ p, I p → p.WellFormed = true ∧ NoViciousCircle p)
    {p : ProofStructure n} (hp : I p) :
    ∃ S, CutStep.Reduces p S ∧ S.cuts = [] ∧ I S := by
  obtain ⟨S, hS, hirr⟩ := exists_irreducible_reduct p
  have hI := reduces_invariant hpres hS hp
  obtain ⟨hwf, hnv⟩ := hgood S hI
  exact ⟨S, hS, cuts_nil_of_irreducible hwf hnv hirr, hI⟩


/-- **ES2022 Thm 4.19 with the reduction discharged, under an invariant**: as sets of entries, the
execution of `R`'s content is the vehicle of some cut-free reduct of `R`. -/
theorem cutElimination_vehicle_of_invariant
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {I : ProofStructure n → Prop}
    (hpres : ∀ p q, I p → CutStep p q → I q)
    (hgood : ∀ p, I p → p.WellFormed = true ∧ NoViciousCircle p)
    {R : ProofStructure n} (hR : I R) {ΦR : RawConstellation signature}
    (hΦ : R.computationalContent? = some ΦR) :
    ∃ S V, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries := by
  obtain ⟨S, hRS, hS, -⟩ := exists_cutFree_of_invariant hpres hgood hR
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ hRS hS
  exact ⟨S, V, hRS, hS, hV, e⟩

/-- **Normal forms agree semantically**, as sets of entries, with no confluence: two cut-free
reducts of one structure with constructed content have vehicles with the same entries. -/
theorem vehicle_starEntries_unique
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {R S S' : ProofStructure n} {ΦR : RawConstellation signature}
    (hΦ : R.computationalContent? = some ΦR) (h : CutStep.Reduces R S) (h' : CutStep.Reduces R S')
    (hS : S.cuts = []) (hS' : S'.cuts = []) {V V' : RawConstellation signature}
    (hV : S.vehicle? = some V) (hV' : S'.vehicle? = some V') :
    V.starEntries = V'.starEntries := by
  obtain ⟨W, hW, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ h hS
  obtain ⟨W', hW', e'⟩ := executionEntries_cutElimination_vehicle hMGU hΦ h' hS'
  rw [hV] at hW
  rw [hV'] at hW'
  cases hW
  cases hW'
  exact e.symm.trans e'

/-! ## Calibration: two axioms cut along both atoms -/

/-- Axioms `(0, 1)` and `(2, 3)`, cuts `(0, 2)` and `(1, 3)`: `⊢ X₀, X₀^⊥` against
`⊢ X₀^⊥, X₀`, every conclusion cut (thesis §70.5's closed shape with `|Γ| = 2`). -/
def doubleCut : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := [(0, 2), (1, 3)]

def doubleCutLabel (v : Fin 4) : Formula :=
  if v.val = 0 ∨ v.val = 3 then .atom 0 else .negAtom 0

theorem doubleCut_wellTyped : doubleCut.WellTyped doubleCutLabel = true := by decide

theorem doubleCut_not_correctMIX : doubleCut.CorrectMIX = false := by decide

/-- One ax/cut step leaves a vicious circle: the axiom `(1, 3)` cut against itself. -/
def doubleCut₁ : ProofStructure 4 := doubleCut.reduceAxiom 0 1 2 3

theorem doubleCut_step : CutStep doubleCut doubleCut₁ :=
  .axiomCut _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem doubleCut₁_vicious : ¬ NoViciousCircle doubleCut₁ := by
  intro h
  exact h 1 3 3 (by decide) (by decide) rfl

private theorem doubleCut₁_circle :
    ∀ x u y : Fin 4, hasUndirectedEdge doubleCut₁.axioms x u = true →
      hasUndirectedEdge doubleCut₁.cuts x y = true → u = y := by decide

theorem doubleCut₁_irreducible (q : ProofStructure 4) : ¬ CutStep doubleCut₁ q := by
  intro h
  cases h with
  | axiomCut x u y v _ hLeft _ hCut hCircle => exact hCircle (doubleCut₁_circle x u y hLeft hCut)
  | tensorPar t _ _ hTensor _ _ => exact absurd hTensor List.not_mem_nil

/-- Every step from `doubleCut` reaches a structure with one cut and no step. -/
theorem doubleCut_step_cases (q : ProofStructure 4) (h : CutStep doubleCut q) :
    q.cuts.length = 1 ∧ ∀ r, ¬ CutStep q r := by
  cases h with
  | axiomCut x u y v _ hLeft hRight hCut hCircle =>
      have key : ∀ x u y v : Fin 4, hasUndirectedEdge doubleCut.axioms x u = true →
          hasUndirectedEdge doubleCut.axioms y v = true →
          hasUndirectedEdge doubleCut.cuts x y = true → u ≠ y →
          (doubleCut.reduceAxiom x u y v).cuts.length = 1 ∧
            ∀ x' u' y' : Fin 4, hasUndirectedEdge (doubleCut.reduceAxiom x u y v).axioms x' u' = true →
              hasUndirectedEdge (doubleCut.reduceAxiom x u y v).cuts x' y' = true → u' = y' := by
        decide
      obtain ⟨hlen, hcirc⟩ := key x u y v hLeft hRight hCut hCircle
      refine ⟨hlen, fun r hr => ?_⟩
      cases hr with
      | axiomCut x' u' y' v' _ hL _ hC hCi => exact hCi (hcirc x' u' y' hL hC)
      | tensorPar t _ _ hT _ _ => exact absurd hT List.not_mem_nil
  | tensorPar t _ _ hTensor _ _ => exact absurd hTensor List.not_mem_nil

/-- **No reduction of `doubleCut` reaches a cut-free structure**, though it is well typed: Thm 4.19
says nothing about it, and no invariant of `exists_cutFree_of_invariant` holds of it. -/
theorem doubleCut_no_cutFree (S : ProofStructure 4) (h : CutStep.Reduces doubleCut S) :
    S.cuts ≠ [] := by
  cases h with
  | refl => decide
  | head hs hr =>
      obtain ⟨hlen, hirr⟩ := doubleCut_step_cases _ hs
      cases hr with
      | refl => intro h; rw [h] at hlen; cases hlen
      | head hs' _ => exact absurd hs' (hirr _)

/-- Its content is constructed, so Thm 4.19's other hypothesis holds. -/
theorem doubleCut_content : doubleCut.computationalContent?.isSome = true := by decide

end TranscendentalSyntax.MLL.CutAdequacyProbe
