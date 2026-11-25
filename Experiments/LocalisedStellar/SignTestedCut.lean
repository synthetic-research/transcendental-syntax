import Experiments.LocalisedStellar.DefinabilityBehaviour
import TranscendentalSyntax.ConflictPreservation

/-!
# The localised stellar model: the sign-tested members are closed under cut

**Closure under cut, with no count** (`signTested_wiredCut`). For members `f` of `⊢ A, Γ` (`A` at
`w`) and `g` of `⊢ A^⊥, Δ` (`A^⊥` at `v`), all addresses apart, that pass their sign tests, the
wired cut `wiredCut hMGU A w v f g` is a member of `⊢ Γ, Δ` that passes its sign test. No count, no
wire shape and no derivation of `f`, `g` or the cut is used; only the membership of the cut's own
wiring comes from a derivation, inside `wiredCut_mem`. In the localised stellar model ((V0) in #58,
C3). Like the rest of the model, this is an experimental alternative in the blueprint's sense (role
X), not ES2022 as printed; (c) stays the established reconstruction in the main library.
- **The payloads are variables** (`variablePayloads_of_signTest`, `VariablePayloads`). The sign test
  makes each payload a variable or the constant of its colour, and a constant is ruled out: a
  positive leaf's payload unifies with `i·Y`, which the tests of `Xᵢ` put there, and a negative
  leaf's with `i·Y` too (`placed_unifiable_of_literalAt`, `placed_unifiable_index_negAtom`).
- **The stars are polar conflicts** (`polarConflict_of_signTest`, `PolarConflict`): each has two
  site rays of opposite signs with one variable for payload. Conversely, an admissible arrow with
  variable payloads whose stars are polar conflicts passes the sign test (`signTest_of_polar`).
- **A forest of polar conflicts** (`polar_frozenContraction`). Let each star of a forest have two
  site rays of opposite signs with one variable, let all payloads be variables, and let every ray
  at the cut be linked. Then the frozen contraction is such too. Its stars are the components of
  the forest (`contracted_one_star_per_component`, through `contractedOccurrence`), and its rays
  those of the contraction, frozen (`frozenContraction_rayRef`); the principal substitutions send
  variables to variables, possibly identifying some, so they are not in general permutations of the
  variables. If a star of the contraction were not in conflict, colour each of its variables
  by the sign of its rays (`signTerm`), and each variable of the component by the colour of its
  principal instance. Each link joins rays of opposite signs with one colour, so it has a wrong end,
  and the free rays are right. A forest has a star whose rays are all right (`exists_good_star`, in
  the main library's `ConflictPreservation`: a walk that never goes back, from a wrong ray to a
  right one and on, cannot go on), and that star is not in conflict.
- **The cut** is the frozen cut at the address of `g` of `f` relocated there
  (`wiredCut_of_admissible_left`, with `exists_movesPlacement`), the contraction of a forest
  (`cut_solvableForest`), with every ray at the cut linked (coverage of both sides). The two
  conditions pass to the relocation and to the union (`variablePayloads_relocate`,
  `polarConflict_relocate`, `variablePayloads_disjointUnion`, `polarConflict_disjointUnion`).

**The count is kept by the cut** (`count_cut`). If `⊢ A, Γ` and `⊢ A^⊥, Δ` meet the zero-defect
condition `2(k⊗ + 1) = n` (`k⊗` the tensors, `n` the leaves), so does `⊢ Γ, Δ`: `A` and `A^⊥` have
`n_A` leaves each and `n_A − 1` tensors between them (`tensorCount_add_parCount`,
`tensorCount_dual`). The closure does not need the condition; with it, it can be iterated inside
the zero-defect sequents.

**The abstract principle.** `polar_frozenContraction` keeps its own stellar proof, which uses
`exists_good_star` but not the main library's `ConflictPreservation.polar_free_pair`. The bridge
from that principle to `polar_frozenContraction` is stated (#58, issuecomment-7159624681), not
proved.

`hMGU` where the cut executes: `contractedOccurrence`, `contracted_one_star_per_component`,
`frozenContraction_rayRef`, `polar_frozenContraction` and `signTested_wiredCut`.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.DefinabilityBehaviour`, `LocalisedStellar.ForestContraction`,
`LocalisedStellar.ExternalCoverage` and `LocalisedStellar.PlacementRelocation`, through their
theorems, and of the main library's `ConflictPreservation`; item 1 [H3]: the library's
ray-injective execution, under `hMGU`, and the contraction of solvable forests.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGraded.lean` (its sections on variable payloads and polar conflicts, on the
frozen contraction of polar conflicts and on the closure under cut) and of the count of
`Probe/PolycategoryCutClosure.lean` (its first section, with `placedApart_cutLeft` and
`placedApart_cutRight`), of branch `research/c3-v0-profiles` at 2a1c06f (the same files at
`research/c3-v0-multiplicative` 97f7640), and `contractedOccurrence` and
`contracted_one_star_per_component` of the probe `Probe/TreeExecutionStructure.lean`, which the
earlier packages did not port. They are unchanged but for these:
- the names: `wiredCut_signTest_general` is `signTested_wiredCut`, `VarPayloads` is
  `VariablePayloads` (and so in the names of its lemmas), `placedLeaves` is `placedLeafCount`, and
  the probes' names for the contraction are the library's (`forestClass` for `classOf`,
  `principalSubst` for `theta`, and the others of the rename map);
- in the proof of `signTested_wiredCut`, `main`'s `exists_movesPlacement`, with no further entry,
  for the probe's `exists_moves`, and `main`'s `cut_solvableForest`, which takes the apartness of
  `(A, v) :: (Γ ++ Δ)` as one hypothesis where the probe's takes three.

Not ported: the probe's two other proofs of the closure (`wiredCut_signTest_of_definable`, through
the definable arrows, and `wiredCut_signTest`, through lists of wires), which need the count;
`signTested_wiredCut` has none. `not_bounded_of_injective` and `exists_good_star` are in
`ConflictPreservation` (#402).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open ConflictPreservation (exists_good_star)

open Classical

/-! ## The count is kept by the cut -/

section Count

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}

/-- **A formula has one connective fewer than leaves.** -/
theorem tensorCount_add_parCount : ∀ C : Formula, tensorCount C + parCount C + 1 = leafCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      have := tensorCount_add_parCount a
      have := tensorCount_add_parCount b
      simp only [tensorCount, parCount, leafCount]
      omega
  | .par a b => by
      have := tensorCount_add_parCount a
      have := tensorCount_add_parCount b
      simp only [tensorCount, parCount, leafCount]
      omega

/-- **The tensors of the dual are the pars.** -/
theorem tensorCount_dual (C : Formula) : tensorCount C.dual = parCount C := by
  have := parCount_dual C.dual
  rw [Formula.dual_dual] at this
  exact this.symm

theorem placedLeafCount_cons (C : Formula) (w : SequentVertex) (Θ : Placement) :
    placedLeafCount ((C, w) :: Θ) = leafCount C + placedLeafCount Θ := by
  simp [placedLeafCount]

theorem placedTensors_cons (C : Formula) (w : SequentVertex) (Θ : Placement) :
    placedTensors ((C, w) :: Θ) = tensorCount C + placedTensors Θ := by
  simp [placedTensors]

theorem placedLeafCount_append (Θ₁ Θ₂ : Placement) :
    placedLeafCount (Θ₁ ++ Θ₂) = placedLeafCount Θ₁ + placedLeafCount Θ₂ := by
  simp [placedLeafCount, List.sum_append]

theorem placedTensors_append (Θ₁ Θ₂ : Placement) :
    placedTensors (Θ₁ ++ Θ₂) = placedTensors Θ₁ + placedTensors Θ₂ := by
  simp [placedTensors, List.sum_append]

/-- **The count is kept by the cut.** If `⊢ A, Γ` and `⊢ A^⊥, Δ` have `2(k⊗ + 1) = n`, so
has `⊢ Γ, Δ`: `A` and `A^⊥` have `n_A` leaves each and `n_A − 1` tensors between them. -/
theorem count_cut (h₁ : 2 * (placedTensors ((A, w) :: Γ) + 1) = placedLeafCount ((A, w) :: Γ))
    (h₂ : 2 * (placedTensors ((A.dual, v) :: Δ) + 1) = placedLeafCount ((A.dual, v) :: Δ)) :
    2 * (placedTensors (Γ ++ Δ) + 1) = placedLeafCount (Γ ++ Δ) := by
  rw [placedTensors_cons, placedLeafCount_cons] at h₁ h₂
  rw [placedTensors_append, placedLeafCount_append]
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_dual A
  have e₃ := leafCount_dual A
  omega

theorem placedApart_cutLeft (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) :
    PlacedApart ((A, w) :: Γ) :=
  hap.sublist (.cons_cons _ (.cons _ (List.sublist_append_left Γ Δ)))

theorem placedApart_cutRight (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) :
    PlacedApart ((A.dual, v) :: Δ) :=
  placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hap

end Count

/-! ## One star for each component of a contraction -/

section Components

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (H : SolvableForest R B N)

/-- The occurrence of `Ψ` at a class. -/
noncomputable def contractedOccurrence
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    (contracted hMGU R B).Occurrence :=
  ⟨d.val.val.natCode, by rw [contracted_code hMGU d]; rfl⟩

/-- **The same for `Ψ`**: its star at the code of `o`'s class is the star of `o`'s component. -/
theorem contracted_one_star_per_component :
    (∀ o' : (contracted hMGU R B).Occurrence, ∃ o : R.Occurrence,
        contractedOccurrence hMGU (forestClass H o) = o') ∧
      ∀ o o' : R.Occurrence, contractedOccurrence hMGU (forestClass H o) =
        contractedOccurrence hMGU (forestClass H o') ↔ R.LinkReach B o.val o'.val := by
  refine ⟨fun o' => ?_, fun o o' => ?_⟩
  · have hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
        d.val.val.natCode = o'.val := by
      refine Classical.byContradiction fun hk => ?_
      have := o'.property
      rw [show contracted hMGU R B o'.val = none from
        ofFamily_eq_none (fun d hd => hk ⟨d, hd⟩)] at this
      cases this
    obtain ⟨d, hd⟩ := hk
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    exact ⟨o, Subtype.ext hd⟩
  · rw [← forestClass_eq_iff H o o']
    constructor
    · intro h
      exact RayInjectiveCorrectSaturatedDiagram.natCode_injective (congrArg Subtype.val h)
    · intro h
      rw [h]

end Components

/-! ## Variable payloads and polar conflicts -/

section Polar


variable {Θ : Placement} {Φ Ψ : RawConstellation signature}

/-- **Every site ray has a variable for payload.** -/
def VariablePayloads (Φ : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
    Φ.rayRef k p = some (siteRay b ℓ t) → ∃ z, t = .var z

/-- **Every star has two site rays of opposite signs with one variable for payload.** -/
def PolarConflict (Φ : RawConstellation signature) : Prop :=
  ∀ k, (Φ k).isSome → ∃ (p p' : Nat) (b : Bool) (ℓ ℓ' : StableSite) (z : Nat),
    Φ.rayRef k p = some (siteRay b ℓ (.var z)) ∧ Φ.rayRef k p' = some (siteRay (!b) ℓ' (.var z))

/-- **The payloads of a member that passes the sign test are variables.** The test makes each a
variable or the constant of its colour; the constant unifies neither with `i·Y`, which the tests
of `Xᵢ` put at a positive leaf (`placed_unifiable_of_literalAt`), nor with what a negative leaf of
`Xᵢ^⊥` admits (`placed_unifiable_index_negAtom`). -/
theorem variablePayloads_of_signTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) : VariablePayloads Φ := by
  intro k p b ℓ t hr
  have ha := isAdmissibleArrow_of_signTest hΘ h hT
  obtain ⟨rfl, C, hC, hℓ⟩ := sign_of_admissible hΘ ha hr
  rcases var_or_eq_of_unifiable (((orthogonal_placedTest_iff hΘ ha).mp hT).1 k p ℓ t hr) with
    hz | rfl
  · exact hz
  · exfalso
    obtain ⟨L, v, hl⟩ := exists_literalAt C.1 C.2 ℓ hℓ
    have hs := placedSign_eq_literalSign hΘ ⟨C, hC, _, hl⟩
    rcases atom_or_negAtom_of_literalAt hl with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hℓv := eq_address_of_literalAt hl
      exact not_unifiable_index_branchTerm i _ (placed_unifiable_of_literalAt hΘ h hC hl
        (plainTerm_indexX i) (show tests (.atom i) v (oneRay false ℓ (dot (indexTerm i) X)) by
          rw [hℓv]; exact oneRay_test (plainTerm_indexX i) ⟨Term.var, Term.var, rfl⟩) hr)
    · exact not_unifiable_index_branchTerm i _
        (placed_unifiable_index_negAtom hΘ h hC hl (by rw [hs] at hr; exact hr))

/-- **Each star of a member that passes the sign test is a polar conflict.** -/
theorem polarConflict_of_signTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) : PolarConflict Φ := fun k hk => by
  have ha := isAdmissibleArrow_of_signTest hΘ h hT
  obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hc⟩ := ((orthogonal_placedTest_iff hΘ ha).mp hT).2 k hk
  exact ⟨p, p', _, ℓ, ℓ', x, hr, by rw [← signColour_ne hc]; exact hr'⟩

/-- **And conversely**: an admissible arrow with variable payloads, each of whose stars is a polar
conflict, passes the sign test. -/
theorem signTest_of_polar (hΘ : PlacedApart Θ) (h : IsAdmissibleArrow Θ Φ) (hv : VariablePayloads Φ)
    (hp : PolarConflict Φ) : Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  refine (orthogonal_placedTest_iff hΘ h).mpr ⟨fun k p ℓ t hr => ?_, fun k hk => ?_⟩
  · obtain ⟨z, rfl⟩ := hv hr
    exact (unifiable_var z _).symm
  · obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := hp k hk
    obtain ⟨e₀, -⟩ := sign_of_admissible hΘ h hr
    obtain ⟨e₁, -⟩ := sign_of_admissible hΘ h hr'
    refine ⟨p, p', ℓ, ℓ', z, by rw [← e₀]; exact hr, by rw [← e₁]; exact hr', fun e => ?_⟩
    unfold signColour at e
    rw [← e₀, ← e₁] at e
    cases b <;> simp at e

theorem variablePayloads_relocate (ρ : SiteRelocation) {L : StableSite → Prop} (hl : Located L Φ)
    (hv : VariablePayloads Φ) : VariablePayloads (ρ.relocate Φ) := by
  intro k p b ℓ t hr
  rw [show (ρ.relocate Φ).rayRef k p = (Φ.rayRef k p).map ρ.ray from
    RawConstellation.rayRef_mapRays _ _ _ _] at hr
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hr
  rcases hl k p x hx with ⟨b₀, ℓ₀, t₀, -, -, rfl⟩ | hpl
  · rw [relocate_siteRay] at e
    obtain ⟨-, -, rfl⟩ := siteRay_inj e
    exact hv hx
  · exact absurd (e ▸ (plainTerm_ray_iff ρ x).mpr hpl) siteRay_not_plain

theorem polarConflict_relocate (ρ : SiteRelocation) (hp : PolarConflict Φ) :
    PolarConflict (ρ.relocate Φ) := fun k hk => by
  have hk' : (Φ k).isSome := (isSome_mapRays _ _ k).symm.trans hk
  obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := hp k hk'
  have ray : ∀ q x, Φ.rayRef k q = some x → (ρ.relocate Φ).rayRef k q = some (ρ.ray x) :=
    fun q x hx => by rw [RawConstellation.rayRef_mapRays, hx]; rfl
  exact ⟨p, p', b, ρ.map ℓ, ρ.map ℓ', z, (ray _ _ hr).trans (by rw [relocate_siteRay]),
    (ray _ _ hr').trans (by rw [relocate_siteRay])⟩

theorem variablePayloads_disjointUnion (h₁ : VariablePayloads Φ) (h₂ : VariablePayloads Ψ) :
    VariablePayloads (Φ.disjointUnion Ψ) := by
  intro k p b ℓ t hr
  rw [RawConstellation.rayRef_disjointUnion] at hr
  split at hr
  · exact h₁ hr
  · exact h₂ hr

theorem polarConflict_disjointUnion (h₁ : PolarConflict Φ) (h₂ : PolarConflict Ψ) :
    PolarConflict (Φ.disjointUnion Ψ) := fun k hk => by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [RawConstellation.disjointUnion_even] at hk
    obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := h₁ m hk
    exact ⟨p, p', b, ℓ, ℓ', z, ProofStructure.rayRef_even hr, ProofStructure.rayRef_even hr'⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [RawConstellation.disjointUnion_odd] at hk
    obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := h₂ m hk
    exact ⟨p, p', b, ℓ, ℓ', z, rayRef_odd hr, rayRef_odd hr'⟩

end Polar

/-! ## The frozen contraction of polar conflicts -/

section Core


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L S : StableSite → Prop} {N : Nat}

/-- **The colour of a sign**: `l` for `+`, `r` for `−`. -/
def signTerm (b : Bool) : Term signature := if b then branchTerm .left else branchTerm .right

theorem signTerm_ne (b : Bool) : signTerm b ≠ signTerm (!b) := fun e => by
  cases b
  · exact absurd (branchTerm_injective (show branchTerm .right = branchTerm .left from e))
      (by decide)
  · exact absurd (branchTerm_injective (show branchTerm .left = branchTerm .right from e))
      (by decide)

theorem frozenContraction_rayRef (k p : Nat) :
    (frozenContraction hMGU L R).rayRef k p =
      ((contracted hMGU R (siteColours L)).rayRef k p).map (freezeRay L) :=
  RawConstellation.rayRef_mapRays _ _ _ _

/-- **The frozen contraction of a forest of polar conflicts is one**, with variable payloads, when
every ray at `L` is linked. Suppose a star of the contraction, the contraction of the component of
`o`, were not in conflict: colour each of its variables by the sign of its rays, and each variable
of the component by the colour of its principal instance. Each link joins two rays of opposite
signs with one colour, so at most one end has the colour of its sign; the free rays have it. A
forest has a star whose rays all have it (`exists_good_star`), and that star is not in conflict. -/
theorem polar_frozenContraction (H : SolvableForest R (siteColours L) N) (hloc : Located S R)
    (hv : VariablePayloads R) (hp : PolarConflict R)
    (hlink : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      R.rayRef k p = some (siteRay b ℓ t) → L ℓ →
        ∃ (c : Nat × Nat) (y : Term signature), R.rayRef c.1 c.2 = some y ∧
          Dual (siteColours L) (siteRay b ℓ t) y) :
    VariablePayloads (frozenContraction hMGU L R) ∧ PolarConflict (frozenContraction hMGU L R) := by
  -- two linked rays: one site, opposite signs, variables
  have pair : ∀ {k p k' p' : Nat} {x y : Term signature}, R.rayRef k p = some x →
      R.rayRef k' p' = some y → Dual (siteColours L) x y →
        ∃ b ℓ z z', x = siteRay b ℓ (.var z) ∧ y = siteRay (!b) ℓ (.var z') := by
    intro k p k' p' x y hx hy hd
    obtain ⟨b, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_located (hloc _ _ _ hx) (hloc _ _ _ hy)
      (Dual.mono (siteColours_le_selectStable _) hd)
    obtain ⟨z, rfl⟩ := hv hx
    obtain ⟨z', rfl⟩ := hv hy
    exact ⟨b, ℓ, z, z', rfl, rfl⟩
  -- the principal substitutions send variables to variables
  have tvar : ∀ i z, ∃ y, principalSubst hMGU H i z = .var y := by
    intro i z
    by_cases hi : (R i).isSome
    · have hκ : R.LinksSolvedBySubstitutions (siteColours L) fun _ _ => Term.var 0 := by
        intro i j s s' hd
        obtain ⟨b, ℓ, z, z', hx, hy⟩ := pair s.rayRef_eq s'.rayRef_eq hd
        rw [hx, hy, subst_underlying_siteRay _ _ _ (.var z),
          subst_underlying_siteRay _ _ _ (.var z')]
        rfl
      obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H hκ ⟨i, hi⟩
      have e := hτ ⟨i, hi⟩ rfl z
      generalize principalSubst hMGU H i z = u at e ⊢
      cases u with
      | var y => exact ⟨y, rfl⟩
      | app f args => exact absurd e (by simp [Term.subst])
    · exact ⟨z, by simp [principalSubst, hi]⟩
  constructor
  · -- variable payloads
    intro k p b ℓ t hr
    rw [frozenContraction_rayRef] at hr
    obtain ⟨y₀, hy₀, e⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨d, q, x, -, -, hx, rfl, hfree⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H hy₀
    rcases hloc _ _ _ hx with ⟨b₀, ℓ₀, t₀, -, -, rfl⟩ | hpl
    · obtain ⟨z, rfl⟩ := hv hx
      obtain ⟨y, hy⟩ := tvar (freeRayRef d q).1 z
      have hL : ¬ L ℓ₀ := fun hL => by
        obtain ⟨c, y', hc, hd⟩ := hlink hx hL
        exact hfree c y' hc hd
      have e₁ : freezeRay L (Term.subst (principalSubst hMGU H (freeRayRef d q).1)
          (siteRay b₀ ℓ₀ (.var z))) = siteRay b₀ ℓ₀ (.var y) := by
        show freezeRay L (siteRay b₀ ℓ₀ (principalSubst hMGU H _ z)) = _
        rw [hy, freezeRay_of_not_selected fun h =>
          hL ((hasSelectedColour_siteRay_iff (.var y)).mp h)]
      rw [e₁] at e
      obtain ⟨-, -, rfl⟩ := siteRay_inj e
      exact ⟨y, rfl⟩
    · have hpl' : PlainTerm (Term.subst (principalSubst hMGU H (freeRayRef d q).1) x) :=
        PlainTerm.subst_closed hpl _ (plainTerm_principalSubst hMGU H _)
      rw [freezeRay_of_not_selected hpl'.not_hasSelectedColour] at e
      exact absurd (e ▸ hpl') siteRay_not_plain
  · -- polar conflicts
    classical
    intro k hk
    have hk' : (contracted hMGU R (siteColours L) k).isSome :=
      (isSome_mapRays _ _ k).symm.trans hk
    obtain ⟨o, ho⟩ := (contracted_one_star_per_component hMGU H).1 ⟨k, hk'⟩
    have hko : (forestClass H o).val.val.natCode = k := congrArg Subtype.val ho
    refine Classical.byContradiction fun hno => ?_
    have hno' : ∀ {p p' : Nat} {b : Bool} {ℓ ℓ' : StableSite} {z : Nat},
        (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ (.var z)) →
          (frozenContraction hMGU L R).rayRef k p' = some (siteRay (!b) ℓ' (.var z)) → False :=
      fun hr hr' => hno ⟨_, _, _, _, _, _, hr, hr'⟩
    -- the colour of each variable of the star, by the sign of its rays
    obtain ⟨μ, hμdef⟩ : ∃ μ : Nat → Term signature, ∀ y, μ y =
        if h : ∃ p b ℓ, (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ (.var y))
        then signTerm (Classical.choose (Classical.choose_spec h)) else signTerm true :=
      ⟨_, fun _ => rfl⟩
    have hμ : ∀ {p : Nat} {b : Bool} {ℓ : StableSite} {y : Nat},
        (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ (.var y)) →
          μ y = signTerm b := by
      intro p b ℓ y hr
      have h : ∃ p b ℓ, (frozenContraction hMGU L R).rayRef k p =
          some (siteRay b ℓ (.var y)) := ⟨p, b, ℓ, hr⟩
      rw [hμdef, dite_eq_left h]
      obtain ⟨ℓ₀, hr₀⟩ := Classical.choose_spec (Classical.choose_spec h)
      by_cases e : Classical.choose (Classical.choose_spec h) = b
      · rw [e]
      · refine (hno' hr₀ (p' := p) (ℓ' := ℓ) ?_).elim
        rw [← Bool.eq_not.mpr (Ne.symm e)]
        exact hr
    have hμval : ∀ y, μ y = signTerm true ∨ μ y = signTerm false := fun y => by
      rw [hμdef]
      by_cases h : ∃ p b ℓ, (frozenContraction hMGU L R).rayRef k p =
          some (siteRay b ℓ (.var y))
      · rw [dite_eq_left h]
        generalize Classical.choose (Classical.choose_spec h) = b
        cases b
        · exact .inr rfl
        · exact .inl rfl
      · rw [dite_eq_right h]
        exact .inl rfl
    -- the colour of each variable of the component, by its principal instance
    let κ : Nat → Nat → Term signature := fun i z => Term.subst μ (principalSubst hMGU H i z)
    have hval : ∀ i z, κ i z = signTerm true ∨ κ i z = signTerm false := fun i z => by
      obtain ⟨y, hy⟩ := tvar i z
      show Term.subst μ (principalSubst hMGU H i z) = _ ∨
        Term.subst μ (principalSubst hMGU H i z) = _
      rw [hy]
      exact hμval y
    have hlinkeq : ∀ {k₁ p₁ k₂ p₂ : Nat} {b : Bool} {ℓ : StableSite} {z z' : Nat},
        R.rayRef k₁ p₁ = some (siteRay b ℓ (.var z)) →
          R.rayRef k₂ p₂ = some (siteRay (!b) ℓ (.var z')) →
            Dual (siteColours L) (siteRay b ℓ (.var z)) (siteRay (!b) ℓ (.var z')) →
              κ k₁ z = κ k₂ z' := by
      intro k₁ p₁ k₂ p₂ b ℓ z z' h₁ h₂ hd
      have e := principalSubst_solves hMGU H (a := (k₁, p₁)) (b := (k₂, p₂)) h₁ h₂ hd
      exact congrArg (Term.subst μ)
        (subst_underlying_siteRay_inj (PlainTerm.var z) (PlainTerm.var z') e)
    -- a ray is bad when its variable does not have the colour of its sign
    let Bad : Nat × Nat → Prop := fun a => ∃ (b : Bool) (ℓ : StableSite) (z : Nat),
      R.rayRef a.1 a.2 = some (siteRay b ℓ (.var z)) ∧ κ a.1 z ≠ signTerm b
    have hbad : ∀ a : Nat × Nat, R.LinkReach (siteColours L) o.val a.1 → Bad a →
        ∃ (x : Term signature) (c : Nat × Nat) (y : Term signature), R.rayRef a.1 a.2 = some x ∧
          R.rayRef c.1 c.2 = some y ∧ Dual (siteColours L) x y ∧ ¬ Bad c := by
      rintro a ha ⟨b, ℓ, z, hx, hκ⟩
      by_cases hpart : ∃ (c : Nat × Nat) (y : Term signature), R.rayRef c.1 c.2 = some y ∧
          Dual (siteColours L) (siteRay b ℓ (.var z)) y
      · obtain ⟨c, y, hy, hd⟩ := hpart
        obtain ⟨b₁, ℓ₁, z₁, z', e₁, rfl⟩ := pair hx hy hd
        obtain ⟨rfl, rfl, e₃⟩ := siteRay_inj e₁
        cases e₃
        refine ⟨_, c, _, hx, hy, hd, ?_⟩
        rintro ⟨b₂, ℓ₂, z₂, hy₂, hκ₂⟩
        rw [hy] at hy₂
        obtain ⟨rfl, rfl, e₂⟩ := siteRay_inj (Option.some.inj hy₂)
        cases e₂
        have heq := hlinkeq hx hy hd
        rcases hval a.1 z with h | h
        · cases b
          · exact hκ₂ (heq.symm.trans h)
          · exact hκ h
        · cases b
          · exact hκ h
          · exact hκ₂ (heq.symm.trans h)
      · exfalso
        have hfree : ∀ (c : Nat × Nat) (y : Term signature), R.rayRef c.1 c.2 = some y →
            ¬ Dual (siteColours L) (siteRay b ℓ (.var z)) y := fun c y hy hd => hpart ⟨c, y, hy, hd⟩
        obtain ⟨d, q, -, hd, hray⟩ := contracted_rayRef_of_free hMGU H hx hfree
        have hcl : d = forestClass H o := hd.trans ((forestClass_eq_iff H o ⟨a.1, _⟩).mpr ha).symm
        have hL : ¬ L ℓ := fun hL => by
          obtain ⟨c, y, hy, hd⟩ := hlink hx hL
          exact hpart ⟨c, y, hy, hd⟩
        obtain ⟨y, hy⟩ := tvar a.1 z
        have h₁ : (contracted hMGU R (siteColours L)).rayRef k q.val =
            some (Term.subst (principalSubst hMGU H a.1) (siteRay b ℓ (.var z))) := by
          rw [← hko, ← hcl]
          exact hray
        have hΨ : (frozenContraction hMGU L R).rayRef k q.val = some (siteRay b ℓ (.var y)) := by
          rw [frozenContraction_rayRef, h₁]
          show some (freezeRay L (siteRay b ℓ (principalSubst hMGU H a.1 z))) = _
          rw [hy, freezeRay_of_not_selected fun h =>
            hL ((hasSelectedColour_siteRay_iff (.var y)).mp h)]
        apply hκ
        show Term.subst μ (principalSubst hMGU H a.1 z) = _
        rw [hy]
        exact hμ hΨ
    obtain ⟨s, -, hsome, hgood⟩ := exists_good_star H.support H.acyclic o.property Bad hbad
    obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := hp s hsome
    have g₁ : κ s z = signTerm b :=
      Classical.byContradiction fun h => hgood p ⟨b, ℓ, z, hr, h⟩
    have g₂ : κ s z = signTerm (!b) :=
      Classical.byContradiction fun h => hgood p' ⟨!b, ℓ', z, hr', h⟩
    exact signTerm_ne b (g₁.symm.trans g₂)

end Core

/-! ## Closure under cut, with no count -/

section Closure


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **Closure under cut, with no count.** For members `f` of `⊢ A, Γ` and `g` of `⊢ A^⊥, Δ` that
pass their sign tests, the wired cut is a member of `⊢ Γ, Δ` that passes its sign test. The wired
cut is the frozen cut at the address of `g` of `f` relocated there (`wiredCut_of_admissible_left`),
a contraction of a forest (`cut_solvableForest`). Both have variable payloads
(`variablePayloads_of_signTest`) and polar conflicts (`polarConflict_of_signTest`), and every ray
at the cut is linked (coverage); so the contraction has variable payloads and polar conflicts
(`polar_frozenContraction`), which is the sign test of an admissible arrow (`signTest_of_polar`). -/
theorem signTested_wiredCut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    (hTf : Orthogonal (placedSites ((A, w) :: Γ)) (signTest ((A, w) :: Γ)) f)
    (hTg : Orthogonal (placedSites ((A.dual, v) :: Δ)) (signTest ((A.dual, v) :: Δ)) g) :
    placed (Γ ++ Δ) (wiredCut hMGU A w v f g) ∧
      Orthogonal (placedSites (Γ ++ Δ)) (signTest (Γ ++ Δ)) (wiredCut hMGU A w v f g) := by
  refine ⟨wiredCut_mem hMGU hap hf hg, ?_⟩
  have hΘf := placedApart_cutLeft hap
  have hΘg := placedApart_cutRight hap
  have af := isAdmissibleArrow_of_signTest hΘf hf hTf
  have ag := isAdmissibleArrow_of_signTest hΘg hg hTg
  -- `f` relocated to the address `v`
  have hap₁ : PlacedApart ((A, w) :: (A, v) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (List.sublist_append_left Γ Δ)))
  have hΘv : PlacedApart ((A, v) :: Γ) := hap₁.tail
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := (A, w) :: Γ) (Θ' := (A, v) :: Γ) rfl hΘf hΘv
    [] fun _ _ _ hc => absurd hc List.not_mem_nil
  obtain ⟨e⟩ := wiredCut_of_admissible_left hMGU hap₁ hf
    (af.admissible (A, w) List.mem_cons_self) hρ g
  have af' : IsAdmissibleArrow ((A, v) :: Γ) (ρ.relocate f) := af.relocate hρ
  have vf : VariablePayloads (ρ.relocate f) :=
    variablePayloads_relocate ρ hf.1.2 (variablePayloads_of_signTest hΘf hf hTf)
  have vg : VariablePayloads g := variablePayloads_of_signTest hΘg hg hTg
  -- the two, beside each other: a forest for the colours of the cut
  have hapΓΔ : PlacedApart (Γ ++ Δ) := hap.tail.tail
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hap.tail af'.arrow.mem hg
  have hloc := Located.disjointUnion af'.arrow.mem.1.2 hg.1.2
  have hv : VariablePayloads ((ρ.relocate f).disjointUnion g) :=
    variablePayloads_disjointUnion vf vg
  have hp : PolarConflict ((ρ.relocate f).disjointUnion g) := polarConflict_disjointUnion
    (polarConflict_relocate ρ (polarConflict_of_signTest hΘf hf hTf))
    (polarConflict_of_signTest hΘg hg hTg)
  -- every ray at the cut is linked
  have mkDual : ∀ {b : Bool} {ℓ : StableSite} {z z' : Nat}, formulaSites A v ℓ →
      Dual (siteColours (formulaSites A v)) (siteRay b ℓ (.var z)) (siteRay (!b) ℓ (.var z')) :=
    fun {b ℓ z z'} hℓ => by
      have hd : Dual selectStable (siteRay b ℓ (.var z)) (siteRay (!b) ℓ (.var z')) :=
        (dual_siteRay_iff (.var z) (.var z')).mpr
          ⟨(Bool.not_not b).symm, rfl, unifiable_var z _⟩
      exact ⟨(hasSelectedColour_siteRay_iff (.var z)).mpr hℓ,
        (hasSelectedColour_siteRay_iff (.var z')).mpr hℓ, hd.2.2⟩
  have hlink : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      ((ρ.relocate f).disjointUnion g).rayRef k p = some (siteRay b ℓ t) →
        formulaSites A v ℓ → ∃ (c : Nat × Nat) (y : Term signature),
          ((ρ.relocate f).disjointUnion g).rayRef c.1 c.2 = some y ∧
            Dual (siteColours (formulaSites A v)) (siteRay b ℓ t) y := by
    intro k p b ℓ t hx hℓ
    obtain ⟨z, rfl⟩ := hv hx
    have hℓ' : formulaSites A.dual v ℓ := by rw [formulaSites_dual]; exact hℓ
    have hsf : placedSign ((A, v) :: Γ) ℓ = leafSign A v ℓ :=
      placedSign_eq_leafSign hΘv (c := (A, v)) List.mem_cons_self hℓ
    have hsg : placedSign ((A.dual, v) :: Δ) ℓ = !leafSign A v ℓ :=
      (placedSign_eq_leafSign hΘg (c := (A.dual, v)) List.mem_cons_self hℓ').trans
        (leafSign_dual A v hℓ)
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · obtain ⟨rfl, -⟩ := sign_of_admissible hΘv af' hx
      obtain ⟨k', p', t', hy⟩ := ((admissibleAt_iff_leafSign.mp
        (ag.admissible (A.dual, v) List.mem_cons_self)) ℓ hℓ' _).mpr rfl
      obtain ⟨z', rfl⟩ := vg hy
      rw [show leafSign A.dual v ℓ = !placedSign ((A, v) :: Γ) ℓ by
        rw [leafSign_dual A v hℓ, hsf]] at hy
      exact ⟨(2 * k' + 1, p'), _, rayRef_odd hy, mkDual hℓ⟩
    · obtain ⟨rfl, -⟩ := sign_of_admissible hΘg ag hx
      obtain ⟨k', p', t', hy⟩ := ((admissibleAt_iff_leafSign.mp
        (af'.admissible (A, v) List.mem_cons_self)) ℓ hℓ _).mpr rfl
      obtain ⟨z', rfl⟩ := vf hy
      rw [show leafSign A v ℓ = !placedSign ((A.dual, v) :: Δ) ℓ by
        rw [hsg, Bool.not_not]] at hy
      exact ⟨(2 * k', p'), _, ProofStructure.rayRef_even hy, mkDual hℓ⟩
  obtain ⟨hv', hp'⟩ := polar_frozenContraction hMGU H hloc hv hp hlink
  -- the sign test of the frozen cut
  have e' : PlainSiteEquivalent (wiredCut hMGU A w v f g)
      (frozenCut hMGU (formulaSites A v) (ρ.relocate f) g) :=
    PlainSiteEquivalent.of_equivalent ⟨e⟩
  rw [orthogonal_erasedEquivalent_iff (ErasedEquivalent.of_equivalent ⟨e⟩)]
  exact signTest_of_polar hapΓΔ ((IsAdmissibleArrow.congr e').mp (af.comp hMGU hap ag)) hv' hp'

end Closure

end TranscendentalSyntax.MLL.LocalisedStellar
