import Calibration.AxiomRealisationExamples
import Calibration.RelocationNaturalityExamples
import TranscendentalSyntax.LocatedCut
import TranscendentalSyntax.LocatedComposition
import TranscendentalSyntax.ProofStructureCutElimination

/-!
# Two axioms cut along an atom: the located composition agrees with cut elimination

A calibration of `LocatedComposition` (#58, C3, gate 4), in #292's linear base at the stable
sites (counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not
ask for, under `hMGU`. A reconstruction (#58's evidence label 6). `sᵢ` is the address site of
`(i, ε)`. Here `P` and `Q` are **proof-net translations** (#294's stable vehicles of #136's
`axiomStructure`, relocated), not arbitrary semantic elements.

- **The premises, relocated** (`P_eq`, `Q_eq`). `P` is the axiom `⊢ X₀, X₀^⊥` with `Γ = X₀` at
  `0` and the cut formula `A = X₀^⊥` moved from `1` to `2`; `Q` is the axiom `⊢ X₀, X₀^⊥` with
  `A^⊥ = X₀` moved from `0` to `3` and `Δ = X₀^⊥` from `1` to `1`: `P = [+s₀(X), +s₂(X)]`,
  `Q = [+s₃(X), +s₁(X)]`, by `SiteRelocation.reindex` of the stable vehicle `ξ`.
- **The wiring** (`K_eq`): `K_{X₀^⊥}` between `2` and `3` is the one cut star `[−s₂(X), −s₃(X)]`.
- **Admissible** (`composite_admissible`): `P ⊎ K ⊎ Q` is, up to presentation
  (`composite_equiv`), `stableTriple s₀ s₂ s₃ s₁`, in the linear base at its four sites,
  and it consumes the interface `{s₂, s₃}`.
- **Observation is the identity** (`composite_linearAt`): its execution lies in `𝒰_{s₀, s₁}`, by
  `linearAt_executionRaw_of_consumes`; no ray is erased.
- **The result is the normal form's vehicle** (`composite_execution`): the execution of
  `P ⊎ K ⊎ Q` for the site colours is `ξ = [+s₀(X), +s₁(X)]`, up to equivalence of presentations,
  multiplicities included (`stableTriple_execution`).
- **Agreement with cut elimination** (`cutPair_typed`, `cutPair_reduces`, `cutPairNormal_stable`,
  `cutPair_cutElimination`). The proof-structure `cutPair` (axioms `(0, 1)`, `(2, 3)`, cut
  `(1, 2)`, labelled `X₀, X₀^⊥, X₀, X₀^⊥`) is well typed with the conclusions `X₀, X₀^⊥`; one
  ax/cut step reduces it to the axiom `(0, 3)`, whose stable vehicle is `ξ`. Independently, the
  library's ES2022 Thm 4.19 (#214), on Def 4.17's content coloured `±c`, gives the normal form's
  vehicle as the entries of its execution. So the stable composite and Def 4.17's execution both
  land on the normal form `(0, 3)`, the first counting classes, the second as sets of entries.
- **Membership, for this translation** (`composite_mem`): over #303's `posBasis`, the result is in
  `⟦⊢ X₀, X₀^⊥⟧` (`posBasis_axiom`). It comes from cut elimination and the realised axiom, not from
  a semantic cut rule, which fails by hand (`LocatedComposition`).
- **Inadmissible pairs.** #309's `[+s₀(X)] ⊎ ∅` does not consume `s₀` (`naive_not_consumes`). The
  member `∅ ∈ ⟦⊢ X₀, X₀^⊥⟧` (`empty_mem`) in place of `P` leaves `K`'s ray `−s₂(X)` without a
  partner (`empty_not_consumes`): consumption against every member of `⟦⊢ Γ, A⟧` is never met,
  so admissibility is pairwise, a property of the objects composed.

Not treated: compound cut formulas, Example 4.20 at the stable sites, other bases.
-/

namespace TranscendentalSyntax.MLL.LocatedCompositionExamples

open SourceStellar AxiomRealisationExamples RelocationNaturalityExamples SequentTestsExamples

/-- The address site `(i, ε)`. -/
abbrev s (i : Nat) : StableSite := axiomSite i

/-! ## The premises and the wiring -/

/-- `P = [+s₀(X), +s₂(X)]`, the axiom with its cut formula at `2`. -/
def P : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (stableRay true (s 0)) (stableRay true (s 2))]

/-- `Q = [+s₃(X), +s₁(X)]`, the axiom with its cut formula at `3`. -/
def Q : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (stableRay true (s 3)) (stableRay true (s 1))]

/-- `K = K_{X₀^⊥}` between the indices `2` and `3`. -/
def K : RawConstellation signature := cutWiring (.negAtom 0) 2 3

/-- **`K` is the one cut star `[−s₂(X), −s₃(X)]`.** -/
theorem K_eq : K = RawConstellation.ofList [cutStar (s 2) (s 3)] := rfl

/-- The swap of two indices. -/
def swapIndex (i j k : Nat) : Nat := if k = i then j else if k = j then i else k

theorem swapIndex_injective {i j : Nat} {k k' : Nat} (h : swapIndex i j k = swapIndex i j k') :
    k = k' := by
  unfold swapIndex at h
  repeat' split at h
  all_goals omega

private theorem mapRays_binaryStar (f : Term signature → Term signature) (t u : Term signature) :
    RawStar.mapRays f (binaryStar t u) = binaryStar (f t) (f u) := by
  show (⟨2, fun k => f (if k.val = 0 then t else u)⟩ : RawStar signature) =
    ⟨2, fun k => if k.val = 0 then f t else f u⟩
  congr 1
  funext k
  split <;> rfl

private theorem relocate_axiomVehicle (ρ : SiteRelocation) :
    ρ.relocate axiomVehicle = RawConstellation.ofList
      [binaryStar (stableRay true (ρ.map (s 0))) (stableRay true (ρ.map (s 1)))] := by
  show (RawConstellation.ofList [axiomStar]).mapRays ρ.ray = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [RawStar.mapRays ρ.ray (binaryStar _ _)] = _
  rw [mapRays_binaryStar, ρ.ray_stableRay, ρ.ray_stableRay]

/-- **`P` is the stable vehicle of the axiom, its index `1` moved to `2`.** -/
theorem P_eq : axiomStructure.stableVehicle? = some axiomVehicle ∧
    (SiteRelocation.reindex (swapIndex 1 2) swapIndex_injective).relocate axiomVehicle = P :=
  ⟨axiom_stableVehicle, relocate_axiomVehicle _⟩

/-- **`Q` is the stable vehicle of the axiom, its index `0` moved to `3`.** -/
theorem Q_eq :
    (SiteRelocation.reindex (swapIndex 0 3) swapIndex_injective).relocate axiomVehicle = Q :=
  relocate_axiomVehicle _

/-! ## The composite -/

/-- The four sites are as an ax/cut step needs. -/
theorem sites : StableTripleSites (s 0) (s 2) (s 3) (s 1) := ⟨by decide, by decide, by decide,
  by decide, by decide⟩

/-- **`P ⊎ K ⊎ Q` is the axiom–cut–axiom composite**, up to equivalence of presentations. -/
noncomputable def composite_equiv :
    (compose P K Q).PresentationEquiv (stableTriple (s 0) (s 2) (s 3) (s 1)) :=
  (((RawConstellation.ofListAppend _ _).symm.disjointUnion
      (RawConstellation.PresentationEquiv.refl Q)).trans
    (RawConstellation.ofListAppend _ _).symm)

/-- **The composite is admissible**: in the linear base at `{s₀, s₁} ∪ {s₂, s₃}`, and consuming
the interface `{s₂, s₃}`. -/
theorem composite_admissible :
    stableLocations.LinearAt selectStable
        (sitesUnion (fun ℓ => ℓ = s 0 ∨ ℓ = s 1) (fun ℓ => ℓ = s 2 ∨ ℓ = s 3))
        (stableTriple (s 0) (s 2) (s 3) (s 1)) ∧
      Consumes (stableTriple (s 0) (s 2) (s 3) (s 1)) (fun ℓ => ℓ = s 2 ∨ ℓ = s 3) :=
  ⟨stableTriple_linearAt sites, stableTriple_consumes sites⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Observation is the identity**: the execution lies in the linear universe at `{s₀, s₁}`. -/
theorem composite_linearAt :
    stableLocations.LinearAt selectStable (fun ℓ => ℓ = s 0 ∨ ℓ = s 1)
      (rayInjectiveExecutionRaw hMGU (stableTriple (s 0) (s 2) (s 3) (s 1)) selectStable) :=
  linearAt_executionRaw_of_consumes hMGU stableTriple_oneVariable composite_admissible.1
    composite_admissible.2

/-- **The executed composite is the normal form's vehicle `ξ = [+s₀(X), +s₁(X)]`**, up to
equivalence of presentations, multiplicities included. -/
theorem composite_execution :
    (rayInjectiveExecutionRaw hMGU (compose P K Q) selectStable).PresentationEquivalent
      axiomVehicle := by
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    composite_equiv
  obtain ⟨e₂⟩ := stableTriple_execution sites hMGU
  exact ⟨e₁.trans e₂⟩

/-- **Over `posBasis` the result is in `⟦⊢ X₀, X₀^⊥⟧`**, as the realised axiom is. -/
theorem composite_mem :
    (posBasis.sequent [.atom 0, .negAtom 0]).carrier
      (rayInjectiveExecutionRaw hMGU (compose P K Q) selectStable) :=
  let ⟨e⟩ := composite_execution hMGU
  IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ e.symm (posBasis_axiom 0)

/-! ## Cut elimination -/

/-- **The two axioms and the cut** `(1, 2)`. -/
def cutPair : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := [(1, 2)]

/-- The labels `X₀, X₀^⊥, X₀, X₀^⊥`. -/
def cutPairLabel (v : Fin 4) : Formula := if v.val % 2 = 0 then .atom 0 else .negAtom 0

/-- **`cutPair` is well typed, with the conclusions `X₀, X₀^⊥`.** -/
theorem cutPair_typed :
    cutPair.WellTyped cutPairLabel = true ∧
      cutPair.conclusions.map cutPairLabel = [.atom 0, .negAtom 0] := by
  decide

/-- **Its normal form**, the axiom `(0, 3)`. -/
def cutPairNormal : ProofStructure 4 := cutPair.reduceAxiom 1 0 2 3

/-- **One ax/cut step reduces it to its normal form**, which has no cut. -/
theorem cutPair_reduces : CutStep cutPair cutPairNormal ∧ cutPairNormal.cuts = [] :=
  ⟨.axiomCut _ 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **The normal form's stable vehicle is `ξ`**: its conclusions are `0` and `3`, at the indices
`0` and `1`. -/
theorem cutPairNormal_stable :
    cutPairNormal.conclusions.map cutPairLabel = [.atom 0, .negAtom 0] ∧
      cutPairNormal.stableVehicle? = some axiomVehicle := by
  have ha : cutPairNormal.address? 0 = some (0, []) ∧ cutPairNormal.address? 3 = some (3, []) := by
    decide
  refine ⟨by decide, ?_⟩
  have e : cutPairNormal.stableAxiomStar? (0, 3) = some axiomStar := by
    simp only [ProofStructure.stableAxiomStar?, ha.1, ha.2]
    rfl
  simp only [ProofStructure.stableVehicle?, show cutPairNormal.axioms = [(0, 3)] by decide,
    List.mapM_cons, List.mapM_nil, e]
  rfl

/-- **ES2022 Thm 4.19 for `cutPair`** (#214): the entries of the execution of Def 4.17's content
for `{±c}` are the stars of the normal form's vehicle. -/
theorem cutPair_cutElimination {Φ : RawConstellation signature}
    (hΦ : cutPair.computationalContent? = some Φ) :
    ∃ V, cutPairNormal.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU Φ selectC = V.starEntries :=
  executionEntries_cutElimination_vehicle hMGU hΦ (cutPair_reduces.1.reduces) cutPair_reduces.2

/-- **`cutPair` has computational content**, so the comparison above is not conditional. -/
theorem cutPair_content_isSome : cutPair.computationalContent?.isSome = true := by decide

/-- **ES2022 Thm 4.19 on `cutPair`, with its content witnessed**: the content exists, and its
execution's entries are those of the normal form's vehicle. Sets of entries, not multiplicities;
this is not a formal relation between this `±c` execution and the `selectStable` execution of
`stableTriple_execution`, only two results that land on the same normal form. -/
theorem cutPair_cutElimination_witnessed :
    ∃ Φ V, cutPair.computationalContent? = some Φ ∧ cutPairNormal.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU Φ selectC = V.starEntries := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp cutPair_content_isSome
  obtain ⟨V, hV, he⟩ := cutPair_cutElimination hMGU hΦ
  exact ⟨Φ, V, hΦ, hV, he⟩

/-! ## Inadmissible pairs -/

/-- **#309's naive composite `[+s₀(X)] ⊎ ∅` does not consume `s₀`.** -/
theorem naive_not_consumes :
    ¬ Consumes ((single true (s 0)).disjointUnion (emptyConstellation signature))
      (fun ℓ => ℓ = s 0) := by
  let r : IndexedRay (single true (s 0)) 0 :=
    { count := 1, star := fun _ => stableRay true (s 0), found := rfl,
      index := ⟨0, Nat.one_pos⟩ }
  exact not_consumes_of_unlinked
    (unlinked_disjointUnion_empty_right single_unlinked)
    (r.relabel (RawConstellation.disjointUnion_even _ _ 0)) (Or.inl ⟨s 0, rfl⟩)
    ⟨s 0, rfl, stableRay_at _ _⟩

/-- **`∅` is a member of `⟦⊢ X₀, X₀^⊥⟧`**, as of every located behaviour. -/
theorem empty_mem :
    (posBasis.sequent [.atom 0, .negAtom 0]).carrier (emptyConstellation signature) :=
  IndexedBehaviour.empty_mem baseUniverse_linearBase _

/-- `K ⊎ Q`, beside `∅` in place of `P`. -/
def emptyComposite : RawConstellation signature :=
  RawConstellation.ofList [cutStar (s 2) (s 3), binaryStar (stableRay true (s 3)) (stableRay true (s 1))]

/-- **`∅ ⊎ K ⊎ Q` is `K ⊎ Q`**, up to equivalence of presentations. -/
noncomputable def emptyComposite_equiv :
    (compose (emptyConstellation signature) K Q).PresentationEquiv emptyComposite :=
  ((RawConstellation.disjointUnion_empty_left K).disjointUnion
      (RawConstellation.PresentationEquiv.refl Q)).trans
    (RawConstellation.ofListAppend [cutStar (s 2) (s 3)] _).symm

/-- **With `∅` in place of `P`, the interface is not consumed**: `K`'s ray `−s₂(X)` has no
partner in `K ⊎ Q`, whose other rays are `−s₃(X)`, `+s₃(X)` and `+s₁(X)`. -/
theorem empty_not_consumes : ¬ Consumes emptyComposite (fun ℓ => ℓ = s 2 ∨ ℓ = s 3) := by
  intro hc
  let r : IndexedRay emptyComposite 0 :=
    { count := 2, star := (cutStar (s 2) (s 3)).2, found := rfl, index := ⟨0, by decide⟩ }
  obtain ⟨k, t, hd⟩ := hc r (Or.inl ⟨s 2, rfl⟩) ⟨s 2, Or.inl rfl, stableRay_at _ _⟩
  have hk : k < 2 := by
    have := RawConstellation.ofList_isSome_iff.mp t.isSome
    simpa using this
  have hk' : k = 0 ∨ k = 1 := by omega
  have hm : t.index.val = 0 ∨ t.index.val = 1 := by
    have h₁ : t.count = 2 := by
      rcases hk' with rfl | rfl
      · exact congrArg Sigma.fst (Option.some.inj t.found.symm)
      · exact congrArg Sigma.fst (Option.some.inj t.found.symm)
    have := t.index.isLt
    omega
  change Dual selectStable (stableRay false (s 2)) t.value at hd
  rcases hk' with rfl | rfl
  · rw [IndexedRay.value_of_binaryStar t rfl] at hd
    rcases hm with e | e <;> simp only [e] at hd <;>
      simp [dual_stableRay_iff] at hd
  · rw [IndexedRay.value_of_binaryStar t rfl] at hd
    rcases hm with e | e <;> simp only [e] at hd <;>
      simp [dual_stableRay_iff] at hd

end TranscendentalSyntax.MLL.LocatedCompositionExamples
