import Probe.PolycategoryCoverageTests

/-!
# Probe (research only, #58 C3): the sign-tested behaviours are closed under cut (P9 d′, step 4)

Track P. Every result is [Lean].

For members `f` of `⊢ A, Γ` (`A` at `w`) and `g` of `⊢ A^⊥, Δ` (`A^⊥` at `v`), all addresses
apart, both sequents with `2(k⊗ + 1) = n`, `f` passing `signTest ((A, w) :: Γ)` and `g` passing
`signTest ((A^⊥, v) :: Δ)`: the wired cut `wiredCut hMGU A w v f g` is a member of `⊢ Γ, Δ` that
passes `signTest (Γ ++ Δ)`, and `⊢ Γ, Δ` has the count. Two proofs.

**Step 0** (`count_cut`). `n_Γ + n_Δ = 2(k⊗(Γ, Δ) + 1)`: `A` and `A^⊥` have `n_A` leaves each,
and `k⊗(A) + k⊗(A^⊥) = k⊗(A) + k⅋(A) = n_A − 1` (`tensorCount_add_parCount`, `tensorCount_dual`).

**Route 1, through the definable arrows** (`wiredCut_signTest_of_definable`). The counts make `f`
and `g` definable up to `~E` (`signTest_iff_definable_of_placed`); the definable arrows compose
(`IsDefinableArrow.comp`); `~E` passes through the cut (`sameErased_wiredCut`); a definable arrow
passes the sign test. `IsDefinableArrow.comp` goes through derivations: a definable arrow is the
interpretation of a derivation (`definable_placed_iff_equivalent`, from the model's completeness
for oriented linkings, which gives a derivation), and the wired cut of two interpretations is the
interpretation of the cut (`wiredCut_interp_equivalent`: the composed linking is the linking of a
derivation by sequentialisation, in `exists_composition`; the contraction of the paths of wires is
the library's `PairReduces.execution`, in `execution_of_composes`).

**Route 2, from interaction** (`wiredCut_signTest`). No derivation of the premises or of the
composite, no correctness of linkings and no definable arrow. A derivation enters only where every
use of the wired cut has one: the cut wiring is a member of `⊢ A^⊥, A` (`placed_cutWires`, through
the vehicle of the η-expansion), inside `wiredCut_mem` and `exWiredCut_equivalent`.
- `erasePlain_wires_of_signTest`: `E f` and `E g` are admissible (the sign test, no count) and
  wire-shaped (each star holds two leaves in conflict, and with the count no star holds three:
  `wireShaped_of_conflict`). **This is the only use of the counts.**
- `wireShaped_wiredCut`, with no count: the wired cut of two wire-shaped admissible arrows is
  wire-shaped. The wired cut is its executed form (`exWiredCut_equivalent`). The two arrows and the
  cut wiring present one list of wires (`exists_ofPairs`), with distinct signed sites and both signs
  at each leaf of the cut (coverage, and the cut wires). The cut is a member of `⊢ Γ, Δ`
  (`wiredCut_mem`), so it has finitely many stars, so the list has finitely many classes
  (`finiteClasses_of_execution`): its wires make no cycle. The library's contraction of paths of
  wires (`exists_pairReduces_linkless`, `PairReduces.execution`) presents the execution as the list
  of wires between the free ends, which are leaves of `⊢ Γ, Δ`; the signs stay opposite along a
  path (`opposed_of_pairReduces`), and freezing at the cut changes nothing.
- `wiredCut_stars`: so each star of the composite is `[σℓ ℓ(x), σℓ' ℓ'(x)]`, with `ℓ`, `ℓ'`
  leaves of `⊢ Γ, Δ` outside the cut, `σ = placedSign (Γ ++ Δ)` their members' signs, which are
  opposite, and one variable: the two ends of a contracted path under its principal solution. Its
  payloads unify with the colours and it is in conflict: the star-wise condition of
  `orthogonal_placedTest_iff`, with admissibility from `IsAdmissibleArrow.comp`.

**Where the count is used.** In both routes only to make the premises wire-shaped (in route 1 inside
`signTest_iff_definable_of_placed`). The contraction step needs wire shape: `PairReduces` contracts
lists of wires, two rays to a star. The count of `⊢ Γ, Δ` is not used; it follows (`count_cut`), so
the closure can be iterated.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` because the cut executes.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFrozenCut (wiredCut wiredCut_mem placedApart_of_snd_sublist)
open ProbeDerivations (WireShaped)

/-! ## Step 0: the count is kept by the cut -/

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

theorem placedLeaves_cons (C : Formula) (w : SequentVertex) (Θ : Placement) :
    placedLeaves ((C, w) :: Θ) = leafCount C + placedLeaves Θ := by
  simp [placedLeaves]

theorem placedTensors_cons (C : Formula) (w : SequentVertex) (Θ : Placement) :
    placedTensors ((C, w) :: Θ) = tensorCount C + placedTensors Θ := by
  simp [placedTensors]

theorem placedLeaves_append (Θ₁ Θ₂ : Placement) :
    placedLeaves (Θ₁ ++ Θ₂) = placedLeaves Θ₁ + placedLeaves Θ₂ := by
  simp [placedLeaves, List.sum_append]

theorem placedTensors_append (Θ₁ Θ₂ : Placement) :
    placedTensors (Θ₁ ++ Θ₂) = placedTensors Θ₁ + placedTensors Θ₂ := by
  simp [placedTensors, List.sum_append]

/-- **Step 0: the count is kept by the cut.** If `⊢ A, Γ` and `⊢ A^⊥, Δ` have `2(k⊗ + 1) = n`, so
has `⊢ Γ, Δ`: `A` and `A^⊥` have `n_A` leaves each and `n_A − 1` tensors between them. -/
theorem count_cut (h₁ : 2 * (placedTensors ((A, w) :: Γ) + 1) = placedLeaves ((A, w) :: Γ))
    (h₂ : 2 * (placedTensors ((A.dual, v) :: Δ) + 1) = placedLeaves ((A.dual, v) :: Δ)) :
    2 * (placedTensors (Γ ++ Δ) + 1) = placedLeaves (Γ ++ Δ) := by
  rw [placedTensors_cons, placedLeaves_cons] at h₁ h₂
  rw [placedTensors_append, placedLeaves_append]
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_dual A
  have e₃ := leafCount_dual A
  omega

end Count

/-! ## Route 1: through the definable arrows -/

section Definability

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

theorem placedApart_cutLeft (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) :
    PlacedApart ((A, w) :: Γ) :=
  hap.sublist (.cons_cons _ (.cons _ (List.sublist_append_left Γ Δ)))

theorem placedApart_cutRight (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) :
    PlacedApart ((A.dual, v) :: Δ) :=
  placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hap

/-- **Route 1: closure under cut, through the definable arrows.** For members `f` of `⊢ A, Γ` and
`g` of `⊢ A^⊥, Δ` that pass their sign tests, both sequents with `2(k⊗ + 1) = n`, the wired cut is
a member of `⊢ Γ, Δ` that passes its sign test. The counts are used to make `f` and `g` definable
up to `~E` (`signTest_iff_definable_of_placed`); the definable arrows compose
(`IsDefinableArrow.comp`, through derivations); `~E` passes through the cut
(`sameErased_wiredCut`); a definable arrow passes the sign test, with no count. -/
theorem wiredCut_signTest_of_definable (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hnf : 2 * (placedTensors ((A, w) :: Γ) + 1) = placedLeaves ((A, w) :: Γ))
    (hng : 2 * (placedTensors ((A.dual, v) :: Δ) + 1) = placedLeaves ((A.dual, v) :: Δ))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    (hTf : Orthogonal (placedSites ((A, w) :: Γ)) (signTest ((A, w) :: Γ)) f)
    (hTg : Orthogonal (placedSites ((A.dual, v) :: Δ)) (signTest ((A.dual, v) :: Δ)) g) :
    placed (Γ ++ Δ) (wiredCut hMGU A w v f g) ∧
      Orthogonal (placedSites (Γ ++ Δ)) (signTest (Γ ++ Δ)) (wiredCut hMGU A w v f g) := by
  obtain ⟨f', hf', ef⟩ := (signTest_iff_definable_of_placed (placedApart_cutLeft hap)
    (List.cons_ne_nil _ _) hnf hf).mpr hTf
  obtain ⟨g', hg', eg⟩ := (signTest_iff_definable_of_placed (placedApart_cutRight hap)
    (List.cons_ne_nil _ _) hng hg).mpr hTg
  refine ⟨wiredCut_mem hMGU hap hf hg, ?_⟩
  rw [orthogonal_sameErased_iff (sameErased_wiredCut hMGU (A := A) (w := w) (w' := v) ef eg)]
  exact orthogonal_signTest_of_definable hap.tail.tail (hf'.comp hMGU hap hg')

end Definability

/-! ## Lists of wires -/

section Pairs

/-- **The two signed sites of each pair have opposite signs.** -/
def Opposed (l : List (SignedSite × SignedSite)) : Prop := ∀ e ∈ l, e.2.1 = !e.1.1

/-- **A contraction keeps opposite signs**: `[w, x]` and `[x̄, z]` give `[w, z]`. -/
theorem opposed_of_pairStep {l l' : List (SignedSite × SignedSite)} (h : PairStep l l')
    (ho : Opposed l) : Opposed l' := by
  obtain ⟨hp, h₁, h₂⟩ := h
  rename_i rest e₁ e₂ w x z
  have mem : ∀ e, e ∈ e₁ :: e₂ :: rest → e.2.1 = !e.1.1 := fun e he => ho e (hp.mem_iff.mpr he)
  have o₁ := mem e₁ List.mem_cons_self
  have o₂ := mem e₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · have hx : x.1 = !w.1 := by
      rcases h₁ with rfl | rfl
      · exact o₁
      · have o : w.1 = !x.1 := o₁
        rw [o, Bool.not_not]
    have hz : z.1 = x.1 := by
      rcases h₂ with rfl | rfl
      · have o : z.1 = !!x.1 := o₂
        rw [o, Bool.not_not]
      · have o : (!x.1) = !z.1 := o₂
        cases hx' : x.1 <;> cases hz' : z.1 <;> simp_all
    show z.1 = !w.1
    rw [hz, hx]
  · exact mem e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))

theorem opposed_of_pairReduces {l E : List (SignedSite × SignedSite)} (h : PairReduces l E)
    (ho : Opposed l) : Opposed E := by
  induction h with
  | refl => exact ho
  | step hs _ ih => exact ih (opposed_of_pairStep hs ho)

/-- **A list of wires of opposite signs is wire-shaped.** -/
theorem wireShaped_ofPairs {l : List (SignedSite × SignedSite)} (h : Opposed l) :
    WireShaped (ofPairs l) := by
  intro k s hs
  have hs' : (l.map pairStar)[k]? = some s := hs
  rw [List.getElem?_map] at hs'
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs'
  refine ⟨e.1.1, e.1.2, e.2.2, 0, ?_⟩
  have ho := h e (List.mem_of_getElem? he)
  show binaryStar (stableRay e.1.1 e.1.2) (stableRay e.2.1 e.2.2) = _
  rw [ho]
  rfl

/-- **A list of wires is located at the sites of its signed sites.** -/
theorem located_ofPairs_of {L : StableSite → Prop} {l : List (SignedSite × SignedSite)}
    (h : ∀ y ∈ pairEnds l, L y.2) : Located L (ofPairs l) := fun _ _ _ hx => by
  obtain ⟨-, y, hy, rfl⟩ := rayRef_ofPairs_lt hx
  exact .inl ⟨y.1, y.2, X, h y (List.mem_of_getElem? hy), plainTerm_X, rfl⟩

/-- **Distinct signed sites in a list of pairs**, from the pairs of distinct indices. -/
theorem nodup_pairEnds_map {α : Type} (f : α → SignedSite × SignedSite) : ∀ {L : List α},
    L.Nodup → (∀ a ∈ L, (f a).1 ≠ (f a).2) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y, (y = (f a).1 ∨ y = (f a).2) →
      (y = (f b).1 ∨ y = (f b).2) → False) → (pairEnds (L.map f)).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: L, hnd, h₁, h₂ => by
      have ha : a ∉ L := (List.nodup_cons.mp hnd).1
      have notin : ∀ y, (y = (f a).1 ∨ y = (f a).2) → y ∉ pairEnds (L.map f) := fun y hy hm => by
        obtain ⟨e, he, hy'⟩ := mem_pairEnds.mp hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
        exact h₂ a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
          (fun e => ha (e ▸ hb)) y hy hy'
      show ((f a).1 :: (f a).2 :: pairEnds (L.map f)).Nodup
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨notin _ (.inr rfl),
        nodup_pairEnds_map f (List.nodup_cons.mp hnd).2
          (fun b hb => h₁ b (List.mem_cons_of_mem _ hb))
          (fun b hb c hc => h₂ b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))⟩⟩
      rcases List.mem_cons.mp hm with e | hm
      · exact h₁ a List.mem_cons_self e
      · exact notin _ (.inl rfl) hm

/-- **Finitely many classes, from finitely many stars of the execution**: each class has its star
at its own code. -/
theorem finiteClasses_of_execution
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {Φ : RawConstellation signature} {B : Bool → Nat → Prop} {N : Nat}
    (h : (rayInjectiveExecutionRaw hMGU Φ B).SupportBelow N) : Φ.FiniteClasses B := by
  classical
  refine ⟨(List.range N).filterMap fun k =>
    if hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B, d.val.val.natCode = k
    then some (Classical.choose hk) else none, fun d => ?_⟩
  have hd : (rayInjectiveExecutionRaw hMGU Φ B d.val.val.natCode).isSome := by
    unfold rayInjectiveExecutionRaw RawConstellation.ofFamily
    rw [dite_eq_left ⟨d, rfl⟩]
    rfl
  have hk : ∃ d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      d'.val.val.natCode = d.val.val.natCode := ⟨d, rfl⟩
  refine List.mem_filterMap.mpr ⟨_, List.mem_range.mpr (h _ hd), ?_⟩
  rw [dite_eq_left hk]
  exact congrArg some (RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (Classical.choose_spec hk))

/-- **A wire-shaped constellation with finitely many stars and one ray at each signed site presents
a list of wires**: the signed sites of its rays, distinct, with opposite signs in each pair. -/
theorem exists_ofPairs {Φ : RawConstellation signature} (hw : WireShaped Φ) {N : Nat}
    (hN : Φ.SupportBelow N)
    (hinj : ∀ {k p k' p' : Nat} {b : Bool} {ℓ : StableSite} {t t' : Term signature},
      Φ.rayRef k p = some (siteRay b ℓ t) → Φ.rayRef k' p' = some (siteRay b ℓ t') →
        (k, p) = (k', p')) :
    ∃ l, Φ.PresentationEquivalent (ofPairs l) ∧ (pairEnds l).Nodup ∧ Opposed l ∧
      ∀ y : SignedSite, y ∈ pairEnds l ↔ ∃ k p t, Φ.rayRef k p = some (siteRay y.1 y.2 t) := by
  -- the pair of each star
  have hpair : ∀ k, ∃ e : SignedSite × SignedSite, e.2.1 = !e.1.1 ∧ ∀ s, Φ k = some s →
      ∃ x, s = binaryStar (siteRay e.1.1 e.1.2 (.var x)) (siteRay e.2.1 e.2.2 (.var x)) := by
    intro k
    cases hk : Φ k with
    | none => exact ⟨((true, .address (0, [])), (false, .address (0, []))), rfl,
        fun s h => by cases h⟩
    | some s =>
        obtain ⟨b, ℓ, ℓ', x, rfl⟩ := hw k s hk
        exact ⟨((b, ℓ), (!b, ℓ')), rfl, fun s' h => ⟨x, (Option.some.inj h).symm⟩⟩
  obtain ⟨pair, hpair⟩ := Classical.axiomOfChoice hpair
  let enum : List Nat := (List.range N).filter fun k => (Φ k).isSome
  have hmem : ∀ k, k ∈ enum ↔ (Φ k).isSome := fun k => by
    simp only [enum, List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hnd : enum.Nodup := List.nodup_range.filter _
  -- the rays of a star are its pair's
  have rays : ∀ {k}, (Φ k).isSome → ∃ x, Φ k = some (binaryStar
      (siteRay (pair k).1.1 (pair k).1.2 (.var x)) (siteRay (pair k).2.1 (pair k).2.2 (.var x))) :=
    fun {k} hk => by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨x, rfl⟩ := (hpair k).2 s hs
      exact ⟨x, hs⟩
  have ends : ∀ y : SignedSite, y ∈ pairEnds (enum.map pair) ↔
      ∃ k p t, Φ.rayRef k p = some (siteRay y.1 y.2 t) := by
    intro y
    constructor
    · intro hy
      obtain ⟨e, he, hy⟩ := mem_pairEnds.mp hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨x, hs⟩ := rays ((hmem k).mp hk)
      rcases hy with rfl | rfl
      · exact ⟨k, 0, _, rayRef_binary_zero hs⟩
      · exact ⟨k, 1, _, rayRef_binary_one hs⟩
    · rintro ⟨k, p, t, h⟩
      have hk := RawConstellation.isSome_of_rayRef h
      obtain ⟨x, hs⟩ := rays hk
      refine mem_pairEnds.mpr ⟨pair k, List.mem_map_of_mem ((hmem k).mpr hk), ?_⟩
      rcases rayRef_binary hs h with ⟨-, e⟩ | ⟨-, e⟩
      · obtain ⟨e₁, e₂, -⟩ := siteRay_inj e
        exact .inl (Prod.ext e₁ e₂)
      · obtain ⟨e₁, e₂, -⟩ := siteRay_inj e
        exact .inr (Prod.ext e₁ e₂)
  refine ⟨enum.map pair, ?_, ?_, ?_, ends⟩
  · -- the presentation
    have e : (enum.map pair).map pairStar =
        (enum.map fun k => (k, pairStar (pair k))).map Prod.snd := by
      simp only [List.map_map]
      rfl
    show Φ.PresentationEquivalent (RawConstellation.ofList ((enum.map pair).map pairStar))
    rw [e]
    have fst : (enum.map fun k => (k, pairStar (pair k))).map Prod.fst = enum := by
      rw [List.map_map]
      exact List.map_id' enum
    refine presents_ofList _ (by rw [fst]; exact hnd) (fun j => ?_) (fun e he => ?_)
    · rw [fst]
      exact (hmem j).symm
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨x, hs⟩ := rays ((hmem k).mp hk)
      refine ⟨_, hs, ?_⟩
      obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(x, 0)] (by simp)
      have hx : ρ.forward x = 0 := hρ (x, 0) List.mem_cons_self
      refine ⟨⟨IndexBijection.identity _, ρ, fun i => ?_⟩⟩
      match i with
      | ⟨0, _⟩ =>
          show siteRay _ _ (.var (ρ.forward x)) = siteRay _ _ X
          rw [hx]
          rfl
      | ⟨1, _⟩ =>
          show siteRay _ _ (.var (ρ.forward x)) = siteRay _ _ X
          rw [hx]
          rfl
  · -- distinct signed sites
    refine nodup_pairEnds_map pair hnd (fun k _ e => ?_) (fun k hk k' hk' hne y hy hy' => ?_)
    · have := congrArg Prod.fst e
      rw [(hpair k).1] at this
      cases h : (pair k).1.1 <;> simp [h] at this
    · have ray : ∀ {k}, k ∈ enum → (y = (pair k).1 ∨ y = (pair k).2) →
          ∃ p t, Φ.rayRef k p = some (siteRay y.1 y.2 t) := fun {k} hk hy => by
        obtain ⟨x, hs⟩ := rays ((hmem k).mp hk)
        rcases hy with rfl | rfl
        · exact ⟨0, _, rayRef_binary_zero hs⟩
        · exact ⟨1, _, rayRef_binary_one hs⟩
      obtain ⟨p, t, h⟩ := ray hk hy
      obtain ⟨p', t', h'⟩ := ray hk' hy'
      exact hne (congrArg Prod.fst (hinj h h'))
  · -- opposite signs
    intro e he
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
    exact (hpair k).1

end Pairs

/-! ## Route 2: the composite of two lists of wires -/

section Wires

open LocalisedStellar.CutWiring (litNeg cutWirePairs cutWirePairs_eq_map)
open LocalisedStellar.TreeExecution (freeze)
open LocalisedStellar.FrozenCutStages (siteOr)
open ProbeFrozenCut (exWiredCut exWiredCut_equivalent wiring formulaSites_iff_route
  leafSign_route admissibleAt_iff_leafSign)
open ProbeResidual (wirePairAt_eq)

variable {A : Formula} {w v : SequentVertex}

/-- **The signed sites of the cut wires**: at the leaf `π` of `A`, `litNeg A π` at `w` and its
opposite at `v`. -/
theorem mem_pairEnds_cutWirePairs {y : SignedSite} : y ∈ pairEnds (cutWirePairs A w v) ↔
    ∃ π ∈ A.leafRoutes, y = (litNeg A π, .address (w.1, w.2 ++ π)) ∨
      y = (!litNeg A π, .address (v.1, v.2 ++ π)) := by
  rw [← cutWirePairs_eq_map, mem_pairEnds]
  constructor
  · rintro ⟨e, he, hy⟩
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp he
    rw [wirePairAt_eq] at hy
    exact ⟨π, hπ, hy⟩
  · rintro ⟨π, hπ, hy⟩
    exact ⟨_, List.mem_map_of_mem hπ, by rw [wirePairAt_eq]; exact hy⟩

theorem opposed_cutWirePairs : Opposed (cutWirePairs A w v) := by
  intro e he
  rw [← cutWirePairs_eq_map] at he
  obtain ⟨π, -, rfl⟩ := List.mem_map.mp he
  rw [wirePairAt_eq]

theorem nodup_pairEnds_cutWirePairs (hwv : MLL.Apart (Below w) (Below v)) :
    (pairEnds (cutWirePairs A w v)).Nodup := by
  rw [← cutWirePairs_eq_map]
  refine nodup_pairEnds_map _ (Formula.leafRoutes_nodup A) (fun π _ e => ?_)
    (fun π _ π' _ hne y hy hy' => ?_)
  · rw [wirePairAt_eq] at e
    exact hwv _ ⟨π, rfl⟩ ⟨π, congrArg Prod.snd e⟩
  · rw [wirePairAt_eq] at hy hy'
    have route : ∀ {u : SequentVertex} {ρ ρ' : List Branch},
        StableSite.address (u.1, u.2 ++ ρ) = .address (u.1, u.2 ++ ρ') → ρ = ρ' := fun e =>
      List.append_cancel_left (congrArg Prod.snd (StableSite.address.inj e))
    rcases hy with rfl | rfl <;> rcases hy' with e | e
    · exact hne (route (congrArg Prod.snd e))
    · exact hwv _ ⟨π, rfl⟩ ⟨π', congrArg Prod.snd e⟩
    · exact hwv _ ⟨π', rfl⟩ ⟨π, (congrArg Prod.snd e).symm⟩
    · exact hne (route (congrArg Prod.snd e))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **An admissible arrow has one ray at each signed site**: its rays have the members' signs,
and there is one at each site. -/
theorem signedSite_inj {Θ : Placement} {Φ : RawConstellation signature}
    (h : IsAdmissibleArrow Θ Φ) {k p k' p' : Nat} {b : Bool} {ℓ : StableSite}
    {t t' : Term signature} (hx : Φ.rayRef k p = some (siteRay b ℓ t))
    (hx' : Φ.rayRef k' p' = some (siteRay b ℓ t')) : (k, p) = (k', p') := by
  obtain ⟨rfl, -⟩ := sign_of_admissible h.arrow.apart h hx
  exact (placed_atMostOneRayPerSite h.arrow.apart h.arrow.mem).eq hx hx'

/-- **The wired cut of two wire-shaped admissible arrows is wire-shaped.** No count. The arrows
and the cut wiring are one list of wires; the cut is a member, so the list has finitely many
classes; the library's contraction of paths of wires gives the execution. -/
theorem wireShaped_wiredCut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsAdmissibleArrow ((A, w) :: Γ) f) (hg : IsAdmissibleArrow ((A.dual, v) :: Δ) g)
    (wf : WireShaped f) (wg : WireShaped g) : WireShaped (wiredCut hMGU A w v f g) := by
  have hΘf := hf.arrow.apart
  have hΘg := hg.arrow.apart
  -- the sites
  have aw : ∀ ℓ, formulaSites A w ℓ → ¬ formulaSites A v ℓ ∧ ¬ placedSites (Γ ++ Δ) ℓ :=
    fun ℓ hℓ => ⟨fun h => hap.head (A, v) List.mem_cons_self ℓ (formulaSites_below _ _ hℓ)
        (formulaSites_below _ _ h),
      fun ⟨c, hc, h⟩ => hap.head c (List.mem_cons_of_mem _ hc) ℓ (formulaSites_below _ _ hℓ)
        (formulaSites_below _ _ h)⟩
  have av : ∀ ℓ, formulaSites A v ℓ → ¬ placedSites (Γ ++ Δ) ℓ := fun ℓ hℓ ⟨c, hc, h⟩ =>
    hap.tail.head c hc ℓ (formulaSites_below _ _ hℓ) (formulaSites_below _ _ h)
  have aΓΔ : ∀ ℓ, placedSites Γ ℓ → ¬ placedSites Δ ℓ :=
    ProbeBlockDecomposition.placedSites_append_apart hap.tail.tail
  have inΓ : ∀ {ℓ}, placedSites Γ ℓ → placedSites (Γ ++ Δ) ℓ :=
    fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩
  have inΔ : ∀ {ℓ}, placedSites Δ ℓ → placedSites (Γ ++ Δ) ℓ :=
    fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_right _ hc, h⟩
  -- the rays of `f` and `g`, and their coverage of the cut
  have Ff : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      f.rayRef k p = some (siteRay b ℓ t) →
        (formulaSites A w ℓ ∧ b = leafSign A w ℓ) ∨ placedSites Γ ℓ := fun {k p b ℓ t} hx => by
    obtain ⟨rfl, c, hc, hℓ⟩ := sign_of_admissible hΘf hf hx
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl ⟨hℓ, placedSign_eq_leafSign hΘf List.mem_cons_self hℓ⟩
    · exact .inr ⟨c, hc, hℓ⟩
  have Fg : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      g.rayRef k p = some (siteRay b ℓ t) →
        (formulaSites A v ℓ ∧ b = !leafSign A v ℓ) ∨ placedSites Δ ℓ := fun {k p b ℓ t} hx => by
    obtain ⟨rfl, c, hc, hℓ⟩ := sign_of_admissible hΘg hg hx
    rcases List.mem_cons.mp hc with rfl | hc
    · have hℓ' : formulaSites A v ℓ := by rw [← formulaSites_dual]; exact hℓ
      exact .inl ⟨hℓ', (placedSign_eq_leafSign hΘg List.mem_cons_self hℓ).trans
        (leafSign_dual A v hℓ')⟩
    · exact .inr ⟨c, hc, hℓ⟩
  have Cf : ∀ {ℓ}, formulaSites A w ℓ →
      ∃ k p t, f.rayRef k p = some (siteRay (leafSign A w ℓ) ℓ t) := fun hℓ =>
    ((admissibleAt_iff_leafSign.mp (hf.admissible (A, w) List.mem_cons_self)) _ hℓ _).mpr rfl
  have Cg : ∀ {ℓ}, formulaSites A v ℓ →
      ∃ k p t, g.rayRef k p = some (siteRay (!leafSign A v ℓ) ℓ t) := fun {ℓ} hℓ => by
    have hℓ' : formulaSites A.dual v ℓ := by rw [formulaSites_dual]; exact hℓ
    have := ((admissibleAt_iff_leafSign.mp (hg.admissible (A.dual, v) List.mem_cons_self)) _
      hℓ' _).mpr rfl
    rwa [leafSign_dual A v hℓ] at this
  -- the cut wires
  have FK : ∀ {y : SignedSite}, y ∈ pairEnds (cutWirePairs A w v) →
      (formulaSites A w y.2 ∧ y.1 = !leafSign A w y.2) ∨
        (formulaSites A v y.2 ∧ y.1 = leafSign A v y.2) := fun hy => by
    obtain ⟨π, hπ, rfl | rfl⟩ := mem_pairEnds_cutWirePairs.mp hy
    · refine .inl ⟨(formulaSites_iff_route A w).mpr ⟨π, hπ, rfl⟩, ?_⟩
      show litNeg A π = !leafSign A w _
      rw [leafSign_route A w hπ, Bool.not_not]
    · refine .inr ⟨(formulaSites_iff_route A v).mpr ⟨π, hπ, rfl⟩, ?_⟩
      show (!litNeg A π) = leafSign A v _
      rw [leafSign_route A v hπ]
  have Kw : ∀ {ℓ}, formulaSites A w ℓ →
      (!leafSign A w ℓ, ℓ) ∈ pairEnds (cutWirePairs A w v) := fun hℓ => by
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A w).mp hℓ
    exact mem_pairEnds_cutWirePairs.mpr ⟨π, hπ, .inl (by rw [leafSign_route A w hπ, Bool.not_not])⟩
  have Kv : ∀ {ℓ}, formulaSites A v ℓ →
      (leafSign A v ℓ, ℓ) ∈ pairEnds (cutWirePairs A w v) := fun hℓ => by
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A v).mp hℓ
    exact mem_pairEnds_cutWirePairs.mpr ⟨π, hπ, .inr (by rw [leafSign_route A v hπ])⟩
  -- the lists of wires
  obtain ⟨N₁, hN₁⟩ := hf.arrow.mem.1.1.1
  obtain ⟨N₂, hN₂⟩ := hg.arrow.mem.1.1.1
  obtain ⟨l₁, ⟨e₁⟩, nd₁, o₁, m₁⟩ := exists_ofPairs wf hN₁ (signedSite_inj hf)
  obtain ⟨l₂, ⟨e₂⟩, nd₂, o₂, m₂⟩ := exists_ofPairs wg hN₂ (signedSite_inj hg)
  let K := cutWirePairs A w v
  let l := (l₁ ++ K) ++ l₂
  have mem : ∀ y, y ∈ pairEnds l ↔ (y ∈ pairEnds l₁ ∨ y ∈ pairEnds K) ∨ y ∈ pairEnds l₂ :=
    fun y => by simp only [l, pairEnds_append, List.mem_append]
  -- both signs at each site of the cut
  have bw : ∀ {ℓ}, formulaSites A w ℓ → ∀ b, (b, ℓ) ∈ pairEnds l := fun {ℓ} hℓ b => by
    by_cases hb : b = leafSign A w ℓ
    · subst hb
      exact (mem _).mpr (.inl (.inl ((m₁ _).mpr (Cf hℓ))))
    · rw [Bool.eq_not.mpr hb]
      exact (mem _).mpr (.inl (.inr (Kw hℓ)))
  have bv : ∀ {ℓ}, formulaSites A v ℓ → ∀ b, (b, ℓ) ∈ pairEnds l := fun {ℓ} hℓ b => by
    by_cases hb : b = leafSign A v ℓ
    · subst hb
      exact (mem _).mpr (.inl (.inr (Kv hℓ)))
    · rw [Bool.eq_not.mpr hb]
      exact (mem _).mpr (.inr ((m₂ _).mpr (Cg hℓ)))
  -- distinct signed sites
  have hnd : (pairEnds l).Nodup := by
    simp only [l, pairEnds_append]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd₁,
      nodup_pairEnds_cutWirePairs (hap.head (A, v) List.mem_cons_self), ?_⟩, nd₂, ?_⟩
    · rintro a ha b hb rfl
      obtain ⟨k, p, t, hx⟩ := (m₁ a).mp ha
      rcases Ff hx with ⟨h₁, s₁⟩ | h₁ <;> rcases FK hb with ⟨h₂, s₂⟩ | ⟨h₂, s₂⟩
      · rw [s₁] at s₂
        exact (Bool.eq_not_self _).mp s₂
      · exact (aw _ h₁).1 h₂
      · exact (aw _ h₂).2 (inΓ h₁)
      · exact av _ h₂ (inΓ h₁)
    · rintro a ha b hb rfl
      obtain ⟨k, p, t, hx⟩ := (m₂ a).mp hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨k', p', t', hx'⟩ := (m₁ a).mp ha
        rcases Ff hx' with ⟨h₁, -⟩ | h₁ <;> rcases Fg hx with ⟨h₂, -⟩ | h₂
        · exact (aw _ h₁).1 h₂
        · exact (aw _ h₁).2 (inΔ h₂)
        · exact av _ h₂ (inΓ h₁)
        · exact aΓΔ _ h₁ h₂
      · rcases FK ha with ⟨h₁, -⟩ | ⟨h₁, s₁⟩ <;> rcases Fg hx with ⟨h₂, s₂⟩ | h₂
        · exact (aw _ h₁).1 h₂
        · exact (aw _ h₁).2 (inΔ h₂)
        · rw [s₁] at s₂
          exact (Bool.eq_not_self _).mp s₂
        · exact av _ h₁ (inΔ h₂)
  -- finitely many classes: the cut is a member, so its stars are finitely many
  obtain ⟨N, hN⟩ := (wiredCut_mem hMGU hap hf.arrow.mem hg.arrow.mem).1.1.1
  obtain ⟨ex⟩ := exWiredCut_equivalent hMGU hap hf.arrow.mem hg.arrow.mem
  obtain ⟨N₃, hN₃⟩ := hN.exists_of_presentationEquiv ex.symm
  have ec : (compose f (wiring A w v) g).PresentationEquiv (ofPairs l) :=
    ((e₁.disjointUnion (RawConstellation.PresentationEquiv.refl _)).disjointUnion e₂).trans
      (((ofPairsAppend l₁ K).symm.disjointUnion (RawConstellation.PresentationEquiv.refl _)).trans
        (ofPairsAppend (l₁ ++ K) l₂).symm)
  obtain ⟨ee⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) ec
  have hc : (rayInjectiveExecutionRaw hMGU (compose f (wiring A w v) g)
      selectStable).SupportBelow N₃ :=
    fun i hi => hN₃ i ((TreeExecution.isSome_mapRays _ _ i).trans hi)
  obtain ⟨N₄, hN₄⟩ := hc.exists_of_presentationEquiv ee
  have hfin := finiteClasses_of_execution hMGU hN₄
  -- the contraction of the paths of wires
  obtain ⟨E, hE, hlink⟩ := exists_pairReduces_linkless hMGU l.length l rfl hnd hfin
  obtain ⟨⟨eE⟩, hperm⟩ := PairReduces.execution hMGU hE hlink hnd hfin
  -- its signed sites are the free ends, which lie outside the cut
  have hloc : Located (placedSites (Γ ++ Δ)) (ofPairs E) := located_ofPairs_of fun y hy => by
    obtain ⟨hy, hy'⟩ := mem_freeEnds.mp (hperm.mem_iff.mp hy)
    rcases (mem y).mp hy with (hy | hy) | hy
    · obtain ⟨k, p, t, hx⟩ := (m₁ y).mp hy
      rcases Ff hx with ⟨h₁, -⟩ | h₁
      · exact absurd (bw h₁ (!y.1)) hy'
      · exact inΓ h₁
    · rcases FK hy with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · exact absurd (bw h₁ (!y.1)) hy'
      · exact absurd (bv h₁ (!y.1)) hy'
    · obtain ⟨k, p, t, hx⟩ := (m₂ y).mp hy
      rcases Fg hx with ⟨h₁, -⟩ | h₁
      · exact absurd (bv h₁ (!y.1)) hy'
      · exact inΔ h₁
  have hfree : freeze (siteOr (formulaSites A w) (formulaSites A v)) (ofPairs E) = ofPairs E :=
    FrozenCutChecks.freeze_eq_self
      (fun ℓ h₁ h₂ => h₁.elim (fun h => (aw ℓ h).2 h₂) (fun h => av ℓ h h₂)) hloc
  have chain := (FrozenCutChecks.freeze_equiv (siteOr (formulaSites A w) (formulaSites A v))
    ee).trans (FrozenCutChecks.freeze_equiv _ eE)
  rw [hfree] at chain
  have hO : Opposed l := fun e he => by
    simp only [l, List.mem_append] at he
    rcases he with (he | he) | he
    · exact o₁ e he
    · exact opposed_cutWirePairs e he
    · exact o₂ e he
  exact wireShaped_of_equivalent ⟨ex.symm.trans chain⟩
    (wireShaped_ofPairs (opposed_of_pairReduces hE hO))

end Wires

/-! ## Route 2: the theorem, from interaction -/

section Direct

open ProbeResidual (erasePlain)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **A member that passes the sign test of a sequent with the count is, without its plain rays, a
wire-shaped admissible arrow.** The sign test makes it admissible
(`isAdmissibleArrow_of_signTest`, no count); each of its stars holds two leaves in conflict
(`orthogonal_placedTest_iff`); with `2(k⊗ + 1) = n` no star holds three
(`wireShaped_of_conflict`). This is the only use of the count. -/
theorem erasePlain_wires_of_signTest {Θ : Placement} {Φ : RawConstellation signature}
    (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ)
    (h : placed Θ Φ) (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) :
    IsAdmissibleArrow Θ (erasePlain Φ) ∧ WireShaped (erasePlain Φ) := by
  have hE : IsAdmissibleArrow Θ (erasePlain Φ) :=
    isAdmissibleArrow_erasePlain_iff.mpr (isAdmissibleArrow_of_signTest hΘ h hT)
  rw [orthogonal_sameErased_iff (sameErased_erasePlain Φ)] at hT
  exact ⟨hE, wireShaped_of_conflict hΘ hne hE hn (fun hx => (ProbeResidual.rayRef_keepRays hx).1)
    ((orthogonal_placedTest_iff hΘ hE).mp hT).2⟩

/-- **The stars of the composite, star by star.** For wire-shaped admissible arrows `f` and `g`,
each star of their wired cut is a wire between two leaves `ℓ`, `ℓ'` of `⊢ Γ, Δ`, outside the cut,
with the members' signs there, which are opposite, and one variable for payload: the contraction
of a path of wires of `f`, of the cut and of `g`, under its principal solution. No count. -/
theorem wiredCut_stars (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsAdmissibleArrow ((A, w) :: Γ) f) (hg : IsAdmissibleArrow ((A.dual, v) :: Δ) g)
    (wf : WireShaped f) (wg : WireShaped g) {k : Nat} {s : RawStar signature}
    (hs : wiredCut hMGU A w v f g k = some s) :
    ∃ ℓ ℓ' x, s = binaryStar (siteRay (placedSign (Γ ++ Δ) ℓ) ℓ (.var x))
        (siteRay (placedSign (Γ ++ Δ) ℓ') ℓ' (.var x)) ∧ placedSites (Γ ++ Δ) ℓ ∧
      placedSites (Γ ++ Δ) ℓ' ∧ placedSign (Γ ++ Δ) ℓ' = !placedSign (Γ ++ Δ) ℓ := by
  have ha := hf.comp hMGU hap hg
  obtain ⟨b, ℓ, ℓ', x, rfl⟩ := wireShaped_wiredCut hMGU hap hf hg wf wg k s hs
  obtain ⟨e₀, h₀⟩ := sign_of_admissible hap.tail.tail ha (rayRef_binary_zero hs)
  obtain ⟨e₁, h₁⟩ := sign_of_admissible hap.tail.tail ha (rayRef_binary_one hs)
  exact ⟨ℓ, ℓ', x, by rw [← e₀, ← e₁], h₀, h₁, by rw [← e₀, ← e₁]⟩

/-- **Route 2: closure under cut, from interaction.** For members `f` of `⊢ A, Γ` and `g` of
`⊢ A^⊥, Δ` that pass their sign tests, both sequents with `2(k⊗ + 1) = n`, the wired cut is a
member of `⊢ Γ, Δ` that passes its sign test. Without their plain rays, `f` and `g` are wire-shaped
admissible arrows (`erasePlain_wires_of_signTest`, the only use of the counts). Their wired cut is
admissible (`IsAdmissibleArrow.comp`), and each of its stars is a wire between two leaves of
`⊢ Γ, Δ` of opposite signs, with one variable (`wiredCut_stars`): so its payloads unify with the
colours and each of its stars is in conflict (`orthogonal_placedTest_iff`). `~E` passes through
the cut (`sameErased_wiredCut`). No derivation beyond the membership of the cut wiring, and no
definable arrow. -/
theorem wiredCut_signTest (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hnf : 2 * (placedTensors ((A, w) :: Γ) + 1) = placedLeaves ((A, w) :: Γ))
    (hng : 2 * (placedTensors ((A.dual, v) :: Δ) + 1) = placedLeaves ((A.dual, v) :: Δ))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    (hTf : Orthogonal (placedSites ((A, w) :: Γ)) (signTest ((A, w) :: Γ)) f)
    (hTg : Orthogonal (placedSites ((A.dual, v) :: Δ)) (signTest ((A.dual, v) :: Δ)) g) :
    placed (Γ ++ Δ) (wiredCut hMGU A w v f g) ∧
      Orthogonal (placedSites (Γ ++ Δ)) (signTest (Γ ++ Δ)) (wiredCut hMGU A w v f g) := by
  obtain ⟨af, wf⟩ := erasePlain_wires_of_signTest (placedApart_cutLeft hap)
    (List.cons_ne_nil _ _) hnf hf hTf
  obtain ⟨ag, wg⟩ := erasePlain_wires_of_signTest (placedApart_cutRight hap)
    (List.cons_ne_nil _ _) hng hg hTg
  refine ⟨wiredCut_mem hMGU hap hf hg, ?_⟩
  rw [orthogonal_sameErased_iff (sameErased_wiredCut hMGU (A := A) (w := w) (w' := v)
    (sameErased_erasePlain f) (sameErased_erasePlain g))]
  refine (orthogonal_placedTest_iff hap.tail.tail (af.comp hMGU hap ag)).mpr
    ⟨fun k p ℓ t hr => ?_, fun k hk => ?_⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hr)
    obtain ⟨ℓ₀, ℓ₁, x, rfl, -⟩ := wiredCut_stars hMGU hap af ag wf wg hs
    obtain rfl : t = .var x := by
      rcases rayRef_binary hs hr with ⟨-, e⟩ | ⟨-, e⟩ <;> exact (siteRay_inj e).2.2
    exact (unifiable_var x _).symm
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨ℓ₀, ℓ₁, x, rfl, -, -, hsg⟩ := wiredCut_stars hMGU hap af ag wf wg hs
    refine ⟨0, 1, ℓ₀, ℓ₁, x, rayRef_binary_zero hs, rayRef_binary_one hs, fun e => ?_⟩
    unfold signColour at e
    rw [hsg] at e
    cases h : placedSign (Γ ++ Δ) ℓ₀ <;> simp [h] at e

end Direct

end TranscendentalSyntax.MLL.ProbeMultiplicative
