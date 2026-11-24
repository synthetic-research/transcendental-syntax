import Probe.ThreeMembers
import Probe.FrozenCutCoherence

/-!
# Probe (research only, #58 C3): the closure of two cuts

Stage W of the frozen-cut probes (branch `research/c3-v0-formula-associativity`), its general half.
The configuration is T3's: a member `Φ` of `⊢ A, Γ`, a member `Ψ` of `⊢ A^⊥, B, Δ'` and a member `Ω`
of `⊢ B^⊥, Δ`, the cuts' addresses and the contexts all apart, under `hMGU`. Write `L_A`, `L_B` for
the sites of `A` and of `B`, and `R = (Φ ⊎ Ψ) ⊎ Ω`.

- **The staged cut** (`two_cuts_staged`). The frozen cut at `A`, then at `B`, lies in
  `⊢ Γ, Δ', Δ`, by `cut_closure` twice, with exchange (`placed_perm`).
- **Coherence** (`two_cuts_coherent`). The tree of `R` beside a test (T3) is what track C's C7b asks
  (`two_cuts_of_tree`): the two staged cuts, `A` first and `B` first, are equivalent to the
  simultaneous frozen contraction of `R` at `L_A ∪ L_B`, and so to each other. This is the
  coherence of two frozen cuts with the contextual tree discharged.
- **The closure, contracted** (`two_cuts_closure_contracted`). So the frozen contraction of `R` at
  `L_A ∪ L_B` lies in `⊢ Γ, Δ', Δ`.
- **The links of `R`** (`three_members_linksAt`). A member has no link inside it
  (`placed_not_dual`), and two members meet only at a cut's sites, so every link of `R` is at `L_A`
  or at `L_B`.
- **The closure, executed** (`two_cuts_closure`). By C5, the model's execution of `R`, with every
  stable site selected, frozen at `L_A ∪ L_B`, presents that contraction, and lies in `⊢ Γ, Δ', Δ`.
  The staged cut is equivalent to it (`two_cuts_staged_equivalent`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` the only hypothesis beyond the placements.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (siteColours contracted freeze noSelectedRay_of_apart)
open LocalisedStellar.FrozenCutStages (siteOr)
open LocalisedStellar.FrozenCutSelection (links_of_located)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenCut frozenExecution LinksAt
  two_cuts_of_tree frozenExecution_equivalent_frozenContraction)
open ProbeFormulaAssociativity (placed_testSide located_disjointUnion)
open ProbeBlockDecomposition (placedTests_inhabited)

/-! ## The links of three members -/

section Links

/-- **A test side has no link inside it**: at each site its one ray of the designated sign unifies
with none of its rays of the other sign (`TestSide.free`). -/
theorem testSide_not_dual {X : RawConstellation signature} {S : StableSite → Prop}
    {σ : StableSite → Bool} (h : TestSide X S σ) {a b : Nat × Nat} {x y : Term signature}
    (hx : X.rayRef a.1 a.2 = some x) (hy : X.rayRef b.1 b.2 = some y) :
    ¬ Dual selectStable x y := by
  intro hd
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, hu⟩ :=
    dual_located (h.loc _ _ _ hx) (h.loc _ _ _ hy) hd
  have hc : c = σ ℓ ∨ c = !σ ℓ := by
    cases c <;> cases σ ℓ <;> simp
  rcases hc with rfl | rfl
  · exact h.free hy hx hu.symm
  · rw [Bool.not_not] at hy
    exact h.free hx hy hu

/-- **A member of an apart placement has no link inside it.** -/
theorem placed_not_dual {Θ : Placement} (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : placed Θ Φ) {a b : Nat × Nat} {x y : Term signature}
    (hx : Φ.rayRef a.1 a.2 = some x) (hy : Φ.rayRef b.1 b.2 = some y) :
    ¬ Dual selectStable x y :=
  testSide_not_dual (placed_testSide hΘ h) hx hy

/-- A ray of a union of three is a ray of one of them. -/
theorem rayRef_union_three {X Y Z : RawConstellation signature} {n q : Nat} {x : Term signature}
    (h : ((X.disjointUnion Y).disjointUnion Z).rayRef n q = some x) :
    (∃ k, X.rayRef k q = some x) ∨ (∃ k, Y.rayRef k q = some x) ∨
      ∃ k, Z.rayRef k q = some x := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · rw [RawConstellation.rayRef_disjointUnion] at h
    split at h
    · exact .inl ⟨_, h⟩
    · exact .inr (.inl ⟨_, h⟩)
  · exact .inr (.inr ⟨_, h⟩)

variable {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

/-- **Every link of the three members is at a cut's sites**: no link is inside a member, and two
members' common sites are those of the cut between them. -/
theorem three_members_linksAt (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    LinksAt (siteOr (formulaSites A w) (formulaSites B v))
      ((Φ.disjointUnion Ψ).disjointUnion Ω) := by
  have I := cutInterface hap
  have eΦ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → formulaSites A w ℓ ∨ placedSites Γ ℓ :=
    fun ℓ h => by rwa [placedSites_cons] at h
  have eΨ : ∀ ℓ, placedSites ((A.dual, w) :: (B, v) :: Δ') ℓ →
      formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Δ' ℓ :=
    fun ℓ h => by rwa [placedSites_cons, placedSites_cons, formulaSites_dual] at h
  have eΩ : ∀ ℓ, placedSites ((B.dual, v) :: Δ) ℓ → formulaSites B v ℓ ∨ placedSites Δ ℓ :=
    fun ℓ h => by rwa [placedSites_cons, formulaSites_dual] at h
  -- the common sites of two members
  have ΦΨ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → placedSites ((A.dual, w) :: (B, v) :: Δ') ℓ →
      formulaSites A w ℓ := fun ℓ h h' => (eΦ ℓ h).elim id fun hΓ =>
    (eΨ ℓ h').elim id fun h' => h'.elim (fun hB => (I.bΓ ℓ hB hΓ).elim)
      (fun hΔ' => (I.ΓΔ' ℓ hΓ hΔ').elim)
  have ΨΩ : ∀ ℓ, placedSites ((A.dual, w) :: (B, v) :: Δ') ℓ → placedSites ((B.dual, v) :: Δ) ℓ →
      formulaSites B v ℓ := fun ℓ h h' => (eΩ ℓ h').elim id fun hΔ =>
    (eΨ ℓ h).elim (fun hA => (I.aΔ ℓ hA hΔ).elim) fun h => h.elim id
      (fun hΔ' => (I.Δ'Δ ℓ hΔ' hΔ).elim)
  have ΦΩ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → placedSites ((B.dual, v) :: Δ) ℓ → False :=
    fun ℓ h h' => (eΦ ℓ h).elim
      (fun hA => (eΩ ℓ h').elim (fun hB => I.ab ℓ hA hB) (fun hΔ => I.aΔ ℓ hA hΔ))
      (fun hΓ => (eΩ ℓ h').elim (fun hB => I.bΓ ℓ hB hΓ) (fun hΔ => I.ΓΔ ℓ hΓ hΔ))
  have hR : Located (fun ℓ => placedSites ((A, w) :: Γ) ℓ ∨
      placedSites ((A.dual, w) :: (B, v) :: Δ') ℓ ∨ placedSites ((B.dual, v) :: Δ) ℓ)
      ((Φ.disjointUnion Ψ).disjointUnion Ω) :=
    located_disjointUnion (located_disjointUnion ((hΦ.1.2).mono fun _ h => .inl h)
      ((hΨ.1.2).mono fun _ h => .inr (.inl h))) ((hΩ.1.2).mono fun _ h => .inr (.inr h))
  refine fun i j r s hd => links_of_located hR (fun r s b ℓ t hr hd => ?_) r s hd
  -- the two rays, at one site
  have hx := r.rayRef_eq
  have hy := s.rayRef_eq
  rw [hr] at hx hd
  obtain ⟨c, ℓ', t', s', -, -, -, -, e₁, e₂, -⟩ :=
    dual_located (hR _ _ _ hx) (hR _ _ _ hy) hd
  obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e₁
  rw [e₂] at hy hd
  rcases rayRef_union_three hx with ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, hx⟩ <;>
    rcases rayRef_union_three hy with ⟨k', hy⟩ | ⟨k', hy⟩ | ⟨k', hy⟩
  · exact (placed_not_dual I.hΦ hΦ (a := (k, _)) (b := (k', _)) hx hy hd).elim
  · exact .inl (ΦΨ _ ((hΦ.1.2).rayRef_siteRay hx).2 ((hΨ.1.2).rayRef_siteRay hy).2)
  · exact (ΦΩ _ ((hΦ.1.2).rayRef_siteRay hx).2 ((hΩ.1.2).rayRef_siteRay hy).2).elim
  · exact .inl (ΦΨ _ ((hΦ.1.2).rayRef_siteRay hy).2 ((hΨ.1.2).rayRef_siteRay hx).2)
  · exact (placed_not_dual I.hΨ hΨ (a := (k, _)) (b := (k', _)) hx hy hd).elim
  · exact .inr (ΨΩ _ ((hΨ.1.2).rayRef_siteRay hx).2 ((hΩ.1.2).rayRef_siteRay hy).2)
  · exact (ΦΩ _ ((hΦ.1.2).rayRef_siteRay hy).2 ((hΩ.1.2).rayRef_siteRay hx).2).elim
  · exact .inr (ΨΩ _ ((hΨ.1.2).rayRef_siteRay hy).2 ((hΩ.1.2).rayRef_siteRay hx).2)
  · exact (placed_not_dual I.hΩ hΩ (a := (k, _)) (b := (k', _)) hx hy hd).elim

end Links

/-! ## The staged cut, coherence, and the closure of two cuts -/

section Closure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

/-- **The staged cut**: the frozen cut at `A` of `Φ` and `Ψ`, cut at `B` with `Ω`, lies in
`⊢ Γ, Δ', Δ`. -/
theorem two_cuts_staged (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (frozenCut hMGU (formulaSites B v)
      (frozenCut hMGU (formulaSites A w) Φ Ψ) Ω) := by
  have I := cutInterface hap
  have hBΓΔ' : PlacedApart ((B, v) :: (Γ ++ Δ')) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons_cons v ((List.Sublist.refl _).append
      (List.sublist_append_left _ _)))) hap
  have hΓBΔ' : PlacedApart (Γ ++ (B, v) :: Δ') := placedApart_perm List.perm_middle.symm hBΓΔ'
  have h₁ : placed (Γ ++ (B, v) :: Δ') (frozenCut hMGU (formulaSites A w) Φ Ψ) :=
    cut_closure hMGU (Γ := Γ) (Δ := (B, v) :: Δ') I.hΦ I.hΨ hΓBΔ' hΦ hΨ
  have h₂ : placed ((B, v) :: (Γ ++ Δ')) (frozenCut hMGU (formulaSites A w) Φ Ψ) :=
    placed_perm List.perm_middle h₁
  have hap' : PlacedApart ((Γ ++ Δ') ++ Δ) := by rw [List.append_assoc]; exact I.hΓΔ
  have h₃ := cut_closure hMGU (Γ := Γ ++ Δ') (Δ := Δ) hBΓΔ' I.hΩ hap' h₂ hΩ
  rw [List.append_assoc] at h₃
  exact h₃

/-- **Coherence of two frozen cuts**, of members: the cut at `A` first and then at `B`, the cut at
`B` first and then at `A`, and the simultaneous frozen contraction of `(Φ ⊎ Ψ) ⊎ Ω` at
`L_A ∪ L_B` are equivalent. C7b (`two_cuts_of_tree`), with its tree from T3. -/
theorem two_cuts_coherent (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    (frozenCut hMGU (formulaSites B v) (frozenCut hMGU (formulaSites A w) Φ Ψ)
        Ω).PresentationEquivalent
        (frozenContraction hMGU (siteOr (formulaSites A w) (formulaSites B v))
          ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU (formulaSites A w) Φ (frozenCut hMGU (formulaSites B v) Ψ
        Ω)).PresentationEquivalent
        (frozenContraction hMGU (siteOr (formulaSites A w) (formulaSites B v))
          ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU (formulaSites B v) (frozenCut hMGU (formulaSites A w) Φ Ψ)
        Ω).PresentationEquivalent
        (frozenCut hMGU (formulaSites A w) Φ (frozenCut hMGU (formulaSites B v) Ψ Ω)) := by
  have I := cutInterface hap
  obtain ⟨T, hT⟩ := placedTests_inhabited (Γ ++ (Δ' ++ Δ))
  have h := three_members_oneClassTree hMGU hap hΦ hΨ hΩ hT
  have hΦB : Φ.NoSelectedRay (siteColours (formulaSites B v)) :=
    noSelectedRay_of_apart (L₁ := formulaSites B v) (fun ℓ hB h' => by
      rw [placedSites_cons] at h'
      exact h'.elim (fun h' => I.ab ℓ h' hB) (fun h' => I.bΓ ℓ hB h')) hΦ.1.2
  have hΩA : Ω.NoSelectedRay (siteColours (formulaSites A w)) :=
    noSelectedRay_of_apart (L₁ := formulaSites A w) (fun ℓ hA h' => by
      rw [placedSites_cons, formulaSites_dual] at h'
      exact h'.elim (fun h' => I.ab ℓ hA h') (fun h' => I.aΔ ℓ hA h')) hΩ.1.2
  exact two_cuts_of_tree hMGU hΦ.1.2 hΨ.1.2 hΩ.1.2 hΦB hΩA h.partner h.acyclic h.connected
    h.single

/-- **The closure of two cuts, contracted**: the frozen contraction of `(Φ ⊎ Ψ) ⊎ Ω` at `L_A ∪ L_B`
lies in `⊢ Γ, Δ', Δ`. -/
theorem two_cuts_closure_contracted (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (frozenContraction hMGU
      (siteOr (formulaSites A w) (formulaSites B v)) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨⟨e⟩, -, -⟩ := two_cuts_coherent hMGU hap hΦ hΨ hΩ
  exact placed_of_equiv (two_cuts_staged hMGU hap hΦ hΨ hΩ) e

/-- **The closure of two cuts, executed**: the model's execution of `(Φ ⊎ Ψ) ⊎ Ω`, with every
stable site selected, frozen at `L_A ∪ L_B`, lies in `⊢ Γ, Δ', Δ`. -/
theorem two_cuts_closure (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (freeze (siteOr (formulaSites A w) (formulaSites B v))
      (rayInjectiveExecutionRaw hMGU ((Φ.disjointUnion Ψ).disjointUnion Ω) selectStable)) := by
  obtain ⟨e⟩ := frozenExecution_equivalent_frozenContraction hMGU
    (three_members_linksAt hap hΦ hΨ hΩ)
  exact placed_of_equiv (two_cuts_closure_contracted hMGU hap hΦ hΨ hΩ) e.symm

/-- **The staged cut is the executed cut**: the frozen cut at `A` and then at `B` is equivalent to
the execution of `(Φ ⊎ Ψ) ⊎ Ω`, with every stable site selected, frozen at `L_A ∪ L_B`. -/
theorem two_cuts_staged_equivalent (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    (frozenCut hMGU (formulaSites B v) (frozenCut hMGU (formulaSites A w) Φ Ψ)
      Ω).PresentationEquivalent
      (freeze (siteOr (formulaSites A w) (formulaSites B v))
        (rayInjectiveExecutionRaw hMGU ((Φ.disjointUnion Ψ).disjointUnion Ω) selectStable)) := by
  obtain ⟨⟨e₁⟩, -, -⟩ := two_cuts_coherent hMGU hap hΦ hΨ hΩ
  obtain ⟨e₂⟩ := frozenExecution_equivalent_frozenContraction hMGU
    (three_members_linksAt hap hΦ hΨ hΩ)
  exact ⟨e₁.trans e₂.symm⟩

end Closure

end TranscendentalSyntax.MLL.ProbeFrozenCut
