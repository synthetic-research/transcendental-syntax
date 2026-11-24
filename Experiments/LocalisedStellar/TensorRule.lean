import Experiments.LocalisedStellar.ParRule
import Experiments.LocalisedStellar.Admissibility

/-!
# The localised stellar model: the tensor rule, for arbitrary members

The union of any member of `⊢ C, Γ` and any member of `⊢ D, Δ`, with `C` and `D` at the children of
an address, is a member of `⊢ C ⊗ D, Γ, Δ`, in the localised stellar model ((V0) in #58, C3). The
operation is the disjoint union, with no execution, and no admissibility is asked; the proof that
the union is a member uses the library's assumption on unification (`hMGU`), through the tree of the
two members cut against a test. And there is no MIX: such a union need not be a member of the par.
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *The semantic tensor rule* (`placed_tensor`):
  ```lean
  theorem placed_tensor
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {C D : Formula} {w : SequentVertex} {Γ Δ : Placement}
      (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ))) {Φ Ψ : RawConstellation signature}
      (hΦ : placed ((C, child w .left) :: Γ) Φ) (hΨ : placed ((D, child w .right) :: Δ) Ψ) :
      placed ((.tensor C D, w) :: (Γ ++ Δ)) (Φ.disjointUnion Ψ)
  ```
  A one-class tree of two located constellations is an orthogonality (`orthogonal_of_oneClassTree`).
- *For morphisms* (`tensor_isMorphism`): for `f : A → B` at the left children of `s` and `t`, and
  `f' : A' → B'` at the right ones, the union is a morphism `A ⊗ A' → B ⊗ B'` at `s` and `t`, and it
  is admissible at its output exactly when the two are at theirs (`tensor_admissibleAt_output`).
- *No MIX* (`genericPairAt_tensor`, `genericPairAt_not_par`): the union of `[+ℓ(X)]` at the left
  child of `w` and `[+ℓ(X)]` at the right one is a member of `⊢ Xᵢ ⊗ Xⱼ`, and not of `⊢ Xᵢ ⅋ Xⱼ`:
  `∅` is a test of both atoms, and alone the union has two classes.
The memberships are of the model's interpretation of sequents (`placed`).

**What it does not say.** One direction only: not that every member of `⊢ C ⊗ D, Γ, Δ` is such a
union. The union of two members is not a member of their par in general (no MIX). The union of two
morphisms is a morphism of the tensors whatever their admissibility; that it is also one of the
pars, and its other ends' admissibility, are not stated here. No units of the tensor, no coherence
laws, no freeness, no cut elimination on derivations; admissibility is not provability.

**The proof** (#58 issuecomment-7135266845). The operation executes nothing; the closure proof does.
A test of `C ⊗ D` is a member of `⊢ C^⊥, D^⊥` at the children (`tests_tensor_eq_placed`,
`LocalisedStellar.ParRule`), so the union, with a test of the conclusion, is the one-class tree of
the two members cut against the test (`two_cuts_oneClassTree`, `LocalisedStellar.TwoCutTrees`),
regrouped. For morphisms: the rule at the output and the par rule at the input. Admissibility:
`admissibleAt_children_iff`, each part having no active ray at the other's leaves
(`no_siteRay_of_apart`, `LocalisedStellar.Admissibility`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ParRule` and `LocalisedStellar.TwoCutTrees`, through their theorems; items 4 and 5
[H3, H4] (the universe and orthogonality) directly.

**Changes from the research proofs.** The probe's `admissible_union`, `admissibleAt_tensor` and
`IsMorphism.no_siteRay` are replaced by `admissibleAt_children_iff`, `admissibleAt_congr` and
`no_siteRay_of_apart` (`LocalisedStellar.Admissibility`), from which `tensor_admissibleAt_output`
follows. `hMGU` comes first in `placed_tensor` and `tensor_isMorphism`, where the probe puts it
after the formulas and the addresses.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The composite through the tensor's wires (`LocalisedStellar.EtaExpandedCut`), and the
cut of a tensor against a par (`LocalisedStellar.TensorParStep`). The tensor and the par of
morphisms as a construction, with their admissibility and the canonical identities, are not ported
here. Statements of the research probes `Probe/MultiplicativeTensor.lean` and
`Probe/MultiplicativeExamples.lean`, of branch `research/c3-v0-formula-associativity`, unchanged but
for the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The semantic tensor rule -/

section Rule

/-- **A one-class tree of two located constellations is an orthogonality.** -/
theorem orthogonal_of_oneClassTree {L : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : Located L X) (hY : Located L Y) (h : OneClassTree (X.disjointUnion Y)) :
    Orthogonal L X Y :=
  ⟨⟨⟨h.supportBelow, h.partner, h.single.finiteClasses⟩, Located.disjointUnion_same hX hY⟩,
    h.single⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w : SequentVertex} {Γ Δ : Placement}

include hMGU in
/-- **The semantic tensor rule**: the union of any member of `⊢ C, Γ`, with `C` at the left child of
`w`, and any member of `⊢ D, Δ`, with `D` at the right child, is a member of `⊢ C ⊗ D, Γ, Δ`, with
the tensor at `w`. A test of `C ⊗ D` is a member of `⊢ C^⊥, D^⊥` at the children
(`tests_tensor_eq_placed`): the union, with a test of the conclusion, is the one-class tree of the
two members cut against it (`two_cuts_oneClassTree`). -/
theorem placed_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ)))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((C, child w .left) :: Γ) Φ)
    (hΨ : placed ((D, child w .right) :: Δ) Ψ) :
    placed ((.tensor C D, w) :: (Γ ++ Δ)) (Φ.disjointUnion Ψ) := by
  have hap' : PlacedApart ((C, child w .left) :: (D.dual, child w .right) :: (Γ ++ ([] ++ Δ))) :=
    hap.children
  have hsites : ∀ ℓ, placedSites ((C, child w .left) :: (D, child w .right) :: (Γ ++ Δ)) ℓ →
      placedSites ((.tensor C D, w) :: (Γ ++ Δ)) ℓ := fun ℓ =>
    (SitePartition.placedSites_children C D _ w _ (.inr rfl) ℓ).mp
  have hLΦ : ∀ ℓ, placedSites ((C, child w .left) :: Γ) ℓ →
      placedSites ((.tensor C D, w) :: (Γ ++ Δ)) ℓ := fun ℓ h =>
    hsites ℓ (placedSites_mono (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hc))) ℓ h)
  have hLΨ : ∀ ℓ, placedSites ((D, child w .right) :: Δ) ℓ →
      placedSites ((.tensor C D, w) :: (Γ ++ Δ)) ℓ := fun ℓ h =>
    hsites ℓ (placedSites_mono (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))) ℓ h)
  have hloc : Located (placedSites ((.tensor C D, w) :: (Γ ++ Δ))) (Φ.disjointUnion Ψ) :=
    Located.disjointUnion_same (hΦ.1.2.mono hLΦ) (hΨ.1.2.mono hLΨ)
  have happ : PlacedApart ((C, child w .left) :: Γ ++ (D, child w .right) :: Δ) :=
    placedApart_of_addresses (hap.children (A := C) (B := D))
  refine ⟨(Universe.union (placedSites_append_apart happ) hΦ.1 hΨ.1).of_equiv
    (fun ℓ h => h.elim (hLΦ ℓ) (hLΨ ℓ)) (RawConstellation.PresentationEquiv.refl _), ?_⟩
  rintro _ ⟨t, T, ht, hT, rfl⟩
  have ht' : placed ((C.dual, child w .left) :: (D.dual, child w .right) :: []) t := by
    rw [← tests_tensor_eq_placed]
    exact ht
  have hΨ' : placed ((D.dual.dual, child w .right) :: Δ) Ψ := by
    rw [Formula.dual_dual]
    exact hΨ
  have tree := two_cuts_oneClassTree hMGU hap' hΦ ht' hΨ' hT
  have hTloc : Located (placedSites ((.tensor C D, w) :: (Γ ++ Δ))) (t.disjointUnion T) := by
    refine Located.disjointUnion_same (ht.1.2.mono fun ℓ h => ?_)
      ((placedTests_located _ hT).mono fun ℓ h => ?_)
    · rw [placedSites_cons]
      exact .inl h
    · rw [placedSites_cons]
      exact .inr h
  -- `((Φ ⊎ t) ⊎ Ψ) ⊎ T`, regrouped
  refine orthogonal_of_oneClassTree hTloc hloc (tree.of_presentationEquiv ?_)
  exact ((((RawConstellation.disjointUnion_comm Φ t).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ)).trans
      (RawConstellation.disjointUnion_assoc t Φ Ψ)).disjointUnion
        (RawConstellation.PresentationEquiv.refl T)).trans
    ((RawConstellation.disjointUnion_assoc t (Φ.disjointUnion Ψ) T).trans
      (((RawConstellation.PresentationEquiv.refl t).disjointUnion
        (RawConstellation.disjointUnion_comm (Φ.disjointUnion Ψ) T)).trans
        (RawConstellation.disjointUnion_assoc t T (Φ.disjointUnion Ψ)).symm))

end Rule

/-! ## The tensor of two morphisms -/

section Morphisms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' : Formula} {s t : SequentVertex} {f f' : RawConstellation signature}

include hMGU in
/-- **The union of two morphisms is a morphism of the tensors**: for `f : A → B` at the left
children of `s` and `t`, and `f' : A' → B'` at the right ones, `f ⊎ f'` is a morphism
`A ⊗ A' → B ⊗ B'` at `s` and `t`: the tensor rule at the output, and the par rule at the input. No
admissibility is asked. -/
theorem tensor_isMorphism (hst : Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    IsMorphism (.tensor A A') (.tensor B B') s t (f.disjointUnion f') := by
  refine ⟨placedApart_pair hst, ?_⟩
  have hap : PlacedApart ((.tensor B B', t) ::
      ([(A.dual, child s .left)] ++ [(A'.dual, child s .right)])) :=
    placedApart_of_addresses ((placedApart_pair (X := Formula.par A.dual A'.dual)
      (Y := Formula.tensor B B') hst).children (A := A.dual) (B := A'.dual))
  have h := placed_tensor hMGU hap (placed_perm (List.Perm.swap _ _ _) hf.mem)
    (placed_perm (List.Perm.swap _ _ _) hf'.mem)
  have h' : placed ((A.dual, child s .left) :: (A'.dual, child s .right) ::
      [(.tensor B B', t)]) (f.disjointUnion f') :=
    placed_perm (List.perm_append_singleton (Formula.tensor B B', t)
      [(A.dual, child s .left), (A'.dual, child s .right)]).symm h
  rw [placed_par_cons hMGU (placedApart_pair hst)] at h'
  exact h'

/-- **The union is admissible at the output of the tensor** exactly when the two morphisms are at
theirs: the case of `admissibleAt_children_iff` for a union whose parts have no ray at each other's
leaves. -/
theorem tensor_admissibleAt_output (hst : Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    AdmissibleAt (.tensor B B') t (f.disjointUnion f') ↔
      AdmissibleAt B (child t .left) f ∧ AdmissibleAt B' (child t .right) f' := by
  have hts : Apart (Below t) (Below s) := fun ℓ h₁ h₂ => hst ℓ h₂ h₁
  have hl : ∀ c ∈ [(A'.dual, child s .right), (B', child t .right)],
      Apart (Below (child t .left)) (Below c.2) := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact apart_children_of_apart hts .left .right
    · rw [List.mem_singleton.mp hc]
      exact apart_children t
  have hr : ∀ c ∈ [(A.dual, child s .left), (B, child t .left)],
      Apart (Below (child t .right)) (Below c.2) := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact apart_children_of_apart hts .right .left
    · rw [List.mem_singleton.mp hc]
      exact fun ℓ h₁ h₂ => apart_children t ℓ h₂ h₁
  rw [admissibleAt_children_iff (.inr rfl),
    admissibleAt_congr (C := B) (Φ := f.disjointUnion f') (Ψ := f) fun b ℓ hℓ => by
      rw [hasSiteRay_disjointUnion]
      exact or_iff_left (no_siteRay_of_apart hf'.mem hl b ℓ hℓ),
    admissibleAt_congr (C := B') (Φ := f.disjointUnion f') (Ψ := f') fun b ℓ hℓ => by
      rw [hasSiteRay_disjointUnion]
      exact or_iff_right (no_siteRay_of_apart hf.mem hr b ℓ hℓ)]

end Morphisms

/-! ## No MIX: the union is a member of the tensor, not of the par -/

section Mix

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (i j : Nat) (w : SequentVertex)

/-- **The two generic members**, `[+ℓ(X)]` at the left child of `w` and at the right one. -/
noncomputable abbrev genericPairAt (w : SequentVertex) : RawConstellation signature :=
  (oneRay true (.address (child w .left)) X).disjointUnion
    (oneRay true (.address (child w .right)) X)

include hMGU in
/-- **Their union is a member of `⊢ Xᵢ ⊗ Xⱼ`**, by the semantic tensor rule. -/
theorem genericPairAt_tensor : placed [(.tensor (.atom i) (.atom j), w)] (genericPairAt w) := by
  have h : ∀ (k : Nat) (d : Branch), placed [(Formula.atom k, child w d)]
      (oneRay true (.address (child w d)) X) := fun k d => by
    rw [placed_singleton]
    exact generators_mem _ (.inl rfl)
  exact placed_tensor hMGU (Γ := []) (Δ := []) (List.pairwise_singleton _ _) (h i .left)
    (h j .right)

/-- **And not of `⊢ Xᵢ ⅋ Xⱼ`**: `∅` is a test of both atoms, and alone the union has two classes. So
there is no MIX: the tensor and the par of two members differ. -/
theorem genericPairAt_not_par :
    ¬ placed [(.par (.atom i) (.atom j), w)] (genericPairAt w) := by
  intro h
  have hE : ∀ (k : Nat) (d : Branch), tests (.atom k) (child w d) (emptyConstellation signature) :=
    fun _ _ => empty_test
  have h' : placed [(Formula.atom i, child w .left), (Formula.atom j, child w .right)]
      (genericPairAt w) := by
    rw [← interp_par_eq_placed, ← placed_singleton]
    exact h
  obtain ⟨-, hsc⟩ := h'.2 _ ⟨_, _, hE i .left, ⟨_, _, hE j .right, rfl, rfl⟩, rfl⟩
  have hsc' : (genericPairAt w).SingleClass selectStable :=
    RawConstellation.SingleClass.of_presentationEquiv
      ((((RawConstellation.PresentationEquiv.refl _).disjointUnion
        (RawConstellation.disjointUnion_empty_left _)).trans
        (RawConstellation.disjointUnion_empty_left _)).disjointUnion
          (RawConstellation.PresentationEquiv.refl _) |>.trans
        (RawConstellation.disjointUnion_empty_left _)) hsc
  obtain ⟨N, hN⟩ := h.1.1.1
  have hnd : ∀ (a b : Nat × Nat) (x y : Term signature),
      (genericPairAt w).rayRef a.1 a.2 = some x → (genericPairAt w).rayRef b.1 b.2 = some y →
        ¬ Dual selectStable x y := by
    have key : ∀ (a : Nat × Nat) (x : Term signature), (genericPairAt w).rayRef a.1 a.2 = some x →
        ∃ ℓ, x = siteRay true ℓ X := by
      intro a x hx
      rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · exact ⟨_, (oneRay_rayRef hx).2.2⟩
      · exact ⟨_, (oneRay_rayRef hx).2.2⟩
    intro a b x y hx hy hd
    obtain ⟨ℓ, rfl⟩ := key a x hx
    obtain ⟨ℓ', rfl⟩ := key b y hy
    exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  have hocc := ((RawConstellation.singleClass_iff_of_noLink hnd hN).mp hsc').2
  have := hocc ⟨0, rfl⟩ ⟨1, rfl⟩
  simp at this

end Mix

end TranscendentalSyntax.MLL.LocalisedStellar
