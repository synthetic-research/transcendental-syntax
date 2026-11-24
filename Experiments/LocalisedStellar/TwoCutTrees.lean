import Experiments.LocalisedStellar.FrozenCut

/-!
# The localised stellar model: the tree of two cuts

Three members with two cuts between them, and a test of the conclusion, make a one-class tree, in
the localised stellar model ((V0) in #58, C3), under the library's assumption on unification
(`hMGU`). Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.** Let `Φ` be a member of `⊢ A, Γ`, `Ψ` one of `⊢ A^⊥, B, Δ'` and `Ω` one of
`⊢ B^⊥, Δ`, with `A` and `A^⊥` at one address, `B` and `B^⊥` at another, and all apart. The contexts
may be empty: with `Δ'` empty, `Ψ` is a member of `⊢ A^⊥, B`, as a wiring is.
- *The forest of two cuts* (`MemberPartition.forest_two_cuts`), for member partitions and test
  partitions.
- *Acyclicity* (`two_cuts_dependencyAcyclic`): with tests of the contexts,
  `(Φ ⊎ (Ω ⊎ tΔ')) ⊎ ((Ψ ⊎ tΔ) ⊎ tΓ)` is acyclic. No `hMGU` is used in these two.
- *The tree of two cuts* (`two_cuts_oneClassTree`). That `(Φ ⊎ Ψ) ⊎ Ω` is connected on its own is
  not claimed.
  ```lean
  theorem two_cuts_oneClassTree
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
      (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
      (hΩ : placed ((B.dual, v) :: Δ) Ω) {T : RawConstellation signature}
      (hT : placedTests (Γ ++ (Δ' ++ Δ)) T) :
      OneClassTree (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion T)
  ```

**The proof** (#58 issuecomment-7130001595, its T3).
- *The forest.* The member partition of `⊢ B^⊥, Δ`, composed with the test partition of `Δ`, is a
  test partition of `B` (`MemberPartition.comp_orth`), so with that of `Δ'` one of `⊢ B, Δ'`; and
  the cut at `A` has a forest (`MemberPartition.forest_cut`), from which the composition is undone
  (`forest_of_comp`).
- *Acyclicity.* The two sides are signed sides on dual placements, as for one cut
  (`LocalisedStellar.CutTrees`).
- *The tree.* The frozen cut of `Ψ` and `Ω` at `B` is a member of `⊢ A^⊥, Δ', Δ` (`cut_closure`), so
  with `Φ` and the test it makes a one-class tree (`cut_oneClassTree`), which comes back along the
  contraction at `B` (`oneClassTree_of_frozen`). The acyclicity is not read off from the closure of
  one cut: the tree that it gives has the links that the contraction at `B` leaves, and says nothing
  of a link that the contraction could lose.

**The key bound.** As in `LocalisedStellar.StarPartitions`, the statement on forests asks `N` to
bound the keys of the sites.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, and the
  contraction of solvable forests, under `hMGU`.
- Item 2 [H4]: located rays and their links.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2]: the interpretation of formulas and its duality.
- Item 9: the n-ary interpretation of placements, and their tests.
Item 3 (the selection) enters only through the colours of some sites, and item 10 (the vehicles) is
not used.

**Changes from the research proofs.** The probe makes one partition of what is cut against `Φ`, by
two compositions, through `B` and then at `A` (its `compose_right_object` and
`three_members_forest`), and collects the apartness facts that it uses (its `CutInterface`); here
the composition through `B` is undone from the forest of the cut at `A`, and each apartness is a
count of addresses (`placedApart_of_addresses`).
`two_cuts_dependencyAcyclic` and `two_cuts_oneClassTree` are its `three_members_acyclic` and
`three_members_oneClassTree`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** What the two cuts give, in `LocalisedStellar.TwoCuts`. Statements of the research
probes `Probe/ThreeMemberPartitions.lean`, `Probe/ThreeMembersAcyclic.lean` and
`Probe/ThreeMembers.lean`, of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Forest TestFamily isPart_comp isPart_union testFamily_basic
  union_left_comm)

/-! ## The forest of two cuts -/

section Forest

variable {N : Nat} {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **The forest of two cuts**: for member partitions `Q₁` of `⊢ A, Γ`, `Q₂` of `⊢ A^⊥, B, Δ'` and
`Q₃` of `⊢ B^⊥, Δ`, and test partitions `P₁` of `Γ`, `P₂` of `Δ'` and `P₃` of `Δ`, all apart,
`Q₁ ∪ Q₃ ∪ P₂` against `Q₂ ∪ P₃ ∪ P₁` is a forest: `Q₃` composed with `P₃` is a test partition of
`B`, so with `P₂` one of `⊢ B, Δ'`, and the cut of `A` gives a forest. -/
theorem MemberPartition.forest_two_cuts {B : Formula} {v : SequentVertex} {Δ' : Placement}
    (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hN : ∀ ℓ, placedSites ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))) ℓ → ℓ.key < N)
    {Q₁ Q₂ Q₃ P₁ P₂ P₃ : Part} (h₁ : MemberPartition N ((A, w) :: Γ) Q₁)
    (h₂ : MemberPartition N ((A.dual, w) :: (B, v) :: Δ') Q₂)
    (h₃ : MemberPartition N ((B.dual, v) :: Δ) Q₃) (p₁ : TestFamily N Γ P₁)
    (p₂ : TestFamily N Δ' P₂) (p₃ : TestFamily N Δ P₃) :
    Forest N (SitePartition.union Q₁ (SitePartition.union Q₃ P₂))
      (SitePartition.union (SitePartition.union Q₂ P₃) P₁) := by
  have hapB : PlacedApart ((B.dual, v) :: Δ) := placedApart_of_addresses hap
  have hapΓ : PlacedApart Γ := placedApart_of_addresses hap
  have hapΔ' : PlacedApart Δ' := placedApart_of_addresses hap
  obtain ⟨q₁, d₁⟩ := testFamily_basic p₁ hapΓ
  obtain ⟨q₂, d₂⟩ := testFamily_basic p₂ hapΔ'
  obtain ⟨q₃, d₃⟩ := testFamily_basic p₃ hapB.tail
  -- the sites of the configuration, in their parts
  have hbΔ : Apart (formulaSites B v) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := B.dual) hapB.head
    rwa [formulaSites_dual] at this
  have f₁ : Apart (placedSites ((B.dual, v) :: Δ)) (placedSites ((A, w) :: (Γ ++ Δ'))) :=
    placedSites_apart_of_addresses hap
  have f₂ : Apart (placedSites (((A.dual, w) :: (B, v) :: Δ') ++ Γ)) (placedSites Δ) :=
    placedSites_apart_of_addresses hap
  have f₃ : Apart (placedSites ((A.dual, w) :: (B, v) :: Δ')) (placedSites Γ) :=
    placedSites_apart_of_addresses hap
  have f₄ : Apart (placedSites ((A, w) :: Γ)) (placedSites Δ') :=
    placedSites_apart_of_addresses hap
  have hN₃ : ∀ ℓ, placedSites ((B.dual, v) :: Δ) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (by
    simp only [placedSites_cons, placedSites_append, sitesUnion, formulaSites_dual] at h ⊢
    exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr h))))
  -- `Q₃` composed with `P₃`, a test partition of `B`
  obtain ⟨hf, ho⟩ := h₃.comp_orth hapB hN₃ p₃
  have hc := MemberPartition.forest_cut (A := A) (w := w) (Γ := Γ) (Δ := (B, v) :: Δ')
    (placedApart_of_addresses hap) (fun ℓ h => hN ℓ (by
      simp only [placedSites_cons, placedSites_append, sitesUnion] at h ⊢
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inl h))))) h₁ h₂ p₁
    ⟨_, P₂, isPart_comp h₃.part q₃, fun _ h => h.1, ho, p₂, rfl⟩
  rw [union_left_comm] at hc
  -- the sites of the two members left out, and of their tests
  have hZ : ∀ ℓ, SitePartition.union Q₁ P₂ ℓ ℓ → placedSites ((A, w) :: (Γ ++ Δ')) ℓ :=
    fun ℓ h => by
      rw [placedSites_cons, placedSites_append]
      rcases h with h | h
      · have := h₁.sites ℓ h
        rw [placedSites_cons] at this
        exact this.elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr (d₂ ℓ h))
  have hX : ∀ ℓ, SitePartition.union Q₂ P₁ ℓ ℓ →
      placedSites (((A.dual, w) :: (B, v) :: Δ') ++ Γ) ℓ := fun ℓ h => by
    rw [placedSites_append]
    exact h.imp (h₂.sites ℓ) (d₁ ℓ)
  have hΔ : ∀ ℓ, placedSites Δ ℓ → placedSites ((B.dual, v) :: Δ) ℓ :=
    placedSites_mono fun _ hc => List.mem_cons_of_mem _ hc
  have := forest_of_comp (K := formulaSites B v) (M := placedSites Δ) h₃.part
    (isPart_union h₂.part q₁ fun ℓ h h' => f₃ ℓ (h₂.sites ℓ h) (d₁ ℓ h')) q₃
    (isPart_union h₁.part q₂ fun ℓ h h' => f₄ ℓ (h₁.sites ℓ h) (d₂ ℓ h'))
    (fun ℓ h h' => f₁ ℓ (h₃.sites ℓ h) (hZ ℓ h'))
    (fun ℓ h => ⟨hbΔ ℓ, fun h' => by
      have := h₃.sites ℓ h
      rw [placedSites_cons, formulaSites_dual] at this
      exact this.resolve_right h'⟩)
    (fun ℓ h => f₂ ℓ (hX ℓ h)) d₃ (fun ℓ h h' => f₁ ℓ (hΔ ℓ h') (hZ ℓ h))
    (fun ℓ h => ?_) hf hc
  · rwa [union_left_comm Q₃, SitePartition.union_assoc Q₂, SitePartition.union_comm P₁,
      ← SitePartition.union_assoc Q₂] at this
  · rcases h with (h | h) | h
    · exact hN₃ ℓ (h₃.sites ℓ h)
    · refine hN ℓ ?_
      have := hZ ℓ h
      simp only [placedSites_cons, placedSites_append, sitesUnion] at this ⊢
      rcases this with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · exact hN₃ ℓ (hΔ ℓ (d₃ ℓ h))

end Forest

/-! ## The acyclicity of two cuts with tests -/

section Acyclic

variable {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}
  {Φ Ψ Ω tΓ tΔ' tΔ : RawConstellation signature}

/-- **Two cuts with tests of their contexts are acyclic.** For a member `Φ` of `⊢ A, Γ`, a member
`Ψ` of `⊢ A^⊥, B, Δ'`, a member `Ω` of `⊢ B^⊥, Δ` and tests `tΓ`, `tΔ'`, `tΔ` of the contexts, all
apart, the union `(Φ ⊎ (Ω ⊎ tΔ')) ⊎ ((Ψ ⊎ tΔ) ⊎ tΓ)` is acyclic. The contexts may be empty. -/
theorem two_cuts_dependencyAcyclic (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) (htΓ : placedTests Γ tΓ) (htΔ' : placedTests Δ' tΔ')
    (htΔ : placedTests Δ tΔ) :
    DependencyAcyclic ((Φ.disjointUnion (Ω.disjointUnion tΔ')).disjointUnion
      ((Ψ.disjointUnion tΔ).disjointUnion tΓ)) selectStable := by
  have hapΦ : PlacedApart ((A, w) :: Γ) := placedApart_of_addresses hap
  have hapΨ : PlacedApart ((A.dual, w) :: (B, v) :: Δ') := placedApart_of_addresses hap
  have hapΩ : PlacedApart ((B.dual, v) :: Δ) := placedApart_of_addresses hap
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ)))
  have hk := hN
  simp only [placedSites_cons, placedSites_append, sitesUnion, or_imp, forall_and] at hk
  obtain ⟨kA, kB, kΓ, kΔ', kΔ⟩ := hk
  have hX₂ : PlacedApart (((B.dual, v) :: Δ) ++ dualPlacement Δ') := placedApart_of_addresses hap
  have hX : PlacedApart (((A, w) :: Γ) ++ (((B.dual, v) :: Δ) ++ dualPlacement Δ')) :=
    placedApart_of_addresses hap
  have hY₁ : PlacedApart (((A.dual, w) :: (B, v) :: Δ') ++ dualPlacement Δ) :=
    placedApart_of_addresses hap
  have hY : PlacedApart ((((A.dual, w) :: (B, v) :: Δ') ++ dualPlacement Δ) ++ dualPlacement Γ) :=
    placedApart_of_addresses hap
  have sΦ := placed_signedSide hapΦ hΦ
  have sΨ := placed_signedSide hapΨ hΨ
  have sΩ := placed_signedSide hapΩ hΩ
  have sΓ := placedTests_signedSide_dual hapΦ.tail htΓ
  have sΔ' := placedTests_signedSide_dual hapΨ.tail.tail htΔ'
  have sΔ := placedTests_signedSide_dual hapΩ.tail htΔ
  refine SignedSide.dependencyAcyclic_of_dual hX hY (N := N) ?_ (sΦ.append hX (sΩ.append hX₂ sΔ'))
    ((sΨ.append hY₁ sΔ).append hY sΓ) ?_
  · simpa only [placedSites_cons, placedSites_append, placedSites_dualPlacement, formulaSites_dual,
      sitesUnion, or_imp, forall_and] using ⟨⟨kA, kΓ⟩, ⟨kB, kΔ⟩, kΔ'⟩
  · rw [sΦ.starPartition_append hX (sΩ.append hX₂ sΔ'), sΩ.starPartition_append hX₂ sΔ',
      (sΨ.append hY₁ sΔ).starPartition_append hY sΓ, sΨ.starPartition_append hY₁ sΔ]
    exact MemberPartition.forest_two_cuts hap hN
      (placed_memberPartition hapΦ (List.cons_ne_nil _ _)
        (by simpa only [placedSites_cons, sitesUnion, or_imp, forall_and] using ⟨kA, kΓ⟩) hΦ)
      (placed_memberPartition hapΨ (List.cons_ne_nil _ _) (by
        simpa only [placedSites_cons, formulaSites_dual, sitesUnion, or_imp, forall_and] using
          ⟨kA, kB, kΔ'⟩) hΨ)
      (placed_memberPartition hapΩ (List.cons_ne_nil _ _) (by
        simpa only [placedSites_cons, formulaSites_dual, sitesUnion, or_imp, forall_and] using
          ⟨kB, kΔ⟩) hΩ)
      (placedTests_testFamily hapΦ.tail kΓ htΓ) (placedTests_testFamily hapΨ.tail.tail kΔ' htΔ')
      (placedTests_testFamily hapΩ.tail kΔ htΔ)

end Acyclic

/-! ## The tree of two cuts -/

section OneClass

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement} {Φ Ψ Ω : RawConstellation signature}

include hMGU in
/-- **The tree of two cuts**: the union of a member of `⊢ A, Γ`, a member of `⊢ A^⊥, B, Δ'`, a
member of `⊢ B^⊥, Δ` and a test of the conclusion `⊢ Γ, Δ', Δ` is a one-class tree. -/
theorem two_cuts_oneClassTree (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) {T : RawConstellation signature}
    (hT : placedTests (Γ ++ (Δ' ++ Δ)) T) :
    OneClassTree (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion T) := by
  -- the cut at `B`, and the cut at `A` of what it gives
  have hapB : PlacedApart ((B, v) :: (((A.dual, w) :: Δ') ++ Δ)) := placedApart_of_addresses hap
  have hapA : PlacedApart ((A, w) :: (Γ ++ (Δ' ++ Δ))) := placedApart_of_addresses hap
  have hΨB : placed ((B, v) :: (A.dual, w) :: Δ') Ψ := placed_perm (List.Perm.swap _ _ _) hΨ
  have hm : placed (((A.dual, w) :: Δ') ++ Δ) (frozenCut hMGU (formulaSites B v) Ψ Ω) :=
    cut_closure hMGU hapB hΨB hΩ
  obtain ⟨T', hT'⟩ := exists_placedTests (((A.dual, w) :: Δ') ++ Δ)
  obtain ⟨N, H⟩ := solvableForest_of_oneClassTree (L₁ := formulaSites B v)
    (cut_oneClassTree hMGU hapB hΨB hΩ hT')
  -- the sites
  have hapL : Apart (formulaSites B v) (placedSites ((A, w) :: (Γ ++ (Δ' ++ Δ)))) := by
    have := placedSites_apart_of_addresses (Θ₁ := [(B, v)])
      (Θ₂ := (A, w) :: (Γ ++ (Δ' ++ Δ))) hap
    rwa [placedSites_singleton] at this
  have hΨ' : Located (sitesUnion (formulaSites B v) (placedSites ((A, w) :: (Γ ++ (Δ' ++ Δ))))) Ψ :=
    hΨB.1.2.mono fun ℓ h => by
      simp only [placedSites_cons, placedSites_append, sitesUnion, formulaSites_dual] at h ⊢
      exact h.imp_right fun h => h.imp_right fun h => .inr (.inl h)
  have hΩ' : Located (sitesUnion (formulaSites B v) (placedSites ((A, w) :: (Γ ++ (Δ' ++ Δ))))) Ω :=
    hΩ.1.2.mono fun ℓ h => by
      simp only [placedSites_cons, placedSites_append, sitesUnion, formulaSites_dual] at h ⊢
      exact h.imp_right fun h => .inr (.inr (.inr h))
  have hu : Located (placedSites ((A, w) :: (Γ ++ (Δ' ++ Δ)))) (Φ.disjointUnion T) :=
    Located.disjointUnion_same (hΦ.1.2.mono (placedSites_mono fun c hc =>
        (List.mem_cons.mp hc).elim (fun h => h ▸ List.mem_cons_self) fun h =>
          List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      ((placedTests_located _ hT).mono (placedSites_mono fun _ hc => List.mem_cons_of_mem _ hc))
  -- the acyclicity, regrouped
  obtain ⟨tΓ, t, htΓ, ht, ⟨e⟩⟩ := placedTests_append_split Γ (Δ' ++ Δ) hT
  obtain ⟨tΔ', tΔ, htΔ', htΔ, ⟨e'⟩⟩ := placedTests_append_split Δ' Δ ht
  have hacyc : DependencyAcyclic ((Ψ.disjointUnion Ω).disjointUnion (Φ.disjointUnion T))
      selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (((unionLeftComm Φ Ω tΔ').disjointUnion
        (RawConstellation.disjointUnion_assoc Ψ tΔ tΓ)).trans
        ((disjointUnion_interchange Ω (Φ.disjointUnion tΔ') Ψ (tΔ.disjointUnion tΓ)).trans
          ((RawConstellation.disjointUnion_comm Ω Ψ).disjointUnion
            ((RawConstellation.disjointUnion_assoc Φ tΔ' _).trans
              ((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
                (((RawConstellation.disjointUnion_assoc tΔ' tΔ tΓ).symm.trans
                  ((e'.disjointUnion (RawConstellation.PresentationEquiv.refl tΓ)).trans
                    (RawConstellation.disjointUnion_comm t tΓ))).trans e))))))).mp
      (two_cuts_dependencyAcyclic hap hΦ hΨ hΩ htΓ htΔ' htΔ)
  exact (oneClassTree_of_frozen hMGU hapL (Located.disjointUnion_same hΨ' hΩ') hu H hacyc
    ((cut_oneClassTree hMGU hapA hΦ hm hT).of_presentationEquiv
      (((RawConstellation.disjointUnion_comm Φ _).disjointUnion
        (RawConstellation.PresentationEquiv.refl T)).trans
        (RawConstellation.disjointUnion_assoc _ Φ T)))).of_presentationEquiv
    ((RawConstellation.disjointUnion_assoc _ Φ T).symm.trans
      (((RawConstellation.disjointUnion_comm _ Φ).trans
        (RawConstellation.disjointUnion_assoc Φ Ψ Ω).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl T)))

end OneClass

end TranscendentalSyntax.MLL.LocalisedStellar
