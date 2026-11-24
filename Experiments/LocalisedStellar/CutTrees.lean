import Experiments.LocalisedStellar.CutPartitions
import Experiments.LocalisedStellar.FrozenContraction

/-!
# The localised stellar model: the tree of a cut

Two members cut against each other, with a test of the conclusion, make a one-class tree, in the
localised stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`).
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.** Let `Φ` be a member of `⊢ A, Γ` and `Ψ` one of `⊢ A^⊥, Δ`, with `A` and `A^⊥` at
one address, and `A`, `Γ` and `Δ` apart. The contexts may be empty.
- *Acyclicity* (`cut_dependencyAcyclic`): with tests `tΓ` and `tΔ` of the contexts,
  `(Φ ⊎ tΔ) ⊎ (Ψ ⊎ tΓ)` is acyclic. No `hMGU` is used.
- *A member against a test of all its formulas but one* (`placed_cons_frozen`): the frozen
  contraction, at the sites of `Δ`, of a member of `⊢ C, Δ` and a test of `Δ` is a member of `⟦C⟧`.
  With a test of `C` the two make a one-class tree (`placed_cons_oneClassTree`, with no `hMGU`).
- *The tree of a cut* (`cut_oneClassTree`): the union of `Φ`, `Ψ` and a test of the conclusion
  `⊢ Γ, Δ` is a one-class tree.
  ```lean
  theorem cut_oneClassTree
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) (hΦ : placed ((A, w) :: Γ) Φ)
      (hΨ : placed ((A.dual, w) :: Δ) Ψ) {T : RawConstellation signature}
      (hT : placedTests (Γ ++ Δ) T) : OneClassTree ((Φ.disjointUnion Ψ).disjointUnion T)
  ```
  It is first proved for the tests of the two contexts (`cut_oneClassTree_tests`).

**The proof** (#58 issuecomment-7127816790 and issuecomment-7129265830).
- *Acyclicity.* The members and the tests are signed sides, the tests on the dual placements, and
  the two unions are signed sides on placements that are dual to each other, up to the order
  (`SignedSide.append`, `SignedSide.dependencyAcyclic_of_dual`). Their star partitions make a forest
  (`MemberPartition.forest_cut`). No duality of the rays is asked.
- *The tree.* `Ψ ⊎ tΔ`, executed at the sites of `Δ` and frozen there, is a test of `A`
  (`placed_cons_frozen`), so with `tΓ` a test of `⊢ A, Γ`, and the union of `Φ` and that test is a
  one-class tree (`placed_test_oneClassTree`). It comes back along the execution
  (`oneClassTree_of_frozen`), by reflection with the acyclicity, and connectivity lifting. A test of
  `⊢ Γ, Δ` is, up to presentation, a union of tests of `Γ` and of `Δ`.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, and the
  contraction of solvable forests, under `hMGU`.
- Item 2 [H4]: located rays and their links.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2]: relative negation and the interpretation of formulas, with its duality.
- Item 9: the n-ary interpretation of placements, and their tests.
Item 3 (the selection) enters only through the colours of some sites, and item 10 (the vehicles) is
not used.

**Changes from the research proofs.** The probes ask the two placements and `Γ ++ Δ` to be apart;
here the configuration `(A, w) :: (Γ ++ Δ)` is, which is the same. `cut_oneClassTree_tests` is their
`cut_oneClassTree`, and `cut_oneClassTree` is the form that their closure theorem uses.
`placed_cons_frozen` is their `cut_frozen_test` and `cut_test_dual`, for any formula, and
`placed_cons_oneClassTree` their `oneClassTree_left`. Their `cut_contracted_oneClassTree` is a step,
since `oneClassTree_of_frozen` (`LocalisedStellar.FrozenContraction`) is stated for frozen
contractions. The acyclicity goes through signed sides, where the probe builds one sign map for the
two sides.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units. `TestSide` keeps its exact
strength: rays of the member sign are neither excluded nor bounded in number by it.

**Not here.** What the cut gives, in `LocalisedStellar.FrozenCut`; its links, in
`LocalisedStellar.CutLinks`; the tree of two cuts, in `LocalisedStellar.TwoCutTrees`. Statements of
the research probes `Probe/CutAcyclic.lean` and `Probe/CutOneClass.lean`, of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The acyclicity of a cut with tests -/

section Acyclic

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement}
  {Φ Ψ tΓ tΔ : RawConstellation signature}

/-- **A cut with tests of its contexts is acyclic.** For a member `Φ` of `⊢ A, Γ`, a member `Ψ` of
`⊢ A^⊥, Δ` and tests `tΓ` of `Γ` and `tΔ` of `Δ`, all apart, with `A` and `A^⊥` at one address, the
union `(Φ ⊎ tΔ) ⊎ (Ψ ⊎ tΓ)` is acyclic. `Γ` and `Δ` may be empty. -/
theorem cut_dependencyAcyclic (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΓ : placedTests Γ tΓ)
    (htΔ : placedTests Δ tΔ) :
    DependencyAcyclic ((Φ.disjointUnion tΔ).disjointUnion (Ψ.disjointUnion tΓ)) selectStable := by
  obtain ⟨hapΓ, hapΔ, -⟩ := placedApart_cut hap
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded ((A, w) :: (Γ ++ Δ))
  have hk := hN
  simp only [placedSites_cons, placedSites_append, sitesUnion, or_imp, forall_and] at hk
  obtain ⟨kA, kΓ, kΔ⟩ := hk
  have hX : PlacedApart (((A, w) :: Γ) ++ dualPlacement Δ) := placedApart_of_addresses hap
  have hY : PlacedApart (((A.dual, w) :: Δ) ++ dualPlacement Γ) := placedApart_of_addresses hap
  have sΦ := placed_signedSide hapΓ hΦ
  have sΨ := placed_signedSide hapΔ hΨ
  have sΓ := placedTests_signedSide_dual hapΓ.tail htΓ
  have sΔ := placedTests_signedSide_dual hapΔ.tail htΔ
  refine SignedSide.dependencyAcyclic_of_dual hX hY (N := N) ?_ (sΦ.append hX sΔ)
    (sΨ.append hY sΓ) ?_
  · simpa only [placedSites_cons, placedSites_append, placedSites_dualPlacement, sitesUnion,
      or_imp, forall_and] using ⟨⟨kA, kΓ⟩, kΔ⟩
  · rw [sΦ.starPartition_append hX sΔ, sΨ.starPartition_append hY sΓ]
    exact MemberPartition.forest_cut hap hN
      (placed_memberPartition hapΓ (List.cons_ne_nil _ _)
        (by simpa only [placedSites_cons, sitesUnion, or_imp, forall_and] using ⟨kA, kΓ⟩) hΦ)
      (placed_memberPartition hapΔ (List.cons_ne_nil _ _) (by
        simpa only [placedSites_cons, formulaSites_dual, sitesUnion, or_imp, forall_and] using
          ⟨kA, kΔ⟩) hΨ)
      (placedTests_testFamily hapΓ.tail kΓ htΓ) (placedTests_testFamily hapΔ.tail kΔ htΔ)

end Acyclic

/-! ## Executing a member against a test of all its formulas but one -/

section Frozen

/-- **The four-fold interchange of disjoint unions**, `(a ⊎ b) ⊎ (c ⊎ d) ≅ (a ⊎ c) ⊎ (b ⊎ d)`. -/
noncomputable def disjointUnion_interchange (a b c d : RawConstellation signature) :
    ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).PresentationEquiv
      ((a.disjointUnion c).disjointUnion (b.disjointUnion d)) :=
  (RawConstellation.disjointUnion_assoc a b _).trans
    (((RawConstellation.PresentationEquiv.refl a).disjointUnion (unionLeftComm b c d)).trans
      (RawConstellation.disjointUnion_assoc a c _).symm)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C : Formula} {w : SequentVertex} {Δ : Placement} {Ψ t s : RawConstellation signature}

/-- **A member of `⊢ C, Δ`, a test of `Δ` and a test of `C` make a one-class tree.** -/
theorem placed_cons_oneClassTree (hap : PlacedApart ((C, w) :: Δ)) (hΨ : placed ((C, w) :: Δ) Ψ)
    (ht : placedTests Δ t) (hs : tests C w s) :
    OneClassTree ((Ψ.disjointUnion t).disjointUnion s) :=
  (placed_test_oneClassTree hap (List.cons_ne_nil _ _) hΨ
    ⟨s, t, hs, ht, rfl⟩).of_presentationEquiv
      (((RawConstellation.PresentationEquiv.refl Ψ).disjointUnion
        (RawConstellation.disjointUnion_comm s t)).trans
        (RawConstellation.disjointUnion_assoc Ψ t s).symm)

/-- **Executing a member against a test of all its formulas but one gives a member of the one
left**: the frozen contraction, at the sites of `Δ`, of a member of `⊢ C, Δ` and a test of `Δ` is a
member of `⟦C⟧`. -/
theorem placed_cons_frozen (hap : PlacedApart ((C, w) :: Δ)) (hΨ : placed ((C, w) :: Δ) Ψ)
    (ht : placedTests Δ t) :
    interp C w (freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion t)
      (siteColours (placedSites Δ)))) := by
  have hCΔ : Apart (formulaSites C w) (placedSites Δ) := formulaSites_apart_placed hap.head
  have hΨ' : Located (sitesUnion (placedSites Δ) (formulaSites C w)) Ψ :=
    hΨ.1.2.mono fun ℓ h => by rw [placedSites_cons] at h; exact h.symm
  obtain ⟨_, s, _, hs, -, -⟩ := exists_placedTests [(C, w)]
  exact frozen_mem hMGU (fun ℓ h h' => hCΔ ℓ h' h)
    (Located.disjointUnion_same hΨ' ((placedTests_located Δ ht).mono fun _ => .inl))
    (T := tests C w) (fun _ hs => hs.1.2)
    (fun Ψ' hU hO => by rw [← neg_neg_interp C w]; exact ⟨hU, hO⟩)
    (fun _ hs => placed_cons_oneClassTree hap hΨ ht hs) ⟨s, hs⟩

end Frozen

/-! ## The tree of a cut -/

section OneClass

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

include hMGU in
/-- **A cut with tests of its contexts is a one-class tree**: `(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)`, for a member
`Φ` of `⊢ A, Γ`, a member `Ψ` of `⊢ A^⊥, Δ` and tests of the contexts. `Ψ ⊎ tΔ`, executed at the
sites of `Δ` and frozen there, is a test of `A`, so with `tΓ` one of `⊢ A, Γ`, and the one-class
tree of `Φ` and that test comes back along the execution. -/
theorem cut_oneClassTree_tests (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ)
    {tΓ tΔ : RawConstellation signature} (htΓ : placedTests Γ tΓ) (htΔ : placedTests Δ tΔ) :
    OneClassTree ((Ψ.disjointUnion tΔ).disjointUnion (Φ.disjointUnion tΓ)) := by
  obtain ⟨hapΓ, hapΔ, -, hAΔ, hΓΔ⟩ := placedApart_cut hap
  have hapL : Apart (placedSites Δ) (placedSites ((A, w) :: Γ)) := fun ℓ h h' => by
    rw [placedSites_cons] at h'
    exact h'.elim (fun h' => hAΔ ℓ h' h) fun h' => hΓΔ ℓ h' h
  have hΨ' : Located (sitesUnion (placedSites Δ) (placedSites ((A, w) :: Γ))) Ψ :=
    hΨ.1.2.mono fun ℓ h => by
      rw [placedSites_cons, formulaSites_dual] at h
      rw [placedSites_cons]
      exact h.elim (fun h => .inr (.inl h)) .inl
  have hu : Located (placedSites ((A, w) :: Γ)) (Φ.disjointUnion tΓ) :=
    Located.disjointUnion_same hΦ.1.2 ((placedTests_located Γ htΓ).mono
      (placedSites_mono fun _ hc => List.mem_cons_of_mem _ hc))
  obtain ⟨_, s, _, hs, -, -⟩ := exists_placedTests [(A.dual, w)]
  obtain ⟨N, H⟩ := solvableForest_of_oneClassTree (L₁ := placedSites Δ)
    (placed_cons_oneClassTree hapΔ hΨ htΔ hs)
  have hr := placed_cons_frozen hMGU hapΔ hΨ htΔ
  rw [interp_dual] at hr
  refine oneClassTree_of_frozen hMGU hapL (Located.disjointUnion_same hΨ'
    ((placedTests_located Δ htΔ).mono fun _ => .inl)) hu H ?_ ?_
  · refine (DependencyAcyclic.presentationEquiv_iff ?_).mp
      (cut_dependencyAcyclic hap hΦ hΨ htΓ htΔ)
    exact (disjointUnion_interchange Φ tΔ Ψ tΓ).trans
      (((RawConstellation.disjointUnion_comm Φ Ψ).disjointUnion
        (RawConstellation.PresentationEquiv.refl _)).trans
        (disjointUnion_interchange Ψ tΔ Φ tΓ).symm)
  · exact (placed_test_oneClassTree hapΓ (List.cons_ne_nil _ _) hΦ
      ⟨_, tΓ, hr, htΓ, rfl⟩).of_presentationEquiv (unionLeftComm Φ _ tΓ)

include hMGU in
/-- **The tree of a cut**: the union of a member of `⊢ A, Γ`, a member of `⊢ A^⊥, Δ` and a test of
the conclusion `⊢ Γ, Δ` is a one-class tree. `Γ` and `Δ` may be empty. -/
theorem cut_oneClassTree (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {T : RawConstellation signature}
    (hT : placedTests (Γ ++ Δ) T) : OneClassTree ((Φ.disjointUnion Ψ).disjointUnion T) := by
  obtain ⟨tΓ, tΔ, htΓ, htΔ, ⟨e⟩⟩ := placedTests_append_split Γ Δ hT
  exact (cut_oneClassTree_tests hMGU hap hΦ hΨ htΓ htΔ).of_presentationEquiv
    ((disjointUnion_interchange Ψ tΔ Φ tΓ).trans
      ((RawConstellation.disjointUnion_comm Ψ Φ).disjointUnion
        ((RawConstellation.disjointUnion_comm tΔ tΓ).trans e)))

end OneClass

end TranscendentalSyntax.MLL.LocalisedStellar
