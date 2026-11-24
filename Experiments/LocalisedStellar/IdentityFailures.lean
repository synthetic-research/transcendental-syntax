import Experiments.LocalisedStellar.BlockDecomposition
import Experiments.LocalisedStellar.FrozenWires
import Experiments.LocalisedStellar.SemicategoryLaws

/-!
# The localised stellar model: the identity laws fail

The composition of members by the frozen cut and by the wired cut has no strict identity law, in the
localised stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`):
not for one-formula members, nor for morphisms of two-formula members, even up to the sites of plain
rays. The one-formula failure is in the configuration of `naive_cut_fails`, where freezing repairs
the cut. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *The configuration of `naive_cut_fails`, frozen* (`wired_cut_naive`, `naive_cut_repaired`). Cut
  `∅`, a member of `⊢ Xᵢ^⊥`, against the axiom's vehicle in `⊢ Xᵢ, Xᵢ^⊥`, through the polarised
  wiring: the execution is not a member of `⊢ Xᵢ^⊥` (`naive_cut_fails`, `LocalisedStellar.Cut`), and
  frozen at the two cut formulas it is, as an instance of `wired_cut_closure`. The execution is one
  wire (`naive_cut_execution`).
- *The strict identity law, for one formula* (`frozen_identity_fails`,
  `frozen_identity_fails_sites`). The axiom's vehicle is the identity of `Xᵢ^⊥`, the canonical one
  (`axiomVehicle_eq_etaWires`, `LocalisedStellar.CanonicalIdentity`), and its frozen cut with `∅`,
  whatever sites are frozen, has a star, so it is not `∅`, up to presentation or up to the sites of
  plain rays.
- *Morphisms* (`identity_law_fails_morphism`). For `A = Xⱼ` and `B = Xᵢ^⊥ ⊗ Xⱼ`, the wire from the
  leaf `Xⱼ` of `B` to `A^⊥` is a morphism `A → B` that misses the leaf `Xᵢ^⊥` (`placed_missingWire`,
  `missingWire_isMorphism`), and the wiring of `B`, a presentation of the canonical identity of `B`
  (`canonicalIdentity_equivalent_wiring`, `LocalisedStellar.CanonicalIdentity`), is a morphism
  `B → B`. Their composite has two stars, the wiring's wire at the missed leaf one of them
  (`exists_missingWire_comp`), so it is not `PlainSiteEquivalent` to any constellation with at most
  one star: not to the morphism, nor to any relocation of it.
  ```lean
  theorem identity_law_fails_morphism
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (i j : Nat) :
      ∃ (A B : Formula) (a b b' c : SequentVertex) (f idB : RawConstellation signature),
        PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] ∧
          IsMorphism A B a b f ∧ IsMorphism B B b' c idB ∧ idB = wiring B b' c ∧
          ¬ TwoStars f ∧ TwoStars (wiredCut hMGU B b b' f idB) ∧
          (∀ f' : RawConstellation signature, ¬ TwoStars f' →
            ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) f') ∧
          ∀ ρ : SiteRelocation,
            ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) (ρ.relocate f)
  ```

**The proof** (#58 issuecomment-7131210359 and issuecomment-7131958606). The configuration of
`naive_cut_fails` executes as two stars joined at one site (`twoStar_execution`). A test of
`⊢ Xⱼ^⊥, Xᵢ^⊥ ⊗ Xⱼ` is a test of `Xⱼ^⊥` beside a member of `⊢ Xᵢ, Xⱼ^⊥`
(`par_subset_placed_append`), and the wire joins the two in the tree of two cuts and a test
(`two_cuts_oneClassTree`), the test `∅` of `Xᵢ` closing it. The composite is a list of wires
(`exists_wiredCut_ofPairs`, `LocalisedStellar.FrozenWires`) whose signed sites are the four free
ends, so two wires.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`.
- Item 2 [H4]: located rays and their links.
- Items 4–8 [H1–H4] and item 9: members of formulas, of placements and of sequents.
- Item 10: the axiom's vehicle and the polarised cut wiring.
Item 3 (the selection) is every stable site, or the colours of the frozen sites.

**Changes from the research proofs.** `wired_cut_naive`, `naive_cut_repaired`,
`frozen_identity_fails` and `frozen_identity_fails_sites` are the probes'. The probe's
`frozen_naive_cut_mem` is, by definition, the proposition of `wired_cut_naive`, with a direct proof,
and is not repeated. `identity_law_fails_morphism` has the probe's form with another example: the
probe's morphism is the star `[+a(X), −y(Y)]`, with two variables, a member of `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`,
and its identity the wires of the η-expansion (`etaWires`); here the morphism is one wire, and the
identity is the wiring of `B`, which has those wires, each in one order or the other
(`reoriented_links_etaExpansion`), so it presents the canonical identity `etaWires B.dual b' c`
(`canonicalIdentity_equivalent_wiring`), and the composites with the two are equivalent
presentations (`wiredCut_congr_equivalent`, `LocalisedStellar.CutArrows`). The probe counts the
components of its composite; here the composite is computed. Its `identity_law_fails_morphism_self`
and `identity_law_fails_any_freezing` are not ported. The membership of the wire uses `hMGU`,
through the tree of two cuts.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The canonical identity, and the admissible morphisms, which it is among and which are
closed under composition, are in `LocalisedStellar.CanonicalIdentity` and
`LocalisedStellar.Admissibility`, the identity laws that hold, exactly at the admissible entries, in
`LocalisedStellar.UnitLaws`, and which objects have an identity, whatever constellation is tried, in
`LocalisedStellar.IdentityCriterion`; any categorical structure is left to a later layer. The rules
for the connectives on arbitrary members (`placed_tensor`, `placed_par_cons`) are another package;
the membership of the wire here is proved for it alone. The other results that bound the model stay
where they bound: the unrestricted cut rule (`naive_cut_fails`, `LocalisedStellar.Cut`),
completeness on an unbalanced sequent (`negLeavesLinking_mem_sequent`,
`LocalisedStellar.BalancedCompleteness`) and associativity on arbitrary behaviours (`par_not_assoc`,
`tensor_not_assoc`, `LocalisedStellar.Associativity`). Statements of the research probes
`Probe/WiredCut.lean` (its instances), `Probe/FrozenCut.lean` and `Probe/FrozenCutIdentity.lean`
(the strict identity law) and `Probe/IdentityMorphismFails.lean` (its statement, with the example
above), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The configuration of `naive_cut_fails`, frozen -/

section Naive

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The cut of `naive_cut_fails`, frozen at its two cut formulas, is a member of `⊢ Xᵢ^⊥`**: the
closure of the wired cut in the model's configuration (`wired_cut_closure`), for `∅` in `⊢ Xᵢ^⊥` and
the axiom's vehicle in `⊢ Xᵢ, Xᵢ^⊥`. -/
theorem wired_cut_naive (i : Nat) :
    sequent [.negAtom i] (freeze (sitesUnion (formulaSites (.negAtom i) (1, []))
        (formulaSites (Formula.negAtom i).dual (2, [])))
      (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
        (oneCutWiring (.negAtom i) 1 2)
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) :=
  wired_cut_closure hMGU (Γ := []) (Δ := [.negAtom i]) (A := .negAtom i)
    (empty_placed_negAtom i _) (wire_placed i (by simp))

/-- **`naive_cut_fails`, repaired by freezing**: with `∅` and the axiom's vehicle on `A = Xᵢ^⊥`, the
execution of the cut is not a member of `⊢ Xᵢ^⊥`, and its freezing at the cut's leaves is. -/
theorem naive_cut_repaired (i : Nat) :
    ¬ sequent [.negAtom i] (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable) ∧
      sequent [.negAtom i] (freeze (sitesUnion (formulaSites (.negAtom i) (1, []))
          (formulaSites (Formula.negAtom i).dual (2, [])))
        (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
          (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
          selectStable)) :=
  ⟨(naive_cut_fails hMGU i).2.2, wired_cut_naive hMGU i⟩

/-- **The execution in that configuration is one wire**, `[+(1, ε)(X), −(0, ε)(X)]`, up to
presentation: the two stars joined at the site `(2, ε)` (`twoStar_execution`). -/
theorem naive_cut_execution (i : Nat) :
    (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
      (oneCutWiring (.negAtom i) 1 2)
      (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
      selectStable).PresentationEquivalent
      (ofPairs [((true, .address (1, [])), (false, .address (0, [])))]) := by
  let w : SignedSite := (true, .address (1, []))
  let x : SignedSite := (false, .address (2, []))
  let z : SignedSite := (false, .address (0, []))
  have hK : oneCutWiring (.negAtom i) 1 2 = ofPairs [(w, x)] :=
    oneCutWiring_negAtom i 1 2 (by decide)
  have hW : oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      ofPairs [(siteOpposite x, z)] := by
    rw [oneLinkingVehicle_eq_ofPairs]
    rfl
  rw [hK, hW]
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(w, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar w x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(w, x)] _).symm
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := twoStar_execution (w := w) (x := x) (z := z) (by decide) (by decide) hMGU
  exact ⟨a.trans b⟩

/-- **The strict identity law fails for the frozen cut, up to the sites of plain rays**, whatever
sites are frozen: the right premise of `naive_cut_fails` is the canonical identity of `Xᵢ^⊥`
(`axiomVehicle_eq_etaWires`), its frozen cut with `∅` has a star, and `∅` has none. -/
theorem frozen_identity_fails_sites (L₁ : StableSite → Prop) (i : Nat) :
    ¬ PlainSiteEquivalent (freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) (emptyConstellation signature) := by
  rintro ⟨e⟩
  obtain ⟨a⟩ := naive_cut_execution hMGU i
  have h₀ := (a.symm.occurrence.forward ⟨0, rfl⟩).property
  have h₁ := (e.occurrence.forward
    ⟨_, by rw [isSome_mapRays, freeze, isSome_mapRays]; exact h₀⟩).property
  simp [emptyConstellation, RawConstellation.mapRays] at h₁

/-- **The strict identity law fails for the frozen cut**, up to presentation, whatever sites are
frozen. -/
theorem frozen_identity_fails (L₁ : StableSite → Prop) (i : Nat) :
    ¬ (freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)).PresentationEquivalent (emptyConstellation signature) := fun h =>
  frozen_identity_fails_sites hMGU L₁ i (PlainSiteEquivalent.of_equivalent h)

end Naive

/-! ## A morphism that misses a leaf -/

section Missing

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {i j : Nat} {a b : SequentVertex}

include hMGU in
/-- **The wire from the leaf `Xⱼ` of `Xᵢ^⊥ ⊗ Xⱼ` at `b` to `Xⱼ^⊥` at `a` is a member of
`⊢ Xⱼ^⊥, Xᵢ^⊥ ⊗ Xⱼ`**: it misses the leaf `Xᵢ^⊥`. A test of the sequent is a test `t₁` of `Xⱼ^⊥` and
one `t₂` of the tensor, a member of `⊢ Xᵢ, Xⱼ^⊥` (a par of members); the wire, an axiom, joins them
in the tree of two cuts, closed at `Xᵢ` by `∅`, a test of `Xᵢ`. -/
theorem placed_missingWire (i j : Nat) (hab : Apart (Below a) (Below b)) :
    placed [(.negAtom j, a), (.tensor (.negAtom i) (.atom j), b)] (wire (child b .right) a) := by
  have hr : Below b (.address (child b .right)) := below_of_child (below_self _)
  have hap : PlacedApart [(Formula.negAtom j, child b .right), (.negAtom j, a),
      (.atom i, child b .left)] := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro c hc ℓ h₁ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hab ℓ h₂ (below_of_child h₁)
      · exact apart_children b ℓ h₂ h₁
    · intro c hc ℓ h₁ h₂
      simp only [List.mem_singleton] at hc
      subst hc
      exact hab ℓ h₁ (below_of_child h₂)
  have hw : placed [(.atom j, child b .right), (.negAtom j, a)] (wire (child b .right) a) :=
    wire_placed j fun e => hab _ (below_self a) (e ▸ hr)
  have hsub : ∀ ℓ, placedSites [(Formula.atom j, child b .right), (.negAtom j, a)] ℓ →
      placedSites [(.negAtom j, a), (.tensor (.negAtom i) (.atom j), b)] ℓ := by
    rintro ℓ ⟨c, hc, hℓ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .inr hℓ⟩
    · exact ⟨_, List.mem_cons_self, hℓ⟩
  refine ⟨⟨hw.1.1, hw.1.2.mono hsub⟩, ?_⟩
  rintro _ ⟨t₁, _, ht₁, ⟨t₂, _, ht₂, rfl, rfl⟩, rfl⟩
  -- the test of the tensor is a member of `⊢ Xᵢ, Xⱼ^⊥`, the test of `Xⱼ^⊥` one of `⊢ Xⱼ`
  have h₂ : placed [(Formula.negAtom j, child b .right), (.atom i, child b .left)] t₂ := by
    rw [← interp_dual] at ht₂
    refine placed_perm (List.Perm.swap _ _ _) (par_subset_placed_append
      (Θ₁ := [(.atom i, child b .left)]) (Θ₂ := [(.negAtom j, child b .right)])
      (placedApart_of_addresses hap) ?_)
    rw [placedSites_singleton, placedSites_singleton, placed_singleton, placed_singleton]
    exact ht₂
  have h₁ : placed [(Formula.atom j, a)] t₁ := by
    rw [placed_singleton, ← tests_dual]
    exact ht₁
  have h₀ : placedTests [(Formula.atom i, child b .left)]
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) := by
    refine ⟨_, _, ?_, rfl, rfl⟩
    rw [← interp_dual, ← placed_singleton]
    exact empty_placed_negAtom i _
  have ht := two_cuts_oneClassTree hMGU (Γ := [(.atom i, child b .left)]) (Δ' := []) (Δ := [])
    hap h₂ hw h₁ h₀
  have e : ((((t₂.disjointUnion (wire (child b .right) a)).disjointUnion t₁).disjointUnion
      ((emptyConstellation signature).disjointUnion
        (emptyConstellation signature)))).PresentationEquiv
      ((t₁.disjointUnion (t₂.disjointUnion (emptyConstellation signature))).disjointUnion
        (wire (child b .right) a)) :=
    ((RawConstellation.PresentationEquiv.refl _).disjointUnion
      (RawConstellation.disjointUnion_empty_left _)).trans
      ((RawConstellation.disjointUnion_empty_right _).trans
        ((RawConstellation.disjointUnion_comm _ _).trans
          ((RawConstellation.disjointUnion_assoc _ _ _).symm.trans
            (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
              (RawConstellation.disjointUnion_empty_right t₂).symm).disjointUnion
              (RawConstellation.PresentationEquiv.refl _)))))
  have ht' := ht.of_presentationEquiv e
  have hT : placedTests [(.negAtom j, a), (.tensor (.negAtom i) (.atom j), b)]
      (t₁.disjointUnion (t₂.disjointUnion (emptyConstellation signature))) :=
    ⟨t₁, _, ht₁, ⟨t₂, _, ht₂, rfl, rfl⟩, rfl⟩
  exact ⟨⟨⟨ht'.supportBelow, ht'.partner, ht'.single.finiteClasses⟩,
    Located.disjointUnion_same (placedTests_located _ hT) (hw.1.2.mono hsub)⟩, ht'.single⟩

include hMGU in
/-- **It is a morphism `Xⱼ → Xᵢ^⊥ ⊗ Xⱼ`.** -/
theorem missingWire_isMorphism (i j : Nat)
    (hab : PlacedApart [(.negAtom j, a), (.tensor (.negAtom i) (.atom j), b)]) :
    IsMorphism (.atom j) (.tensor (.negAtom i) (.atom j)) a b (wire (child b .right) a) :=
  ⟨hab, placed_missingWire hMGU i j (hab.head _ List.mem_cons_self)⟩

/-- **Its composite with the wiring of `B = Xᵢ^⊥ ⊗ Xⱼ`**, which presents the canonical identity of
`B` (`canonicalIdentity_equivalent_wiring`), is a list of wires frozen at the interface, whose
signed sites are the free ends of the three lists. -/
theorem exists_missingWire_comp (i j : Nat) {b' c : SequentVertex}
    (hap : PlacedApart [(.negAtom j, a), (.tensor (.negAtom i) (.atom j), b),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, b'), (.tensor (.negAtom i) (.atom j), c)])
    (hnd : (pairEnds ([((true, .address (child b .right)), (false, .address a))] ++
      cutWirePairs (.tensor (.negAtom i) (.atom j)) b b' ++
      cutWirePairs (.tensor (.negAtom i) (.atom j)) b' c)).Nodup) :
    ∃ E, (pairEnds E).Perm (freeEnds ([((true, .address (child b .right)), (false, .address a))] ++
        cutWirePairs (.tensor (.negAtom i) (.atom j)) b b' ++
        cutWirePairs (.tensor (.negAtom i) (.atom j)) b' c)) ∧
      (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) b b' (wire (child b .right) a)
        (wiring (.tensor (.negAtom i) (.atom j)) b' c)).PresentationEquivalent
        (freeze (sitesUnion (formulaSites (.tensor (.negAtom i) (.atom j)) b)
          (formulaSites (.tensor (.negAtom i) (.atom j)) b')) (ofPairs E)) := by
  have hX : placed ((Formula.tensor (.negAtom i) (.atom j), b) :: [(.negAtom j, a)])
      (ofPairs [((true, .address (child b .right)), (false, .address a))]) := by
    rw [← wire_eq_ofPairs]
    exact placed_perm (List.Perm.swap _ _ _)
      (placed_missingWire hMGU i j (hap.head _ List.mem_cons_self))
  rw [wire_eq_ofPairs]
  exact exists_wiredCut_ofPairs hMGU (Γ := [(.negAtom j, a)])
    (Δ := [(.tensor (.negAtom i) (.atom j), c)]) (placedApart_of_addresses hap) hX
    (placed_wiring (Γ := []) (placedApart_of_addresses hap)) hnd

/-- **The identity law fails for morphisms**, with the wiring of `B` as its identity, a presentation
of the canonical identity of `B` (`canonicalIdentity_equivalent_wiring`). For all atoms `i` and `j`,
with `A = Xⱼ` and `B = Xᵢ^⊥ ⊗ Xⱼ`, at the roots `0` to `3`: the wire `f` from the leaf `Xⱼ` of `B`
to `A^⊥ = Xⱼ^⊥` is a morphism `A → B`, and the composite of `f` with the identity of `B` has two
stars, the wiring's wire at the leaf `Xᵢ^⊥` that `f` misses being one. So it is not
`PlainSiteEquivalent` to any constellation with at most one star: not to `f`, nor to any relocation
of `f`. -/
theorem identity_law_fails_morphism (i j : Nat) :
    ∃ (A B : Formula) (a b b' c : SequentVertex) (f idB : RawConstellation signature),
      PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] ∧
        IsMorphism A B a b f ∧ IsMorphism B B b' c idB ∧ idB = wiring B b' c ∧
        ¬ TwoStars f ∧ TwoStars (wiredCut hMGU B b b' f idB) ∧
        (∀ f' : RawConstellation signature, ¬ TwoStars f' →
          ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) f') ∧
        ∀ ρ : SiteRelocation,
          ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) (ρ.relocate f) := by
  have hap : PlacedApart [((Formula.atom j).dual, ((0 : Nat), ([] : List Branch))),
      (.tensor (.negAtom i) (.atom j), (1, [])),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, (2, [])),
      (.tensor (.negAtom i) (.atom j), (3, []))] :=
    rootPlacement_apart [_, _, _, _] 0
  obtain ⟨E, hp, ⟨e⟩⟩ := exists_missingWire_comp hMGU (a := (0, [])) (b := (1, [])) i j hap
    (by simp only [cutWirePairs]; decide)
  have hE : 2 ≤ E.length := by
    have h₁ := hp.length_eq
    have h₂ : (freeEnds ([((true, .address (child (1, []) .right)), (false, .address (0, [])))] ++
        cutWirePairs (.tensor (.negAtom i) (.atom j)) (1, []) (2, []) ++
        cutWirePairs (.tensor (.negAtom i) (.atom j)) (2, []) (3, []))).length = 4 := by
      simp only [cutWirePairs]
      decide
    rw [length_pairEnds, h₂] at h₁
    omega
  have hTS :=
    TwoStars.of_presentationEquiv e.symm ((TwoStars.freeze_iff _).mpr (twoStars_ofPairs hE))
  have hf : ¬ TwoStars (wire (child ((1 : Nat), ([] : List Branch)) .right) (0, [])) := by
    rw [wire_eq_ofPairs]
    exact not_twoStars_ofPairs_singleton _
  exact ⟨.atom j, .tensor (.negAtom i) (.atom j), (0, []), (1, []), (2, []), (3, []), _, _, hap,
    missingWire_isMorphism hMGU i j (placedApart_of_addresses hap),
    ⟨placedApart_of_addresses hap, placed_wiring (Γ := []) (placedApart_of_addresses hap)⟩, rfl,
    hf, hTS, fun f' hf' h => hf' (TwoStars.of_plainSite h hTS),
    fun ρ h => hf ((twoStars_mapRays_iff _).mp (TwoStars.of_plainSite h hTS))⟩

end Missing

end TranscendentalSyntax.MLL.LocalisedStellar
