import Probe.BlockFactsRelocation
import Experiments.LocalisedStellar.Soundness
import TranscendentalSyntax.DerivationCutReindex
import TranscendentalSyntax.PolarisedCutComposite

/-!
# Probe (W0, #58 C3): the cut wiring is a member of the identity's sequent

Research probe for #58 (C3). The polarised cut wiring `oneCutWiring A n m` (`PolarisedCutComposite`)
is a member of the interpretation of the sequent `⊢ A^⊥, A` placed with `A^⊥` at `(n, [])` and `A`
at `(m, [])`, for `n ≠ m` (`placed_oneCutWiring`).

- **The η-expansion's wires** (`wires`, `etaWires`). For `C` at `v` and `C^⊥` at `v'`, the axiom
  links of the η-expanded derivation of `⊢ C, C^⊥` are the pairs `wires C v v'` (`links_etaExpansion`):
  at a leaf, the leaf of `Xᵢ` first. Their polarised vehicle is `etaWires C v v'`.
- **Placement relocation** (`image_placed`, `image_tests_moves`): a relocation moving the subtree of
  every address of a placement sends its interpretation onto that of the placement at the new
  addresses. Any two apart addresses are the images of the roots `(0, [])`, `(1, [])` under a
  relocation (`exists_reloc_pair`: a shift into fresh conclusions, then two subtree exchanges). So the
  identity's wires are a member of the sequent at every two apart addresses (`placed_etaWires`),
  from the cut-free soundness of the η-expansion (`oneVehicle_mem_sequent`).
- **The cut wiring** (`oneCutWiring_presentationEquivalent`): for `n ≠ m`, `oneCutWiring A n m` presents
  `etaWires A.dual (n, []) (m, [])`, star by star up to the order of the two rays of a star: the
  sign of each wire's ray at `A^⊥`'s leaf at `n` and at `A`'s leaf at `m`.

The orientation is as printed: `A^⊥` at `(n, [])` and `A` at `(m, [])`. At a leaf of `A` with the
literal `Xᵢ` the wire is `[−(n, π)(X), +(m, π)(X)]`; with the literal `Xᵢ^⊥` it is
`[+(n, π)(X), −(m, π)(X)]`. Read in the sequent `⊢ A^⊥, A` these are positive at a leaf of `Xᵢ` and
negative at a leaf of `Xᵢ^⊥`, as a vehicle's wires are.

Nothing here uses `hMGU` or changes the model.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.CutWiring

open SourceStellar
open BlockFacts (swapReloc swapReloc_fix swapReloc_movesBelow relocTrans relocTrans_map)

/-! ## The η-expansion's wires -/

section Wires

/-- **The identity's wires of `C` at `v` and `C^⊥` at `v'`**: one link per leaf, the leaf of `Xᵢ`
first, the leaf of `Xᵢ^⊥` second: at an atom of `C`, from `v` to `v'`, at a negated atom, from `v'`
to `v`. -/
def wires : Formula → SequentVertex → SequentVertex → Links
  | .atom _, v, v' => [(v, v')]
  | .negAtom _, v, v' => [(v', v)]
  | .tensor a b, v, v' =>
      wires a (child v .left) (child v' .left) ++ wires b (child v .right) (child v' .right)
  | .par a b, v, v' =>
      wires a (child v .left) (child v' .left) ++ wires b (child v .right) (child v' .right)

/-- **The axiom links of the η-expanded derivation** at a placement of `C` at `v` and `C^⊥` at
`v'`. -/
theorem links_etaExpansion : ∀ (C : Formula) (v v' : SequentVertex),
    (Derivation.etaExpansion C).links [(C, v), (C.dual, v')] = wires C v v'
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor a b, v, v' => by
      show (Derivation.etaExpansion a).links [(a, child v .left), (a.dual, child v' .left)] ++
        (Derivation.etaExpansion b).links [(b, child v .right), (b.dual, child v' .right)] = _
      rw [links_etaExpansion a, links_etaExpansion b]
      rfl
  | .par a b, v, v' => by
      show (Derivation.etaExpansion a).links [(a, child v .left), (a.dual, child v' .left)] ++
        (Derivation.etaExpansion b).links [(b, child v .right), (b.dual, child v' .right)] = _
      rw [links_etaExpansion a, links_etaExpansion b]
      rfl

/-- **The polarised wires of `C` at `v` and `C^⊥` at `v'`.** -/
noncomputable def etaWires (C : Formula) (v v' : SequentVertex) : RawConstellation signature :=
  oneLinkingVehicle (wires C v v')

theorem etaWires_eq_ofPairs (C : Formula) (v v' : SequentVertex) :
    etaWires C v v' = ofPairs ((wires C v v').map oneLinkPair) :=
  oneLinkingVehicle_eq_ofPairs _

/-- **The η-expanded derivation's vehicle at the roots is the wires'.** -/
theorem oneVehicle_etaExpansion (C : Formula) :
    (Derivation.etaExpansion C).oneVehicle = etaWires C (0, []) (1, []) := by
  unfold Derivation.oneVehicle Derivation.linking etaWires
  rw [show rootPlacement [C, C.dual] 0 = [(C, (0, [])), (C.dual, (1, []))] from rfl,
    links_etaExpansion]

/-- **The identity of `C` at the roots**: a member of `⟦⊢ C, C^⊥⟧` (`oneVehicle_mem_sequent`). -/
theorem placed_etaWires_root (C : Formula) :
    placed [(C, (0, [])), (C.dual, (1, []))] (etaWires C (0, []) (1, [])) := by
  have h := oneVehicle_mem_sequent (Derivation.etaExpansion C) (Derivation.etaExpansion_mixFree C)
  rw [oneVehicle_etaExpansion C] at h
  exact h

end Wires

/-! ## Relocating a placement -/

section Relocate

variable {ρ : SiteRelocation}

/-- **The tests of a formula, relocated**, when the relocation moves the formula's subtree. -/
theorem image_tests_moves (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') :
    PreBehaviour.image ρ.relocate (tests C w) = tests C w' := by
  unfold tests
  rw [← image_neg (formulaSites C w) (fun Φ hΦ => (interp_sub C w Φ hΦ).sitePrefixed),
    SiteRelocation.imageSites_formulaSites C h, ← interp_reloc C h]

/-- **The empty constellation, relocated.** -/
theorem relocate_emptyConstellation :
    ρ.relocate (emptyConstellation signature) = emptyConstellation signature := rfl

/-- **The tests of a placement, relocated**, formula by formula. -/
theorem image_placedTests (g : SequentVertex → SequentVertex) : ∀ (Θ : Placement),
    (∀ c ∈ Θ, ρ.MovesBelow c.2 (g c.2)) →
      PreBehaviour.image ρ.relocate (placedTests Θ) = placedTests (Θ.map fun c => (c.1, g c.2))
  | [], _ => by
      funext Φ
      apply propext
      constructor
      · rintro ⟨Ψ, hΨ, rfl⟩
        subst hΨ
        exact relocate_emptyConstellation
      · rintro rfl
        exact ⟨_, rfl, relocate_emptyConstellation⟩
  | (C, w) :: Θ, h => by
      show PreBehaviour.image ρ.relocate ((tests C w).pretensor (placedTests Θ)) =
        (tests C (g w)).pretensor (placedTests (Θ.map fun c => (c.1, g c.2)))
      rw [PreBehaviour.image_pretensor (SiteRelocation.relocate_disjointUnion ρ),
        image_tests_moves C (h (C, w) List.mem_cons_self),
        image_placedTests g Θ fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- **The sites of a placement, relocated.** -/
theorem imageSites_placedSites (g : SequentVertex → SequentVertex) (Θ : Placement)
    (h : ∀ c ∈ Θ, ρ.MovesBelow c.2 (g c.2)) :
    ρ.imageSites (placedSites Θ) = placedSites (Θ.map fun c => (c.1, g c.2)) := by
  funext ℓ'
  apply propext
  constructor
  · rintro ⟨ℓ, ⟨c, hc, hf⟩, e⟩
    refine ⟨(c.1, g c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
    rw [← SiteRelocation.imageSites_formulaSites c.1 (h c hc)]
    exact ⟨ℓ, hf, e⟩
  · rintro ⟨c', hc', hf⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [← SiteRelocation.imageSites_formulaSites c.1 (h c hc)] at hf
    obtain ⟨ℓ, hf, e⟩ := hf
    exact ⟨ℓ, ⟨c, hc, hf⟩, e⟩

/-- **The interpretation of a placement, relocated**: if `ρ` moves the subtree of every address `w`
of `Θ` onto that of `g w`, it sends `⟦Θ⟧` onto the interpretation of the placement at the moved
addresses. -/
theorem image_placed (g : SequentVertex → SequentVertex) {Θ : Placement}
    (h : ∀ c ∈ Θ, ρ.MovesBelow c.2 (g c.2)) :
    PreBehaviour.image ρ.relocate (placed Θ) = placed (Θ.map fun c => (c.1, g c.2)) := by
  unfold placed
  rw [← image_neg (placedSites Θ) (fun Φ hΦ =>
      SitePrefixed.of_objective (placedTests_located Θ hΦ).objective),
    imageSites_placedSites g Θ h, image_placedTests g Θ h]

/-- **The exchange of two subtrees that are not apart is the identity.** -/
theorem swapReloc_neg {p q : SequentVertex} (h : ¬ Apart (Below p) (Below q)) (ℓ : StableSite) :
    (swapReloc p q).map ℓ = ℓ :=
  ite_eq_right h

/-- **Two apart addresses are the images of the roots**: a relocation moving the subtree of
`(0, [])` onto `v` and the subtree of `(1, [])` onto `v'`. A shift into two fresh conclusions, then
the exchange of each with its target. -/
theorem exists_reloc_pair {v v' : SequentVertex} (hap : Apart (Below v) (Below v')) :
    ∃ ρ : SiteRelocation, ρ.MovesBelow (0, []) v ∧ ρ.MovesBelow (1, []) v' := by
  let N := max v.1 v'.1 + 1
  have hN : v.1 < N := by omega
  have hN' : v'.1 < N := by omega
  have apart_of_index : ∀ {u u' : SequentVertex}, u.1 ≠ u'.1 → Apart (Below u) (Below u') :=
    fun {u u'} hne ℓ h₁ h₂ => hne ((index_of_below h₁).symm.trans (index_of_below h₂))
  let s : SequentVertex := (N, [])
  let s' : SequentVertex := (N + 1, [])
  have hsv : Apart (Below s) (Below v) := apart_of_index (by show N ≠ v.1; omega)
  have hsv' : Apart (Below s) (Below v') := apart_of_index (by show N ≠ v'.1; omega)
  have hs'v : Apart (Below s') (Below v) := apart_of_index (by show N + 1 ≠ v.1; omega)
  have hs'v' : Apart (Below s') (Below v') := apart_of_index (by show N + 1 ≠ v'.1; omega)
  have hss' : Apart (Below s) (Below s') := apart_of_index (by show N ≠ N + 1; omega)
  let ρ₁ := SiteRelocation.shift N
  let ρ₂ := swapReloc s v
  let ρ₃ := swapReloc s' v'
  -- the shift moves the roots to the fresh conclusions
  have m₀ : ρ₁.MovesBelow (0, []) s := fun π => by
    show StableSite.address (0 + N, [] ++ π) = StableSite.address (N, [] ++ π)
    rw [Nat.zero_add]
  have m₁ : ρ₁.MovesBelow (1, []) s' := fun π => by
    show StableSite.address (1 + N, [] ++ π) = StableSite.address (N + 1, [] ++ π)
    rw [Nat.add_comm 1 N]
  -- a swap keeps a subtree apart from its two sides
  have fix : ∀ {u p q : SequentVertex}, Apart (Below u) (Below p) → Apart (Below u) (Below q) →
      (swapReloc p q).MovesBelow u u := fun {u p q} hu hu' => fun π => by
    by_cases hpq : Apart (Below p) (Below q)
    · exact swapReloc_fix hpq (fun h => hu _ (BlockFacts.below_address π) h)
        (fun h => hu' _ (BlockFacts.below_address π) h)
    · exact swapReloc_neg hpq _
  refine ⟨relocTrans ρ₁ (relocTrans ρ₂ ρ₃), fun π => ?_, fun π => ?_⟩
  · rw [relocTrans_map, relocTrans_map, m₀ π]
    rw [swapReloc_movesBelow hsv π]
    exact fix (u := v) (p := s') (q := v') (by
      intro ℓ h₁ h₂; exact hs'v ℓ h₂ h₁) hap π
  · rw [relocTrans_map, relocTrans_map, m₁ π]
    rw [fix (u := s') (p := s) (q := v) (fun ℓ h₁ h₂ => hss' ℓ h₂ h₁) hs'v π]
    exact swapReloc_movesBelow hs'v' π

/-- **The identity's links, relocated.** -/
theorem wires_relocate : ∀ (C : Formula) {v v' w w' : SequentVertex}, ρ.MovesBelow v w →
    ρ.MovesBelow v' w' →
    (wires C v v').map (fun e => (ρ.map (.address e.1), ρ.map (.address e.2))) =
      (wires C w w').map (fun e => (StableSite.address e.1, StableSite.address e.2))
  | .atom _, _, _, _, _, h, h' => by
      show [(ρ.map _, ρ.map _)] = [(StableSite.address _, StableSite.address _)]
      rw [h.root, h'.root]
  | .negAtom _, _, _, _, _, h, h' => by
      show [(ρ.map _, ρ.map _)] = [(StableSite.address _, StableSite.address _)]
      rw [h.root, h'.root]
  | .tensor a b, _, _, _, _, h, h' => by
      simp only [wires, List.map_append]
      rw [wires_relocate a (h.child .left) (h'.child .left),
        wires_relocate b (h.child .right) (h'.child .right)]
  | .par a b, _, _, _, _, h, h' => by
      simp only [wires, List.map_append]
      rw [wires_relocate a (h.child .left) (h'.child .left),
        wires_relocate b (h.child .right) (h'.child .right)]

/-- **The polarised wires, relocated.** -/
theorem relocate_etaWires (C : Formula) {v v' w w' : SequentVertex} (h : ρ.MovesBelow v w)
    (h' : ρ.MovesBelow v' w') : ρ.relocate (etaWires C v v') = etaWires C w w' := by
  rw [etaWires_eq_ofPairs, etaWires_eq_ofPairs, relocate_ofPairs, List.map_map]
  have hw := congrArg (List.map fun s : StableSite × StableSite => ((true, s.1), (false, s.2)))
    (wires_relocate C h h')
  rw [List.map_map, List.map_map] at hw
  exact congrArg ofPairs hw

end Relocate

/-! ## The identity at two apart addresses -/

section Identity

/-- **The identity's wires are a member of the sequent** `⊢ C, C^⊥` placed at any two apart
addresses: the root case (`placed_etaWires_root`), relocated. -/
theorem placed_etaWires (C : Formula) {v v' : SequentVertex} (hap : Apart (Below v) (Below v')) :
    placed [(C, v), (C.dual, v')] (etaWires C v v') := by
  obtain ⟨ρ, h, h'⟩ := exists_reloc_pair hap
  let g : SequentVertex → SequentVertex := fun u => if u = (0, []) then v else
    if u = (1, []) then v' else u
  have hmoves : ∀ c ∈ ([(C, (0, [])), (C.dual, (1, []))] : Placement),
      ρ.MovesBelow c.2 (g c.2) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · show ρ.MovesBelow (0, []) (if ((0, []) : SequentVertex) = (0, []) then v else
        if ((0, []) : SequentVertex) = (1, []) then v' else _)
      simpa using h
    · rw [List.mem_singleton] at hc
      subst hc
      show ρ.MovesBelow (1, []) (if ((1, []) : SequentVertex) = (0, []) then v else
        if ((1, []) : SequentVertex) = (1, []) then v' else _)
      simpa using h'
  have himg := image_placed (ρ := ρ) g hmoves
  have hmem : PreBehaviour.image ρ.relocate (placed [(C, (0, [])), (C.dual, (1, []))])
      (etaWires C v v') :=
    ⟨_, placed_etaWires_root C, relocate_etaWires C h h'⟩
  rw [himg] at hmem
  have hmap : ([(C, (0, [])), (C.dual, (1, []))] : Placement).map (fun c => (c.1, g c.2)) =
      [(C, v), (C.dual, v')] := by
    simp [g]
  rw [hmap] at hmem
  exact hmem

end Identity

/-! ## The cut wiring, read star by star -/

section Wiring

/-- **Whether the literal of a formula at a leaf route is negative** (`Xᵢ^⊥`). -/
def litNeg : Formula → List Branch → Bool
  | .atom _, _ => false
  | .negAtom _, _ => true
  | .tensor a b, π =>
      match π with
      | .left :: π => litNeg a π
      | .right :: π => litNeg b π
      | [] => false
  | .par a b, π =>
      match π with
      | .left :: π => litNeg a π
      | .right :: π => litNeg b π
      | [] => false

/-- **A site of the left child's subtree is not a leaf of the right child.** -/
theorem not_formulaSites_right (b : Formula) {w : SequentVertex} {ℓ : StableSite}
    (h : Below (child w .left) ℓ) : ¬ formulaSites b (child w .right) ℓ := fun h' =>
  apart_children w ℓ h (formulaSites_below b _ h')

/-- **And conversely.** -/
theorem not_formulaSites_left (a : Formula) {w : SequentVertex} {ℓ : StableSite}
    (h : Below (child w .right) ℓ) : ¬ formulaSites a (child w .left) ℓ := fun h' =>
  apart_children w ℓ (formulaSites_below a _ h') h

/-- **The negative leaves of a formula, along its leaf routes.** -/
theorem isNegativeLeaf_route : ∀ (C : Formula) (w : SequentVertex) {π : List Branch},
    π ∈ C.leafRoutes → isNegativeLeaf C w (.address (w.1, w.2 ++ π)) = litNeg C π
  | .atom _, _, _, _ => rfl
  | .negAtom _, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      simp only [isNegativeLeaf, litNeg, List.append_nil, decide_true]
  | .tensor a b, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have ha := isNegativeLeaf_route a (child w .left) h'
        have hb : isNegativeLeaf b (child w .right)
            (.address (w.1, w.2 ++ (Branch.left :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites b _ _ (not_formulaSites_right b ⟨π', by simp [child]⟩)
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at ha
        simp only [isNegativeLeaf, hb, Bool.or_false, litNeg]
        exact ha
      · have hb := isNegativeLeaf_route b (child w .right) h'
        have ha : isNegativeLeaf a (child w .left)
            (.address (w.1, w.2 ++ (Branch.right :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites a _ _ (not_formulaSites_left a ⟨π', by simp [child]⟩)
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at hb
        simp only [isNegativeLeaf, ha, Bool.false_or, litNeg]
        exact hb
  | .par a b, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have ha := isNegativeLeaf_route a (child w .left) h'
        have hb : isNegativeLeaf b (child w .right)
            (.address (w.1, w.2 ++ (Branch.left :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites b _ _ (not_formulaSites_right b ⟨π', by simp [child]⟩)
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at ha
        simp only [isNegativeLeaf, hb, Bool.or_false, litNeg]
        exact ha
      · have hb := isNegativeLeaf_route b (child w .right) h'
        have ha : isNegativeLeaf a (child w .left)
            (.address (w.1, w.2 ++ (Branch.right :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites a _ _ (not_formulaSites_left a ⟨π', by simp [child]⟩)
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at hb
        simp only [isNegativeLeaf, ha, Bool.false_or, litNeg]
        exact hb

/-- **At a leaf route, the dual's literal has the opposite sign.** -/
theorem litNeg_dual : ∀ (C : Formula) {π : List Branch}, π ∈ C.leafRoutes →
    litNeg C.dual π = !litNeg C π
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor a b, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · exact litNeg_dual a h'
      · exact litNeg_dual b h'
  | .par a b, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · exact litNeg_dual a h'
      · exact litNeg_dual b h'

/-- **The cut wires of `A`**, with `A^⊥` at `w` (the cut wiring's first address) and `A` at `w'`:
`[−w·π, +w'·π]` at a leaf with the literal `Xᵢ`, `[+w·π, −w'·π]` at one with `Xᵢ^⊥`. -/
def cutWirePairs : Formula → SequentVertex → SequentVertex → List (SignedSite × SignedSite)
  | .atom _, w, w' => [((false, .address w), (true, .address w'))]
  | .negAtom _, w, w' => [((true, .address w), (false, .address w'))]
  | .tensor a b, w, w' =>
      cutWirePairs a (child w .left) (child w' .left) ++ cutWirePairs b (child w .right) (child w' .right)
  | .par a b, w, w' =>
      cutWirePairs a (child w .left) (child w' .left) ++ cutWirePairs b (child w .right) (child w' .right)

/-- **The wire at a leaf route of `A`**, by the sign of its literal. -/
def wirePairAt (A : Formula) (w w' : SequentVertex) (π : List Branch) : SignedSite × SignedSite :=
  if litNeg A π = true then ((true, .address (w.1, w.2 ++ π)), (false, .address (w'.1, w'.2 ++ π)))
  else ((false, .address (w.1, w.2 ++ π)), (true, .address (w'.1, w'.2 ++ π)))

/-- **The cut wires, along the leaf routes.** -/
theorem cutWirePairs_eq_map : ∀ (A : Formula) (w w' : SequentVertex),
    A.leafRoutes.map (wirePairAt A w w') = cutWirePairs A w w'
  | .atom _, w, w' => by
      simp [Formula.leafRoutes, wirePairAt, litNeg, cutWirePairs]
  | .negAtom _, w, w' => by
      simp [Formula.leafRoutes, wirePairAt, litNeg, cutWirePairs]
  | .tensor a b, w, w' => by
      have ha := cutWirePairs_eq_map a (child w .left) (child w' .left)
      have hb := cutWirePairs_eq_map b (child w .right) (child w' .right)
      simp only [Formula.leafRoutes, List.map_append, List.map_map, cutWirePairs]
      rw [← ha, ← hb]
      congr 1
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, litNeg, child, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, litNeg, child, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
  | .par a b, w, w' => by
      have ha := cutWirePairs_eq_map a (child w .left) (child w' .left)
      have hb := cutWirePairs_eq_map b (child w .right) (child w' .right)
      simp only [Formula.leafRoutes, List.map_append, List.map_map, cutWirePairs]
      rw [← ha, ← hb]
      congr 1
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, litNeg, child, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, litNeg, child, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl

/-! ### The flip of the cut stars at the negative leaves -/

/-- **At `A`'s leaf route, the negative leaves of the cut pair at `n`.** -/
theorem cutNegSites_first (A : Formula) {n m : Nat} (hnm : n ≠ m) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) : cutNegSites A n m (.address (n, π)) ↔ litNeg A π = true := by
  have e₁ : isNegativeLeaf A (n, []) (.address (n, π)) = litNeg A π := by
    simpa only [List.nil_append] using isNegativeLeaf_route A (n, []) hπ
  have e₂ : isNegativeLeaf A.dual (m, []) (.address (n, π)) = false :=
    isNegativeLeaf_of_not_formulaSites _ _ _ fun h =>
      hnm (index_of_below (formulaSites_below _ _ h))
  show (leafSign A (n, []) (.address (n, π)) && (leafSign A.dual (m, []) (.address (n, π)) && true))
    = false ↔ _
  cases h : litNeg A π <;> simp [leafSign, e₁, e₂, h]

/-- **At `A`'s leaf route, the negative leaves of the cut pair at `m`.** -/
theorem cutNegSites_second (A : Formula) {n m : Nat} (hnm : n ≠ m) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) : cutNegSites A n m (.address (m, π)) ↔ litNeg A π = false := by
  have e₁ : isNegativeLeaf A.dual (m, []) (.address (m, π)) = !litNeg A π := by
    rw [← litNeg_dual A hπ]
    simpa only [List.nil_append] using isNegativeLeaf_route A.dual (m, [])
      (by rw [Formula.leafRoutes_dual]; exact hπ)
  have e₂ : isNegativeLeaf A (n, []) (.address (m, π)) = false :=
    isNegativeLeaf_of_not_formulaSites _ _ _ fun h =>
      hnm (index_of_below (formulaSites_below _ _ h)).symm
  show (leafSign A (n, []) (.address (m, π)) && (leafSign A.dual (m, []) (.address (m, π)) && true))
    = false ↔ _
  cases h : litNeg A π <;> simp [leafSign, e₁, e₂, h]

/-- **The flipped cut pair at a leaf route of `A` is the wire at that route.** -/
theorem flipPairAt_cutPairAt (A : Formula) {n m : Nat} (hnm : n ≠ m) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) :
    flipPairAt (cutNegSites A n m) (cutPairAt n (m, π)) = wirePairAt A (n, []) (m, []) π := by
  have h₁ := cutNegSites_first A hnm hπ
  have h₂ := cutNegSites_second A hnm hπ
  unfold flipPairAt cutPairAt wirePairAt
  dsimp only
  cases hl : litNeg A π with
  | true =>
      have hN : cutNegSites A n m (.address (n, π)) := h₁.mpr hl
      have hM : ¬ cutNegSites A n m (.address (m, π)) := fun h => by
        rw [h₂.mp h] at hl; cases hl
      rw [flipSiteAt_of_mem (y := (false, StableSite.address (n, π))) hN,
        flipSiteAt_of_not_mem (y := (false, StableSite.address (m, π))) hM]
      rfl
  | false =>
      have hN : ¬ cutNegSites A n m (.address (n, π)) := fun h => by
        rw [h₁.mp h] at hl; cases hl
      have hM : cutNegSites A n m (.address (m, π)) := h₂.mpr hl
      rw [flipSiteAt_of_not_mem (y := (false, StableSite.address (n, π))) hN,
        flipSiteAt_of_mem (y := (false, StableSite.address (m, π))) hM]
      rfl

/-- **The cut wiring is the wires, in the order of the leaf routes of `A`**, for `n ≠ m`. -/
theorem oneCutWiring_eq_ofPairs (A : Formula) {n m : Nat} (hnm : n ≠ m) :
    oneCutWiring A n m = ofPairs (cutWirePairs A (n, []) (m, [])) := by
  unfold oneCutWiring
  rw [cutPairs, List.map_map, List.map_map, ← cutWirePairs_eq_map A (n, []) (m, [])]
  refine congrArg ofPairs (List.map_congr_left fun π hπ => ?_)
  exact flipPairAt_cutPairAt A hnm hπ

/-! ### The η-wires present the cut wires -/

/-- **Two lists of pairs, each pair of one the other's or its flip, present one constellation.** -/
theorem ofPairs_reoriented : ∀ {X Y : List (SignedSite × SignedSite)}, Reoriented X Y →
    (ofPairs X).PresentationEquivalent (ofPairs Y)
  | _, _, .nil => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _ :: X, _ :: Y, .cons (e := e) (e' := e') h rest => by
      obtain ⟨b⟩ := ofPairs_cons_congr e (ofPairs_reoriented rest)
      have hp : SamePair e' e.1 e.2 := by
        rcases h with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      obtain ⟨a⟩ := ofPairs_samePair_head hp Y
      exact ⟨b.trans a.symm⟩

/-- **The η-wires of `A^⊥` at `w` and `A` at `w'`, reoriented star by star, are the cut wires.** -/
theorem reoriented_wires : ∀ (A : Formula) (w w' : SequentVertex),
    Reoriented ((wires A.dual w w').map oneLinkPair) (cutWirePairs A w w')
  | .atom _, _, _ => .cons (.inr rfl) .nil
  | .negAtom _, _, _ => .cons (.inl rfl) .nil
  | .tensor a b, w, w' => by
      show Reoriented (((wires a.dual _ _) ++ (wires b.dual _ _)).map oneLinkPair)
        (cutWirePairs a _ _ ++ cutWirePairs b _ _)
      rw [List.map_append]
      exact (reoriented_wires a _ _).append (reoriented_wires b _ _)
  | .par a b, w, w' => by
      show Reoriented (((wires a.dual _ _) ++ (wires b.dual _ _)).map oneLinkPair)
        (cutWirePairs a _ _ ++ cutWirePairs b _ _)
      rw [List.map_append]
      exact (reoriented_wires a _ _).append (reoriented_wires b _ _)

/-- **The η-wires present the cut wiring.** -/
theorem oneCutWiring_presentationEquivalent (A : Formula) {n m : Nat} (hnm : n ≠ m) :
    (etaWires A.dual (n, []) (m, [])).PresentationEquivalent (oneCutWiring A n m) := by
  rw [etaWires_eq_ofPairs, oneCutWiring_eq_ofPairs A hnm]
  exact ofPairs_reoriented (reoriented_wires A (n, []) (m, []))

end Wiring

/-! ## The cut wiring is a member -/

section Membership

/-- **The cut wires at any two apart addresses** `w` for `A^⊥` and `w'` for `A` are a member of the
interpretation of `⊢ A^⊥, A` placed there: they present the η-expansion's wires. -/
theorem placed_cutWires (A : Formula) {w w' : SequentVertex} (hap : Apart (Below w) (Below w')) :
    placed [(A.dual, w), (A, w')] (ofPairs (cutWirePairs A w w')) := by
  have h := placed_etaWires A.dual hap
  rw [Formula.dual_dual] at h
  obtain ⟨e⟩ := ofPairs_reoriented (reoriented_wires A w w')
  rw [etaWires_eq_ofPairs] at h
  exact placed_of_equiv h e

/-- **W0: the cut wiring is a member of the identity's sequent**: `oneCutWiring A n m` is in the
interpretation of `⊢ A^⊥, A` with `A^⊥` at `(n, [])` and `A` at `(m, [])`, for `n ≠ m`. -/
theorem placed_oneCutWiring (A : Formula) {n m : Nat} (hnm : n ≠ m) :
    placed [(A.dual, (n, [])), (A, (m, []))] (oneCutWiring A n m) := by
  rw [oneCutWiring_eq_ofPairs A hnm]
  exact placed_cutWires A (fun ℓ h₁ h₂ => hnm ((index_of_below h₁).symm.trans (index_of_below h₂)))

end Membership

end TranscendentalSyntax.MLL.LocalisedStellar.CutWiring
