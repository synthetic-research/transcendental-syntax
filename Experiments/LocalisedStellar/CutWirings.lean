import Experiments.LocalisedStellar.PlacementRelocation
import TranscendentalSyntax.PolarisedCutComposite

/-!
# The localised stellar model: the wiring of a cut

The polarised wiring of the cut of `A` is a member of `⊢ A^⊥, A`, in the localised stellar model
((V0) in #58, C3). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it defines and proves.**
- *The wires* (`cutWirePairs`), with `A^⊥` at `w` and `A` at `w'`, one for each leaf `π` of `A`:
  `[−w·π(X), +w'·π(X)]` at a leaf of `Xᵢ`, `[+w·π(X), −w'·π(X)]` at one of `Xᵢ^⊥`. In the sequent
  `⊢ A^⊥, A` each is positive at its leaf of `Xᵢ` and negative at that of `Xᵢ^⊥`, as the wires of a
  polarised vehicle are. They are the main library's polarised cut wiring
  (`oneCutWiring_eq_ofPairs`), for two different conclusions.
- *Membership.* At any two apart addresses they are a member of `⊢ A^⊥, A` (`placed_cutWires`), and
  so is the polarised cut wiring, for `n ≠ m` (`placed_oneCutWiring`).
  ```lean
  theorem placed_oneCutWiring (A : Formula) {n m : Nat} (hnm : n ≠ m) :
      placed [(A.dual, (n, [])), (A, (m, []))] (oneCutWiring A n m)
  ```

**The proof** (#58 issuecomment-7130001595, its W0). The vehicle of the η-expanded derivation of
`⊢ A^⊥, A` is a member at the roots, by the model's soundness (`oneVehicle_mem_sequent`), and its
wires are those of the cut, each in one order or the other (`reoriented_links_etaExpansion`), so the
two present one constellation (`ofPairs_reoriented`). A relocation moves the roots to the two
addresses (`exists_movesBelow_pair`, `MovesPlacement.placed_iff`), and the wires with them
(`cutWirePairs_relocate`). The polarised wiring flips the stars of the cut at the leaves whose sign
is `−` (`map_flipPairAt_leafRoutes`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 2 [H4]: site rays.
- Item 9: the interpretation of placements, which does not see presentations.
- Item 10: the polarised vehicle of a derivation, and the model's soundness for it, with its
  hypotheses H1–H4.
The other items are used only through soundness. No most general unifiers (`hMGU`) are used.

**Changes from the research proofs.** `placed_cutWires` and `placed_oneCutWiring` are the probe's.
It names the wires of the η-expansion and their vehicle, and compares them with those of the cut in
two steps; here `reoriented_links_etaExpansion` is one induction. `oneCutWiring_eq_ofPairs` is the
probe's too, proved here from the leaf signs by one induction on `A`, where the probe goes through
the sign of the literal at a leaf route.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed:
not Def 4.17's `Φ^cut_S`. No equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The cut through the wiring, in `LocalisedStellar.WiredCut`. Statements of the research
probe `Probe/CutWiringMembership.lean` (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The wires of a cut -/

section Wires

/-- **The wires of the cut of `A`**, with `A^⊥` at `w` and `A` at `w'`, leaf by leaf:
`[−w·π, +w'·π]` at a leaf of `Xᵢ`, `[+w·π, −w'·π]` at one of `Xᵢ^⊥`. -/
def cutWirePairs : Formula → SequentVertex → SequentVertex → List (SignedSite × SignedSite)
  | .atom _, w, w' => [((false, .address w), (true, .address w'))]
  | .negAtom _, w, w' => [((true, .address w), (false, .address w'))]
  | .tensor a b, w, w' => cutWirePairs a (child w .left) (child w' .left) ++
      cutWirePairs b (child w .right) (child w' .right)
  | .par a b, w, w' => cutWirePairs a (child w .left) (child w' .left) ++
      cutWirePairs b (child w .right) (child w' .right)

/-- **The η-expanded derivation's vehicle has the same wires**, each in one order or the other: with
`C` at `v` and `C^⊥` at `v'`, those of the cut of `C^⊥`. -/
theorem reoriented_links_etaExpansion : ∀ (C : Formula) (v v' : SequentVertex),
    Reoriented (((Derivation.etaExpansion C).links [(C, v), (C.dual, v')]).map oneLinkPair)
      (cutWirePairs C.dual v v')
  | .atom _, _, _ => .cons (.inl rfl) .nil
  | .negAtom _, _, _ => .cons (.inr rfl) .nil
  | .tensor a b, v, v' => by
      show Reoriented (List.map oneLinkPair
        ((Derivation.etaExpansion a).links [(a, child v .left), (a.dual, child v' .left)] ++
          (Derivation.etaExpansion b).links [(b, child v .right), (b.dual, child v' .right)])) _
      rw [List.map_append]
      exact (reoriented_links_etaExpansion a _ _).append (reoriented_links_etaExpansion b _ _)
  | .par a b, v, v' => by
      show Reoriented (List.map oneLinkPair
        ((Derivation.etaExpansion a).links [(a, child v .left), (a.dual, child v' .left)] ++
          (Derivation.etaExpansion b).links [(b, child v .right), (b.dual, child v' .right)])) _
      rw [List.map_append]
      exact (reoriented_links_etaExpansion a _ _).append (reoriented_links_etaExpansion b _ _)

/-- **Two lists of wires, each wire of one the other's in either order, present one
constellation.** -/
theorem ofPairs_reoriented : ∀ {X Y : List (SignedSite × SignedSite)}, Reoriented X Y →
    (ofPairs X).PresentationEquivalent (ofPairs Y)
  | _, _, .nil => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _ :: X, _ :: Y, .cons (e := e) (e' := e') h rest => by
      obtain ⟨b⟩ := ofPairs_cons_congr e (ofPairs_reoriented rest)
      have hp : SamePair e' e.1 e.2 := h
      obtain ⟨a⟩ := ofPairs_samePair_head hp Y
      exact ⟨b.trans a.symm⟩

/-- **The wires, relocated**, when the two subtrees are moved. -/
theorem cutWirePairs_relocate {ρ : SiteRelocation} : ∀ (A : Formula) {v v' w w' : SequentVertex},
    ρ.MovesBelow v w → ρ.MovesBelow v' w' →
      (cutWirePairs A v v').map (fun e => ((e.1.1, ρ.map e.1.2), (e.2.1, ρ.map e.2.2))) =
        cutWirePairs A w w'
  | .atom _, _, _, _, _, h, h' => by
      show [((false, ρ.map _), (true, ρ.map _))] = _
      rw [h.root, h'.root]; rfl
  | .negAtom _, _, _, _, _, h, h' => by
      show [((true, ρ.map _), (false, ρ.map _))] = _
      rw [h.root, h'.root]; rfl
  | .tensor a b, _, _, _, _, h, h' => by
      simp only [cutWirePairs, List.map_append]
      rw [cutWirePairs_relocate a (h.child .left) (h'.child .left),
        cutWirePairs_relocate b (h.child .right) (h'.child .right)]
  | .par a b, _, _, _, _, h, h' => by
      simp only [cutWirePairs, List.map_append]
      rw [cutWirePairs_relocate a (h.child .left) (h'.child .left),
        cutWirePairs_relocate b (h.child .right) (h'.child .right)]

/-- **The wires are the flipped cut stars, along the leaf routes of `A`**: the star of a route has
its ray flipped at the leaf whose sign is `−`, for signs `σ` with the leaf signs of `A` at `w` and
of `A^⊥` at `w'`. -/
theorem map_flipPairAt_leafRoutes {σ : StableSite → Bool} : ∀ (A : Formula) {w w' : SequentVertex},
    HasLeafSigns σ A w → HasLeafSigns σ A.dual w' →
      (A.leafRoutes.map fun π => flipPairAt (fun ℓ => σ ℓ = false)
        ((false, .address (w.1, w.2 ++ π)), (false, .address (w'.1, w'.2 ++ π)))) =
        cutWirePairs A w w'
  | .atom _, w, w', h, h' => by
      have h : σ (.address w) = true := h
      have h' : σ (.address w') = false := h'
      simp only [Formula.leafRoutes, List.map_cons, List.map_nil, List.append_nil, flipPairAt]
      rw [flipSiteAt_of_not_mem (y := (false, .address w)) (by simp [h]),
        flipSiteAt_of_mem (y := (false, .address w')) h']
      rfl
  | .negAtom _, w, w', h, h' => by
      have h : σ (.address w) = false := h
      have h' : σ (.address w') = true := h'
      simp only [Formula.leafRoutes, List.map_cons, List.map_nil, List.append_nil, flipPairAt]
      rw [flipSiteAt_of_mem (y := (false, .address w)) h,
        flipSiteAt_of_not_mem (y := (false, .address w')) (by simp [h'])]
      rfl
  | .tensor a b, w, w', ⟨ha, hb⟩, ⟨ha', hb'⟩ => by
      simp only [Formula.leafRoutes, List.map_append, List.map_map, cutWirePairs,
        ← map_flipPairAt_leafRoutes a ha ha', ← map_flipPairAt_leafRoutes b hb hb']
      simp only [child, List.append_assoc, List.cons_append, List.nil_append, Function.comp_def]
  | .par a b, w, w', ⟨ha, hb⟩, ⟨ha', hb'⟩ => by
      simp only [Formula.leafRoutes, List.map_append, List.map_map, cutWirePairs,
        ← map_flipPairAt_leafRoutes a ha ha', ← map_flipPairAt_leafRoutes b hb hb']
      simp only [child, List.append_assoc, List.cons_append, List.nil_append, Function.comp_def]

/-- **The polarised cut wiring is its wires**, for two conclusions: `A^⊥` read at `(n, [])` and `A`
at `(m, [])`. -/
theorem oneCutWiring_eq_ofPairs (A : Formula) {n m : Nat} (hnm : n ≠ m) :
    oneCutWiring A n m = ofPairs (cutWirePairs A (n, []) (m, [])) := by
  have hap : PlacedApart [(A, (n, [])), (A.dual, (m, []))] :=
    List.pairwise_cons.mpr ⟨fun c hc ℓ h h' => by
      rw [List.mem_singleton] at hc
      subst hc
      exact hnm ((index_of_below h).symm.trans (index_of_below h')), List.pairwise_singleton _ _⟩
  unfold oneCutWiring cutPairs
  rw [List.map_map, List.map_map]
  refine congrArg ofPairs (map_flipPairAt_leafRoutes (σ := placedSign _) A (w := (n, []))
    (w' := (m, [])) ?_ ?_)
  · exact hasLeafSigns_of_agree _ A _ fun ℓ hℓ =>
      placedSign_eq_leafSign hap (c := (A, (n, []))) List.mem_cons_self hℓ
  · exact hasLeafSigns_of_agree _ A.dual _ fun ℓ hℓ =>
      placedSign_eq_leafSign hap (c := (A.dual, (m, [])))
        (List.mem_cons_of_mem _ List.mem_cons_self) hℓ

end Wires

/-! ## The wiring is a member -/

section Membership

/-- **The wires of a cut are a member of `⊢ A^⊥, A`**, at any two apart addresses: they present the
vehicle of the η-expanded derivation, which is a member at the roots by soundness, relocated. -/
theorem placed_cutWires (A : Formula) {w w' : SequentVertex} (hap : Apart (Below w) (Below w')) :
    placed [(A.dual, w), (A, w')] (ofPairs (cutWirePairs A w w')) := by
  have hroot : placed [(A.dual, (0, [])), (A, (1, []))]
      (ofPairs (cutWirePairs A (0, []) (1, []))) := by
    have h := oneVehicle_mem_sequent _ (Derivation.etaExpansion_mixFree A.dual)
    obtain ⟨e⟩ := ofPairs_reoriented (reoriented_links_etaExpansion A.dual (0, []) (1, []))
    have h' := placed_of_equiv (Θ := rootPlacement [A.dual, A.dual.dual] 0) h
      ((by rw [Derivation.oneVehicle, oneLinkingVehicle_eq_ofPairs]; exact e))
    rwa [Formula.dual_dual] at h'
  obtain ⟨ρ, h, h'⟩ := exists_movesBelow_pair hap
  have hm := (MovesPlacement.cons A.dual h (.cons A h' .nil)).placed_iff.mpr hroot
  rwa [relocate_ofPairs, cutWirePairs_relocate A h h'] at hm

/-- **The polarised cut wiring is a member of `⊢ A^⊥, A`**, with `A^⊥` at `(n, [])` and `A` at
`(m, [])`, for `n ≠ m`. -/
theorem placed_oneCutWiring (A : Formula) {n m : Nat} (hnm : n ≠ m) :
    placed [(A.dual, (n, [])), (A, (m, []))] (oneCutWiring A n m) := by
  rw [oneCutWiring_eq_ofPairs A hnm]
  exact placed_cutWires A fun ℓ h₁ h₂ =>
    hnm ((index_of_below h₁).symm.trans (index_of_below h₂))

end Membership

end TranscendentalSyntax.MLL.LocalisedStellar
