import TranscendentalSyntax.DerivationCut
import TranscendentalSyntax.LeafAdequacy

/-!
# Reindexing the located interpretation, and the derivation cut at the canonical indices

#58's C3 programme, after #324's review (section 2). A reconstruction (#58's evidence label 6).

## The theorems

**Relocating the interpretation** (`LocatedBasis.interp_isRelocation`). Take a located basis `Ω`
over a base that does not see relocations of site-prefixed constellations, such as #292's linear
base, by #296. Take a relocation `σ` that moves the address subtree below `w` onto the one below
`w'`, route by route (`SiteRelocation.MovesBelow`). Then `σ` relocates `⟦A⟧_w` onto `⟦A⟧_{w'}`,
for every formula `A`: the sites go to their images, and the constellations go to their
relocations. The proof is by the interpretation's recursion:
- **at the atoms**, #306's locality, `behaviour_eq_image`: every relocation that sends `s_w` to
  `s_{w'}` sends `Ω i w` onto `Ω i w'`;
- **at the negation, the tensor and the par**, #299's `image_negAt`, `image_tensorAt` and
  `image_parAt`.

This is relocation naturality *of the interpretation*, for compound formulas. It is not
naturality of every compound behaviour: it holds because `⟦A⟧` is built from the atoms of one
basis, where locality applies. #302's adapter is used only at the atoms, through #306.

**Relocating a placement** (`LocatedBasis.placed_isRelocation`). Over the linear base, `σ`
relocates `⟦Θ⟧` onto `⟦Θ'⟧` when `Θ'` keeps the formulas of `Θ`, moves each address `w` to
`g w`, and `σ` moves the subtree below each `w` onto the one below `g w`. The formulas are fixed;
only the sites move.

**The canonical indices.** `canonicalReindex n` is the injective map of indices (#312's
`SiteRelocation.reindex`) that sends `0` to `n`, sends `j + 1` to `j` for `j < n`, and fixes
every index past `n`. For `n = |Γ|`, it relocates `⟦Γ⟧` at the indices `1, …, n` onto
`⟦⊢ Γ⟧ = ⟦Γ⟧` at `0, …, n − 1` (`sequent_isRelocation`).

**The cut theorem for derivation inputs lands in `⟦⊢ Γ⟧`.** This holds in two forms, which are
related by the vehicle covariance.
- **Proof-derived** (`LocatedBasis.cut_mem_of_derivations_sequent`). Place the cut formula past
  `Γ`'s canonical indices: `Γ` at `0, …, n − 1`, `A` at `n`, and `A^⊥` at `n + 1`. Then #324's
  theorem gives `Ex(P' ⊎ K_A(n, n+1) ⊎ Q) ∈ ⟦⊢ Γ⟧` directly, with `P'` the links of `d'` at that
  placement. No behaviour is relocated.
- **Through the reindexing** (`LocatedBasis.cut_mem_of_derivations_canonical`). Take #324's root
  corollary, with `P` the vehicle `d'.vehicle` (`A` at `0`), `Q` at `n + 1`, and the conclusion in
  `⟦Γ⟧` at `1, …, n`. Then `σ(Ex(P ⊎ K_A(0, n+1) ⊎ Q)) ∈ ⟦⊢ Γ⟧` for `σ = canonicalReindex n`,
  by the placement covariance.
- **The vehicles move accordingly** (`relocate_root_inputs`). `σ(P ⊎ K_A(0, n+1) ⊎ Q)` is
  exactly `P' ⊎ K_A(n, n+1) ⊎ Q`, as constellations, by #324's `Derivation.links_map`. So the
  first form is about `Ex(σ R)` and the second about `σ(Ex R)` for one `R`.

  Relocation is not proved to commute with execution here. #294's `executionRaw_relocate` asks
  that every moved ray be linked, which fails for `Γ`'s free rays. So the two forms are stated
  separately.

**A non-empty `Δ`: #322's candidate test, for a derivation input** (`context_candidate_not_mem`).
#322's route tests `P ∈ ⟦A, Γ⟧` against `T_Γ ⊎ Ex(K_A ⊎ Q ⊎ T_Δ)`, which must be at `A`'s sites.
For `A = X₀^⊥` and `Q` the vehicle of the axiom `⊢ X₀, X₀^⊥`, `∅` is a test of `⟦Δ⟧`, but
`Ex((K_A ⊎ Q) ⊎ ∅)` is not in `⟦A⟧^⊥`, over every located basis of the linear base: its `Δ` ray
stays outside `A`'s sites. So the obstruction applies to derivation inputs too. It is about the
route, not a counterexample to the cut. The missing lemmas are listed in
`docs/located-linear-semantics.md`.

## Scope

All of this is a reconstruction (#58's evidence label 6). The naturality lemmas need only a located
basis over a base blind to relocations. The cut theorems are stated for:
- derivation-generated vehicles (#321's `Derivation.links`);
- flip-closed (#317) located bases (#302) that realise every atomic axiom (#303);
- #292's linear base (finite support, at most one partner for each ray, finitely many correct
  saturated classes: the counting-classes reading);
- the library's ray-injective execution under `hMGU`, at #294's stable sites.

`Δ` is empty for the cut theorems, as in #324. No source item states these results. "Canonical" names the indices
`0, …, |Γ| − 1` of #302's `sequent`; it is not a claim about the sources.

## What is not claimed

- The cut with `Δ` non-empty, proved or refuted.
- Arbitrary members of `⟦⊢ A, Γ⟧` or `⟦A^⊥⟧`.
- Relocation naturality of compound behaviours that are not interpretations.
- Commutation of execution with relocation.
- Cut elimination, a syntactic cut rule, `Ex(flip R) ≃ flip(Ex R)` in general, and ES2022
  Thm 6.12.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Relocations that move an address subtree -/

namespace SiteRelocation

/-- **`σ` moves the subtree below `w` onto the one below `w'`**: each address `w·π` goes to
`w'·π`. -/
def MovesBelow (σ : SiteRelocation) (w w' : SequentVertex) : Prop :=
  ∀ π : List Branch, σ.map (.address (w.1, w.2 ++ π)) = .address (w'.1, w'.2 ++ π)

variable {σ : SiteRelocation} {w w' : SequentVertex}

theorem MovesBelow.root (h : σ.MovesBelow w w') : σ.map (.address w) = .address w' := by
  simpa using h []

theorem MovesBelow.child (h : σ.MovesBelow w w') (b : Branch) :
    σ.MovesBelow (MLL.child w b) (MLL.child w' b) := fun π => by
  show σ.map (.address (w.1, (w.2 ++ [b]) ++ π)) = .address (w'.1, (w'.2 ++ [b]) ++ π)
  rw [List.append_assoc, List.append_assoc]
  exact h (b :: π)

/-- **An index map moves every subtree at its index.** -/
theorem reindex_movesBelow {f : Nat → Nat} (hf : ∀ {i j : Nat}, f i = f j → i = j)
    (w : SequentVertex) : (reindex f hf).MovesBelow w (f w.1, w.2) := fun _ => rfl

/-- **The located universe is carried onto the located universe at the image sites**, for a base
that does not see `σ` on site-prefixed constellations (#296's transport). -/
theorem image_universeAt {U : PreBehaviour signature}
    (hU : ∀ Z, SitePrefixed Z → (U (σ.relocate Z) ↔ U Z)) (L : StableSite → Prop) :
    PreBehaviour.image σ.relocate (stableLocations.UniverseAt selectStable U L) =
      stableLocations.UniverseAt selectStable U (σ.imageSites L) :=
  funext fun Φ' => propext
    ⟨fun ⟨Φ, h, e⟩ => e ▸ (transport hU L).maps Φ h, fun h => (transport hU L).onto Φ' h⟩

theorem imageSites_none : σ.imageSites (fun _ => False) = fun _ => False :=
  funext fun _ => propext ⟨fun ⟨_, h, _⟩ => h, False.elim⟩

end SiteRelocation

/-! ## Relocations of indexed behaviours -/

namespace IndexedBehaviour

variable {U : PreBehaviour signature}

/-- **`Y` is the relocation of `X` by `σ`**: its sites are the images of `X`'s, and its
constellations the relocations of `X`'s. -/
def IsRelocation (σ : SiteRelocation) (X Y : IndexedBehaviour U) : Prop :=
  Y.sites = σ.imageSites X.sites ∧ Y.carrier = PreBehaviour.image σ.relocate X.carrier

/-- **The members of an indexed behaviour are site-prefixed.** -/
theorem sitePrefixed_carrier (X : IndexedBehaviour U) : ∀ Φ, X.carrier Φ → SitePrefixed Φ :=
  fun Φ h => SitePrefixed.of_locatedAt (X.isBehaviour.subset Φ h).2

/-- **A relocated member is a member of the relocation.** -/
theorem IsRelocation.mem {σ : SiteRelocation} {X Y : IndexedBehaviour U} (h : IsRelocation σ X Y)
    {Φ : RawConstellation signature} (hΦ : X.carrier Φ) : Y.carrier (σ.relocate Φ) := by
  rw [h.2]
  exact ⟨Φ, hΦ, rfl⟩

variable {σ : SiteRelocation} (hU : ∀ Z, SitePrefixed Z → (U (σ.relocate Z) ↔ U Z))
include hU

/-- **With the negation**, by #299's `image_negAt`. -/
theorem IsRelocation.neg {X Y : IndexedBehaviour U} (h : IsRelocation σ X Y) :
    IsRelocation σ X.neg Y.neg := by
  refine ⟨h.1, ?_⟩
  show negAt U Y.sites Y.carrier = PreBehaviour.image σ.relocate (negAt U X.sites X.carrier)
  rw [SiteRelocation.image_negAt σ hU X.sitePrefixed_carrier, h.1, h.2]

/-- **With the tensor**, by #299's `image_tensorAt`. -/
theorem IsRelocation.tensor {X X' Y Y' : IndexedBehaviour U} (h : IsRelocation σ X Y)
    (h' : IsRelocation σ X' Y') (hX : Apart X.sites X'.sites) (hY : Apart Y.sites Y'.sites) :
    IsRelocation σ (X.tensor X' hX) (Y.tensor Y' hY) := by
  refine ⟨?_, ?_⟩
  · show sitesUnion Y.sites Y'.sites = σ.imageSites (sitesUnion X.sites X'.sites)
    rw [SiteRelocation.imageSites_sitesUnion, h.1, h'.1]
  · show tensorAt U Y.sites Y'.sites Y.carrier Y'.carrier =
      PreBehaviour.image σ.relocate (tensorAt U X.sites X'.sites X.carrier X'.carrier)
    rw [SiteRelocation.image_tensorAt σ hU X.sitePrefixed_carrier X'.sitePrefixed_carrier, h.1,
      h.2, h'.1, h'.2]

/-- **With the par**, by #299's `image_parAt`. -/
theorem IsRelocation.par {X X' Y Y' : IndexedBehaviour U} (h : IsRelocation σ X Y)
    (h' : IsRelocation σ X' Y') (hX : Apart X.sites X'.sites) (hY : Apart Y.sites Y'.sites) :
    IsRelocation σ (X.par X' hX) (Y.par Y' hY) := by
  refine ⟨?_, ?_⟩
  · show sitesUnion Y.sites Y'.sites = σ.imageSites (sitesUnion X.sites X'.sites)
    rw [SiteRelocation.imageSites_sitesUnion, h.1, h'.1]
  · show parAt U Y.sites Y'.sites Y.carrier Y'.carrier =
      PreBehaviour.image σ.relocate (parAt U X.sites X'.sites X.carrier X'.carrier)
    rw [SiteRelocation.image_parAt σ hU X.sitePrefixed_carrier X'.sitePrefixed_carrier, h.1,
      h.2, h'.1, h'.2]

/-- **The empty-site neutral object is its own relocation.** -/
theorem isRelocation_one (hB : PreBehaviour.BaseUniverse selectStable U) :
    IsRelocation σ (one hB) (one hB) := by
  refine ⟨SiteRelocation.imageSites_none.symm, ?_⟩
  show unitAt U = PreBehaviour.image σ.relocate (unitAt U)
  unfold unitAt
  rw [SiteRelocation.image_universeAt hU, SiteRelocation.imageSites_none]

end IndexedBehaviour

/-! ## Relocating the interpretation -/

namespace LocatedBasis

open IndexedBehaviour

section Interp

variable {U : PreBehaviour signature} (Ω : LocatedBasis U) {σ : SiteRelocation}
  (hU : ∀ Z, SitePrefixed Z → (U (σ.relocate Z) ↔ U Z))
include hU

omit hU in
/-- **At an atom**: #306's locality. -/
theorem behaviour_isRelocation (i : Nat) {w w' : SequentVertex} (h : σ.MovesBelow w w') :
    IsRelocation σ (Ω.behaviour i w) (Ω.behaviour i w') :=
  ⟨by rw [Ω.sites_eq, Ω.sites_eq, imageSites_addressSite h.root], Ω.behaviour_eq_image i h.root⟩

/-- **The interpretation is natural under relocation** (a reconstruction, for any base that does
not see `σ` on site-prefixed constellations, such as the linear base): if `σ` moves the subtree
below `w` onto the one below `w'`, it relocates `⟦A⟧_w` onto `⟦A⟧_{w'}`, for every formula. At
the atoms by #306's locality, then by the recursion, with #299's `image_negAt`, `image_tensorAt`
and `image_parAt`. -/
theorem interp_isRelocation :
    ∀ (A : Formula) {w w' : SequentVertex}, σ.MovesBelow w w' →
      IsRelocation σ (Ω.interp A w) (Ω.interp A w')
  | .atom i, _, _, h => Ω.behaviour_isRelocation i h
  | .negAtom i, _, _, h => IsRelocation.neg hU (Ω.behaviour_isRelocation i h)
  | .tensor a b, _, _, h =>
      IsRelocation.tensor hU (interp_isRelocation a (h.child .left))
        (interp_isRelocation b (h.child .right)) (Ω.interp_apart a b _) (Ω.interp_apart a b _)
  | .par a b, _, _, h =>
      IsRelocation.par hU (interp_isRelocation a (h.child .left))
        (interp_isRelocation b (h.child .right)) (Ω.interp_apart a b _) (Ω.interp_apart a b _)

end Interp

section Placed

variable (Ω : LocatedBasis linearBase)

/-- **The linear base does not see relocations of site-prefixed constellations** (#296). -/
theorem linearBase_relocate (σ : SiteRelocation) :
    ∀ Z, SitePrefixed Z → (linearBase (σ.relocate Z) ↔ linearBase Z) :=
  fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ

/-- **A placement, relocated** (linear base, a reconstruction): if `σ` moves the subtree below each
address `w` of `Θ` onto the one below `g w`, it relocates `⟦Θ⟧` onto `⟦Θ'⟧`, `Θ'` being `Θ` with
each `w` moved to `g w` and every formula kept. -/
theorem placed_isRelocation (σ : SiteRelocation) (g : SequentVertex → SequentVertex) :
    ∀ (Θ : Placement) (h : PlacedApart Θ) (h' : PlacedApart (Θ.map fun c => (c.1, g c.2))),
      (∀ c ∈ Θ, σ.MovesBelow c.2 (g c.2)) →
        IsRelocation σ (Ω.placed Θ h) (Ω.placed (Θ.map fun c => (c.1, g c.2)) h')
  | [], _, _, _ => isRelocation_one (linearBase_relocate σ) baseUniverse_linearBase
  | (C, w) :: Θ, h, h', hm => by
      rw [Ω.placed_cons C w Θ h]
      have e : ((C, w) :: Θ).map (fun c => (c.1, g c.2)) =
          (C, g w) :: Θ.map (fun c => (c.1, g c.2)) := rfl
      rw [Ω.placed_congr e h' (e ▸ h'), Ω.placed_cons C (g w) _ (e ▸ h')]
      exact IsRelocation.par (linearBase_relocate σ)
        (Ω.interp_isRelocation (linearBase_relocate σ) C (hm (C, w) List.mem_cons_self))
        (placed_isRelocation σ g Θ h.tail h'.tail fun c hc => hm c (List.mem_cons_of_mem _ hc))
        _ _

end Placed

end LocatedBasis

/-! ## The canonical indices -/

section Canonical

/-- **The cycle of indices** for `n`: `0 ↦ n`, `j + 1 ↦ j` for `j < n`, every index past `n`
fixed. -/
def cycleIndex (n k : Nat) : Nat :=
  if k = 0 then n else if k ≤ n then k - 1 else k

theorem cycleIndex_injective (n : Nat) {i j : Nat} (h : cycleIndex n i = cycleIndex n j) : i = j := by
  unfold cycleIndex at h
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hi' : i ≤ n <;> by_cases hj' : j ≤ n <;>
    simp only [hi, hj, hi', hj', ite_true, ite_false] at h <;> omega

theorem cycleIndex_zero (n : Nat) : cycleIndex n 0 = n := rfl

theorem cycleIndex_succ {n j : Nat} (h : j < n) : cycleIndex n (1 + j) = j := by
  unfold cycleIndex
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem cycleIndex_past {n k : Nat} (h : n < k) : cycleIndex n k = k := by
  unfold cycleIndex
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The canonical reindexing** for `n` conclusions: #312's `SiteRelocation.reindex` by the
cycle `0 ↦ n`, `j + 1 ↦ j` (`j < n`). -/
def canonicalReindex (n : Nat) : SiteRelocation :=
  SiteRelocation.reindex (cycleIndex n) (cycleIndex_injective n)

/-- The address map of the canonical reindexing. -/
def cycleVertex (n : Nat) (w : SequentVertex) : SequentVertex := (cycleIndex n w.1, w.2)

theorem canonicalReindex_map (n : Nat) (w : SequentVertex) :
    (canonicalReindex n).map (.address w) = .address (cycleVertex n w) := rfl

/-- **The root placement from `1`, moved by the cycle, is the root placement from `0`.** -/
theorem rootPlacement_cycle (n : Nat) :
    ∀ (Γ : List Formula) (k : Nat), k + Γ.length ≤ n + 1 → 0 < k →
      (rootPlacement Γ k).map (fun c => (c.1, cycleVertex n c.2)) = rootPlacement Γ (k - 1)
  | [], _, _, _ => rfl
  | C :: Γ, k, h, hk => by
      simp only [rootPlacement, List.map_cons]
      have e : cycleIndex n k = k - 1 := by
        have := cycleIndex_succ (n := n) (j := k - 1) (by simp at h; omega)
        rwa [show 1 + (k - 1) = k by omega] at this
      rw [rootPlacement_cycle n Γ (k + 1) (by simp at h; omega) (by omega),
        show k + 1 - 1 = k - 1 + 1 by omega]
      simp [cycleVertex, e]

/-- **The root placement of `A, Γ`, moved by the cycle**: `A` at `|Γ|`, `Γ` at `0, …`. -/
theorem rootPlacement_cons_cycle (A : Formula) (Γ : List Formula) :
    (rootPlacement (A :: Γ) 0).map (fun c => (c.1, cycleVertex Γ.length c.2)) =
      (A, (Γ.length, [])) :: rootPlacement Γ 0 := by
  simp only [rootPlacement, List.map_cons]
  rw [rootPlacement_cycle Γ.length Γ 1 (by omega) (by omega)]
  rfl

/-- **`A` past `Γ`, `Γ` at its root**: pairwise apart. -/
theorem placedApart_past (A : Formula) (Γ : List Formula) :
    PlacedApart ((A, (Γ.length, [])) :: rootPlacement Γ 0) :=
  List.pairwise_cons.mpr ⟨fun c hc ℓ h₁ h₂ => by
      obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
      have hj' : j < Γ.length := (List.getElem?_eq_some_iff.mp hj).1
      rw [e] at h₂
      have := (index_of_below h₁).symm.trans (index_of_below h₂)
      simp at this
      omega,
    rootPlacement_apart Γ 0⟩

theorem rootPlacement_index_lt {Γ : List Formula} {c : Formula × SequentVertex}
    (hc : c ∈ rootPlacement Γ 0) : c.2.1 < Γ.length := by
  obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
  rw [e]
  have := (List.getElem?_eq_some_iff.mp hj).1
  simpa using this

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **`⟦⊢ Γ⟧` is the canonical reindexing of `⟦Γ⟧` at the indices `1, …, |Γ|`** (linear base, a
reconstruction). -/
theorem sequent_isRelocation (Γ : List Formula) :
    IndexedBehaviour.IsRelocation (canonicalReindex Γ.length)
      (Ω.conclusions (indexed Γ 1) (nodup_indexed Γ 1)) (Ω.sequent Γ) := by
  have h := Ω.placed_isRelocation (canonicalReindex Γ.length) (cycleVertex Γ.length)
    (rootPlacement Γ 1) (rootPlacement_apart Γ 1)
    (by rw [rootPlacement_cycle _ Γ 1 (by omega) (by omega)]; exact rootPlacement_apart Γ 0)
    (fun c _ => SiteRelocation.reindex_movesBelow _ c.2)
  rw [Ω.placed_rootPlacement Γ 1,
    Ω.placed_congr (rootPlacement_cycle _ Γ 1 (by omega) (by omega)) _ (rootPlacement_apart Γ 0),
    ← sequent_eq_placed] at h
  exact h

end LocatedBasis

end Canonical

/-! ## The vehicles, relocated -/

section Vehicles

/-- **A list of binary stars, relocated**: each signed site moved by `σ`. -/
theorem relocate_ofPairs (σ : SiteRelocation) (l : List (SignedSite × SignedSite)) :
    σ.relocate (ofPairs l) =
      ofPairs (l.map fun e => ((e.1.1, σ.map e.1.2), (e.2.1, σ.map e.2.2))) := by
  unfold ofPairs SiteRelocation.relocate
  rw [RawConstellation.mapRays_ofList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  show RawStar.mapRays _ (binaryStar _ _) = _
  rw [mapRays_binaryStar, SiteRelocation.ray_stableRay, SiteRelocation.ray_stableRay]
  rfl

/-- **A linking vehicle, relocated by the canonical reindexing**, is the vehicle of the moved
linking. -/
theorem relocate_linkingVehicle (n : Nat) (L : List (SequentVertex × SequentVertex)) :
    (canonicalReindex n).relocate (linkingVehicle L) =
      linkingVehicle (L.map fun e => (cycleVertex n e.1, cycleVertex n e.2)) := by
  rw [linkingVehicle_eq_ofPairs, linkingVehicle_eq_ofPairs, relocate_ofPairs, List.map_map,
    List.map_map]
  rfl

/-- **The cut wiring, relocated by the canonical reindexing**: `K_A(0, m)` goes to `K_A(n, m)` for
`m` past `n`. -/
theorem relocate_cutWiring (A : Formula) {n m : Nat} (hm : n < m) :
    (canonicalReindex n).relocate (cutWiring A 0 m) = cutWiring A n m := by
  rw [cutWiring_eq_ofPairs, cutWiring_eq_ofPairs, relocate_ofPairs, List.map_map, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  show ((false, StableSite.address (cycleIndex n 0, π)),
      (false, StableSite.address (cycleIndex n m, π))) = _
  rw [cycleIndex_zero, cycleIndex_past hm]
  rfl

/-- **The root inputs of the cut, relocated by the canonical reindexing, are the inputs at the
canonical indices** (as constellations): `σ(P ⊎ K_A(0, n+1) ⊎ Q) = P' ⊎ K_A(n, n+1) ⊎ Q`, with
`P = d'.vehicle`, `P'` the links of `d'` with `A` at `n = |Γ|` and `Γ` at `0, …, n − 1`, and `Q`
the vehicle of `d` at `n + 1`, which `σ` fixes. By #324's `Derivation.links_map`. -/
theorem relocate_root_inputs {A : Formula} {Γ : List Formula} (d' : Derivation (A :: Γ))
    (d : Derivation [A.dual]) :
    (canonicalReindex Γ.length).relocate
        (d'.vehicle.disjointUnion ((cutWiring A 0 (Γ.length + 1)).disjointUnion
          (linkingVehicle (d.links [(A.dual, (Γ.length + 1, []))])))) =
      (linkingVehicle (d'.links ((A, (Γ.length, [])) :: rootPlacement Γ 0))).disjointUnion
        ((cutWiring A Γ.length (Γ.length + 1)).disjointUnion
          (linkingVehicle (d.links [(A.dual, (Γ.length + 1, []))]))) := by
  rw [SiteRelocation.relocate_disjointUnion, SiteRelocation.relocate_disjointUnion,
    relocate_cutWiring A (Nat.lt_succ_self _)]
  congr 1
  · rw [Derivation.vehicle, Derivation.linking, relocate_linkingVehicle,
      ← Derivation.links_map (cycleVertex Γ.length) (fun _ _ => rfl), rootPlacement_cons_cycle]
  · congr 1
    rw [relocate_linkingVehicle, ← Derivation.links_map (cycleVertex Γ.length) (fun _ _ => rfl)]
    simp only [List.map_cons, List.map_nil, cycleVertex, cycleIndex_past (Nat.lt_succ_self _)]

end Vehicles

/-! ## The cut at the canonical indices, `Δ` empty -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

namespace LocatedBasis

variable {Ω : LocatedBasis linearBase}

/-- **The located denotational cut for derivation inputs, in `⟦⊢ Γ⟧`, proof-derived** (a
reconstruction, linear base, counting classes, ray-injective execution under `hMGU`, `Δ` empty).
Over a flip-closed located basis realising every atomic axiom: for `d'` a cut-free derivation of
`⊢ A, Γ` with `Γ` at its canonical indices `0, …, n − 1` and `A` at `n = |Γ|`, and `d` one of
`⊢ A^⊥` at `n + 1`, `Ex(P' ⊎ K_A(n, n+1) ⊎ Q) ∈ ⟦⊢ Γ⟧`. #324's `cut_mem_of_derivations` at that
placement; no behaviour is relocated. -/
theorem cut_mem_of_derivations_sequent (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    {Γ : List Formula} (d' : Derivation (A :: Γ)) (d : Derivation [A.dual]) :
    (Ω.sequent Γ).carrier (rayInjectiveExecutionRaw hMGU
      ((linkingVehicle (d'.links ((A, (Γ.length, [])) :: rootPlacement Γ 0))).disjointUnion
        ((cutWiring A Γ.length (Γ.length + 1)).disjointUnion
          (linkingVehicle (d.links [(A.dual, (Γ.length + 1, []))]))))
      selectStable) := by
  have h := cut_mem_of_derivations hMGU hflip hax d' (rootPlacement Γ 0) (map_fst_rootPlacement Γ 0)
    (Nat.ne_of_lt (Nat.lt_succ_self _)) (placedApart_past A Γ)
    (fun c hc => Nat.ne_of_lt (Nat.lt_succ_of_lt (rootPlacement_index_lt hc))) d
  rw [Ω.placed_congr rfl _ (rootPlacement_apart Γ 0), ← sequent_eq_placed] at h
  exact h

/-- **The root corollary, reindexed to `⟦⊢ Γ⟧`** (a reconstruction, linear base, counting classes,
ray-injective execution under `hMGU`, `Δ` empty). Over a flip-closed located basis realising
every atomic axiom: for `d'` a cut-free derivation of `⊢ A, Γ` with its vehicle `d'.vehicle`
(`A` at `0`), and `d` one of `⊢ A^⊥` at `n + 1` (`n = |Γ|`), the canonical reindexing of
`Ex(P ⊎ K_A(0, n+1) ⊎ Q)` lies in `⟦⊢ Γ⟧`. #324's root corollary, with the placement covariance
`sequent_isRelocation`. -/
theorem cut_mem_of_derivations_canonical (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    {Γ : List Formula} (d' : Derivation (A :: Γ)) (d : Derivation [A.dual]) :
    (Ω.sequent Γ).carrier ((canonicalReindex Γ.length).relocate (rayInjectiveExecutionRaw hMGU
      (d'.vehicle.disjointUnion ((cutWiring A 0 (Γ.length + 1)).disjointUnion
        (linkingVehicle (d.links [(A.dual, (Γ.length + 1, []))]))))
      selectStable)) :=
  (Ω.sequent_isRelocation Γ).mem
    (cut_mem_of_derivations_root hMGU hflip hax d' (Nat.lt_succ_self _) d)

end LocatedBasis

end Cut

/-! ## A non-empty `Δ`: #322's candidate test, for a derivation input -/

section Context

/-- **A list of binary stars with a signed site outside an indexed behaviour's sites is not a
member of it**: members are located at the behaviour's sites. -/
theorem not_mem_of_pairEnds_outside {U : PreBehaviour signature} {X : IndexedBehaviour U}
    {l : List (SignedSite × SignedSite)} {x : SignedSite} (hx : x ∈ pairEnds l)
    (hout : ¬ X.sites x.2) : ¬ X.carrier (ofPairs l) := fun h => by
  obtain ⟨j, s, hs⟩ := ray_of_mem_pairEnds hx
  obtain ⟨ℓ, hℓ, hat⟩ := (X.isBehaviour.subset _ h).2 s
    (by rw [hs]; exact hasSelectedColour_stableRay.mpr selectStable_mem)
  rw [hs] at hat
  exact hout (site_of_signedRay hat ▸ hℓ)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **#322's candidate test fails for a derivation input with `Δ` non-empty** (a reconstruction,
linear base, ray-injective execution under `hMGU`, every located basis). Take `A = X₀^⊥` at
`(k, ε)`, and `Q` the vehicle of the axiom `⊢ A^⊥, Δ = ⊢ X₀, X₀^⊥`, with `A^⊥` at `(m, ε)` and
`Δ = X₀^⊥` at `(n, ε)`, the three indices distinct. Then `∅` is a test of `⟦Δ⟧`, as of every
indexed behaviour (#302's `empty_mem`). But `Ex((K_A ⊎ Q) ⊎ ∅)`, the candidate's component at
`A`'s sites, is not in `⟦A⟧^⊥`: it is `[−(k, ε)(X), +(n, ε)(X)]` (#317's `transport_atomic`), and
its `Δ` ray is at `(n, ε)`, outside `A`'s sites. So #322's route, which tests `P ∈ ⟦A, Γ⟧` against
`T_Γ ⊎ Ex(K_A ⊎ Q ⊎ T_Δ)`, is not available for derivation inputs either. This does not refute the
cut's conclusion; it is about the route. -/
theorem context_candidate_not_mem (Ω : LocatedBasis linearBase) {k m n : Nat} (hkm : k ≠ m)
    (hnk : n ≠ k) (hnm : n ≠ m) :
    (Ω.interp (.negAtom 0) (n, [])).neg.carrier (emptyConstellation signature) ∧
      ¬ (Ω.interp (.negAtom 0) (k, [])).neg.carrier (rayInjectiveExecutionRaw hMGU
        (((cutWiring (.negAtom 0) k m).disjointUnion
          (linkingVehicle ((Derivation.ax 0).links [(.atom 0, (m, [])), (.negAtom 0, (n, []))]))).disjointUnion
          (emptyConstellation signature)) selectStable) := by
  refine ⟨IndexedBehaviour.empty_mem baseUniverse_linearBase _, fun h => ?_⟩
  have hab : StableSite.address (k, []) ≠ .address (m, []) := fun e =>
    hkm (congrArg Prod.fst (StableSite.address.inj e))
  have hdb : StableSite.address (n, []) ≠ .address (m, []) := fun e =>
    hnm (congrArg Prod.fst (StableSite.address.inj e))
  have hda : StableSite.address (n, []) ≠ .address (k, []) := fun e =>
    hnk (congrArg Prod.fst (StableSite.address.inj e))
  obtain ⟨e₀⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (RawConstellation.disjointUnion_empty_right
      ((RawConstellation.ofList [cutStar (.address (k, [])) (.address (m, []))]).disjointUnion
        (RawConstellation.ofList
          [binaryStar (stableRay true (.address (m, []))) (stableRay true (.address (n, [])))])))
  obtain ⟨e⟩ := transport_atomic hMGU (x := true) hab hdb hda
  rw [relocate_flipAt_binary hdb hda] at e
  have h' := IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ (e₀.trans e) h
  refine not_mem_of_pairEnds_outside (X := (Ω.interp (.negAtom 0) (k, [])).neg)
    (l := [((false, .address (k, [])), (true, .address (n, [])))]) (x := (true, .address (n, [])))
    (by simp [pairEnds]) (fun hs => ?_) h'
  change (Ω.behaviour 0 (k, [])).sites _ at hs
  rw [Ω.sites_eq] at hs
  exact hda hs

end Context

end TranscendentalSyntax.MLL
