import TranscendentalSyntax.LocatedSoundnessWithCut
import Probe.V0SequentSoundness
import Probe.V0Coverage
import Probe.V0WireIdentity

/-!
# Probe (experiment only, #58 C3): cut for (V0), scoping

Cut in the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), for the n-ary sequent
interpretation `osequent` (`(T₁ ⊙ ⋯ ⊙ Tₙ)^⊥`), on the library's ray-injective execution under
`hMGU`. Three questions, `research/c3/notes/c3-v0-cut.md`.

**C1, derivation vehicles** (`cut_execution`, `cut_osequent`). For MIX-free cut-free derivations
`d'` of `⊢ A, Γ` and `d` of `⊢ A^⊥, Δ`, placed as #330 and #351 place them (`cutLeft`, `cutRight`),
with their polarised vehicles `P`, `Q` and the polarised cut wiring `K^pol_A` (`oneCutWiring`,
#312's `K_A` flipped at its negative leaves), `Ex(P ⊎ K^pol_A ⊎ Q)` presents the polarised vehicle
of a MIX-free derivation of `⊢ Γ, Δ`, so it lies in `osequent (Γ ++ Δ)`. An assembly:
- the polarised composite is #347's composite flipped at the negative leaves
  (`oneCompositePairs_eq`), and the flip commutes with contraction (`pairReduces_flipSP`) and
  does not see the multigraph (`vertexEdges_map_flipSP`);
- #351 gives the composed linking, `CorrectMIX` and typed, and finitely many classes
  (`exists_correct_composition`, `multiForest_cutComposite`); #347 computes the execution
  (`PairReduces.execution`); #327 sequentialises;
- the derivation is MIX-free by the library's edge count (`mixFree_of_cut`);
- (V0)'s cut-free soundness (`ProbeV0SequentSoundness.sequent_osequent`) concludes.

**C1(b), the semantic route** (`OΩ_not_located`, `not_flipClosed_OΩ`, `oneCutWiring_eta`,
`oneCutWiring_osequent`, `oneComposite_atMostOnePartner`). (V0)'s atoms are no located basis
and are not flip-closed, so the library's `DerivationCutContext` does not apply; no flip is
needed, as `K^pol_A` is (V0)'s own identity vehicle of `A^⊥`.

**C2, arbitrary members** (`naive_cut_fails`). The rule fails as stated: `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ`, cut
against the axiom's own vehicle, leaves the cut wire's ray at the consumed site.

**C3, the axiom–cut step as two wire fusions** (`axCut_fusion₁`, `axCut_fusion₂`,
`axCut_singleClass_iff`, `axCut_fused_ref`; the other order `axCut_fusionK`, `axCut_fusionAx`,
and `axCut_orders_agree`). Each fusion's `WireFusion` hypotheses are discharged, the second in
the constellation the first leaves (`ref_eq`, `partner_ref`, `partner_shape`,
`atMostOnePartner_fused`, `ref_unfuse`). What remains assumed: at most one partner in the union,
and the identification of the fusion that moves the right premise's ray (`AxIdent`), trivial
when its payload is `X`.

Scope: `𝒰ᵒ` with a site-only selection, counting classes, #292's linear base, stable sites, the
library's ray-injective execution. Not ES2022 as printed (not Def 4.17's `±c` content, not
Thm 4.19, 6.7 or 6.12), and nothing about Def 6.2's iterated ⅋ for three or more conclusions.
(V0) is experimental; (c) stays the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Cut

open SourceStellar ProofLikeStructure ProbeV0Obj ProbeV0SequentSoundness ProbeV0Contraction

/-! ## A. Signs flipped at a set of sites, on lists of binary stars -/

section Flip

variable (N : StableSite → Prop)

open Classical in
/-- **A signed site with its sign flipped when its site is in `N`.** -/
noncomputable def flipSS (y : SignedSite) : SignedSite :=
  if N y.2 then siteOpposite y else y

/-- **Both ends of a binary star flipped at `N`.** -/
noncomputable def flipSP (e : SignedSite × SignedSite) : SignedSite × SignedSite :=
  (flipSS N e.1, flipSS N e.2)

variable {N}

@[simp] theorem flipSS_snd (y : SignedSite) : (flipSS N y).2 = y.2 := by
  unfold flipSS
  split <;> rfl

theorem flipSS_of_mem {y : SignedSite} (h : N y.2) : flipSS N y = siteOpposite y := by
  simp [flipSS, h]

theorem flipSS_of_not_mem {y : SignedSite} (h : ¬ N y.2) : flipSS N y = y := by
  simp [flipSS, h]

theorem flipSS_siteOpposite (y : SignedSite) :
    flipSS N (siteOpposite y) = siteOpposite (flipSS N y) := by
  by_cases h : N y.2
  · rw [flipSS_of_mem (by simpa using h), flipSS_of_mem h]
  · rw [flipSS_of_not_mem (by simpa using h), flipSS_of_not_mem h]

theorem flipSS_flipSS (y : SignedSite) : flipSS N (flipSS N y) = y := by
  by_cases h : N y.2
  · rw [flipSS_of_mem h, flipSS_of_mem (by simpa using h), siteOpposite_siteOpposite]
  · rw [flipSS_of_not_mem h, flipSS_of_not_mem h]

theorem flipSS_congr {N' : StableSite → Prop} {y : SignedSite} (h : N y.2 ↔ N' y.2) :
    flipSS N y = flipSS N' y := by
  by_cases hN : N y.2
  · rw [flipSS_of_mem hN, flipSS_of_mem (h.mp hN)]
  · rw [flipSS_of_not_mem hN, flipSS_of_not_mem (fun h' => hN (h.mpr h'))]

theorem flipSS_injective {y y' : SignedSite} (h : flipSS N y = flipSS N y') : y = y' := by
  rw [← flipSS_flipSS (N := N) y, h, flipSS_flipSS]

/-- **The ray of a flipped signed site is the flipped ray.** -/
theorem signedRay_flipSS (y : SignedSite) :
    signedRay (flipSS N y) = flipRay N (signedRay y) := by
  obtain ⟨b, ℓ⟩ := y
  by_cases h : N ℓ
  · rw [flipSS_of_mem h, show signedRay (b, ℓ) = stableRay b ℓ from rfl,
      flipRay_stableRay_of_mem h]
    rfl
  · rw [flipSS_of_not_mem h, show signedRay (b, ℓ) = stableRay b ℓ from rfl,
      flipRay_stableRay_of_not_mem h]

/-- **The flip of a list of binary stars at `N`** is the list of flipped pairs. -/
theorem flipAt_ofPairs (l : List (SignedSite × SignedSite)) :
    flipAt N (ofPairs l) = ofPairs (l.map (flipSP N)) := by
  unfold flipAt ofPairs
  rw [RawConstellation.mapRays_ofList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  show RawStar.mapRays _ (binaryStar _ _) = binaryStar _ _
  rw [mapRays_binaryStar, ← signedRay_flipSS, ← signedRay_flipSS]
  rfl

theorem pairEnds_map_flipSP : ∀ l : List (SignedSite × SignedSite),
    pairEnds (l.map (flipSP N)) = (pairEnds l).map (flipSS N)
  | [] => rfl
  | e :: l => by
      simp only [List.map_cons, pairEnds, pairEnds_map_flipSP l]
      rfl

theorem nodup_flipSP {l : List (SignedSite × SignedSite)} (h : (pairEnds l).Nodup) :
    (pairEnds (l.map (flipSP N))).Nodup := by
  rw [pairEnds_map_flipSP]
  exact nodup_map_of_inj (fun _ _ e => flipSS_injective e) h

theorem samePair_flipSP {e : SignedSite × SignedSite} {a b : SignedSite} (h : SamePair e a b) :
    SamePair (flipSP N e) (flipSS N a) (flipSS N b) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **A contraction commutes with the flip**: the flip at `N` keeps the two signs of a site
opposite. -/
theorem pairStep_flipSP {l l' : List (SignedSite × SignedSite)} (h : PairStep l l') :
    PairStep (l.map (flipSP N)) (l'.map (flipSP N)) := by
  obtain ⟨hp, h₁, h₂⟩ := h
  have h₂' := samePair_flipSP (N := N) h₂
  rw [flipSS_siteOpposite] at h₂'
  exact .contract (hp.map _) (samePair_flipSP h₁) h₂'

theorem pairReduces_flipSP {l E : List (SignedSite × SignedSite)} (h : PairReduces l E) :
    PairReduces (l.map (flipSP N)) (E.map (flipSP N)) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (pairStep_flipSP hs) ih

theorem linkless_flipSP {l : List (SignedSite × SignedSite)} (h : Linkless l) :
    Linkless (l.map (flipSP N)) := by
  intro y hy hy'
  rw [pairEnds_map_flipSP] at hy hy'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨x', hx', e⟩ := List.mem_map.mp hy'
  rw [← flipSS_siteOpposite] at e
  exact h x hx (flipSS_injective e ▸ hx')

theorem addressVertex_flipSS (y : SignedSite) : addressVertex (flipSS N y) = addressVertex y := by
  unfold addressVertex
  rw [flipSS_snd]

/-- **The multigraph of a list does not see the signs.** -/
theorem vertexEdges_map_flipSP (l : List (SignedSite × SignedSite)) :
    vertexEdges (l.map (flipSP N)) = vertexEdges l := by
  unfold vertexEdges
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  show (addressVertex (flipSS N e.1), addressVertex (flipSS N e.2)) = _
  rw [addressVertex_flipSS, addressVertex_flipSS]

end Flip

/-! ## B. The polarised cut composite as a list of binary stars -/

section Composite

/-- **The polarised link star `[+s_u(X), −s_v(X)]` as a pair** (`oneLinkStar`). -/
def onePair (e : SequentVertex × SequentVertex) : SignedSite × SignedSite :=
  ((true, .address e.1), (false, .address e.2))

theorem oneLinkingVehicle_eq_ofPairs (L : Links) :
    oneLinkingVehicle L = ofPairs (L.map onePair) := by
  unfold oneLinkingVehicle ofPairs
  rw [List.map_map]
  rfl

/-- **#312's cut stars**, `[−(k, π)(X), −(m, π)(X)]` for each leaf route `π` of `A`. -/
def cutPairs (A : Formula) (k m : Nat) : List (SignedSite × SignedSite) :=
  (A.leafRoutes.map (m, ·)).map (cutPairAt k)

/-- **The negative leaves of the cut's two formulas**, `A` at `(k, ε)` and `A^⊥` at `(m, ε)`: the
sites where the member sign is `−`. -/
def cutNeg (A : Formula) (k m : Nat) : StableSite → Prop :=
  fun ℓ => psg [(A, (k, [])), (A.dual, (m, []))] ℓ = false

/-- **The polarised cut wiring `K^pol_A`**: #312's `K_A` with each star's sign flipped at its
negative leaf. One wire per leaf route `π` of `A`: `[−(k, π)(X), +(m, π)(X)]` where `A` has `Xᵢ`,
and `[+(k, π)(X), −(m, π)(X)]` where `A` has `Xᵢ^⊥`. So each wire is positive at a leaf of `Xᵢ`
and negative at a leaf of `Xᵢ^⊥`, as a polarised vehicle's wires are. -/
noncomputable def oneCutWiring (A : Formula) (k m : Nat) : RawConstellation signature :=
  ofPairs ((cutPairs A k m).map (flipSP (cutNeg A k m)))

/-- **It is the flip of #312's `K_A` at the negative leaves.** -/
theorem oneCutWiring_eq_flipAt (A : Formula) (k m : Nat) :
    oneCutWiring A k m = flipAt (cutNeg A k m) (cutWiring A k m) := by
  rw [cutWiring_eq_ofPairs, flipAt_ofPairs]
  rfl

/-- **The polarised cut composite `P ⊎ K^pol_A ⊎ Q`**, as a list of binary stars. -/
noncomputable def oneCompositePairs (L₁ : Links) (A : Formula) (k m : Nat) (L₂ : Links) :
    List (SignedSite × SignedSite) :=
  L₁.map onePair ++ (cutPairs A k m).map (flipSP (cutNeg A k m)) ++ L₂.map onePair

/-- **The composite is the list's constellation**, up to presentation. -/
noncomputable def oneCompose_presentationEquiv (L₁ : Links) (A : Formula) (k m : Nat) (L₂ : Links) :
    (compose (oneLinkingVehicle L₁) (oneCutWiring A k m) (oneLinkingVehicle L₂)).PresentationEquiv
      (ofPairs (oneCompositePairs L₁ A k m L₂)) := by
  rw [oneLinkingVehicle_eq_ofPairs, oneLinkingVehicle_eq_ofPairs]
  exact (((ofPairsAppend _ _).symm.disjointUnion (RawConstellation.PresentationEquiv.refl _)).trans
    (ofPairsAppend _ _).symm)

/-- **A leaf route of `C` gives a leaf site of `C`**, below its address. -/
theorem formulaSites_of_route : ∀ (C : Formula) (w : SequentVertex) {π : List Branch},
    π ∈ C.leafRoutes → formulaSites C w (.address (w.1, w.2 ++ π))
  | .atom _, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      show StableSite.address _ = StableSite.address w
      simp
  | .negAtom _, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      show StableSite.address _ = StableSite.address w
      simp
  | .tensor a b, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have := formulaSites_of_route a (child w .left) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact .inl this
      · have := formulaSites_of_route b (child w .right) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact .inr this
  | .par a b, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have := formulaSites_of_route a (child w .left) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact .inl this
      · have := formulaSites_of_route b (child w .right) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact .inr this

variable {Γ Δ : List Formula} {A : Formula}

/-- **The negative leaves of the whole cut placement**, `A`, `A^⊥` and `Γ, Δ` at their roots. -/
def allNeg (Γ Δ : List Formula) (A : Formula) : StableSite → Prop :=
  fun ℓ => psg (cutAll Γ Δ A) ℓ = false

theorem cutPair_apart (Γ Δ : List Formula) (A : Formula) :
    PlacedApart [(A, (Γ.length + Δ.length, [])), (A.dual, (Γ.length + Δ.length + 1, []))] :=
  (cutAll_apart Γ Δ A).sublist ((List.nil_sublist _).cons_cons _ |>.cons_cons _)

/-- **At the interface, the two flips agree**: a site of `A` at `n` or of `A^⊥` at `n + 1` is a
negative leaf of the whole placement exactly when it is one of the two cut formulas. -/
theorem allNeg_iff_cutNeg {ℓ : StableSite}
    (h : formulaSites A (Γ.length + Δ.length, []) ℓ ∨
      formulaSites A.dual (Γ.length + Δ.length + 1, []) ℓ) :
    allNeg Γ Δ A ℓ ↔ cutNeg A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) ℓ := by
  unfold allNeg cutNeg
  rcases h with h | h
  · rw [psg_at (cutAll_apart Γ Δ A) (c := (A, (Γ.length + Δ.length, []))) List.mem_cons_self h,
      psg_at (cutPair_apart Γ Δ A) (c := (A, (Γ.length + Δ.length, []))) List.mem_cons_self h]
  · rw [psg_at (cutAll_apart Γ Δ A) (c := (A.dual, (Γ.length + Δ.length + 1, [])))
        (List.mem_cons_of_mem _ List.mem_cons_self) h,
      psg_at (cutPair_apart Γ Δ A) (c := (A.dual, (Γ.length + Δ.length + 1, [])))
        (List.mem_cons_of_mem _ List.mem_cons_self) h]

/-- **The cut stars flip alike** at the whole placement's negative leaves and at the cut's. -/
theorem cutPairs_flip (Γ Δ : List Formula) (A : Formula) :
    (cutPairs A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)).map (flipSP (allNeg Γ Δ A)) =
      (cutPairs A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)).map
        (flipSP (cutNeg A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))) := by
  refine List.map_congr_left fun e he => ?_
  unfold cutPairs at he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu
  have h₁ := formulaSites_of_route A (Γ.length + Δ.length, []) hπ
  have h₂ := formulaSites_of_route A.dual (Γ.length + Δ.length + 1, [])
    (by rw [Formula.leafRoutes_dual]; exact hπ)
  simp only [List.nil_append] at h₁ h₂
  have e₁ := allNeg_iff_cutNeg (Γ := Γ) (Δ := Δ) (.inl h₁)
  have e₂ := allNeg_iff_cutNeg (Γ := Γ) (Δ := Δ) (.inr h₂)
  unfold flipSP cutPairAt
  dsimp only
  rw [flipSS_congr (y := (false, StableSite.address (Γ.length + Δ.length, π))) e₁,
    flipSS_congr (y := (false, StableSite.address (Γ.length + Δ.length + 1, π))) e₂]

/-- **A typed link of the placement flips into its polarised star**: positive first end, negative
second end. -/
theorem linkPair_flip {Θ : Placement} (hs : ∀ c ∈ Θ, c ∈ cutAll Γ Δ A)
    {e : SequentVertex × SequentVertex}
    (he : ∃ i, PLit Θ (.address e.1) (.atom i) ∧ PLit Θ (.address e.2) (.negAtom i)) :
    flipSP (allNeg Γ Δ A) (linkPair e) = onePair e := by
  obtain ⟨i, h₁, h₂⟩ := he
  have p₁ := psg_lit (cutAll_apart Γ Δ A) (plit_mono hs h₁)
  have p₂ := psg_lit (cutAll_apart Γ Δ A) (plit_mono hs h₂)
  unfold flipSP linkPair onePair
  rw [flipSS_of_not_mem (N := allNeg Γ Δ A) (by
      show ¬ (psg (cutAll Γ Δ A) (.address e.1) = false)
      rw [p₁]; simp [litSign]),
    flipSS_of_mem (N := allNeg Γ Δ A) (by
      show psg (cutAll Γ Δ A) (.address e.2) = false
      rw [p₂]; rfl)]
  rfl

/-- **The polarised composite is the flip of #347's composite at the negative leaves**, for the
links of two derivations placed as #330 places them. -/
theorem oneCompositePairs_eq (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ)) :
    oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)
        (d.links (cutRight Γ Δ A)) =
      (cutCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
        (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A))).map (flipSP (allNeg Γ Δ A)) := by
  unfold oneCompositePairs cutCompositePairs
  have hl : (d'.links (cutLeft Γ Δ A)).map onePair =
      (d'.links (cutLeft Γ Δ A)).map (flipSP (allNeg Γ Δ A) ∘ linkPair) :=
    List.map_congr_left fun e he => (linkPair_flip cutLeft_sub
      (links_lit d' _ (by simp [map_fst_rootPlacement]) e he)).symm
  have hr : (d.links (cutRight Γ Δ A)).map onePair =
      (d.links (cutRight Γ Δ A)).map (flipSP (allNeg Γ Δ A) ∘ linkPair) :=
    List.map_congr_left fun e he => (linkPair_flip cutRight_sub
      (links_lit d _ (by simp [map_fst_rootPlacement]) e he)).symm
  rw [hl, hr, ← cutPairs_flip]
  simp only [cutPairs, List.map_append, List.map_map]

end Composite

/-! ## C. Counting: the composed linking's derivation has no MIX -/

section Count

theorem size_leafRoutes : ∀ A : Formula, A.size + 1 = 2 * A.leafRoutes.length
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      have ha := size_leafRoutes a
      have hb := size_leafRoutes b
      simp only [Formula.size, Formula.leafRoutes, List.length_append, List.length_map]
      omega

theorem size_dual : ∀ A : Formula, A.dual.size = A.size
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      simp only [Formula.dual, Formula.size, size_dual a, size_dual b]

/-- **A ⊗ in `A` is a ⅋ in `A^⊥`**: two switched edges and one, for each binary connective. -/
theorem switchedEdges_dual : ∀ A : Formula,
    A.switchedEdges + A.dual.switchedEdges + 3 = 3 * A.leafRoutes.length
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      have ha := switchedEdges_dual a
      have hb := switchedEdges_dual b
      simp only [Formula.dual, Formula.switchedEdges, Formula.leafRoutes, List.length_append,
        List.length_map]
      omega

theorem length_linkEnds : ∀ L : Links, (linkEnds L).length = 2 * L.length
  | [] => rfl
  | e :: L => by
      have := length_linkEnds L
      simp only [linkEnds, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at this ⊢
      omega

theorem length_leafVertices : ∀ (Γ : List Formula) (k : Nat),
    (leafVertices Γ k).length = (Γ.map fun C => C.leafRoutes.length).sum
  | [], _ => rfl
  | C :: Γ, k => by
      simp only [leafVertices, List.length_append, List.length_map, routes_eq_leafRoutes,
        length_leafVertices Γ (k + 1), List.map_cons, List.sum_cons]

theorem sum_switchedEdges_rootPlacement (Γ : List Formula) (k : Nat) :
    ((rootPlacement Γ k).map fun c => c.1.switchedEdges).sum =
      (Γ.map Formula.switchedEdges).sum := by
  have h : (rootPlacement Γ k).map (fun c => c.1.switchedEdges) =
      ((rootPlacement Γ k).map Prod.fst).map Formula.switchedEdges := by
    rw [List.map_map]
    rfl
  rw [h, map_fst_rootPlacement]

theorem mixCount_of_mixFree : ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree → d.mixCount = 0
  | _, .ax _, _ => rfl
  | _, .par d, h => mixCount_of_mixFree d h
  | _, .tensor d e, h => by
      simp only [Derivation.mixCount, mixCount_of_mixFree d h.1, mixCount_of_mixFree e h.2]
  | _, .mix _ _, h => h.elim
  | _, .exch _ d, h => mixCount_of_mixFree d h

variable {Γ Δ : List Formula} {A : Formula}

/-- **The composed linking's derivations have no MIX.** For MIX-free premises, a derivation of
`⊢ Γ, Δ` whose linking is the composed linking `L`, up to orientation and order, is MIX-free: by
the library's edge count (`Derivation.edges_length`), a MIX rule would cost one edge, and the
counts of the premises and of `L` leave none to spare (`|L| = |L₁| + |L₂| − #leaves(A)`, and a
binary connective of `A` is a ⊗ on one side of the cut and a ⅋ on the other). -/
theorem mixFree_of_cut (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) {L : Links} (hlink : IsLinking (Γ ++ Δ) L)
    (d₀ : Derivation (Γ ++ Δ)) (hdL : LinkEquiv d₀.linking L) : d₀.MixFree := by
  refine d₀.mixFree_of_mixCount ?_
  let ϕ : Switching := fun _ => false
  have e₁ := d'.edges_length (cutLeft Γ Δ A) (by simp [map_fst_rootPlacement]) ϕ
  have e₂ := d.edges_length (cutRight Γ Δ A) (by simp [map_fst_rootPlacement]) ϕ
  have e₀ := d₀.edges_length (rootPlacement (Γ ++ Δ) 0) (map_fst_rootPlacement _ _) ϕ
  rw [mixCount_of_mixFree d' hm'] at e₁
  rw [mixCount_of_mixFree d hm] at e₂
  simp only [placedEdges_length, List.map_cons, List.sum_cons, sum_switchedEdges_rootPlacement,
    List.map_append, List.sum_append, total, total_append, size_dual] at e₁ e₂ e₀
  -- the links
  have l₁ := ((d'.placedCorrect_left (Δ := Δ)).ends_left).length_eq
  have l₂ := ((d.placedCorrect_right (Γ := Γ)).ends_right).length_eq
  have l₀ := hlink.length_eq
  obtain ⟨L₀, hr, hp⟩ := hdL
  have hlen : d₀.linking.length = L.length := hr.length_eq.trans hp.length_eq
  rw [show (L.flatMap fun e => [e.1, e.2]) = linkEnds L from rfl, length_linkEnds,
    leafVertices_append, List.length_append, length_leafVertices, length_leafVertices] at l₀
  rw [length_linkEnds, List.length_append, length_leafVertices, List.length_map] at l₁ l₂
  have hs := size_leafRoutes A
  have hw := switchedEdges_dual A
  unfold Derivation.linking at hlen
  omega

end Count

/-! ## D. C1: the polarised cut of two MIX-free derivations -/

section Cut

/-- **A contraction never ends at the empty list.** -/
theorem pairReduces_nil {l E : List (SignedSite × SignedSite)} (h : PairReduces l E)
    (hE : E = []) : l = [] := by
  induction h with
  | refl => exact hE
  | step hs _ ih =>
      cases hs with
      | contract => exact absurd (ih hE) (List.cons_ne_nil _ _)

/-- **Equal heads, equivalent tails.** -/
theorem ofPairs_cons_congr (a : SignedSite × SignedSite) {l l' : List (SignedSite × SignedSite)}
    (h : (ofPairs l).PresentationEquivalent (ofPairs l')) :
    (ofPairs (a :: l)).PresentationEquivalent (ofPairs (a :: l')) := by
  obtain ⟨e⟩ := h
  exact ⟨((ofPairsAppend [a] l).trans
    ((RawConstellation.PresentationEquiv.refl _).disjointUnion e)).trans (ofPairsAppend [a] l').symm⟩

/-- **Reorienting the pairs of a linking, star by star**: for a map `f` that turns with its pair,
the reoriented list's stars present `g`'s stars when `g` agrees with `f` on the list. -/
theorem ofPairs_reorient (f g : SequentVertex × SequentVertex → SignedSite × SignedSite)
    (hf : ∀ e, f (e.2, e.1) = ((f e).2, (f e).1)) :
    ∀ {X Y : Links}, Reorient X Y → (∀ e ∈ X, g e = f e) →
      (ofPairs (Y.map f)).PresentationEquivalent (ofPairs (X.map g))
  | _, _, .nil, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | e :: X, f' :: Y, .cons h rest, hg => by
      have ih := ofPairs_reorient f g hf rest fun e' he' => hg e' (List.mem_cons_of_mem _ he')
      have hhead : SamePair (f f') (g e).1 (g e).2 := by
        rw [hg e List.mem_cons_self]
        rcases h with rfl | rfl
        · exact .inl rfl
        · rw [hf]
          exact .inr rfl
      obtain ⟨a⟩ := ofPairs_samePair_head hhead (Y.map f)
      obtain ⟨b⟩ := ofPairs_cons_congr ((g e).1, (g e).2) ih
      simp only [List.map_cons]
      exact ⟨a.trans b⟩

variable {Γ Δ : List Formula} {A : Formula}

/-- **The flipped composed linking presents the vehicle of its derivation.** For a derivation `d₀`
of `⊢ Γ, Δ` whose linking is `L` up to orientation and order, the stars of `L` flipped at the
negative leaves present `d₀`'s polarised vehicle: `d₀`'s links have their positive leaf first. -/
theorem flipped_vehicle (d₀ : Derivation (Γ ++ Δ)) {L : Links} (hdL : LinkEquiv d₀.linking L) :
    (ofPairs ((L.map linkPair).map (flipSP (allNeg Γ Δ A)))).PresentationEquivalent
      d₀.oneVehicle := by
  obtain ⟨L₀, hr, hp⟩ := hdL
  have hsub : ∀ c ∈ rootPlacement (Γ ++ Δ) 0, c ∈ cutAll Γ Δ A :=
    fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  obtain ⟨a⟩ := ofPairs_perm ((hp.symm.map linkPair).map (flipSP (allNeg Γ Δ A)))
  rw [List.map_map, List.map_map] at a
  obtain ⟨b⟩ := ofPairs_reorient (flipSP (allNeg Γ Δ A) ∘ linkPair) onePair (fun _ => rfl) hr
    fun e he => (linkPair_flip hsub
      (links_lit d₀ _ (map_fst_rootPlacement _ _) e he)).symm
  rw [List.map_map]
  show (ofPairs _).PresentationEquivalent (oneLinkingVehicle d₀.linking)
  rw [oneLinkingVehicle_eq_ofPairs]
  exact ⟨a.trans b⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **C1, the execution: the polarised cut of two MIX-free derivations executes to the vehicle of
a MIX-free derivation of `⊢ Γ, Δ`.** Let `d'` derive `⊢ A, Γ` and `d` derive `⊢ A^⊥, Δ`, with no
MIX, placed as #330 places them (`A` at `n = |Γ| + |Δ|`, `A^⊥` at `n + 1`, `Γ, Δ` at their root
indices), `P` and `Q` their polarised vehicles and `K^pol_A` the polarised cut wiring. Then
`Ex(P ⊎ K^pol_A ⊎ Q)` presents `d₀.oneVehicle` for a MIX-free derivation `d₀` of `⊢ Γ, Δ`,
counting classes, multiplicities included. The proof: the polarised composite is the flip at the
negative leaves of #347's composite (`oneCompositePairs_eq`), so #347's contractions, flipped,
contract it (`pairReduces_flipSP`); #351's multigraph forest gives finitely many classes
(`finiteClasses_of_multiForest`, which does not see signs); #347's `PairReduces.execution` computes
the execution; #351's composed linking is a derivation's (#327), MIX-free by the edge count
(`mixFree_of_cut`), and the flipped linking presents its polarised vehicle (`flipped_vehicle`). -/
theorem cut_execution (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    ∃ d₀ : Derivation (Γ ++ Δ), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable).PresentationEquivalent
        d₀.oneVehicle := by
  have h₁ := d'.placedCorrect_left (Δ := Δ)
  have h₂ := d.placedCorrect_right (Γ := Γ)
  obtain ⟨L, hL, hlink, hd, hc, -⟩ := exists_correct_composition h₁ h₂ hMGU
  -- `⊢ Γ, Δ` is not empty: the composite has a star and contracts to `L`'s.
  have hne : Γ ++ Δ ≠ [] := by
    intro h0
    have hL0 : L = [] := by
      have := hlink.length_eq
      rw [h0] at this
      simp only [leafVertices, List.length_nil] at this
      rw [show (L.flatMap fun e => [e.1, e.2]) = linkEnds L from rfl, length_linkEnds] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have h00 := pairReduces_nil hL (by rw [hL0]; rfl)
    unfold cutCompositePairs at h00
    have := links_ne_nil d' (cutLeft Γ Δ A) (by simp [map_fst_rootPlacement])
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h00
    exact this h00.1.1
  obtain ⟨d₀, hd₀⟩ := MLL.exists_derivation_of_correctMIX hne hlink hd hc
  refine ⟨d₀, mixFree_of_cut d' hm' d hm hlink d₀ hd₀, ?_⟩
  have hnd := cutCompositePairs_nodup (PlacedCorrect.ends_left h₁) (PlacedCorrect.ends_right h₂)
    cut_leaves_nodup
  have hpr := pairReduces_flipSP (N := allNeg Γ Δ A) hL
  rw [← oneCompositePairs_eq d' d] at hpr
  have hnd' : (pairEnds (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).Nodup := by
    rw [oneCompositePairs_eq]
    exact nodup_flipSP hnd
  have hf : (ofPairs (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).FiniteClasses selectStable := by
    refine finiteClasses_of_multiForest hnd' ?_
    rw [oneCompositePairs_eq, vertexEdges_map_flipSP]
    exact (multiForest_cutComposite h₁ h₂ fun _ => false).of_append_left
  obtain ⟨⟨ex⟩, -⟩ := PairReduces.execution hMGU hpr (linkless_flipSP (linkless_linkPairs L)) hnd' hf
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (oneCompose_presentationEquiv (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))
  obtain ⟨b⟩ := flipped_vehicle (A := A) d₀ hd₀
  exact ⟨a.trans (ex.trans b)⟩

/-- **C1: the polarised cut of two MIX-free derivations is in `⟦⊢ Γ, Δ⟧ᵒ`.** With `d'`, `d`, `P`,
`Q` and `K^pol_A` as in `cut_execution`, `Ex(P ⊎ K^pol_A ⊎ Q)` lies in `osequent (Γ ++ Δ)`, at the
root placement of `⊢ Γ, Δ`: (V0)'s cut-free soundness (`sequent_osequent`) for the MIX-free
derivation that `cut_execution` gives, moved along the presentation (`osequent_of_equiv`). -/
theorem cut_osequent (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    osequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) := by
  obtain ⟨d₀, hm₀, ⟨e⟩⟩ := cut_execution hMGU d' hm' d hm
  exact osequent_of_equiv (sequent_osequent d₀ hm₀) e.symm

end Cut

/-! ## E. C2: the cut rule for arbitrary members fails as stated -/

section Naive

/-- **(V0)'s interpretation of a placement**: the orthogonal, in `𝒰ᵒ` at the placement's sites, of
the pretensor of one test of each formula. `osequent Γ` is its value at `Γ`'s root placement. -/
def oplaced (Θ : Placement) : PreBehaviour signature :=
  oneg (placedSites Θ) (oplacedTests Θ)

theorem osequent_eq_oplaced (Γ : List Formula) : osequent Γ = oplaced (rootPlacement Γ 0) := rfl

/-- **`∅` lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`**, at any address: every test of `Xᵢ^⊥` is a member of `¬¬Ωᵒ_i`, and
`∅` is a member of `¬Ωᵒ_i` (Probe-prev `negAtom_empty_member`). Not a derivation's vehicle:
`⊢ Xᵢ^⊥` is not derivable. -/
theorem empty_oplaced_negAtom (i : Nat) (w : SequentVertex) :
    oplaced [(.negAtom i, w)] (emptyConstellation signature) := by
  refine ⟨empty_OU _, ?_⟩
  rintro _ ⟨b, _, hb, rfl, rfl⟩
  have h := hb.2 _ (ProbeV0Coverage.negAtom_empty_member i w).1
  refine OOneAt.of_equiv (X := emptyConstellation signature) (Y := b) ?_ ?_ h.symm.symm
  · exact (RawConstellation.disjointUnion_comm _ _).trans
      ((RawConstellation.disjointUnion_empty_right b).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _))
  · exact fun ℓ hℓ => ⟨_, List.mem_cons_self, hℓ⟩

/-- **The axiom's vehicle lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ` at any two distinct addresses**: Probe-prev
`typed_realised`, which is this membership. -/
theorem wire_oplaced (i : Nat) {u v : SequentVertex} (huv : u ≠ v) :
    oplaced [(.atom i, u), (.negAtom i, v)] (ProbeV0.wire u v) :=
  typed_realised huv i

/-- The polarised cut wiring of `Xᵢ^⊥`: one wire, positive at `A`'s leaf, negative at `A^⊥`'s. -/
theorem oneCutWiring_negAtom (i k m : Nat) (hkm : k ≠ m) :
    oneCutWiring (.negAtom i) k m = ofPairs [((true, .address (k, [])), (false, .address (m, [])))] := by
  have hk : cutNeg (.negAtom i) k m (.address (k, [])) := by
    show (ProbeV0Transport.sg (.negAtom i) (k, []) (.address (k, [])) &&
      (ProbeV0Transport.sg (.atom i) (m, []) (.address (k, [])) && true)) = false
    simp [ProbeV0Transport.sg, ProbeV0Generic.negLeaf]
  have hm : ¬ cutNeg (.negAtom i) k m (.address (m, [])) := by
    show ¬ (ProbeV0Transport.sg (.negAtom i) (k, []) (.address (m, [])) &&
      (ProbeV0Transport.sg (.atom i) (m, []) (.address (m, [])) && true)) = false
    simp [ProbeV0Transport.sg, ProbeV0Generic.negLeaf, Ne.symm hkm]
  unfold oneCutWiring cutPairs
  simp only [Formula.leafRoutes, List.map_cons, List.map_nil, cutPairAt]
  unfold flipSP
  rw [flipSS_of_mem (y := (false, .address (k, []))) hk,
    flipSS_of_not_mem (y := (false, .address (m, []))) hm]
  rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **C2: the cut rule for arbitrary members fails as stated, with a nonempty context.** Cut `⊢ Xᵢ^⊥`
(`A = Xᵢ^⊥`, `Γ` empty) against the axiom `⊢ Xᵢ, Xᵢ^⊥` (`A^⊥ = Xᵢ`, `Δ = Xᵢ^⊥`), placed as in
`cut_osequent`. The left member is `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` (`empty_oplaced_negAtom`); the right one is the
axiom's vehicle, the derivation's own (`wire_oplaced`). The wire of `K^pol` has no partner at
`A`'s leaf, so it survives, joined to the axiom: `Ex(∅ ⊎ K^pol ⊎ W) ≃ [+(1, ε)(X), −(0, ε)(X)]`
(#347's `twoStar_execution`), whose ray at the consumed site `(1, ε)` is outside `⟦⊢ Xᵢ^⊥⟧ᵒ`'s
universe. This is `LocatedCut`'s mechanism (a ray without partner survives the execution) in
(V0), where `∅` is a member of `⟦Xᵢ^⊥⟧` but not of every behaviour. -/
theorem naive_cut_fails (i : Nat) :
    oplaced (cutLeft [] [.negAtom i] (.negAtom i)) (emptyConstellation signature) ∧
      oplaced (cutRight [] [.negAtom i] (.negAtom i))
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))) ∧
      ¬ osequent [.negAtom i] (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable) := by
  refine ⟨empty_oplaced_negAtom i _, wire_oplaced i (by simp), fun h => ?_⟩
  let w : SignedSite := (true, .address (1, []))
  let x : SignedSite := (false, .address (2, []))
  let z : SignedSite := (false, .address (0, []))
  have hK : oneCutWiring (.negAtom i) 1 2 = ofPairs [(w, x)] := oneCutWiring_negAtom i 1 2 (by decide)
  have hW : oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      ofPairs [(siteOpposite x, z)] := by
    rw [oneLinkingVehicle_eq_ofPairs]
    rfl
  rw [hK, hW] at h
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(w, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar w x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(w, x)] _).symm
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := twoStar_execution (w := w) (x := x) (z := z) (by decide) (by decide) hMGU
  have hU := h.1.of_equiv (fun _ h => h) (a.trans b)
  have hr : (ofPairs [(w, z)]).rayRef 0 0 = some (signedRay w) := by
    rw [rayRef_ofPairs]
    rfl
  rcases hU.2 0 0 _ hr with ⟨c, ℓ, t, hℓ, -, he⟩ | hp
  · obtain ⟨-, rfl, -⟩ := ray_inj (b := true) (t := X) he
    obtain ⟨c', hc', hs⟩ := hℓ
    simp only [rootPlacement, List.mem_singleton] at hc'
    subst hc'
    exact absurd (StableSite.address.inj hs) (by simp)
  · exact ray_not_plain hp

end Naive

/-! ## F. C3: the axiom–cut step is two wire fusions, each with its hypotheses discharged

The configuration: the left premise's axiom `P = [+u(X), −k(X)]` (its leaf `k` of `A = Xᵢ^⊥`),
the cut wire `K = [+k(X), −m(X)]` (`K^pol` for `Xᵢ^⊥`, `oneCutWiring_negAtom`), a right premise
`W` whose star `jw` carries `+m(t)` at `pw`, and the rest `T` (the tests, and any other stars):
`R = ((P ⊎ K) ⊎ W) ⊎ T`. In `R`, `P` is at `0`, `K` at `4`, `W`'s star `jw` at `4 jw + 2`.
- **Fusion 1**: the wire `K` (`x = −m(X)`, `y = +k(X)`) into `W`'s ray `z = +m(t)`, with
  `y' = +k(t)`. Its identification is discharged by at most one partner: the only ray dual to
  `+k(X)` is the axiom's `−k(X)`, which is dual to `+k(t)`.
- **Fusion 2**, in the fused constellation `R₁`: the wire `P` (`x = −k(X)`, `y = +u(X)`) into
  the fused ray `+k(t)`, with `y' = +u(t)`. Its fields come from `R₁` itself: the wire's rays by
  `ref_eq`, the partner by `partner_ref`, at most one partner by `atMostOnePartner_fused`, and the
  identification from `R`'s by `ref_unfuse` (the fused ray `+k(t)` is at another site).
The one hypothesis on the whole union is at most one partner. The identification of fusion 2 is a
hypothesis on `R` (`AxIdent`): every ray dual to `+u(X)` is dual to `+u(t)`. It holds when
`t = X` (derivation vehicles, `axIdent_X`); for arbitrary members it is a condition on payloads. -/

section AxiomCut

open ProbeV0

variable {u k m : SequentVertex} {W T : RawConstellation signature} {jw pw : Nat}
  {t : Term signature}

/-- **The axiom–cut configuration** `((P ⊎ K) ⊎ W) ⊎ T`. -/
abbrev axCut (u k m : SequentVertex) (W T : RawConstellation signature) :
    RawConstellation signature :=
  (compose (wire u k) (wire k m) W).disjointUnion T

/-- **The identification of the second fusion**, stated in `R`: every ray dual to the axiom's
free end `+u(X)` is dual to `+u(t)`. -/
def AxIdent (R : RawConstellation signature) (u : SequentVertex) (t : Term signature) : Prop :=
  ∀ (a : Nat × Nat) (v : Term signature), R.rayRef a.1 a.2 = some v →
    Dual selectStable (ray true (.address u) X) v → Dual selectStable (ray true (.address u) t) v

/-- With `t = X`, the identification holds trivially. -/
theorem axIdent_X (R : RawConstellation signature) (u : SequentVertex) : AxIdent R u X :=
  fun _ _ _ h => h

theorem axCut_ref_P (q : Nat) : (axCut u k m W T).rayRef 0 q = (wire u k).rayRef 0 q := by
  simp only [RawConstellation.rayRef_disjointUnion, compose]
  rfl

theorem axCut_ref_K (q : Nat) : (axCut u k m W T).rayRef 4 q = (wire k m).rayRef 0 q := by
  simp only [RawConstellation.rayRef_disjointUnion, compose]
  rfl

theorem axCut_ref_W (j q : Nat) : (axCut u k m W T).rayRef (4 * j + 2) q = W.rayRef j q := by
  simp only [RawConstellation.rayRef_disjointUnion, compose]
  have h₁ : (4 * j + 2) % 2 = 0 := by omega
  have h₂ : (4 * j + 2) / 2 % 2 = 1 := by omega
  have h₃ : (4 * j + 2) / 2 / 2 = j := by omega
  simp only [h₁, h₂, h₃, ↓reduceIte, Nat.one_ne_zero]

theorem wire_ref0 (u v : SequentVertex) : (wire u v).rayRef 0 0 = some (ray true (.address u) X) :=
  rfl

theorem wire_ref1 (u v : SequentVertex) : (wire u v).rayRef 0 1 = some (ray false (.address v) X) :=
  rfl

theorem dual_neg_pos {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s) :
    Dual selectStable (ray false ℓ X) (ray true ℓ s) :=
  (dual_ray_iff plainTerm_X hs).mpr ⟨rfl, rfl, unif_X s⟩

theorem dual_pos_neg {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s) :
    Dual selectStable (ray true ℓ s) (ray false ℓ X) :=
  (dual_neg_pos hs).symm

theorem hasVar_X' {b : Bool} {ℓ : StableSite} : (ray b ℓ X).HasVar 0 :=
  ⟨⟨0, arity_site ℓ⟩, rfl⟩

theorem vars_X {b : Bool} {ℓ : StableSite} : ∀ v, (ray b ℓ X).HasVar v → v = 0 :=
  fun _ ⟨_, h⟩ => h.symm

/-- **Fusion 1, the cut wire into the right premise**, every hypothesis discharged: the wire's
shape, the partner `+m(t)` and the plain equation `X = t` from the configuration, at most one
partner from `R`, and the identification from at most one partner (the only ray dual to
`+k(X)` is the axiom's `−k(X)`). -/
theorem axCut_fusion₁
    (hW : W.rayRef jw pw = some (ray true (.address m) t)) (ht : PlainTerm t)
    (hone : (axCut u k m W T).AtMostOnePartner selectStable) :
    (axCut u k m W T).WireFusion
      ((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (wireFusedRay (ray true (.address k) X) t))
      selectStable 4 1 0 (4 * jw + 2) pw 0 (ray false (.address m) X) (ray true (.address k) X)
      (ray true (.address m) t) t := by
  have yref : (axCut u k m W T).rayRef 4 0 = some (ray true (.address k) X) := by
    rw [axCut_ref_K]; rfl
  have aref : (axCut u k m W T).rayRef 0 1 = some (ray false (.address k) X) := by
    rw [axCut_ref_P]; rfl
  refine RawConstellation.WireFusion.of_fuseWireAt (by omega) (by decide) rfl
    (by rw [axCut_ref_K]; rfl) yref (by rw [axCut_ref_W]; exact hW) (dual_neg_pos ht) hone
    hasVar_X' vars_X vars_X ht (ProbeV0WireIdentity.link_eq_ray false true _ ht) ?_
  intro j s hs
  -- the only partner of `+k(X)` is the axiom's `−k(X)` at `(0, 1)`
  have hd₀ : Dual selectStable (ray true (.address k) X) (ray false (.address k) X) :=
    dual_pos_neg plainTerm_X
  have e := (RawConstellation.atMostOnePartner_iff_refs.mp hone) (4, 0) (0, 1) (j, s.index.val)
    _ _ _ yref aref s.rayRef_eq hd₀ hs
  obtain ⟨hj, hq⟩ := Prod.mk.inj e
  have h' := s.rayRef_eq
  rw [← hq] at h'
  subst hj
  have hv : s.value = ray false (.address k) X := Option.some.inj (h'.symm.trans aref)
  rw [hv, ProbeV0WireIdentity.fusedRay_ray]
  exact dual_pos_neg ht

/-- **Fusion 2, the axiom into the fused star**, in the constellation that fusion 1 leaves. Its
fields are read in `R₁`: the axiom's rays (`ref_eq`), the partner `+k(t)` (`partner_ref`), at most
one partner (`atMostOnePartner_fused`), and the identification, from `AxIdent` in `R` through
`ref_unfuse`. -/
theorem axCut_fusion₂
    (hW : W.rayRef jw pw = some (ray true (.address m) t)) (ht : PlainTerm t)
    (hone : (axCut u k m W T).AtMostOnePartner selectStable)
    (hid : AxIdent (axCut u k m W T) u t) :
    ((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (wireFusedRay (ray true (.address k) X) t)).WireFusion
      (((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw
        (wireFusedRay (ray true (.address k) X) t)).fuseWireAt 0 (4 * jw + 2) pw
          (wireFusedRay (ray true (.address u) X) t))
      selectStable 0 1 0 (4 * jw + 2) pw 0 (ray false (.address k) X) (ray true (.address u) X)
      (ray true (.address k) t) t := by
  have h₁ := axCut_fusion₁ hW ht hone
  have keep : ∀ q, ((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw
      (wireFusedRay (ray true (.address k) X) t)).rayRef 0 q = (axCut u k m W T).rayRef 0 q :=
    fun q => h₁.ref_eq (by decide) (fun hc => by omega)
  refine RawConstellation.WireFusion.of_fuseWireAt (by omega) (by decide) ?_
    (by rw [keep, axCut_ref_P]; rfl) (by rw [keep, axCut_ref_P]; rfl) h₁.partner_ref
    (dual_neg_pos ht) h₁.atMostOnePartner_fused hasVar_X' vars_X vars_X ht
    (ProbeV0WireIdentity.link_eq_ray false true _ ht) ?_
  · unfold RawConstellation.fuseWireAt
    rw [ite_eq_right (by decide), ite_eq_right (by omega)]
    rfl
  · intro j s hs
    have hv := h₁.ref_unfuse s.rayRef_eq
    by_cases hm : j = 4 * jw + 2 ∧ s.index.val = pw
    · -- the fused ray `+k(t)` is not dual to `+u(X)`: same sign
      obtain ⟨rfl, hq⟩ := hm
      have h' := s.rayRef_eq
      rw [hq] at h'
      have hval := h₁.fused_value h'
      rw [hval, ProbeV0WireIdentity.fusedRay_ray] at hs
      exact absurd hs (ProbeB2.not_dual_same_sign plainTerm_X ht)
    · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm, unfuseValue_of_kept hm] at hv
      rw [ProbeV0WireIdentity.fusedRay_ray]
      exact hid (j, s.index.val) _ hv hs

/-- **The axiom–cut step keeps the classes, one to one**: two `WireFusion.classBijection`s, the
second in the constellation the first leaves. So `R` has exactly one class (finitely many, none)
exactly when the twice-fused constellation has. -/
theorem axCut_singleClass_iff
    (hW : W.rayRef jw pw = some (ray true (.address m) t)) (ht : PlainTerm t)
    (hone : (axCut u k m W T).AtMostOnePartner selectStable)
    (hid : AxIdent (axCut u k m W T) u t) :
    ((axCut u k m W T).SingleClass selectStable ↔
      (((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (ray true (.address k) t)).fuseWireAt 0
        (4 * jw + 2) pw (ray true (.address u) t)).SingleClass selectStable) ∧
    ((axCut u k m W T).FiniteClasses selectStable ↔
      (((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (ray true (.address k) t)).fuseWireAt 0
        (4 * jw + 2) pw (ray true (.address u) t)).FiniteClasses selectStable) :=
  ⟨(axCut_fusion₁ hW ht hone).singleClass_iff.trans
      (axCut_fusion₂ hW ht hone hid).singleClass_iff,
    (axCut_fusion₁ hW ht hone).finiteClasses_iff.trans
      (axCut_fusion₂ hW ht hone hid).finiteClasses_iff⟩

/-- **What is left**: no star at the axiom's or the wire's place, and `W`'s ray `+m(t)` replaced by
`+u(t)`: the right premise moved from the cut's leaf `m` to the axiom's other leaf `u`, beside `T`.
That is the axiom–cut reduction. -/
theorem axCut_fused_ref (hW : W.rayRef jw pw = some (ray true (.address m) t)) (j q : Nat) :
    (((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (ray true (.address k) t)).fuseWireAt 0
        (4 * jw + 2) pw (ray true (.address u) t)).rayRef j q =
      if j = 0 ∨ j = 4 then none
      else if j = 4 * jw + 2 ∧ q = pw then some (ray true (.address u) t)
      else (axCut u k m W T).rayRef j q := by
  have hz : (axCut u k m W T).rayRef (4 * jw + 2) pw = some (ray true (.address m) t) := by
    rw [axCut_ref_W]; exact hW
  rw [RawConstellation.rayRef_fuseWireAt _ _ _ (by omega)]
  by_cases h0 : j = 0
  · simp [h0]
  rw [ite_eq_right h0]
  by_cases hk : j = 4 * jw + 2 ∧ q = pw
  · obtain ⟨rfl, rfl⟩ := hk
    rw [ite_eq_left ⟨rfl, rfl⟩, RawConstellation.rayRef_fuseWireAt _ _ _ (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, hz,
      ite_eq_right (show ¬ (4 * jw + 2 = 0 ∨ 4 * jw + 2 = 4) by omega), ite_eq_left ⟨rfl, rfl⟩]
    rfl
  · rw [ite_eq_right hk, RawConstellation.rayRef_fuseWireAt _ _ _ (by omega)]
    by_cases h4 : j = 4
    · simp [h4]
    · rw [ite_eq_right h4, ite_eq_right hk]
      simp [h0, h4, hk]

/-- **The other order**: the cut wire `K` into the axiom first (its partner `−k(X)`, with
`t = X`, so the identification holds trivially), which leaves the axiom `[+u(X), −m(X)]`. -/
theorem axCut_fusionK (hone : (axCut u k m W T).AtMostOnePartner selectStable) :
    (axCut u k m W T).WireFusion
      ((axCut u k m W T).fuseWireAt 4 0 1 (wireFusedRay (ray false (.address m) X) X))
      selectStable 4 0 1 0 1 0 (ray true (.address k) X) (ray false (.address m) X)
      (ray false (.address k) X) X := by
  refine RawConstellation.WireFusion.of_fuseWireAt (by decide) (by decide) rfl
    (by rw [axCut_ref_K]; rfl) (by rw [axCut_ref_K]; rfl) (by rw [axCut_ref_P]; rfl)
    (dual_pos_neg plainTerm_X) hone hasVar_X' vars_X vars_X plainTerm_X
    (ProbeV0WireIdentity.link_eq_ray true false _ plainTerm_X) ?_
  intro j s hs
  rw [ProbeV0WireIdentity.fusedRay_ray]
  exact hs

/-- **Then the axiom that results, into the right premise**: the wire `[+u(X), −m(X)]` into `W`'s
ray `+m(t)`, in the constellation the first fusion leaves. Its identification is `AxIdent` again;
the fused ray `−m(X)` is dual to `+u(X)` only if `u` and `m` are one site, and then it is dual to
`+u(t)` too. -/
theorem axCut_fusionAx
    (hW : W.rayRef jw pw = some (ray true (.address m) t)) (ht : PlainTerm t)
    (hone : (axCut u k m W T).AtMostOnePartner selectStable)
    (hid : AxIdent (axCut u k m W T) u t) :
    ((axCut u k m W T).fuseWireAt 4 0 1 (wireFusedRay (ray false (.address m) X) X)).WireFusion
      (((axCut u k m W T).fuseWireAt 4 0 1 (wireFusedRay (ray false (.address m) X) X)).fuseWireAt
        0 (4 * jw + 2) pw (wireFusedRay (ray true (.address u) X) t))
      selectStable 0 1 0 (4 * jw + 2) pw 0 (ray false (.address m) X) (ray true (.address u) X)
      (ray true (.address m) t) t := by
  have h₁ := axCut_fusionK (u := u) (k := k) (m := m) (W := W) (T := T) hone
  refine RawConstellation.WireFusion.of_fuseWireAt (by omega) (by decide) ?_ h₁.partner_ref ?_ ?_
    (dual_neg_pos ht) h₁.atMostOnePartner_fused hasVar_X' vars_X vars_X ht
    (ProbeV0WireIdentity.link_eq_ray false true _ ht) ?_
  · rw [h₁.partner_shape]
    rfl
  · rw [h₁.partner_other 0 (by decide), axCut_ref_P]
    rfl
  · rw [h₁.ref_eq (by omega) (fun hc => by omega), axCut_ref_W]
    exact hW
  · intro j s hs
    have hv := h₁.ref_unfuse s.rayRef_eq
    by_cases hm : j = 0 ∧ s.index.val = 1
    · obtain ⟨rfl, hq⟩ := hm
      have h' := s.rayRef_eq
      rw [hq] at h'
      have hval := h₁.fused_value h'
      rw [hval, ProbeV0WireIdentity.fusedRay_ray] at hs ⊢
      obtain ⟨-, hum, -⟩ := (dual_ray_iff plainTerm_X plainTerm_X).mp hs
      rw [ProbeV0WireIdentity.fusedRay_ray, hum]
      exact dual_pos_neg ht
    · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm, unfuseValue_of_kept hm] at hv
      rw [ProbeV0WireIdentity.fusedRay_ray]
      exact hid (j, s.index.val) _ hv hs

/-- **The two orders reach one constellation**: the cut wire into the axiom then the axiom into
`W`, or the cut wire into `W` then the axiom into the result. -/
theorem axCut_orders_agree :
    ((axCut u k m W T).fuseWireAt 4 0 1 (ray false (.address m) X)).fuseWireAt 0 (4 * jw + 2) pw
        (ray true (.address u) t) =
      ((axCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (ray true (.address k) t)).fuseWireAt 0
        (4 * jw + 2) pw (ray true (.address u) t) := by
  funext j
  unfold RawConstellation.fuseWireAt
  by_cases h0 : j = 0
  · simp [h0]
  by_cases hw : j = 4 * jw + 2
  · subst hw
    have h4 : ¬ (4 * jw + 2 = 4) := by omega
    simp only [h0, h4, ↓reduceIte, Option.map_map]
    congr 1
    funext s
    simp only [Function.comp]
    congr 1
    funext q
    split <;> rfl
  · by_cases h4 : j = 4
    · have h2 : ¬ (4 * jw = 2) := by omega
      simp [h4, h2]
    · simp [h0, hw, h4]

end AxiomCut

/-! ## G. C1(b): what (c)'s semantic route asks, read in (V0)

(c)'s `DerivationCutContext` asks for a located basis of the linear base, flip-closed (#317), and
gets `K_A ∈ ⟦A⟧^⊥ ⅋ ⟦A⟧` from the flip of the η-expansion (`cutWiring_mem`). In (V0):
- `Ωᵒ_i(ℓ)` has members outside (c)'s universe (`OΩ_not_located`), and is not flip-closed
  (`not_flipClosed_OΩ`);
- no flip is needed: `K^pol_A` is (V0)'s own polarised η-vehicle of `A^⊥`
  (`oneCutWiring_eta`), so `K^pol_A ∈ ⟦⊢ A^⊥, A⟧ᵒ` by identity soundness (`oneCutWiring_osequent`).
What (V0) lacks for the semantic route is the modus ponens of `cut_mem_of_three`, a one-class
execution invariance in `𝒰ᵒ`. -/

section Semantic

open ProbeV0 ProbeB2

/-- **The flip of `[+ℓ(X)]` at `ℓ` is `[−ℓ(X)]`.** -/
theorem flipAt_posS (ℓ : StableSite) :
    flipAt (· = ℓ) (posS ℓ X) = RawConstellation.ofList [unaryStar (ray false ℓ X)] := by
  unfold flipAt posS
  rw [RawConstellation.mapRays_ofList]
  simp only [List.map_cons, List.map_nil]
  congr 2
  unfold RawStar.mapRays unaryStar
  congr 1
  funext q
  exact flipRay_stableRay_of_mem (M := (· = ℓ)) rfl true

/-- **(V0)'s atoms are not flip-closed** (#317's hypothesis): `[+ℓ(X)] ∈ Ωᵒ_i(ℓ)`, and its flip
`[−ℓ(X)]` is not, since every member has a positive ray at `ℓ` (Probe-prev `member_sideΩ`). -/
theorem not_flipClosed_OΩ (i : Nat) (ℓ : StableSite) :
    OΩ i ℓ (posS ℓ X) ∧ ¬ OΩ i ℓ (flipAt (· = ℓ) (posS ℓ X)) := by
  refine ⟨gens_memO _ (.inl rfl), fun h => ?_⟩
  obtain ⟨s, r, hS, hne, -⟩ := member_sideΩ h
  have hr := hS.special hne
  rw [flipAt_posS] at hr
  obtain ⟨-, -, he⟩ := unary_rayRef hr
  exact absurd (ray_inj he).1 (by decide)

/-- **(V0)'s atoms leave (c)'s universe**: the generator `[+ℓ(i·X)] ∈ Ωᵒ_i(ℓ)` has a ray of a site
colour at no stable location, its payload not being a variable, so it is located at no set of
sites. So `Ωᵒ_i` is no behaviour of #302's located bases, whose members are located. -/
theorem OΩ_not_located (i : Nat) (ℓ : StableSite) (L : StableSite → Prop) :
    OΩ i ℓ (posS ℓ (dot (idxTerm i) X)) ∧
      ¬ stableLocations.LocatedAt L selectStable (posS ℓ (dot (idxTerm i) X)) := by
  refine ⟨gens_memO _ (.inr rfl), fun h => ?_⟩
  have href : (posS ℓ (dot (idxTerm i) X)).rayRef 0 0 = some (ray true ℓ (dot (idxTerm i) X)) :=
    rfl
  obtain ⟨r, -, hv⟩ := RawConstellation.exists_ray_of_rayRef href
  have hsel : HasSelectedColour selectStable r.value := by
    rw [hv]
    exact .inl ⟨ℓ, rfl⟩
  obtain ⟨ℓ', -, hat⟩ := h r hsel
  rw [hv] at hat
  obtain ⟨x, hx⟩ := underlying_of_stableAt hat
  have hx' : Term.app (.plain ℓ.colour) (fun _ => Term.underlying (dot (idxTerm i) X)) =
      Term.app (.plain ℓ'.colour) (fun _ => Term.var x) := hx
  injection hx' with hh ha
  injection hh with hc
  obtain rfl := StableSite.colour_injective hc
  have h0 := congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩
  rw [PlainTerm.underlying_eq (plainTerm_idxX i)] at h0
  unfold dot at h0
  cases h0

/-- **The literal at a leaf route**: the subformula at `π`, if atomic, is the literal at the leaf
`w·π`. -/
theorem litAt_of_at? : ∀ (C : Formula) (w : SequentVertex) {π : List Branch} {L : Formula},
    C.at? π = some L → L.IsAtomic = true →
      LitAt C w (.address (w.1, w.2 ++ π)) L (w.1, w.2 ++ π)
  | .atom _, w, [], _, h, _ => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
  | .negAtom _, w, [], _, h, _ => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
  | .atom _, _, _ :: _, _, h, _ => by simp [Formula.at?] at h
  | .negAtom _, _, _ :: _, _, h, _ => by simp [Formula.at?] at h
  | .tensor _ _, _, [], _, h, hL => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      cases hL
  | .par _ _, _, [], _, h, hL => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      cases hL
  | .tensor a _, w, .left :: π, _, h, hL => .inl (by
      have := litAt_of_at? a (child w .left) h hL
      simpa [child] using this)
  | .tensor _ b, w, .right :: π, _, h, hL => .inr (by
      have := litAt_of_at? b (child w .right) h hL
      simpa [child] using this)
  | .par a _, w, .left :: π, _, h, hL => .inl (by
      have := litAt_of_at? a (child w .left) h hL
      simpa [child] using this)
  | .par _ b, w, .right :: π, _, h, hL => .inr (by
      have := litAt_of_at? b (child w .right) h hL
      simpa [child] using this)

/-- Whether the subformula at a route is a positive atom. -/
def posAt (C : Formula) (π : List Branch) : Bool :=
  ((C.at? π).map Formula.IsPositiveAtom).getD false

/-- **The η-expansion's links, leaf by leaf**: at each leaf route, the pair of the two copies, the
positive one first. -/
theorem etaLinks_routes : ∀ (C : Formula) (w w' : SequentVertex),
    etaLinks C w w' = C.leafRoutes.map fun π =>
      if posAt C π then ((w.1, w.2 ++ π), (w'.1, w'.2 ++ π))
      else ((w'.1, w'.2 ++ π), (w.1, w.2 ++ π))
  | .atom _, w, w' => by simp [etaLinks, Formula.leafRoutes, posAt, Formula.IsPositiveAtom]
  | .negAtom _, w, w' => by simp [etaLinks, Formula.leafRoutes, posAt, Formula.IsPositiveAtom]
  | .tensor a b, w, w' => by
      rw [show etaLinks (.tensor a b) w w' = etaLinks a (child w .left) (child w' .left) ++
          etaLinks b (child w .right) (child w' .right) from rfl,
        etaLinks_routes a, etaLinks_routes b]
      simp only [Formula.leafRoutes, List.map_append, List.map_map]
      congr 1 <;> refine List.map_congr_left fun π _ => ?_ <;>
        simp only [Function.comp, child, List.append_assoc, List.singleton_append] <;> rfl
  | .par a b, w, w' => by
      rw [show etaLinks (.par a b) w w' = etaLinks a (child w .left) (child w' .left) ++
          etaLinks b (child w .right) (child w' .right) from rfl,
        etaLinks_routes a, etaLinks_routes b]
      simp only [Formula.leafRoutes, List.map_append, List.map_map]
      congr 1 <;> refine List.map_congr_left fun π _ => ?_ <;>
        simp only [Function.comp, child, List.append_assoc, List.singleton_append] <;> rfl

/-- **Lists equal star by star up to the order of each star's two ends.** -/
theorem ofPairs_map_samePair {α : Type} (f g : α → SignedSite × SignedSite) :
    ∀ (l : List α), (∀ a ∈ l, SamePair (f a) (g a).1 (g a).2) →
      (ofPairs (l.map f)).PresentationEquivalent (ofPairs (l.map g))
  | [], _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | a :: l, h => by
      obtain ⟨e₁⟩ := ofPairs_samePair_head (h a List.mem_cons_self) (l.map f)
      obtain ⟨e₂⟩ := ofPairs_cons_congr ((g a).1, (g a).2)
        (ofPairs_map_samePair f g l fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons]
      exact ⟨e₁.trans e₂⟩

/-- **The sign at a leaf of the cut's two formulas** is the literal's: `−` exactly at `Xᵢ^⊥`. -/
theorem cutNeg_route {A : Formula} {k m : Nat}
    (hap : PlacedApart [(A, (k, [])), (A.dual, (m, []))]) {π : List Branch} {L : Formula}
    (hL : A.at? π = some L) (hLa : L.IsAtomic = true) :
    (cutNeg A k m (.address (k, π)) ↔ litSign L = false) ∧
      (cutNeg A k m (.address (m, π)) ↔ litSign L.dual = false) := by
  have l₁ := litAt_of_at? A (k, []) hL hLa
  have hL' : A.dual.at? π = some L.dual := by rw [Formula.at?_dual, hL]; rfl
  have l₂ := litAt_of_at? A.dual (m, []) hL' (isAtomic_dual hLa)
  simp only [List.nil_append] at l₁ l₂
  have p₁ := psg_lit hap ⟨_, List.mem_cons_self, _, l₁⟩
  have p₂ := psg_lit hap ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, l₂⟩
  unfold cutNeg
  rw [p₁, p₂]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **`K^pol_A` is (V0)'s polarised η-vehicle of `A^⊥`**, between `A^⊥`'s copy at `k` and `A`'s at
`m`, up to the order of each wire's two rays: no flip is involved. -/
theorem oneCutWiring_eta (A : Formula) {k m : Nat}
    (hap : PlacedApart [(A, (k, [])), (A.dual, (m, []))]) :
    (oneCutWiring A k m).PresentationEquivalent
      (oneLinkingVehicle (etaLinks A.dual (k, []) (m, []))) := by
  rw [oneLinkingVehicle_eq_ofPairs, etaLinks_routes, Formula.leafRoutes_dual, List.map_map]
  unfold oneCutWiring cutPairs
  rw [List.map_map, List.map_map]
  refine ofPairs_map_samePair _ _ A.leafRoutes fun π hπ => ?_
  obtain ⟨L, hL, hLa⟩ := at?_of_mem_routes A π (by rw [routes_eq_leafRoutes]; exact hπ)
  obtain ⟨hk, hm⟩ := cutNeg_route hap hL hLa
  have hL' : A.dual.at? π = some L.dual := by rw [Formula.at?_dual, hL]; rfl
  simp only [Function.comp, cutPairAt, flipSP, onePair, posAt, hL', List.nil_append]
  cases L with
  | atom i =>
      rw [flipSS_of_not_mem (by rw [hk]; simp [litSign]), flipSS_of_mem (by rw [hm]; rfl)]
      exact .inr rfl
  | negAtom i =>
      rw [flipSS_of_mem (by rw [hk]; rfl), flipSS_of_not_mem (by rw [hm]; simp [litSign, Formula.dual])]
      exact .inl rfl
  | tensor _ _ => cases hLa
  | par _ _ => cases hLa

/-- **`K^pol_A` is the identity of `⟦A⟧` as a member, with no flip**: at the root placement of
`⊢ A^⊥, A`, it lies in `⟦⊢ A^⊥, A⟧ᵒ` by (V0)'s identity soundness for `A^⊥`
(`identity_osequent_seq` through `eta_vehicle`). (c)'s `cutWiring_mem` needs #317's
flip-closure for the same fact. -/
theorem oneCutWiring_osequent (A : Formula) : osequent [A.dual, A] (oneCutWiring A 0 1) := by
  have hap : PlacedApart [(A, ((0 : Nat), ([] : List Branch))), (A.dual, (1, []))] :=
    rootPlacement_apart [A, A.dual] 0
  obtain ⟨e₁⟩ := oneCutWiring_eta A hap
  have h := sequent_osequent (etaDer A.dual) (etaDer_mixFree A.dual)
  have hv : (etaDer A.dual).oneVehicle = oneLinkingVehicle (etaLinks A.dual (0, []) (1, [])) := by
    show oneLinkingVehicle ((etaDer A.dual).links [(A.dual, (0, [])), (A.dual.dual, (1, []))]) = _
    rw [etaDer_links]
  rw [hv, Formula.dual_dual] at h
  exact osequent_of_equiv h e₁.symm

/-- **The polarised composite has at most one partner per ray**: its signed sites are distinct, so
the leafwise `K^pol_A` gives each interface ray one partner, for compound `A` as for atoms. -/
theorem oneComposite_atMostOnePartner {Γ Δ : List Formula} {A : Formula}
    (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ)) :
    (ofPairs (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).AtMostOnePartner selectStable := by
  have h₁ := d'.placedCorrect_left (Δ := Δ)
  have h₂ := d.placedCorrect_right (Γ := Γ)
  rw [oneCompositePairs_eq]
  have hnd := nodup_flipSP (N := allNeg Γ Δ A) (cutCompositePairs_nodup
    (PlacedCorrect.ends_left h₁) (PlacedCorrect.ends_right h₂) cut_leaves_nodup)
  exact fun {_ _ _} r s s' hd hd' => atMostOnePartner_ofPairs hnd r s s' hd hd'

end Semantic

end TranscendentalSyntax.MLL.ProbeV0Cut
