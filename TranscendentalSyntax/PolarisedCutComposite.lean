import TranscendentalSyntax.SignedPairFlip
import TranscendentalSyntax.LocatedOneClassOrientation

/-!
# The polarised cut composite, as #347's composite flipped at the negative leaves

Supporting lemmas (role S) for `PolarisedCutExecution`, #58 (C3, the (V0) cut experiment): the
polarised cut wiring, the polarised cut composite of two derivations as a list of binary stars, its
relation to #347's composite, and the edge count that makes the composed derivation MIX-free.
Syntax, lists of stars and presentations: no execution, basis or behaviour.

**The polarised cut wiring** (`oneCutWiring`, `K^pol_A`) is a reconstruction, not a source
definition (see `PolarisedCutExecution`): #312's `K_A` (`cutWiring`, one star
`[−(k, π)(X), −(m, π)(X)]` per leaf route `π` of `A`, `cutPairs`) with each star's sign flipped at
its negative leaf, the leaf of `Xᵢ^⊥` among the leaves of `A` at `k` and `A^⊥` at `m`
(`cutNegSites`, `oneCutWiring_eq_flipAt`). So the wire at `π` is `[−(k, π)(X), +(m, π)(X)]` where
`A` has `Xᵢ` and `[+(k, π)(X), −(m, π)(X)]` where `A` has `Xᵢ^⊥` (`oneCutWiring_negAtom` at a
negative atom): one positive and one negative ray, as the polarised vehicle's wires have. In the
cut's labels each ray is dual to the polarised vehicle's ray at its leaf, which is positive at a
leaf of `Xᵢ` and negative at a leaf of `Xᵢ^⊥`; read in `⊢ A^⊥, A`, with `A^⊥` at `k` and `A` at
`m`, each wire is positive at its leaf of `Xᵢ` and negative at its leaf of `Xᵢ^⊥`.

**The composite as a list** (`oneLinkPair`, `oneCompositePairs`, `oneCompose_presentationEquiv`).
The polarised link star `[+s_u(X), −s_v(X)]` of a pair (`oneLinkStar`) is the binary star of
`oneLinkPair`, so `oneLinkingVehicle L = ofPairs (L.map oneLinkPair)`
(`oneLinkingVehicle_eq_ofPairs`), and `P ⊎ K^pol_A ⊎ Q` presents the constellation of one list.

**#347's composite, flipped** (`oneCompositePairs_eq`). For the links of two derivations at #330's
placements (`cutLeft`, `cutRight`), the polarised composite is #347's composite
(`cutCompositePairs`: positive link stars, `linkPair`, with `K_A`'s negative ones) flipped at the
negative leaves of the whole cut placement (`cutAllNegSites`, `A`, `A^⊥` and `Γ, Δ` at their roots, `cutAll`): a link
of a derivation runs from a leaf of `Xᵢ` to one of `Xᵢ^⊥` (`links_literals`), so its star flips
into its polarised star (`linkPair_flip`); and at the interface the flips at the whole placement
and at the cut's two formulas agree (`cutAllNegSites_iff_cutNegSites`, `cutPairs_flip`), the leaves
of a leaf route of a formula being its leaf sites (`formulaSites_of_route`, `cutPair_apart`).

**The flipped composed linking** (`flipped_vehicle`). For a derivation `d₀` of `⊢ Γ, Δ` whose
linking is `L` up to orientation and order, the stars of `L` flipped at the negative leaves present
`d₀`'s polarised vehicle: `d₀`'s links have their leaf of `Xᵢ` first, and a list of pairs reoriented
star by star presents the same constellation (`ofPairs_reorient`, `ofPairs_cons_congr`).

**The edge count of the cut** (`mixFree_of_cut`). For MIX-free premises, a derivation of `⊢ Γ, Δ`
whose linking is a linking `L` of its leaves, up to orientation and order, is MIX-free, by the
library's edge count (`Derivation.edges_length`): a MIX rule would cost one edge, and the counts of
the premises and of `L` leave none to spare. The counts: a formula has one more vertex than twice
its leaves (`Formula.size_leafRoutes`), a binary connective of `A` is a ⊗ on one side of the cut and
a ⅋ on the other (`Formula.switchedEdges_dual`), and the leaves of a sequent are its formulas' leaf
routes (`length_leafVertices`), with `DerivationConnectedness`'s `Formula.size_dual`,
`length_linkEnds`, `sum_switchedEdges_rootPlacement` and `Derivation.mixCount_of_mixFree`.
These three counts mention #312's `Formula.leafRoutes`, which `DerivationConnectedness` does not
import, so they are here, beside their one client.

**Not claimed.** No statement here is about execution; the execution is `PolarisedCutExecution`'s.
`mixFree_of_cut` assumes the composed derivation's linking is a linking of `⊢ Γ, Δ`; it does not
construct it.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## The polarised cut composite as a list of binary stars -/

section Composite

/-- **The polarised link star `[+s_u(X), −s_v(X)]` as a pair** (`oneLinkStar`). -/
def oneLinkPair (e : SequentVertex × SequentVertex) : SignedSite × SignedSite :=
  ((true, .address e.1), (false, .address e.2))

theorem oneLinkingVehicle_eq_ofPairs (L : Links) :
    oneLinkingVehicle L = ofPairs (L.map oneLinkPair) := by
  unfold oneLinkingVehicle ofPairs
  rw [List.map_map]
  rfl

/-- **#312's cut stars**, `[−(k, π)(X), −(m, π)(X)]` for each leaf route `π` of `A`. -/
def cutPairs (A : Formula) (k m : Nat) : List (SignedSite × SignedSite) :=
  (A.leafRoutes.map (m, ·)).map (cutPairAt k)

/-- **The negative leaves of the cut's two formulas**, `A` at `(k, ε)` and `A^⊥` at `(m, ε)`: the
sites where the member sign is `−`. -/
def cutNegSites (A : Formula) (k m : Nat) : StableSite → Prop :=
  fun ℓ => placedSign [(A, (k, [])), (A.dual, (m, []))] ℓ = false

/-- **The polarised cut wiring `K^pol_A`**: #312's `K_A` with each star's sign flipped at its
negative leaf. One wire per leaf route `π` of `A`: `[−(k, π)(X), +(m, π)(X)]` where `A` has `Xᵢ`,
and `[+(k, π)(X), −(m, π)(X)]` where `A` has `Xᵢ^⊥`. So each wire has one positive and one negative
ray, as a polarised vehicle's wires have: in the cut's labels it is negative at its leaf of `Xᵢ` and
positive at its leaf of `Xᵢ^⊥`, dual to the polarised vehicle's ray at each leaf; read in
`⊢ A^⊥, A`, with `A^⊥` at `k` and `A` at `m`, it is positive at its leaf of `Xᵢ` and negative at
its leaf of `Xᵢ^⊥`, as a polarised vehicle's wires are. A reconstruction, not ES2022 Def 4.17's
`Φ^cut_S`. -/
noncomputable def oneCutWiring (A : Formula) (k m : Nat) : RawConstellation signature :=
  ofPairs ((cutPairs A k m).map (flipPairAt (cutNegSites A k m)))

/-- **It is the flip of #312's `K_A` at the negative leaves.** -/
theorem oneCutWiring_eq_flipAt (A : Formula) (k m : Nat) :
    oneCutWiring A k m = flipAt (cutNegSites A k m) (cutWiring A k m) := by
  rw [cutWiring_eq_ofPairs, flipAt_ofPairs]
  rfl

/-- **The polarised cut composite `P ⊎ K^pol_A ⊎ Q`**, as a list of binary stars. -/
noncomputable def oneCompositePairs (L₁ : Links) (A : Formula) (k m : Nat) (L₂ : Links) :
    List (SignedSite × SignedSite) :=
  L₁.map oneLinkPair ++ (cutPairs A k m).map (flipPairAt (cutNegSites A k m)) ++ L₂.map oneLinkPair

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
def cutAllNegSites (Γ Δ : List Formula) (A : Formula) : StableSite → Prop :=
  fun ℓ => placedSign (cutAll Γ Δ A) ℓ = false

theorem cutPair_apart (Γ Δ : List Formula) (A : Formula) :
    PlacedApart [(A, (Γ.length + Δ.length, [])), (A.dual, (Γ.length + Δ.length + 1, []))] :=
  (cutAll_apart Γ Δ A).sublist ((List.nil_sublist _).cons_cons _ |>.cons_cons _)

/-- **At the interface, the two flips agree**: a site of `A` at `n` or of `A^⊥` at `n + 1` is a
negative leaf of the whole placement exactly when it is one of the two cut formulas. -/
theorem cutAllNegSites_iff_cutNegSites {ℓ : StableSite}
    (h : formulaSites A (Γ.length + Δ.length, []) ℓ ∨
      formulaSites A.dual (Γ.length + Δ.length + 1, []) ℓ) :
    cutAllNegSites Γ Δ A ℓ ↔ cutNegSites A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) ℓ := by
  unfold cutAllNegSites cutNegSites
  rcases h with h | h
  · rw [placedSign_eq_leafSign (cutAll_apart Γ Δ A) (c := (A, (Γ.length + Δ.length, [])))
        List.mem_cons_self h,
      placedSign_eq_leafSign (cutPair_apart Γ Δ A) (c := (A, (Γ.length + Δ.length, [])))
        List.mem_cons_self h]
  · rw [placedSign_eq_leafSign (cutAll_apart Γ Δ A) (c := (A.dual, (Γ.length + Δ.length + 1, [])))
        (List.mem_cons_of_mem _ List.mem_cons_self) h,
      placedSign_eq_leafSign (cutPair_apart Γ Δ A) (c := (A.dual, (Γ.length + Δ.length + 1, [])))
        (List.mem_cons_of_mem _ List.mem_cons_self) h]

/-- **The cut stars flip alike** at the whole placement's negative leaves and at the cut's. -/
theorem cutPairs_flip (Γ Δ : List Formula) (A : Formula) :
    (cutPairs A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)).map
        (flipPairAt (cutAllNegSites Γ Δ A)) =
      (cutPairs A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)).map
        (flipPairAt (cutNegSites A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))) := by
  refine List.map_congr_left fun e he => ?_
  unfold cutPairs at he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu
  have h₁ := formulaSites_of_route A (Γ.length + Δ.length, []) hπ
  have h₂ := formulaSites_of_route A.dual (Γ.length + Δ.length + 1, [])
    (by rw [Formula.leafRoutes_dual]; exact hπ)
  simp only [List.nil_append] at h₁ h₂
  have e₁ := cutAllNegSites_iff_cutNegSites (Γ := Γ) (Δ := Δ) (.inl h₁)
  have e₂ := cutAllNegSites_iff_cutNegSites (Γ := Γ) (Δ := Δ) (.inr h₂)
  unfold flipPairAt cutPairAt
  dsimp only
  rw [flipSiteAt_congr (y := (false, StableSite.address (Γ.length + Δ.length, π))) e₁,
    flipSiteAt_congr (y := (false, StableSite.address (Γ.length + Δ.length + 1, π))) e₂]

/-- **A typed link of the placement flips into its polarised star**: positive first end, negative
second end. -/
theorem linkPair_flip {Θ : Placement} (hs : ∀ c ∈ Θ, c ∈ cutAll Γ Δ A)
    {e : SequentVertex × SequentVertex}
    (he : ∃ i, PlacedLiteral Θ (.address e.1) (.atom i) ∧
      PlacedLiteral Θ (.address e.2) (.negAtom i)) :
    flipPairAt (cutAllNegSites Γ Δ A) (linkPair e) = oneLinkPair e := by
  obtain ⟨i, h₁, h₂⟩ := he
  have p₁ := placedSign_eq_literalSign (cutAll_apart Γ Δ A) (h₁.mono hs)
  have p₂ := placedSign_eq_literalSign (cutAll_apart Γ Δ A) (h₂.mono hs)
  unfold flipPairAt linkPair oneLinkPair
  rw [flipSiteAt_of_not_mem (N := cutAllNegSites Γ Δ A) (by
      show ¬ (placedSign (cutAll Γ Δ A) (.address e.1) = false)
      rw [p₁]; simp [literalSign]),
    flipSiteAt_of_mem (N := cutAllNegSites Γ Δ A) (by
      show placedSign (cutAll Γ Δ A) (.address e.2) = false
      rw [p₂]; rfl)]
  rfl

/-- **The polarised composite is the flip of #347's composite at the negative leaves**, for the
links of two derivations placed as #330 places them. -/
theorem oneCompositePairs_eq (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ)) :
    oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)
        (d.links (cutRight Γ Δ A)) =
      (cutCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
        (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A))).map
          (flipPairAt (cutAllNegSites Γ Δ A)) := by
  unfold oneCompositePairs cutCompositePairs
  have hl : (d'.links (cutLeft Γ Δ A)).map oneLinkPair =
      (d'.links (cutLeft Γ Δ A)).map (flipPairAt (cutAllNegSites Γ Δ A) ∘ linkPair) :=
    List.map_congr_left fun e he => (linkPair_flip cutLeft_sub
      (links_literals d' _ (by simp [map_fst_rootPlacement]) e he)).symm
  have hr : (d.links (cutRight Γ Δ A)).map oneLinkPair =
      (d.links (cutRight Γ Δ A)).map (flipPairAt (cutAllNegSites Γ Δ A) ∘ linkPair) :=
    List.map_congr_left fun e he => (linkPair_flip cutRight_sub
      (links_literals d _ (by simp [map_fst_rootPlacement]) e he)).symm
  rw [hl, hr, ← cutPairs_flip]
  simp only [cutPairs, List.map_append, List.map_map]

end Composite

/-- **The polarised cut wiring of `Xᵢ^⊥`**: one wire, positive at `A`'s leaf, negative at `A^⊥`'s. -/
theorem oneCutWiring_negAtom (i k m : Nat) (hkm : k ≠ m) :
    oneCutWiring (.negAtom i) k m = ofPairs [((true, .address (k, [])), (false, .address (m, [])))] := by
  have hk : cutNegSites (.negAtom i) k m (.address (k, [])) := by
    show (leafSign (.negAtom i) (k, []) (.address (k, [])) &&
      (leafSign (.atom i) (m, []) (.address (k, [])) && true)) = false
    simp [leafSign, isNegativeLeaf]
  have hm : ¬ cutNegSites (.negAtom i) k m (.address (m, [])) := by
    show ¬ (leafSign (.negAtom i) (k, []) (.address (m, [])) &&
      (leafSign (.atom i) (m, []) (.address (m, [])) && true)) = false
    simp [leafSign, isNegativeLeaf, Ne.symm hkm]
  unfold oneCutWiring cutPairs
  simp only [Formula.leafRoutes, List.map_cons, List.map_nil, cutPairAt]
  unfold flipPairAt
  rw [flipSiteAt_of_mem (y := (false, .address (k, []))) hk,
    flipSiteAt_of_not_mem (y := (false, .address (m, []))) hm]
  rfl

/-! ## Counting: the composed linking's derivation has no MIX -/

section Count

theorem Formula.size_leafRoutes : ∀ A : Formula, A.size + 1 = 2 * A.leafRoutes.length
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      have ha := Formula.size_leafRoutes a
      have hb := Formula.size_leafRoutes b
      simp only [Formula.size, Formula.leafRoutes, List.length_append, List.length_map]
      omega

/-- **A ⊗ in `A` is a ⅋ in `A^⊥`**: two switched edges and one, for each binary connective. -/
theorem Formula.switchedEdges_dual : ∀ A : Formula,
    A.switchedEdges + A.dual.switchedEdges + 3 = 3 * A.leafRoutes.length
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      have ha := Formula.switchedEdges_dual a
      have hb := Formula.switchedEdges_dual b
      simp only [Formula.dual, Formula.switchedEdges, Formula.leafRoutes, List.length_append,
        List.length_map]
      omega

theorem length_leafVertices : ∀ (Γ : List Formula) (k : Nat),
    (leafVertices Γ k).length = (Γ.map fun C => C.leafRoutes.length).sum
  | [], _ => rfl
  | C :: Γ, k => by
      simp only [leafVertices, List.length_append, List.length_map, routes_eq_leafRoutes,
        length_leafVertices Γ (k + 1), List.map_cons, List.sum_cons]

variable {Γ Δ : List Formula} {A : Formula}

/-- **The composed linking's derivations have no MIX.** For MIX-free premises, a derivation of
`⊢ Γ, Δ` whose linking is a linking `L` of its leaves (the composed linking, in `cut_execution`),
up to orientation and order, is MIX-free: by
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
  rw [d'.mixCount_of_mixFree hm'] at e₁
  rw [d.mixCount_of_mixFree hm] at e₂
  simp only [placedEdges_length, List.map_cons, List.sum_cons, sum_switchedEdges_rootPlacement,
    List.map_append, List.sum_append, total, total_append, Formula.size_dual] at e₁ e₂ e₀
  -- the links
  have l₁ := ((d'.placedCorrect_left (Δ := Δ)).ends_left).length_eq
  have l₂ := ((d.placedCorrect_right (Γ := Γ)).ends_right).length_eq
  have l₀ := hlink.length_eq
  obtain ⟨L₀, hr, hp⟩ := hdL
  have hlen : d₀.linking.length = L.length := hr.length_eq.trans hp.length_eq
  rw [show (L.flatMap fun e => [e.1, e.2]) = linkEnds L from rfl, length_linkEnds,
    leafVertices_append, List.length_append, length_leafVertices, length_leafVertices] at l₀
  rw [length_linkEnds, List.length_append, length_leafVertices, List.length_map] at l₁ l₂
  have hs := Formula.size_leafRoutes A
  have hw := Formula.switchedEdges_dual A
  unfold Derivation.linking at hlen
  omega

end Count

/-! ## The flipped composed linking presents the composed derivation's polarised vehicle -/

section Vehicle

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
    (ofPairs ((L.map linkPair).map (flipPairAt (cutAllNegSites Γ Δ A)))).PresentationEquivalent
      d₀.oneVehicle := by
  obtain ⟨L₀, hr, hp⟩ := hdL
  have hsub : ∀ c ∈ rootPlacement (Γ ++ Δ) 0, c ∈ cutAll Γ Δ A :=
    fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  obtain ⟨a⟩ := ofPairs_perm ((hp.symm.map linkPair).map (flipPairAt (cutAllNegSites Γ Δ A)))
  rw [List.map_map, List.map_map] at a
  obtain ⟨b⟩ := ofPairs_reorient (flipPairAt (cutAllNegSites Γ Δ A) ∘ linkPair) oneLinkPair
    (fun _ => rfl) hr
    fun e he => (linkPair_flip hsub
      (links_literals d₀ _ (map_fst_rootPlacement _ _) e he)).symm
  rw [List.map_map]
  show (ofPairs _).PresentationEquivalent (oneLinkingVehicle d₀.linking)
  rw [oneLinkingVehicle_eq_ofPairs]
  exact ⟨a.trans b⟩

end Vehicle

end TranscendentalSyntax.MLL
