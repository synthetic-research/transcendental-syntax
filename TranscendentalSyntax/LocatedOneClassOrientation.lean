import TranscendentalSyntax.LocatedOneClassProperness
import TranscendentalSyntax.LocatedOneClassSoundness
import TranscendentalSyntax.LinkingVehicleInjectivity
import TranscendentalSyntax.ProofTranslation

/-!
# Orienting a linking by its labels, for the polarised vehicle

#58 (C3), the typed-orientation bridge that #350's review asked for. #350's one-class model uses a
polarised vehicle, one star `[+s_u(X), −s_v(X)]` per pair `(u, v)` (`oneLinkingVehicle`), and
#323's `LinkEquiv` identifies `(u, v)` with `(v, u)`, which this vehicle does not. This module is
representation infrastructure for that model: an orientation of a linking fixed by the leaves'
labels, a signed equivalence of linkings, and the transfer of the `LinkEquiv`-based results.
None of it is a source definition: ES2022 writes axioms as unordered links, and its vehicle
`Φ^ax_S` (Def 4.17, p. 36) puts two address rays in each axiom star, not polarised this way.

**The orientation** (`leafLabel`, `orient`): each pair of a linking `L` of `⊢ Γ` is turned so that
its first end is a leaf labelled by a positive atom `Xᵢ`. The labels are `Γ`'s, those of #315's
`seqLabel Γ` at the leaves (`leafLabel_eq_seqLabel`).
- `orient Γ L` is `L` up to `LinkEquiv` (`linkEquiv_orient`), and a linking of `⊢ Γ` with `L`
  (`isLinking_orient`); under #315's `JoinsDual Γ L` it is typed, `Xᵢ` first and `Xᵢ^⊥` second
  (`orient_typed`).
- **It is invariant** (`orient_signed`): under `JoinsDual Γ L`, `LinkEquiv L L'` gives
  `orient Γ L` and `orient Γ L'` equal up to the order of their pairs, with no flips.
- **Derivations are already oriented** (`Derivation.orient_linking`): `orient Γ d.linking` is
  `d.linking`, by the first ends of the axiom links (`links_first_atom`), a strengthening of
  #321's `links_typed`. #350's soundness proof does not use this: its axiom case reads the
  orientation off the placement `[(Xᵢ, u), (Xᵢ^⊥, v)]` directly; `Derivation.oneVehicle`'s
  docstring now cites this fact for the orientation of `d.linking`. With the invariance, a
  derivation whose linking is `L` up to `LinkEquiv` has the linking `orient Γ L` up to order,
  with no flips (`perm_orient`).

**The signed equivalence** (`SignedLinkEquiv`): the same pairs, up to order, with no flips. For
linkings of `⊢ Γ`, the polarised vehicles are equivalent presentations exactly when the linkings
are `SignedLinkEquiv` (`oneLinkingVehicle_injective`, `oneLinkingVehicle_presentationEquivalent_iff`),
as #348's `linkingVehicle_injective`, with each ray keeping its site and now its sign
(`oneLinkStar_variantMap`). Reversing a pair changes the vehicle
(`oneLinkingVehicle_not_swap`): `[(u, v)]` and `[(v, u)]` are `LinkEquiv`, and their polarised
vehicles are not equivalent presentations when `u ≠ v`.

**The bridge.** `depolarise` makes every negative colour at the head of a ray positive; it sends
`oneLinkingVehicle L` to #315's `linkingVehicle L` (`depolarise_oneLinkingVehicle`), so the
polarised vehicle of `orient Γ L` depolarises to a presentation of `linkingVehicle L`
(`depolarise_orient`). Under `JoinsDual`, the polarised vehicles of oriented linkings determine the
linkings up to `LinkEquiv`, exactly as the unpolarised ones do (`orient_presentationEquivalent_iff`,
`orient_presentationEquivalent_iff_linkingVehicle`). The `LinkEquiv`-based results transfer
through it:
- **#348**: vehicle injectivity, above, and the proof-like form (`orient_linkEquiv_of_presents`:
  two linkings whose oriented polarised vehicles present one `Φ` are `LinkEquiv`);
- **#333**: their structures are isomorphic along the identity (`orient_isoVia`);
- **derivations**: two derivations of `⊢ Γ` have equivalent polarised vehicles exactly when
  their linkings are `LinkEquiv` (`Derivation.oneVehicle_presentationEquivalent_iff`), and a
  derivation whose linking is `L` up to `LinkEquiv` has the polarised vehicle of `orient Γ L`
  (`Derivation.oneVehicle_orient`); so one-class soundness (`OneClassBasis.vehicle_mem`, #354's
  form without (N)) covers every typed linking that is a MIX-free derivation's up to `LinkEquiv`,
  at its oriented vehicle (`OneClassBasis.orient_mem`);
- **#344**: its statements (certification as `seqLabel Γ` exactly under `JoinsDual` up to
  `LinkEquiv`) are about linkings, not vehicles, so they apply unchanged to the linkings that the
  oriented polarised vehicles determine; nothing new is proved for them here.

The reading is presentation-theoretic: `PresentationEquivalent` is a bijection of occurrences,
multiplicities included, at the stable sites. No `linearBase` membership, execution or `hMGU` is
used, except in `OneClassBasis.orient_mem`, which is one-class soundness.

**Not claimed.** An orientation for linkings that are not typed (`orient` is defined for all,
but is typed and invariant only under `JoinsDual`); #347's cut composition for polarised vehicles;
anything about constellations that present no polarised vehicle of a linking; sets of entries.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## The labels of the leaves -/

/-- **The label of the leaf `x` of `⊢ Γ`**: the subformula at its position, #315's `seqLabel Γ`
there (`leafLabel_eq_seqLabel`). -/
def leafLabel (Γ : List Formula) (x : SequentVertex) : Formula :=
  subAtSeq Γ 0 (vertexPos Γ 0 0 x)

/-- **It is `seqLabel Γ` at the leaf's position.** -/
theorem leafLabel_eq_seqLabel {Γ : List Formula} {x : SequentVertex}
    (hx : x ∈ leafVertices Γ 0) : leafLabel Γ x = seqLabel Γ (pos Γ (vertexPos Γ 0 0 x)) := by
  have := vertexPos_lt' hx
  simp only [leafLabel, seqLabel, pos_val (Γ := Γ) (show vertexPos Γ 0 0 x < total Γ + 1 by omega)]

/-- **It is the formula at the vertex.** -/
theorem leafLabel_of_isVertex {Γ : List Formula} {x : SequentVertex} {C : Formula}
    (h : IsVertex Γ x C) : leafLabel Γ x = C := by
  obtain ⟨B, hB, hx⟩ := h
  exact (subAtSeq_vertexPos Γ 0 0 x (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hB) hx).2

/-- **A positive atom** `Xᵢ`. -/
def Formula.IsPositiveAtom : Formula → Bool
  | .atom _ => true
  | _ => false

/-! ## The orientation -/

/-- **A pair turned to put its positive atom first**, by the labels of `⊢ Γ`. -/
def orientPair (Γ : List Formula) (e : SequentVertex × SequentVertex) : SequentVertex × SequentVertex :=
  if (leafLabel Γ e.1).IsPositiveAtom then e else (e.2, e.1)

/-- **A linking oriented by the labels of `⊢ Γ`**: each pair with the leaf of `Xᵢ` first.
Representation infrastructure for #350's polarised vehicle, not a source definition. -/
def orient (Γ : List Formula) (L : Links) : Links :=
  L.map (orientPair Γ)

theorem reorient_orient (Γ : List Formula) : ∀ L : Links, Reorient L (orient Γ L)
  | [] => .nil
  | e :: L => .cons (by unfold orientPair; split <;> simp) (reorient_orient Γ L)

/-- **The oriented linking is the linking up to `LinkEquiv`.** -/
theorem linkEquiv_orient (Γ : List Formula) (L : Links) : LinkEquiv L (orient Γ L) :=
  LinkEquiv.of_reorient (reorient_orient Γ L)

/-- **It is a linking of `⊢ Γ`** when `L` is. -/
theorem isLinking_orient {Γ : List Formula} {L : Links} (hL : IsLinking Γ L) :
    IsLinking Γ (orient Γ L) := by
  obtain ⟨C, hC, hp⟩ := UnorientedPerm.of_linkEquiv (linkEquiv_orient Γ L)
  exact (hC.ends_perm.trans (hp.flatMap_right _)).symm.trans hL

/-- **A typed pair is oriented the same in both directions.** -/
theorem orientPair_swap {Γ : List Formula} {e : SequentVertex × SequentVertex}
    (hd : ∃ C, IsVertex Γ e.1 C ∧ C.IsAtomic = true ∧ IsVertex Γ e.2 C.dual) :
    orientPair Γ (e.2, e.1) = orientPair Γ e := by
  obtain ⟨C, h₁, hC, h₂⟩ := hd
  have l₁ := leafLabel_of_isVertex h₁
  have l₂ := leafLabel_of_isVertex h₂
  cases C <;> simp_all [Formula.IsAtomic, orientPair, Formula.dual, Formula.IsPositiveAtom]

/-- **`JoinsDual` does not see orientation or order.** -/
theorem joinsDual_of_linkEquiv {Γ : List Formula} {L L' : Links} (h : LinkEquiv L L')
    (hd : JoinsDual Γ L) : JoinsDual Γ L' := fun e' he' => by
  obtain ⟨e, he, h | h⟩ := (UnorientedPerm.of_linkEquiv h).mem he'
  · rw [h]
    exact hd e he
  · rw [h]
    obtain ⟨C, h₁, hC, h₂⟩ := hd e he
    refine ⟨C.dual, h₂, ?_, by rw [Formula.dual_dual]; exact h₁⟩
    cases C <;> simp_all [Formula.IsAtomic, Formula.dual]

theorem orient_eq_of_reorient {Γ : List Formula} {L L₀ : Links} (hr : Reorient L L₀)
    (hd : JoinsDual Γ L) : orient Γ L = orient Γ L₀ := by
  induction hr with
  | nil => rfl
  | @cons e f L L' hf _ ih =>
      simp only [orient, List.map_cons] at ih ⊢
      rw [ih fun x hx => hd x (List.mem_cons_of_mem _ hx)]
      rcases hf with rfl | rfl
      · rfl
      · rw [orientPair_swap (hd _ List.mem_cons_self)]

/-- **Under `JoinsDual`, the oriented linking is typed**: `Xᵢ` first, `Xᵢ^⊥` second. -/
theorem orient_typed {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L) :
    ∀ e ∈ orient Γ L, ∃ i, IsVertex Γ e.1 (.atom i) ∧ IsVertex Γ e.2 (.negAtom i) := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨C, h₁, hC, h₂⟩ := hd e₀ he₀
  have l₁ := leafLabel_of_isVertex h₁
  cases C with
  | atom i =>
      simp only [Formula.dual] at h₂
      exact ⟨i, by simp [orientPair, l₁, Formula.IsPositiveAtom, h₁, h₂]⟩
  | negAtom i =>
      simp only [Formula.dual] at h₂
      exact ⟨i, by simp [orientPair, l₁, Formula.IsPositiveAtom, h₁, h₂]⟩
  | tensor => cases hC
  | par => cases hC

/-- **A linking whose first ends are positive atoms is oriented.** -/
theorem orient_eq_self {Γ : List Formula} {L : Links}
    (h : ∀ e ∈ L, ∃ i, IsVertex Γ e.1 (.atom i)) : orient Γ L = L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      obtain ⟨i, hi⟩ := h e List.mem_cons_self
      simp only [orient, List.map_cons] at ih ⊢
      rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
      simp [orientPair, leafLabel_of_isVertex hi, Formula.IsPositiveAtom]

/-! ## The signed equivalence -/

/-- **`L` and `L'` are the same pairs up to order, with no flips.** Representation infrastructure
for #350's polarised vehicle, not a source definition. -/
def SignedLinkEquiv (L L' : Links) : Prop := L.Perm L'

/-- **Signed equivalence is `LinkEquiv` with no flips.** -/
theorem SignedLinkEquiv.linkEquiv {L L' : Links} (h : SignedLinkEquiv L L') : LinkEquiv L L' :=
  ⟨L, Reorient.refl L, h⟩

/-- **The orientation is invariant**: under `JoinsDual Γ L`, linkings equal up to `LinkEquiv`
have oriented linkings equal up to order, with no flips. -/
theorem orient_signed {Γ : List Formula} {L L' : Links} (h : LinkEquiv L L')
    (hd : JoinsDual Γ L) : SignedLinkEquiv (orient Γ L) (orient Γ L') := by
  obtain ⟨L₀, hr, hp⟩ := h
  rw [orient_eq_of_reorient hr hd]
  exact hp.map _

/-! ## Derivations are oriented -/

/-- **The first end of each axiom link is a positive atom**, at a vertex of the placement: the
axiom `⊢ Xᵢ, Xᵢ^⊥` gives `(u, v)` with `Xᵢ` at `u`. A strengthening of #321's `links_typed`. -/
theorem links_first_atom : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ e ∈ d.links Θ, ∃ i, PlacedVertex Θ e.1 (.atom i)
  | _, .ax i, Θ, hΘ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        intro e he
        simp only [Derivation.links, List.mem_singleton] at he
        subst he
        exact ⟨i, _, List.mem_cons_self, [], by simp, rfl⟩
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        obtain ⟨i, h₁⟩ := links_first_atom d _ (by simp [hΘ]) e he
        obtain ⟨c, hc, π, ex, hπ⟩ := h₁
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨i, PlacedVertex.child (b := .left) (by simp [Formula.at?])
            ⟨_, List.mem_cons_self, π, ex, hπ⟩⟩
        · exact ⟨i, PlacedVertex.child (D := B) (b := .right) (by simp [Formula.at?])
            (PlacedVertex.mono (Θ := (B, child w .right) :: Θ) (fun c h => h)
              ⟨c, hc, π, ex, hπ⟩)⟩
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨i, h₁⟩ := links_first_atom d₁ _
            (by simp only [List.map_cons, map_fst_take hΘ]) e he
          exact ⟨i, PlacedVertex.child (D := A) (b := .left) (by simp [Formula.at?])
            (PlacedVertex.mono (fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hc)) h₁)⟩
        · obtain ⟨i, h₁⟩ := links_first_atom d₂ _
            (by simp only [List.map_cons, map_fst_drop hΘ]) e he
          exact ⟨i, PlacedVertex.child (D := B) (b := .right) (by simp [Formula.at?])
            (PlacedVertex.mono (fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop hc)) h₁)⟩
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ => by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, h₁⟩ := links_first_atom d₁ _ (map_fst_take hΘ) e he
        exact ⟨i, h₁.mono fun _ => List.mem_of_mem_take⟩
      · obtain ⟨i, h₁⟩ := links_first_atom d₂ _ (map_fst_drop hΘ) e he
        exact ⟨i, h₁.mono fun _ => List.mem_of_mem_drop⟩
  | _, .exch Γ d, Θ, hΘ => fun e he => by
      obtain ⟨i, h₁⟩ := links_first_atom d _ (by rw [map_swapAt, hΘ, swapAt_append]) e he
      exact ⟨i, h₁.mono fun c => (swapAt_perm Γ.length Θ).mem_iff.mp⟩

/-- **A derivation's linking is oriented**: `orient Γ d.linking = d.linking`. -/
theorem Derivation.orient_linking {Γ : List Formula} (d : Derivation Γ) :
    orient Γ d.linking = d.linking :=
  orient_eq_self fun e he =>
    let ⟨i, h⟩ := links_first_atom d _ (map_fst_rootPlacement Γ 0) e he
    ⟨i, isVertex_of_placedVertex h⟩

/-- **A derivation's linking is the oriented linking of its proof net, up to order, with no
flips**: when `d.linking` is `L` up to orientation and order (`LinkEquiv`), it is `orient Θ L` up
to the order of the pairs. By `orient_signed`, which applies since a derivation's linking joins
dual atoms, and `Derivation.orient_linking`. The linking form of `Derivation.oneVehicle_orient`. -/
theorem perm_orient {Θ : List Formula} (d : Derivation Θ) {L : Links} (h : LinkEquiv d.linking L) :
    d.linking.Perm (orient Θ L) := by
  have hs := orient_signed h d.joinsDual
  rwa [d.orient_linking] at hs

/-! ## The polarised vehicle determines a signed linking -/

/-- **A renaming keeps a stable ray's sign and site.** -/
theorem sign_vertex_eq_of_rename {ρ : Nat → Nat} {b b' : Bool} {w w' : SequentVertex}
    (h : Term.rename ρ (stableRay b (.address w)) = stableRay b' (.address w')) :
    b = b' ∧ w = w' := by
  refine ⟨?_, ?_⟩
  · unfold stableRay colouredBy Term.rename at h
    injection h with h₁
    injection h₁
  · have := site_eq_of_rename_stableRay h
    injection this

/-- **A polarised link star is its two sites, in order**: a variant map between the polarised
link stars at `(u, v)` and at `(u', v')` makes `(u', v')` equal to `(u, v)`. -/
theorem oneLinkStar_variantMap {u v u' v' : SequentVertex}
    (m : (oneLinkStar u v).VariantMap (oneLinkStar u' v')) : (u', v') = (u, v) := by
  have h0 := m.maps ⟨0, Nat.zero_lt_succ 1⟩
  have h1 := m.maps ⟨1, Nat.lt_succ_self 1⟩
  revert h0 h1
  generalize m.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ = i
  generalize m.rays.forward ⟨1, Nat.lt_succ_self 1⟩ = j
  intro h0 h1
  match i, j, h0, h1 with
  | ⟨1, _⟩, _, h0, _ => exact nomatch (sign_vertex_eq_of_rename h0).1
  | ⟨0, _⟩, ⟨0, _⟩, _, h1 => exact nomatch (sign_vertex_eq_of_rename h1).1
  | ⟨0, _⟩, ⟨1, _⟩, h0, h1 =>
      rw [(sign_vertex_eq_of_rename h0).2, (sign_vertex_eq_of_rename h1).2]

theorem oneLinkingVehicle_apply (L : Links) (i : Nat) :
    oneLinkingVehicle L i = (L[i]?).map fun e => oneLinkStar e.1 e.2 := by
  simp [oneLinkingVehicle, RawConstellation.ofList]

/-- **Each pair of `L` is a pair of `L'`, in the same orientation**, when their polarised vehicles
are equivalent presentations. -/
theorem mem_of_oneLinkingVehicle_presentationEquiv {L L' : Links}
    (e : (oneLinkingVehicle L).PresentationEquiv (oneLinkingVehicle L')) : ∀ p ∈ L, p ∈ L' := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hsome : (oneLinkingVehicle L i).isSome := by simp [oneLinkingVehicle_apply, hi]
  let o : (oneLinkingVehicle L).Occurrence := ⟨i, hsome⟩
  have m := e.star o
  generalize e.occurrence.forward o = o' at m
  obtain ⟨j, hj⟩ := o'
  have hj' : j < L'.length := by
    rw [oneLinkingVehicle_apply] at hj
    rcases Nat.lt_or_ge j L'.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hs : (oneLinkingVehicle L).starAt o = oneLinkStar L[i].1 L[i].2 := by
    simp [RawConstellation.starAt, o, oneLinkingVehicle_apply, hi]
  have hs' : (oneLinkingVehicle L').starAt ⟨j, hj⟩ = oneLinkStar L'[j].1 L'[j].2 := by
    simp [RawConstellation.starAt, oneLinkingVehicle_apply, hj']
  rw [hs, hs'] at m
  have h' : L'[j] = L[i] := oneLinkStar_variantMap m
  exact h' ▸ List.getElem_mem hj'

/-- **Polarised vehicle injectivity**: two linkings of the leaves of `⊢ Γ` whose polarised
vehicles are equivalent presentations (counting occurrences, at the stable sites) are the same
pairs up to order, with no flips. -/
theorem oneLinkingVehicle_injective {Γ : List Formula} {L L' : Links} (hL : IsLinking Γ L)
    (hL' : IsLinking Γ L')
    (h : (oneLinkingVehicle L).PresentationEquivalent (oneLinkingVehicle L')) :
    SignedLinkEquiv L L' := by
  obtain ⟨e⟩ := h
  refine perm_of_nodup_subset (nodup_of_nodup_ends (hL.nodup_iff.mpr (leafVertices_nodup Γ 0)))
    (mem_of_oneLinkingVehicle_presentationEquiv e) ?_
  have := hL.length_eq.trans hL'.length_eq.symm
  rw [linkingEnds_length, linkingEnds_length] at this
  omega

/-- **Signed-equivalent linkings have equivalent polarised vehicles.** -/
theorem oneLinkingVehicle_presentationEquivalent {L L' : Links} (h : SignedLinkEquiv L L') :
    (oneLinkingVehicle L).PresentationEquivalent (oneLinkingVehicle L') :=
  RawConstellation.ofList_perm (h.map _)

/-- **Up to presentation, the polarised vehicle of a linking of `⊢ Γ` is the linking up to
`SignedLinkEquiv`.** -/
theorem oneLinkingVehicle_presentationEquivalent_iff {Γ : List Formula} {L L' : Links}
    (hL : IsLinking Γ L) (hL' : IsLinking Γ L') :
    (oneLinkingVehicle L).PresentationEquivalent (oneLinkingVehicle L') ↔ SignedLinkEquiv L L' :=
  ⟨oneLinkingVehicle_injective hL hL', oneLinkingVehicle_presentationEquivalent⟩

/-- **Reversing a pair changes the polarised vehicle**: `[(u, v)]` and `[(v, u)]` are `LinkEquiv`
(#323's `LinkEquiv.swap`), and for `u ≠ v` their polarised vehicles are not equivalent
presentations. -/
theorem oneLinkingVehicle_not_swap {u v : SequentVertex} (huv : u ≠ v) :
    ¬ (oneLinkingVehicle [(u, v)]).PresentationEquivalent (oneLinkingVehicle [(v, u)]) :=
  fun ⟨e⟩ => by
    have := mem_of_oneLinkingVehicle_presentationEquiv e (u, v) List.mem_cons_self
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    exact huv this.1

/-! ## The bridge to the unpolarised vehicle -/

/-- **A ray with its head colour made positive**; other rays are unchanged. -/
def depolariseRay {σ : Signature} : Term σ → Term σ
  | .app (.colour _ f hf) args => .app (.colour true f hf) args
  | t => t

/-- **A constellation with the head colour of each ray made positive.** On a polarised vehicle it
flips the rays of the negative ends. It is a representation projection, used only on the image of
`oneLinkingVehicle` (`depolarise_oneLinkingVehicle`): it is not shown to preserve execution,
polarity or orthogonality on general constellations, and no naturality is claimed. -/
def depolarise {σ : Signature} (Φ : RawConstellation σ) : RawConstellation σ :=
  fun i => (Φ i).map fun s => ⟨s.1, fun k => depolariseRay (s.2 k)⟩

/-- **It sends the polarised vehicle of a linking to #315's vehicle of the same linking.** -/
theorem depolarise_oneLinkingVehicle (L : Links) :
    depolarise (oneLinkingVehicle L) = linkingVehicle L := by
  funext i
  simp only [depolarise, oneLinkingVehicle_apply, linkingVehicle, RawConstellation.ofList,
    List.getElem?_map, Option.map_map]
  congr 1
  funext e
  show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext k
  simp only [oneLinkStar, binaryStar]
  split <;> rfl

/-- **The bridge**: the polarised vehicle of the oriented linking depolarises to a presentation of
#315's vehicle of `L`. -/
theorem depolarise_orient (Γ : List Formula) (L : Links) :
    (depolarise (oneLinkingVehicle (orient Γ L))).PresentationEquivalent (linkingVehicle L) := by
  rw [depolarise_oneLinkingVehicle]
  exact linkingVehicle_presentationEquivalent (linkEquiv_orient Γ L).symm

/-- **The oriented polarised vehicles determine the linkings up to `LinkEquiv`**, for typed
linkings of `⊢ Γ`: #348's vehicle injectivity, transferred. -/
theorem orient_presentationEquivalent_iff {Γ : List Formula} {L L' : Links} (hL : IsLinking Γ L)
    (hL' : IsLinking Γ L') (hd : JoinsDual Γ L) :
    (oneLinkingVehicle (orient Γ L)).PresentationEquivalent (oneLinkingVehicle (orient Γ L')) ↔
      LinkEquiv L L' :=
  ⟨fun h => (linkEquiv_orient Γ L).trans ((oneLinkingVehicle_injective (isLinking_orient hL)
      (isLinking_orient hL') h).linkEquiv.trans (linkEquiv_orient Γ L').symm),
    fun h => oneLinkingVehicle_presentationEquivalent (orient_signed h hd)⟩

/-- **The oriented polarised vehicles are equivalent exactly when the unpolarised ones are**, for
typed linkings of `⊢ Γ`. -/
theorem orient_presentationEquivalent_iff_linkingVehicle {Γ : List Formula} {L L' : Links}
    (hL : IsLinking Γ L) (hL' : IsLinking Γ L') (hd : JoinsDual Γ L) :
    (oneLinkingVehicle (orient Γ L)).PresentationEquivalent (oneLinkingVehicle (orient Γ L')) ↔
      (linkingVehicle L).PresentationEquivalent (linkingVehicle L') :=
  (orient_presentationEquivalent_iff hL hL' hd).trans
    (linkingVehicle_presentationEquivalent_iff hL hL').symm

/-! ## Transfers -/

/-- **The oriented polarised vehicle determines the linking**, up to `LinkEquiv`: #348's
`LocatedProofLike.linkEquiv`, transferred. -/
theorem orient_linkEquiv_of_presents {Γ : List Formula} {Φ : RawConstellation signature}
    {L L' : Links} (hL : IsLinking Γ L) (hL' : IsLinking Γ L') (hd : JoinsDual Γ L)
    (hΦ : Φ.PresentationEquivalent (oneLinkingVehicle (orient Γ L)))
    (hΦ' : Φ.PresentationEquivalent (oneLinkingVehicle (orient Γ L'))) : LinkEquiv L L' := by
  obtain ⟨e⟩ := hΦ
  obtain ⟨e'⟩ := hΦ'
  exact (orient_presentationEquivalent_iff hL hL' hd).mp ⟨e.symm.trans e'⟩

/-- **Equivalent oriented polarised vehicles give isomorphic structures**, along the identity:
#333's `isoVia_id_of_linkEquiv`, transferred. -/
theorem orient_isoVia {Γ : List Formula} {L L' : Links} (hL : IsLinking Γ L)
    (hL' : IsLinking Γ L') (hd : JoinsDual Γ L)
    (h : (oneLinkingVehicle (orient Γ L)).PresentationEquivalent (oneLinkingVehicle (orient Γ L'))) :
    ProofStructure.IsoVia id (structureOf Γ L) (structureOf Γ L') :=
  isoVia_id_of_linkEquiv ((orient_presentationEquivalent_iff hL hL' hd).mp h)

/-- **A derivation's polarised vehicle is that of the oriented linking**, for any typed linking
equal to its linking up to `LinkEquiv`. -/
theorem Derivation.oneVehicle_orient {Γ : List Formula} (d : Derivation Γ) {L : Links}
    (h : LinkEquiv d.linking L) :
    d.oneVehicle.PresentationEquivalent (oneLinkingVehicle (orient Γ L)) := by
  have := oneLinkingVehicle_presentationEquivalent (orient_signed h d.joinsDual)
  rwa [d.orient_linking] at this

/-- **Two derivations of `⊢ Γ` have equivalent polarised vehicles exactly when their linkings are
`LinkEquiv`.** -/
theorem Derivation.oneVehicle_presentationEquivalent_iff {Γ : List Formula}
    (d d' : Derivation Γ) :
    d.oneVehicle.PresentationEquivalent d'.oneVehicle ↔ LinkEquiv d.linking d'.linking := by
  have := orient_presentationEquivalent_iff d.isLinking d'.isLinking d.joinsDual
  rwa [d.orient_linking, d'.orient_linking] at this

/-- **One-class soundness at the oriented vehicle of a typed linking**: over a one-class basis
realising the axioms, if a MIX-free derivation has the linking `L` up to `LinkEquiv`, the polarised
vehicle of `orient Γ L` lies in `⟦⊢ Γ⟧¹`. -/
theorem OneClassBasis.orient_mem (Ω : OneClassBasis) (hax : Ω.AxiomRealised) {Γ : List Formula}
    (d : Derivation Γ) (hm : d.MixFree) {L : Links}
    (h : LinkEquiv d.linking L) : Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) := by
  obtain ⟨e⟩ := d.oneVehicle_orient h
  exact Ω.placed_of_equiv e (Ω.vehicle_mem hax d hm)

end TranscendentalSyntax.MLL
