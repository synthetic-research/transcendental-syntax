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
labels, a signed equivalence of linkings, the transfer of the `LinkEquiv`-based results, and the
signs and literals at the leaves, which the polarised vehicle's rays carry.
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

**The signs and literals of the leaves** (`isNegativeLeaf`, `leafSign`, `HasLeafSigns`,
`LiteralAt`, `literalSign`). At the leaf sites of a formula `C` placed at an address `w`
(`formulaSites`), a leaf of `Xᵢ` has the sign `true` (`+`) and a leaf of `Xᵢ^⊥` the sign `false`
(`−`), the signs of `oneLinkStar`'s rays at the two ends of an axiom link; `leafSign C w` is `true`
off the leaves. A sign map has the leaf signs of `C` (`HasLeafSigns`) when it agrees with `leafSign C w`
at the leaves (`hasLeafSigns_of_agree`). The dual exchanges the signs at the leaves
(`isNegativeLeaf_dual`, `leafSign_dual`, `hasLeafSigns_dual`), and a leaf carries one literal
(`literalAt_unique`). For a placement (`placedSign`, `PlacedLiteral`, `PlacedAtom`), at most one
entry of an apart placement holds a site (`PlacedApart.entry_unique`), so the sign at the site is
that entry's (`placedSign_eq_leafSign`) and its literal's (`placedSign_eq_literalSign`), and the
site carries one literal and one atom index (`placedLiteral_unique`, `placedAtom_unique`).

**Derivations link dual literals** (`links_literals`): at every placement of its conclusions, each
axiom link of a derivation joins a leaf of `Xᵢ`, its first end, to a leaf of `Xᵢ^⊥`, the literal
form of `links_first_atom`. A derivation has a link at every such placement
(`Derivation.links_ne_nil`); the ends of its linking are distinct
(`Derivation.linking_ends_nodup`), and its pairs join dual literals of its root placement
(`Derivation.linking_literals`). The polarised vehicle of a linking `L` has a star exactly below
the length of `L` (`oneLinkingVehicle_isSome_iff`, `oneLinkingVehicle_supportBelow`), so a
derivation's polarised vehicle has a star (`Derivation.exists_oneVehicle_isSome`). These are facts
about the syntax alone; they arose in #58's C3 (V0) experiment.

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

/-- **A leaf is a vertex with its label.** -/
theorem isVertex_leafLabel {Γ : List Formula} {x : SequentVertex} (hx : x ∈ leafVertices Γ 0) :
    IsVertex Γ x (leafLabel Γ x) := by
  obtain ⟨C, hC, -⟩ := mem_leafVertices_iff.mp hx
  rw [leafLabel_of_isVertex hC]
  exact hC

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

/-- **A constellation whose stars are the link stars of a pair function presents their vehicle**,
the pairs listed by the stars' indices: the enumeration of the localised stellar model's
`exists_vehicle_of_wireShaped`, with the pairs given. -/
theorem presents_of_pairs {Φ : RawConstellation signature} {N : Nat} (hN : Φ.SupportBelow N)
    (pair : Nat → SequentVertex × SequentVertex)
    (hpair : ∀ k s, Φ k = some s → Nonempty (s.VariantMap (oneLinkStar (pair k).1 (pair k).2))) :
    Φ.PresentationEquivalent
      (oneLinkingVehicle (((List.range N).filter fun k => (Φ k).isSome).map pair)) := by
  let enum : List Nat := (List.range N).filter fun k => (Φ k).isSome
  have hmem : ∀ k, k ∈ enum ↔ (Φ k).isSome := fun k => by
    simp only [enum, List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hnd : enum.Nodup := List.nodup_range.filter _
  have happ : ∀ j, oneLinkingVehicle (enum.map pair) j =
      (enum[j]?).map fun k => oneLinkStar (pair k).1 (pair k).2 := fun j => by
    rw [oneLinkingVehicle_apply, List.getElem?_map, Option.map_map]
    rfl
  have hlt : ∀ j, (oneLinkingVehicle (enum.map pair) j).isSome → j < enum.length := fun j h => by
    rw [happ] at h
    rcases Nat.lt_or_ge j enum.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  have hsome : ∀ j, j < enum.length → (oneLinkingVehicle (enum.map pair) j).isSome := fun j h => by
    rw [happ, List.getElem?_eq_getElem h]
    rfl
  have hidx : ∀ k, (Φ k).isSome → enum.idxOf k < enum.length := fun k h =>
    List.idxOf_lt_length_of_mem ((hmem k).mpr h)
  refine ⟨{
    occurrence :=
      { forward := fun o => ⟨enum.idxOf o.val, hsome _ (hidx o.val o.property)⟩
        backward := fun o => ⟨enum[o.val]'(hlt _ o.property),
          (hmem _).mp (List.getElem_mem _)⟩
        leftInv := fun o => Subtype.ext (List.getElem_idxOf (hidx o.val o.property))
        rightInv := fun o => Subtype.ext (hnd.idxOf_getElem _ (hlt _ o.property)) }
    star := fun o => Classical.choice ?_ }⟩
  obtain ⟨k, hk⟩ := o
  have h₁ : Φ k = some (Φ.starAt ⟨k, hk⟩) := (Option.some_get hk).symm
  have h₂ : (oneLinkingVehicle (enum.map pair)).starAt
      ⟨enum.idxOf k, hsome _ (hidx k hk)⟩ = oneLinkStar (pair k).1 (pair k).2 := by
    have := happ (enum.idxOf k)
    rw [List.getElem?_eq_getElem (hidx k hk), List.getElem_idxOf (hidx k hk)] at this
    simp [RawConstellation.starAt, this]
  show Nonempty ((Φ.starAt ⟨k, hk⟩).VariantMap ((oneLinkingVehicle (enum.map pair)).starAt
    ⟨enum.idxOf k, hsome _ (hidx k hk)⟩))
  rw [h₂]
  exact hpair k _ h₁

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

/-! ## The signs and literals of the leaves

The leaves of a formula `C` placed at the address `w` are the address sites of its literals
(`formulaSites`). A leaf of `Xᵢ` has the sign `+` and a leaf of `Xᵢ^⊥` the sign `−`, the signs of
the rays of `oneLinkStar` at the two ends of an axiom link. -/

section Leaves

/-- **Whether `ℓ` is a negative leaf of `C` at `w`**: the address site of a leaf `Xᵢ^⊥`. -/
def isNegativeLeaf : Formula → SequentVertex → StableSite → Bool
  | .atom _, _, _ => false
  | .negAtom _, w, ℓ => decide (ℓ = .address w)
  | .tensor a b, w, ℓ =>
      isNegativeLeaf a (child w .left) ℓ || isNegativeLeaf b (child w .right) ℓ
  | .par a b, w, ℓ =>
      isNegativeLeaf a (child w .left) ℓ || isNegativeLeaf b (child w .right) ℓ

/-- **A negative leaf is a leaf.** -/
theorem formulaSites_of_isNegativeLeaf : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    isNegativeLeaf C w ℓ = true → formulaSites C w ℓ
  | .atom _, _, _, h => by simp [isNegativeLeaf] at h
  | .negAtom _, w, ℓ, h => by simp only [isNegativeLeaf, decide_eq_true_eq] at h; exact h
  | .tensor a b, w, ℓ, h => by
      simp only [isNegativeLeaf, Bool.or_eq_true] at h
      exact h.elim (fun h => .inl (formulaSites_of_isNegativeLeaf a _ ℓ h))
        (fun h => .inr (formulaSites_of_isNegativeLeaf b _ ℓ h))
  | .par a b, w, ℓ, h => by
      simp only [isNegativeLeaf, Bool.or_eq_true] at h
      exact h.elim (fun h => .inl (formulaSites_of_isNegativeLeaf a _ ℓ h))
        (fun h => .inr (formulaSites_of_isNegativeLeaf b _ ℓ h))

/-- **Off the leaves, no negative leaf.** -/
theorem isNegativeLeaf_of_not_formulaSites (C : Formula) (w : SequentVertex) (ℓ : StableSite)
    (h : ¬ formulaSites C w ℓ) : isNegativeLeaf C w ℓ = false := by
  cases e : isNegativeLeaf C w ℓ
  · rfl
  · exact (h (formulaSites_of_isNegativeLeaf C w ℓ e)).elim

/-- **At a leaf, the dual exchanges the negative leaves and the others.** -/
theorem isNegativeLeaf_dual : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ → isNegativeLeaf C.dual w ℓ = !isNegativeLeaf C w ℓ
  | .atom _, _, _, h => by simp [Formula.dual, isNegativeLeaf]; exact h
  | .negAtom _, _, _, h => by simp [Formula.dual, isNegativeLeaf]; exact h
  | .tensor a b, w, ℓ, h => by
      simp only [Formula.dual, isNegativeLeaf]
      rcases h with h | h
      · have h' : ¬ formulaSites b (child w .right) ℓ := formulaSites_apart a b w ℓ h
        rw [isNegativeLeaf_dual a _ ℓ h, isNegativeLeaf_of_not_formulaSites b _ ℓ h',
          isNegativeLeaf_of_not_formulaSites b.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp
      · have h' : ¬ formulaSites a (child w .left) ℓ := fun h'' => formulaSites_apart a b w ℓ h'' h
        rw [isNegativeLeaf_dual b _ ℓ h, isNegativeLeaf_of_not_formulaSites a _ ℓ h',
          isNegativeLeaf_of_not_formulaSites a.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp
  | .par a b, w, ℓ, h => by
      simp only [Formula.dual, isNegativeLeaf]
      rcases h with h | h
      · have h' : ¬ formulaSites b (child w .right) ℓ := formulaSites_apart a b w ℓ h
        rw [isNegativeLeaf_dual a _ ℓ h, isNegativeLeaf_of_not_formulaSites b _ ℓ h',
          isNegativeLeaf_of_not_formulaSites b.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp
      · have h' : ¬ formulaSites a (child w .left) ℓ := fun h'' => formulaSites_apart a b w ℓ h'' h
        rw [isNegativeLeaf_dual b _ ℓ h, isNegativeLeaf_of_not_formulaSites a _ ℓ h',
          isNegativeLeaf_of_not_formulaSites a.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp

/-- **The signs of the leaves of `C` at `w`**: `false` at the negative leaves, `true` at the
others and off the leaves. -/
abbrev leafSign (C : Formula) (w : SequentVertex) : StableSite → Bool :=
  fun ℓ => !isNegativeLeaf C w ℓ

theorem leafSign_of_not_formulaSites {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : ¬ formulaSites C w ℓ) : leafSign C w ℓ = true := by
  simp only [leafSign, isNegativeLeaf_of_not_formulaSites C w ℓ h, Bool.not_false]

/-- **At a leaf, the dual flips the sign.** -/
theorem leafSign_dual (C : Formula) (w : SequentVertex) {ℓ : StableSite} (h : formulaSites C w ℓ) :
    leafSign C.dual w ℓ = !leafSign C w ℓ := by
  simp only [leafSign, isNegativeLeaf_dual C w ℓ h]

theorem not_not_leafSign (C : Formula) (w : SequentVertex) :
    (fun ℓ => !(fun ℓ => !leafSign C w ℓ) ℓ) = leafSign C w :=
  funext fun _ => Bool.not_not _

/-- **`σ` gives each leaf of `C` at `w` the sign of its literal**: `true` at a leaf of `Xᵢ`,
`false` at a leaf of `Xᵢ^⊥`. -/
def HasLeafSigns (σ : StableSite → Bool) : Formula → SequentVertex → Prop
  | .atom _, w => σ (.address w) = true
  | .negAtom _, w => σ (.address w) = false
  | .tensor a b, w => HasLeafSigns σ a (child w .left) ∧ HasLeafSigns σ b (child w .right)
  | .par a b, w => HasLeafSigns σ a (child w .left) ∧ HasLeafSigns σ b (child w .right)

/-- **A sign map that agrees with the leaf signs at the leaves has them.** -/
theorem hasLeafSigns_of_agree (σ : StableSite → Bool) :
    ∀ (C : Formula) (w : SequentVertex), (∀ ℓ, formulaSites C w ℓ → σ ℓ = !isNegativeLeaf C w ℓ) →
      HasLeafSigns σ C w
  | .atom _, w, h => by
      have := h _ rfl; simp only [isNegativeLeaf, Bool.not_false] at this; exact this
  | .negAtom _, w, h => by
      have := h _ rfl; simp only [isNegativeLeaf, decide_true, Bool.not_true] at this; exact this
  | .tensor a b, w, h => ⟨hasLeafSigns_of_agree σ a _ fun ℓ hℓ => by
        rw [h ℓ (.inl hℓ)]; simp only [isNegativeLeaf]
        cases hb : isNegativeLeaf b (child w .right) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ hℓ (formulaSites_of_isNegativeLeaf b _ ℓ hb)).elim,
      hasLeafSigns_of_agree σ b _ fun ℓ hℓ => by
        rw [h ℓ (.inr hℓ)]; simp only [isNegativeLeaf]
        cases ha : isNegativeLeaf a (child w .left) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ (formulaSites_of_isNegativeLeaf a _ ℓ ha) hℓ).elim⟩
  | .par a b, w, h => ⟨hasLeafSigns_of_agree σ a _ fun ℓ hℓ => by
        rw [h ℓ (.inl hℓ)]; simp only [isNegativeLeaf]
        cases hb : isNegativeLeaf b (child w .right) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ hℓ (formulaSites_of_isNegativeLeaf b _ ℓ hb)).elim,
      hasLeafSigns_of_agree σ b _ fun ℓ hℓ => by
        rw [h ℓ (.inr hℓ)]; simp only [isNegativeLeaf]
        cases ha : isNegativeLeaf a (child w .left) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ (formulaSites_of_isNegativeLeaf a _ ℓ ha) hℓ).elim⟩

/-- **The leaf signs of `C`, negated, are those of `C^⊥`.** -/
theorem hasLeafSigns_dual (C : Formula) (w : SequentVertex) :
    HasLeafSigns (fun ℓ => !leafSign C w ℓ) C.dual w :=
  hasLeafSigns_of_agree _ C.dual w fun s hs => by
    rw [formulaSites_dual] at hs
    show (!leafSign C w s) = leafSign C.dual w s
    rw [leafSign_dual C w hs]

/-- **`ℓ` is the leaf of `C` at `w` carrying the literal `L`, placed at `v`.** -/
def LiteralAt : Formula → SequentVertex → StableSite → Formula → SequentVertex → Prop
  | .atom i, w, ℓ, L, v => L = .atom i ∧ v = w ∧ ℓ = .address w
  | .negAtom i, w, ℓ, L, v => L = .negAtom i ∧ v = w ∧ ℓ = .address w
  | .tensor a b, w, ℓ, L, v =>
      LiteralAt a (child w .left) ℓ L v ∨ LiteralAt b (child w .right) ℓ L v
  | .par a b, w, ℓ, L, v =>
      LiteralAt a (child w .left) ℓ L v ∨ LiteralAt b (child w .right) ℓ L v

/-- **The sign of a literal**: `false` for `Xᵢ^⊥`, `true` otherwise. -/
def literalSign : Formula → Bool
  | .negAtom _ => false
  | _ => true

theorem formulaSites_of_literalAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v → formulaSites C w ℓ
  | .atom _, _, _, _, _, ⟨_, _, h⟩ => h
  | .negAtom _, _, _, _, _, ⟨_, _, h⟩ => h
  | .tensor _ _, _, _, _, _, h =>
      h.elim (fun h => .inl (formulaSites_of_literalAt h))
        (fun h => .inr (formulaSites_of_literalAt h))
  | .par _ _, _, _, _, _, h =>
      h.elim (fun h => .inl (formulaSites_of_literalAt h))
        (fun h => .inr (formulaSites_of_literalAt h))

/-- **A leaf is negative exactly when its literal's sign is `false`.** -/
theorem isNegativeLeaf_of_literalAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v → isNegativeLeaf C w ℓ = !literalSign L
  | .atom _, _, _, _, _, ⟨rfl, _, _⟩ => rfl
  | .negAtom _, _, _, _, _, ⟨rfl, _, h⟩ => by simp [isNegativeLeaf, h, literalSign]
  | .tensor a b, w, ℓ, _, _, h => by
      simp only [isNegativeLeaf]
      rcases h with h | h
      · rw [isNegativeLeaf_of_literalAt h, isNegativeLeaf_of_not_formulaSites b _ ℓ
          (formulaSites_apart a b w ℓ (formulaSites_of_literalAt h))]
        simp
      · rw [isNegativeLeaf_of_literalAt h, isNegativeLeaf_of_not_formulaSites a _ ℓ
          (fun h' => formulaSites_apart a b w ℓ h' (formulaSites_of_literalAt h))]
        simp
  | .par a b, w, ℓ, _, _, h => by
      simp only [isNegativeLeaf]
      rcases h with h | h
      · rw [isNegativeLeaf_of_literalAt h, isNegativeLeaf_of_not_formulaSites b _ ℓ
          (formulaSites_apart a b w ℓ (formulaSites_of_literalAt h))]
        simp
      · rw [isNegativeLeaf_of_literalAt h, isNegativeLeaf_of_not_formulaSites a _ ℓ
          (fun h' => formulaSites_apart a b w ℓ h' (formulaSites_of_literalAt h))]
        simp

/-- **The literal at a leaf is an atom or a negated atom.** -/
theorem atom_or_negAtom_of_literalAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v →
      (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i
  | .atom _, _, _, _, _, ⟨rfl, _, _⟩ => .inl ⟨_, rfl⟩
  | .negAtom _, _, _, _, _, ⟨rfl, _, _⟩ => .inr ⟨_, rfl⟩
  | .tensor _ _, _, _, _, _, h => h.elim atom_or_negAtom_of_literalAt atom_or_negAtom_of_literalAt
  | .par _ _, _, _, _, _, h => h.elim atom_or_negAtom_of_literalAt atom_or_negAtom_of_literalAt

/-- **A leaf carries one literal.** -/
theorem literalAt_unique : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L L' : Formula}
    {v v' : SequentVertex}, LiteralAt C w ℓ L v → LiteralAt C w ℓ L' v' → L = L'
  | .atom _, _, _, _, _, _, _, ⟨rfl, _, _⟩, ⟨rfl, _, _⟩ => rfl
  | .negAtom _, _, _, _, _, _, _, ⟨rfl, _, _⟩, ⟨rfl, _, _⟩ => rfl
  | .tensor a b, w, ℓ, _, _, _, _, h, h' => by
      rcases h with h | h <;> rcases h' with h' | h'
      · exact literalAt_unique h h'
      · exact (formulaSites_apart a b w ℓ (formulaSites_of_literalAt h)
          (formulaSites_of_literalAt h')).elim
      · exact (formulaSites_apart a b w ℓ (formulaSites_of_literalAt h')
          (formulaSites_of_literalAt h)).elim
      · exact literalAt_unique h h'
  | .par a b, w, ℓ, _, _, _, _, h, h' => by
      rcases h with h | h <;> rcases h' with h' | h'
      · exact literalAt_unique h h'
      · exact (formulaSites_apart a b w ℓ (formulaSites_of_literalAt h)
          (formulaSites_of_literalAt h')).elim
      · exact (formulaSites_apart a b w ℓ (formulaSites_of_literalAt h')
          (formulaSites_of_literalAt h)).elim
      · exact literalAt_unique h h'

theorem negAtom_of_literalSign_eq_false {L : Formula}
    (h : (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i) (hs : literalSign L = false) :
    ∃ i, L = .negAtom i :=
  h.elim (fun ⟨_, e⟩ => by subst e; cases hs) id

theorem atom_of_literalSign_eq_true {L : Formula}
    (h : (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i) (hs : literalSign L = true) :
    ∃ i, L = .atom i :=
  h.resolve_right fun ⟨_, e⟩ => by subst e; cases hs

end Leaves

/-! ## The signs and literals of a placement -/

section Placements

/-- **The leaf signs of a placement**: those of each formula at its address, `true` off the
sites. -/
def placedSign : Placement → StableSite → Bool
  | [] => fun _ => true
  | (C, w) :: Θ => fun ℓ => leafSign C w ℓ && placedSign Θ ℓ

theorem placedSign_of_not_placedSites : ∀ (Θ : Placement) {ℓ : StableSite}, ¬ placedSites Θ ℓ →
    placedSign Θ ℓ = true
  | [], _, _ => rfl
  | (C, w) :: Θ, ℓ, h => by
      rw [placedSites_cons] at h
      show (leafSign C w ℓ && placedSign Θ ℓ) = true
      rw [leafSign_of_not_formulaSites fun h' => h (.inl h'),
        placedSign_of_not_placedSites Θ fun h' => h (.inr h'), Bool.true_and]

/-- **The sign of a placement at a site is its formula's.** -/
theorem placedSign_eq_leafSign : ∀ {Θ : Placement}, PlacedApart Θ → ∀ {c : Formula × SequentVertex}
    {ℓ : StableSite}, c ∈ Θ → formulaSites c.1 c.2 ℓ → placedSign Θ ℓ = leafSign c.1 c.2 ℓ
  | [], _, _, _, hc, _ => by cases hc
  | (C, w) :: Θ, h, c, ℓ, hc, hl => by
      show (leafSign C w ℓ && placedSign Θ ℓ) = _
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [placedSign_of_not_placedSites Θ fun ⟨d, hd, hl'⟩ => h.head d hd ℓ
          (formulaSites_below _ _ hl) (formulaSites_below _ _ hl'), Bool.and_true]
      · rw [leafSign_of_not_formulaSites fun h' => h.head c hc ℓ (formulaSites_below _ _ h')
          (formulaSites_below _ _ hl), Bool.true_and]
        exact placedSign_eq_leafSign h.tail hc hl

/-- **On the sites of the tail, the sign is the tail's.** -/
theorem placedSign_cons_of_placedSites {C : Formula} {w : SequentVertex} {Θ : Placement}
    (h : PlacedApart ((C, w) :: Θ)) {ℓ : StableSite} (hl : placedSites Θ ℓ) :
    placedSign ((C, w) :: Θ) ℓ = placedSign Θ ℓ := by
  show (leafSign C w ℓ && placedSign Θ ℓ) = placedSign Θ ℓ
  obtain ⟨d, hd, hl'⟩ := hl
  rw [leafSign_of_not_formulaSites fun h' => h.head d hd ℓ (formulaSites_below _ _ h')
    (formulaSites_below _ _ hl'), Bool.true_and]

/-- **At most one entry of an apart placement holds a site.** -/
theorem PlacedApart.entry_unique : ∀ {Θ : Placement}, PlacedApart Θ →
    ∀ {c c' : Formula × SequentVertex} {ℓ : StableSite}, c ∈ Θ → c' ∈ Θ →
      formulaSites c.1 c.2 ℓ → formulaSites c'.1 c'.2 ℓ → c = c'
  | [], _, _, _, _, hc, _, _, _ => by cases hc
  | d :: Θ, h, c, c', ℓ, hc, hc', hl, hl' => by
      have hd := h.head
      rcases List.mem_cons.mp hc with e | m
      · rcases List.mem_cons.mp hc' with e' | m'
        · exact e.trans e'.symm
        · subst e
          exact (hd c' m' ℓ (formulaSites_below _ _ hl) (formulaSites_below _ _ hl')).elim
      · rcases List.mem_cons.mp hc' with e' | m'
        · subst e'
          exact (hd c m ℓ (formulaSites_below _ _ hl') (formulaSites_below _ _ hl)).elim
        · exact PlacedApart.entry_unique h.tail m m' hl hl'

/-- **The literal at a site of a placement.** -/
def PlacedLiteral (Θ : Placement) (ℓ : StableSite) (L : Formula) : Prop :=
  ∃ c ∈ Θ, ∃ v, LiteralAt c.1 c.2 ℓ L v

/-- **The atom index at a site of a placement**: the site is a leaf of `Xᵢ` or of `Xᵢ^⊥`. -/
def PlacedAtom (Θ : Placement) (ℓ : StableSite) (i : Nat) : Prop :=
  PlacedLiteral Θ ℓ (.atom i) ∨ PlacedLiteral Θ ℓ (.negAtom i)

/-- **A site of an apart placement carries one literal.** -/
theorem placedLiteral_unique {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite}
    {L L' : Formula} (h : PlacedLiteral Θ ℓ L) (h' : PlacedLiteral Θ ℓ L') : L = L' := by
  obtain ⟨c, hc, v, hl⟩ := h
  obtain ⟨c', hc', v', hl'⟩ := h'
  obtain rfl : c = c' :=
    hΘ.entry_unique hc hc' (formulaSites_of_literalAt hl) (formulaSites_of_literalAt hl')
  exact literalAt_unique hl hl'

/-- **A site of an apart placement carries one atom index.** -/
theorem placedAtom_unique {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite} {i i' : Nat}
    (h : PlacedAtom Θ ℓ i) (h' : PlacedAtom Θ ℓ i') : i = i' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · cases placedLiteral_unique hΘ h h'; rfl
  · cases placedLiteral_unique hΘ h h'
  · cases placedLiteral_unique hΘ h h'
  · cases placedLiteral_unique hΘ h h'; rfl

theorem placedSites_of_placedLiteral {Θ : Placement} {ℓ : StableSite} {L : Formula}
    (h : PlacedLiteral Θ ℓ L) : placedSites Θ ℓ :=
  let ⟨c, hc, _, hl⟩ := h
  ⟨c, hc, formulaSites_of_literalAt hl⟩

/-- **The sign of an apart placement at a leaf is its literal's.** -/
theorem placedSign_eq_literalSign {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite}
    {L : Formula} (h : PlacedLiteral Θ ℓ L) : placedSign Θ ℓ = literalSign L := by
  obtain ⟨c, hc, v, hl⟩ := h
  rw [placedSign_eq_leafSign hΘ hc (formulaSites_of_literalAt hl), leafSign,
    isNegativeLeaf_of_literalAt hl, Bool.not_not]

theorem PlacedLiteral.mono {Θ Θ' : Placement} (hs : ∀ c ∈ Θ, c ∈ Θ') {ℓ : StableSite}
    {L : Formula} (h : PlacedLiteral Θ ℓ L) : PlacedLiteral Θ' ℓ L :=
  let ⟨c, hc, v, hl⟩ := h
  ⟨c, hs c hc, v, hl⟩

/-- **A literal of the premises' placement is one of the conclusion's**, for a ⅋ or a ⊗. -/
theorem PlacedLiteral.of_children {A B C : Formula} {w : SequentVertex} {Θ : Placement}
    (hC : C = .par A B ∨ C = .tensor A B) {ℓ : StableSite} {L : Formula}
    (h : PlacedLiteral ((A, child w .left) :: (B, child w .right) :: Θ) ℓ L) :
    PlacedLiteral ((C, w) :: Θ) ℓ L := by
  obtain ⟨c, hc, v, hl⟩ := h
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · exact ⟨(C, w), List.mem_cons_self, v, by rcases hC with rfl | rfl <;> exact .inl hl⟩
  · exact ⟨(C, w), List.mem_cons_self, v, by rcases hC with rfl | rfl <;> exact .inr hl⟩
  · exact ⟨c, List.mem_cons_of_mem _ hc, v, hl⟩

theorem atom_or_negAtom_of_placedLiteral {Θ : Placement} {ℓ : StableSite} {L : Formula}
    (h : PlacedLiteral Θ ℓ L) : (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i :=
  let ⟨_, _, _, hl⟩ := h
  atom_or_negAtom_of_literalAt hl

end Placements

/-! ## The links of a derivation join dual literals -/

/-- **Each axiom link joins a leaf of `Xᵢ` to a leaf of `Xᵢ^⊥`**, at sites of the placement,
the leaf of `Xᵢ` first. By induction on the derivation, as `links_typed` and
`links_first_atom`. -/
theorem links_literals : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ e ∈ d.links Θ,
      ∃ i, PlacedLiteral Θ (.address e.1) (.atom i) ∧ PlacedLiteral Θ (.address e.2) (.negAtom i)
  | _, .ax i, Θ, hΘ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        intro e he
        simp only [Derivation.links, List.mem_singleton] at he
        subst he
        exact ⟨i, ⟨_, List.mem_cons_self, u, rfl, rfl, rfl⟩,
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, v, rfl, rfl, rfl⟩⟩
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        obtain ⟨i, h₁, h₂⟩ := links_literals d _ (by simp [hΘ]) e he
        exact ⟨i, PlacedLiteral.of_children (.inl rfl) h₁, PlacedLiteral.of_children (.inl rfl) h₂⟩
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        have sub₁ : ∀ c ∈ (A, child w .left) :: Θ.take Γ.length,
            c ∈ (A, child w .left) :: (B, child w .right) :: Θ := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hc))
        have sub₂ : ∀ c ∈ (B, child w .right) :: Θ.drop Γ.length,
            c ∈ (A, child w .left) :: (B, child w .right) :: Θ := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_drop hc))
        rcases List.mem_append.mp he with he | he
        · obtain ⟨i, h₁, h₂⟩ := links_literals d₁ _
            (by simp only [List.map_cons, map_fst_take hΘ]) e he
          exact ⟨i, PlacedLiteral.of_children (.inr rfl) (h₁.mono sub₁),
            PlacedLiteral.of_children (.inr rfl) (h₂.mono sub₁)⟩
        · obtain ⟨i, h₁, h₂⟩ := links_literals d₂ _
            (by simp only [List.map_cons, map_fst_drop hΘ]) e he
          exact ⟨i, PlacedLiteral.of_children (.inr rfl) (h₁.mono sub₂),
            PlacedLiteral.of_children (.inr rfl) (h₂.mono sub₂)⟩
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ => by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, h₁, h₂⟩ := links_literals d₁ _ (map_fst_take hΘ) e he
        exact ⟨i, h₁.mono fun _ => List.mem_of_mem_take, h₂.mono fun _ => List.mem_of_mem_take⟩
      · obtain ⟨i, h₁, h₂⟩ := links_literals d₂ _ (map_fst_drop hΘ) e he
        exact ⟨i, h₁.mono fun _ => List.mem_of_mem_drop, h₂.mono fun _ => List.mem_of_mem_drop⟩
  | _, .exch Γ d, Θ, hΘ => fun e he => by
      obtain ⟨i, h₁, h₂⟩ := links_literals d _ (by rw [map_swapAt, hΘ, swapAt_append]) e he
      have hs : ∀ c ∈ swapAt Γ.length Θ, c ∈ Θ := fun c => (swapAt_perm Γ.length Θ).mem_iff.mp
      exact ⟨i, h₁.mono hs, h₂.mono hs⟩

/-- **A derivation has a link**, at every placement of its conclusions. -/
theorem Derivation.links_ne_nil : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → d.links Θ ≠ []
  | _, .ax _, Θ, hΘ => by
      match Θ, hΘ with
      | [(_, _), (_, _)], _ => exact List.cons_ne_nil _ _
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        exact Derivation.links_ne_nil d ((A, child w .left) :: (B, child w .right) :: Θ)
          (by simp [hΘ.2])
  | _, .tensor (A := A) (Γ := Γ) d₁ _, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        exact List.append_ne_nil_of_left_ne_nil (Derivation.links_ne_nil d₁
          ((A, child w .left) :: Θ.take Γ.length)
          (by simp only [List.map_cons, map_fst_take hΘ.2])) _
  | _, .mix (Γ := Γ) d₁ _, Θ, hΘ =>
      List.append_ne_nil_of_left_ne_nil (Derivation.links_ne_nil d₁ _ (map_fst_take hΘ)) _
  | _, .exch Γ d, Θ, hΘ => Derivation.links_ne_nil d _ (by rw [map_swapAt, hΘ, swapAt_append])

section Linking

variable {Γ : List Formula}

/-- **The ends of a derivation's linking are distinct** (#315's `IsLinking`). -/
theorem Derivation.linking_ends_nodup (d : Derivation Γ) :
    (d.linking.flatMap fun e => [e.1, e.2]).Nodup :=
  d.isLinking.nodup_iff.mpr (ProofLikeStructure.leafVertices_nodup Γ 0)

/-- **Each pair of a derivation's linking joins a leaf of `Xᵢ` to a leaf of `Xᵢ^⊥`**, at its
root placement. -/
theorem Derivation.linking_literals (d : Derivation Γ) {k : Nat} (hk : k < d.linking.length) :
    ∃ i, PlacedLiteral (rootPlacement Γ 0) (.address d.linking[k].1) (.atom i) ∧
      PlacedLiteral (rootPlacement Γ 0) (.address d.linking[k].2) (.negAtom i) :=
  links_literals d _ (map_fst_rootPlacement Γ 0) _ (List.getElem_mem hk)

end Linking

/-! ## The stars of the polarised vehicle -/

/-- **The polarised vehicle of `L` has a star exactly below the length of `L`.** -/
theorem oneLinkingVehicle_isSome_iff (L : List (SequentVertex × SequentVertex)) (k : Nat) :
    ((oneLinkingVehicle L) k).isSome ↔ k < L.length := by
  unfold oneLinkingVehicle RawConstellation.ofList
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge k L.length with h | h
  · rw [List.getElem?_eq_getElem h]; simp [h]
  · rw [List.getElem?_eq_none h]; simp; omega

theorem oneLinkingVehicle_supportBelow (L : List (SequentVertex × SequentVertex)) :
    (oneLinkingVehicle L).SupportBelow L.length := fun n hn =>
  (oneLinkingVehicle_isSome_iff L n).mp hn

section Vehicle

variable {Γ : List Formula}

/-- **A derivation's polarised vehicle has a star**, as the derivation has a link. -/
theorem Derivation.exists_oneVehicle_isSome (d : Derivation Γ) : ∃ o, (d.oneVehicle o).isSome :=
  ⟨0, (oneLinkingVehicle_isSome_iff _ 0).mpr (List.length_pos_iff.mpr
    (d.links_ne_nil _ (map_fst_rootPlacement Γ 0)))⟩

end Vehicle

end TranscendentalSyntax.MLL
