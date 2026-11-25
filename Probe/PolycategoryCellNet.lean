import Probe.PolycategoryCells
import Probe.PolycategoryStaticNet

/-!
# Probe (research only, #58 C3): a correct G-net as a cell net (WP3)

WP3 of the Lean design for the generalised sequentialisation (`lit/seq-design.md` §4.2), after
track D. Every result is [Lean].

**The cell net of a G-net** (`GNet.toCNet`), for a G-net `N` on the root placement of `Γ`: one cell
of `GSig` per star, in index order below a bound of the support (`occList`). A star's cell lists,
ray by ray, the ray's sign, the atom index at its site (`atomAt`) and its variable, at the ray's
address (`GNet.cellAt`). The rays are decoded by `rayDecode`; every ray of a G-net is a site ray
`±v(z)` at a leaf, of its literal's sign (`GNet.ray_spec`, from `VarSide`).
- **The cell condition** (`GNet.gAxiom_starAt`): `index` and `positive` from `VarClasses`, `polar`
  from `PolarConflict`.
- **`cover`** (`GNet.cells_cover`): both lists have distinct entries (`GNet.cellLeaves_nodup` by
  `VehicleSide.uniq`, `leaves_nodup`), and they have the same members: a cell's leaf is a leaf of
  the roots by `VehicleSide`, and every leaf of the roots is held by `VarSide.cover`
  (`mem_leaves_iff`, layer 2's leaves against `PlacedLiteral`).
- **The stars** (`GNet.toCNet_stars`): the star of each cell is its star (`netBlockStar_cellAt`), so
  the stars of the cells, as a list, present the G-net: a finite constellation whose occurrences
  are listed once each is a presentation of the list of its stars (`presentationEquiv_ofList`,
  through `PresentationEquiv.viaIndex`).
- **The star partition** (`GNet.starPartition_iff`): two sites are in one block exactly when they
  are leaf sites of the cells (`cellSites`, cell by cell) whose cells have one name (`siteCell`, by
  layer 2's `holder`). A star holds exactly the sites of its cell (`GNet.holdsSite_iff`), and the
  names of distinct cells differ, as the addresses of their first rays.

**For any G-shaped constellation** (B2 of the static-correctness design,
`lit/static-correctness-design.md` §4.3). The construction uses only the conditions of a G-net
other than (e), `GShape` (`Probe/PolycategoryStaticNet.lean`), so each step is stated for
`hG : GShape (rootPlacement Γ 0) Ψ` (`GShape.ray_spec`, `GShape.cellAt`, `GShape.cells_cover`,
`GShape.toCNet`, `GShape.toCNet_stars`, `GShape.holdsSite_iff`, `GShape.starPartition_iff`), and
the `GNet` forms, with their statements unchanged, are the instances at `GNet.toGShape`.

Scope: G-nets and G-shaped constellations on the root placement; layer 2's interface, unchanged;
no `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFormulaAssociativity (eq_address_of_literalAt)

/-! ## Decoding the rays of a G-net -/

section Decode

attribute [local instance low] Classical.propDecidable

/-- **The decoding of a site ray** `±v(z)` at an address site: its sign, address and variable,
and a default off such rays. -/
noncomputable def rayDecode (x : Term signature) : Bool × SequentVertex × Nat :=
  if h : ∃ d : Bool × SequentVertex × Nat, x = siteRay d.1 (.address d.2.1) (.var d.2.2) then
    h.choose
  else (true, (0, []), 0)

theorem rayDecode_siteRay (b : Bool) (v : SequentVertex) (z : Nat) :
    rayDecode (siteRay b (.address v) (.var z)) = (b, v, z) := by
  have h : ∃ d : Bool × SequentVertex × Nat,
      siteRay b (.address v) (.var z) = siteRay d.1 (.address d.2.1) (.var d.2.2) :=
    ⟨(b, v, z), rfl⟩
  unfold rayDecode
  split
  · next h' =>
    have hs := h'.choose_spec
    generalize h'.choose = d at hs ⊢
    obtain ⟨b', v', z'⟩ := d
    obtain ⟨rfl, hℓ, ht⟩ := siteRay_inj hs
    cases hℓ
    cases ht
    rfl
  · next h' => exact absurd h h'

/-- **The atom index at a site of `Θ`**, and a default off the leaves. -/
noncomputable def atomAt (Θ : Placement) (ℓ : StableSite) : Nat :=
  if h : ∃ i, PlacedAtom Θ ℓ i then h.choose else 0

theorem atomAt_eq {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite} {i : Nat}
    (h : PlacedAtom Θ ℓ i) : atomAt Θ ℓ = i := by
  unfold atomAt
  split
  · next he => exact placedAtom_unique hΘ he.choose_spec h
  · next he => exact absurd ⟨i, h⟩ he

/-- **A literal is its sign and its atom index.** -/
theorem lit_literalSign_atomAt {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite}
    {L : Formula} (h : PlacedLiteral Θ ℓ L) : lit (literalSign L) (atomAt Θ ℓ) = L := by
  rcases atom_or_negAtom_of_placedLiteral h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [atomAt_eq hΘ (.inl h)]
    rfl
  · rw [atomAt_eq hΘ (.inr h)]
    rfl

/-- **The entry of a ray**: its sign, the atom index at its site, and its variable. -/
noncomputable def rayEntry (Θ : Placement) (x : Term signature) : GEntry :=
  ((rayDecode x).1, atomAt Θ (.address (rayDecode x).2.1), (rayDecode x).2.2)

/-- **The address of a ray**, as a layer-2 address. -/
noncomputable def rayAddr (x : Term signature) : CellNets.Addr :=
  vertexToAddr (rayDecode x).2.1

/-- **The leaf of a ray**: the literal of its entry, at its address. -/
noncomputable def rayLeaf (Θ : Placement) (x : Term signature) : Formula × CellNets.Addr :=
  (lit (rayEntry Θ x).1 (rayEntry Θ x).2.1, rayAddr x)

theorem rayEntry_siteRay (Θ : Placement) (b : Bool) (v : SequentVertex) (z : Nat) :
    rayEntry Θ (siteRay b (.address v) (.var z)) = (b, atomAt Θ (.address v), z) := by
  simp only [rayEntry, rayDecode_siteRay]

theorem rayAddr_siteRay (b : Bool) (v : SequentVertex) (z : Nat) :
    rayAddr (siteRay b (.address v) (.var z)) = vertexToAddr v := by
  simp only [rayAddr, rayDecode_siteRay]

theorem rayLeaf_siteRay {Θ : Placement} (hΘ : PlacedApart Θ) {v : SequentVertex} {L : Formula}
    (hL : PlacedLiteral Θ (.address v) L) (z : Nat) :
    rayLeaf Θ (siteRay (literalSign L) (.address v) (.var z)) = (L, vertexToAddr v) := by
  simp only [rayLeaf, rayEntry_siteRay, rayAddr_siteRay, lit_literalSign_atomAt hΘ hL]

variable {Θ : Placement} {Ψ : RawConstellation signature}

/-- **Every ray of a G-shaped constellation is a site ray at a leaf**, of its literal's sign, with
a variable. -/
theorem GShape.ray_spec (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) {k p : Nat} {x : Term signature}
    (hx : Ψ.rayRef k p = some x) :
    ∃ v z L, PlacedLiteral Θ (.address v) L ∧
      x = siteRay (literalSign L) (.address v) (.var z) := by
  obtain ⟨ℓ, t, hℓ, -, rfl⟩ := hG.side.isSiteRay hx
  obtain ⟨z, rfl⟩ := hG.vars hx
  obtain ⟨c, hc, hs⟩ := hℓ
  obtain ⟨L, v, hl⟩ := exists_literalAt c.1 c.2 ℓ hs
  have hL : PlacedLiteral Θ ℓ L := ⟨c, hc, v, hl⟩
  obtain rfl := eq_address_of_literalAt hl
  exact ⟨v, z, L, hL, by rw [placedSign_eq_literalSign hΘ hL]⟩

/-- **Every ray of a G-net is a site ray at a leaf**, of its literal's sign, with a variable. -/
theorem GNet.ray_spec (hΘ : PlacedApart Θ) (N : GNet Θ) {k p : Nat} {x : Term signature}
    (hx : N.stars.rayRef k p = some x) :
    ∃ v z L, PlacedLiteral Θ (.address v) L ∧ x = siteRay (literalSign L) (.address v) (.var z) :=
  N.toGShape.ray_spec hΘ hx

/-- **Two rays of a G-shaped constellation at one address are one ray** (`VehicleSide.uniq`). -/
theorem GShape.rayAddr_inj (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) {k p k' p' : Nat}
    {x x' : Term signature} (hx : Ψ.rayRef k p = some x)
    (hx' : Ψ.rayRef k' p' = some x') (h : rayAddr x = rayAddr x') : k = k' ∧ p = p' := by
  obtain ⟨v, z, L, hL, rfl⟩ := hG.ray_spec hΘ hx
  obtain ⟨v', z', L', hL', rfl⟩ := hG.ray_spec hΘ hx'
  rw [rayAddr_siteRay, rayAddr_siteRay] at h
  have hv : v = v' := by
    rw [← toVertex_vertexToAddr v, ← toVertex_vertexToAddr v', h]
  subst hv
  obtain rfl := placedLiteral_unique hΘ hL hL'
  rw [← placedSign_eq_literalSign hΘ hL] at hx hx'
  have := hG.side.uniq hx hx'
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Two rays of a G-net at one address are one ray** (`VehicleSide.uniq`). -/
theorem GNet.rayAddr_inj (hΘ : PlacedApart Θ) (N : GNet Θ) {k p k' p' : Nat}
    {x x' : Term signature} (hx : N.stars.rayRef k p = some x)
    (hx' : N.stars.rayRef k' p' = some x') (h : rayAddr x = rayAddr x') : k = k' ∧ p = p' :=
  N.toGShape.rayAddr_inj hΘ hx hx' h

end Decode

/-! ## The cell of a star -/

section Cells

variable {Θ : Placement} {Ψ : RawConstellation signature}

theorem pairwise_ofFn {α : Type} {n : Nat} {f : Fin n → α} {R : α → α → Prop}
    (h : ∀ i j : Fin n, i < j → R (f i) (f j)) : (List.ofFn f).Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij

/-- **The entries of a star of a G-shaped constellation form a generalised axiom.** -/
theorem GShape.gAxiom_starAt (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (o : Ψ.Occurrence) :
    GAxiom (List.ofFn fun p => rayEntry Θ ((Ψ.starAt o).2 p)) where
  index c hc c' hc' hz := by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨p', rfl⟩ := List.mem_ofFn.mp hc'
    obtain ⟨v, z, L, hL, hx⟩ := hG.ray_spec hΘ (rayRef_starAt o p)
    obtain ⟨v', z', L', hL', hx'⟩ := hG.ray_spec hΘ (rayRef_starAt o p')
    have h₁ := rayRef_starAt o p
    have h₂ := rayRef_starAt o p'
    rw [hx] at h₁ hz ⊢
    rw [hx'] at h₂ hz ⊢
    simp only [rayEntry_siteRay] at hz ⊢
    subst hz
    obtain ⟨⟨i, hi, hi'⟩, -⟩ := hG.classes h₁ h₂
    rw [atomAt_eq hΘ hi, atomAt_eq hΘ hi']
  positive := pairwise_ofFn fun p p' hpp' hz hb hb' => by
    obtain ⟨v, z, L, hL, hx⟩ := hG.ray_spec hΘ (rayRef_starAt o p)
    obtain ⟨v', z', L', hL', hx'⟩ := hG.ray_spec hΘ (rayRef_starAt o p')
    have h₁ := rayRef_starAt o p
    have h₂ := rayRef_starAt o p'
    rw [hx] at h₁ hz hb
    rw [hx'] at h₂ hz hb'
    simp only [rayEntry_siteRay] at hz hb hb'
    subst hz
    have := (hG.classes h₁ h₂).2 hb hb'
    exact absurd (Fin.ext this) (Fin.ne_of_lt hpp')
  polar := by
    obtain ⟨p, p', b, ℓ, ℓ', z, h₁, h₂⟩ := hG.polar o.val o.property
    obtain ⟨hp, e₁⟩ := (rayRef_starAt_iff o).mp h₁
    obtain ⟨hp', e₂⟩ := (rayRef_starAt_iff o).mp h₂
    obtain ⟨v, z₁, L, hL, hx⟩ := hG.ray_spec hΘ h₁
    obtain ⟨v', z₂, L', hL', hx'⟩ := hG.ray_spec hΘ h₂
    obtain ⟨-, rfl, -⟩ := siteRay_inj hx
    obtain ⟨-, rfl, -⟩ := siteRay_inj hx'
    obtain ⟨⟨i, hi, hi'⟩, -⟩ := hG.classes h₁ h₂
    have m₁ : (b, i, z) ∈ List.ofFn fun p => rayEntry Θ ((Ψ.starAt o).2 p) :=
      List.mem_ofFn.mpr ⟨⟨p, hp⟩, by rw [e₁, rayEntry_siteRay, atomAt_eq hΘ hi]⟩
    have m₂ : (!b, i, z) ∈ List.ofFn fun p => rayEntry Θ ((Ψ.starAt o).2 p) :=
      List.mem_ofFn.mpr ⟨⟨p', hp'⟩, by rw [e₂, rayEntry_siteRay, atomAt_eq hΘ hi']⟩
    cases b
    · exact ⟨i, z, m₂, m₁⟩
    · exact ⟨i, z, m₁, m₂⟩

/-- **The entries of a star of a G-net form a generalised axiom.** -/
theorem GNet.gAxiom_starAt (hΘ : PlacedApart Θ) (N : GNet Θ) (o : N.stars.Occurrence) :
    GAxiom (List.ofFn fun p => rayEntry Θ ((N.stars.starAt o).2 p)) :=
  N.toGShape.gAxiom_starAt hΘ o

/-- **The cell of a star occurrence of a G-shaped constellation**: the entries of its rays, at
their addresses. -/
noncomputable def GShape.cellAt (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (o : Ψ.Occurrence) :
    CellNets.PCell GSig :=
  ⟨⟨_, hG.gAxiom_starAt hΘ o⟩, List.ofFn fun p => rayAddr ((Ψ.starAt o).2 p)⟩

/-- **The cell of a star occurrence of a G-net**: the entries of its rays, at their addresses. -/
noncomputable def GNet.cellAt (hΘ : PlacedApart Θ) (N : GNet Θ) (o : N.stars.Occurrence) :
    CellNets.PCell GSig :=
  N.toGShape.cellAt hΘ o

end Cells

/-! ## The occurrences of a finite constellation, as a list -/

section Occurrences

variable {σ : Signature}

/-- **The occurrences below `M`**, in index order. -/
def occList (Φ : RawConstellation σ) (M : Nat) : List Φ.Occurrence :=
  (List.range M).filterMap fun k => if h : (Φ k).isSome then some ⟨k, h⟩ else none

theorem mem_occList {Φ : RawConstellation σ} {M : Nat} (hM : Φ.SupportBelow M)
    (o : Φ.Occurrence) : o ∈ occList Φ M :=
  List.mem_filterMap.mpr ⟨o.val, List.mem_range.mpr (hM _ o.property), by
    rw [dite_eq_left o.property]⟩

theorem occList_nodup (Φ : RawConstellation σ) (M : Nat) : (occList Φ M).Nodup := by
  refine List.Pairwise.filterMap _ (fun a a' h b hb b' hb' => ?_) List.nodup_range
  split at hb <;> split at hb' <;> cases hb <;> cases hb'
  exact fun e => h (congrArg Subtype.val e)

theorem getElem_inj_of_nodup {α : Type} {l : List α} (h : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd e (List.pairwise_iff_getElem.mp h i j hi hj hij)
  · rfl
  · exact absurd e.symm (List.pairwise_iff_getElem.mp h j i hj hi hij)

/-- **A constellation whose occurrences are listed once each is the constellation of the list of
its stars**, up to presentation. -/
noncomputable def presentationEquiv_ofList (Φ : RawConstellation σ) (os : List Φ.Occurrence)
    (hnd : os.Nodup) (hall : ∀ o, o ∈ os) :
    Φ.PresentationEquiv (RawConstellation.ofList (os.map Φ.starAt)) :=
  RawConstellation.PresentationEquiv.viaIndex (IndexBijection.identity _)
    (IndexBijection.ofBijective
      (fun j : (RawConstellation.ofList (os.map Φ.starAt)).Occurrence =>
        os[j.val]'(by simpa using RawConstellation.ofList_isSome_iff.mp j.property))
      (fun j j' h => Subtype.ext (getElem_inj_of_nodup hnd _ _ h))
      (fun o => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall o)
        exact ⟨⟨j, RawConstellation.ofList_isSome_iff.mpr (by simpa using hj)⟩, rfl⟩))
    Φ.starAt (fun _ => rfl)
    (fun j => by
      rw [RawConstellation.ofList_starAt]
      simp [IndexBijection.ofBijective])

end Occurrences

/-! ## The leaves of the roots, in layer 2's terms -/

section Leaves

theorem toVertex_injective {a a' : CellNets.Addr} (h : a.toVertex = a'.toVertex) : a = a' := by
  rw [← vertexToAddr_toVertex a, ← vertexToAddr_toVertex a', h]

/-- **The leaves of a formula at an address are its literals there.** -/
theorem mem_litLeaves_iff : ∀ (C : Formula) (w : CellNets.Addr) (L : Formula) (a : CellNets.Addr),
    (L, a) ∈ CellNets.litLeaves C w ↔ LiteralAt C w.toVertex (.address a.toVertex) L a.toVertex
  | .atom _, w, L, a => by
      simp only [CellNets.litLeaves, List.mem_singleton, Prod.mk.injEq, LiteralAt]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, h, -⟩
        exact ⟨rfl, toVertex_injective h⟩
  | .negAtom _, w, L, a => by
      simp only [CellNets.litLeaves, List.mem_singleton, Prod.mk.injEq, LiteralAt]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, h, -⟩
        exact ⟨rfl, toVertex_injective h⟩
  | .tensor A B, w, L, a => by
      simp only [CellNets.litLeaves, List.mem_append, LiteralAt, mem_litLeaves_iff A,
        mem_litLeaves_iff B, toVertex_child]
      rfl
  | .par A B, w, L, a => by
      simp only [CellNets.litLeaves, List.mem_append, LiteralAt, mem_litLeaves_iff A,
        mem_litLeaves_iff B, toVertex_child]
      rfl

theorem rootAddrs_succ (k n : Nat) :
    CellNets.rootAddrs k (n + 1) = (k, []) :: CellNets.rootAddrs (k + 1) n := by
  simp only [CellNets.rootAddrs, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.add_zero, List.cons.injEq, true_and]
  exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; congr 1; omega

/-- **The root placement, in layer 2's addresses.** -/
theorem map_zip_rootAddrs : ∀ (Γ : List Formula) (k : Nat),
    (Γ.zip (CellNets.rootAddrs k Γ.length)).map (fun c => (c.1, c.2.toVertex)) = rootPlacement Γ k
  | [], _ => rfl
  | A :: Γ, k => by
      rw [List.length_cons, rootAddrs_succ, List.zip_cons_cons, List.map_cons,
        map_zip_rootAddrs Γ (k + 1)]
      rfl

/-- **The leaves of the roots are the literals of the root placement.** -/
theorem mem_leaves_iff (Γ : List Formula) (k : Nat) (L : Formula) (a : CellNets.Addr) :
    (L, a) ∈ CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs k Γ.length)) ↔
      PlacedLiteral (rootPlacement Γ k) (.address a.toVertex) L := by
  rw [← map_zip_rootAddrs Γ k]
  simp only [CellNets.Plc.leaves, List.mem_flatMap, PlacedLiteral, List.mem_map]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨_, ⟨c, hc, rfl⟩, a.toVertex, (mem_litLeaves_iff _ _ _ _).mp h⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, v, h⟩
    obtain rfl : a.toVertex = v := by
      have := eq_address_of_literalAt h
      cases this
      rfl
    exact ⟨c, hc, (mem_litLeaves_iff _ _ _ _).mpr h⟩

theorem litLeaves_below : ∀ (C : Formula) (w : CellNets.Addr) {x : Formula × CellNets.Addr},
    x ∈ CellNets.litLeaves C w → w.1 = x.2.1 ∧ w.2 <+: x.2.2
  | .atom _, w, x, h => by
      rw [CellNets.litLeaves, List.mem_singleton] at h
      subst h
      exact ⟨rfl, List.prefix_refl _⟩
  | .negAtom _, w, x, h => by
      rw [CellNets.litLeaves, List.mem_singleton] at h
      subst h
      exact ⟨rfl, List.prefix_refl _⟩
  | .tensor A B, w, x, h | .par A B, w, x, h => by
      rw [CellNets.litLeaves, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h₁, h₂⟩ := litLeaves_below A _ h
        exact ⟨h₁, (List.prefix_append _ _).trans h₂⟩
      · obtain ⟨h₁, h₂⟩ := litLeaves_below B _ h
        exact ⟨h₁, (List.prefix_append _ _).trans h₂⟩

theorem nodup_of_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  (List.pairwise_map.mp h).imp fun hne e => hne (congrArg f e)

/-- **The leaves of a formula have distinct addresses.** -/
theorem litLeaves_nodup : ∀ (C : Formula) (w : CellNets.Addr),
    ((CellNets.litLeaves C w).map Prod.snd).Nodup
  | .atom _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | .negAtom _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | .tensor A B, w | .par A B, w => by
      rw [CellNets.litLeaves, List.map_append, List.nodup_append]
      refine ⟨litLeaves_nodup A _, litLeaves_nodup B _, fun a ha b hb e => ?_⟩
      subst e
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hb
      have h₁ := (litLeaves_below A _ hx).2
      have h₂ := (litLeaves_below B _ hy).2
      rw [hyx] at h₂
      have := List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h₁ h₂ (by
        simp [CellNets.Addr.child])) (by simp [CellNets.Addr.child])
      simp [CellNets.Addr.child] at this

/-- **The leaves of the roots have distinct addresses.** -/
theorem leaves_nodup : ∀ (Γ : List Formula) (k : Nat),
    ((CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs k Γ.length))).map Prod.snd).Nodup
  | [], _ => List.nodup_nil
  | A :: Γ, k => by
      rw [List.length_cons, rootAddrs_succ, List.zip_cons_cons]
      simp only [CellNets.Plc.leaves, List.flatMap_cons, List.map_append]
      rw [List.nodup_append]
      refine ⟨litLeaves_nodup A _, leaves_nodup Γ (k + 1), fun a ha b hb e => ?_⟩
      subst e
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hb
      have h₁ := (litLeaves_below A _ hx).1
      obtain ⟨c, hc, hy'⟩ := List.mem_flatMap.mp hy
      have h₂ := (litLeaves_below _ _ hy').1
      rw [hyx] at h₂
      have hm : (c.1, c.2.toVertex) ∈ rootPlacement Γ (k + 1) := by
        rw [← map_zip_rootAddrs Γ (k + 1)]
        exact List.mem_map.mpr ⟨c, hc, rfl⟩
      obtain ⟨j, hj, -⟩ := mem_rootPlacement Γ (k + 1) hm
      simp only [CellNets.Addr.toVertex, Prod.mk.injEq] at hj
      simp only at h₁
      omega

end Leaves

/-! ## The cell net of a G-net -/

section CellNet

variable {Θ : Placement} {Ψ : RawConstellation signature}

theorem zip_ofFn {α β : Type} {n : Nat} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- **The leaves of the cell of a star**: the leaves of its rays. -/
theorem GShape.leaves_cellAt (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (o : Ψ.Occurrence) :
    (hG.cellAt hΘ o).leaves = List.ofFn fun p => rayLeaf Θ ((Ψ.starAt o).2 p) := by
  simp only [CellNets.PCell.leaves, GShape.cellAt, GSig, GAxiom.sequent, List.map_ofFn, zip_ofFn]
  rfl

/-- **The leaves of the cell of a star of a G-net**: the leaves of its rays. -/
theorem GNet.leaves_cellAt (hΘ : PlacedApart Θ) (N : GNet Θ) (o : N.stars.Occurrence) :
    (N.cellAt hΘ o).leaves = List.ofFn fun p => rayLeaf Θ ((N.stars.starAt o).2 p) :=
  N.toGShape.leaves_cellAt hΘ o

/-- **The leaves of distinct rays of a G-shaped constellation are distinct.** -/
theorem GShape.cellLeaves_nodup (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (os : List Ψ.Occurrence)
    (hos : os.Nodup) : ((os.map (hG.cellAt hΘ)).flatMap CellNets.PCell.leaves).Nodup := by
  rw [List.flatMap_map]
  refine List.pairwise_flatMap.mpr ⟨fun o _ => ?_, hos.imp fun {o o'} hne x hx y hy e => ?_⟩
  · rw [hG.leaves_cellAt]
    exact pairwise_ofFn fun p p' hpp' e => by
      have := hG.rayAddr_inj hΘ (rayRef_starAt o p) (rayRef_starAt o p') (congrArg Prod.snd e)
      exact absurd (Fin.ext this.2) (Fin.ne_of_lt hpp')
  · rw [hG.leaves_cellAt] at hx hy
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨p', rfl⟩ := List.mem_ofFn.mp hy
    exact hne (Subtype.ext
      (hG.rayAddr_inj hΘ (rayRef_starAt o p) (rayRef_starAt o' p') (congrArg Prod.snd e)).1)

/-- **The leaves of distinct rays of a G-net are distinct.** -/
theorem GNet.cellLeaves_nodup (hΘ : PlacedApart Θ) (N : GNet Θ) (os : List N.stars.Occurrence)
    (hos : os.Nodup) : ((os.map (N.cellAt hΘ)).flatMap CellNets.PCell.leaves).Nodup :=
  N.toGShape.cellLeaves_nodup hΘ os hos

variable {Γ : List Formula}

/-- **A bound of the support of a G-shaped constellation**, chosen. -/
noncomputable def GShape.bound (hG : GShape Θ Ψ) : Nat := hG.support.choose

theorem GShape.supportBelow (hG : GShape Θ Ψ) : Ψ.SupportBelow hG.bound := hG.support.choose_spec

/-- **A bound of the support of a G-net**, chosen. -/
noncomputable def GNet.bound (N : GNet Θ) : Nat := N.toGShape.bound

theorem GNet.supportBelow (N : GNet Θ) : N.stars.SupportBelow N.bound := N.toGShape.supportBelow

/-- **The cells of a G-shaped constellation at the roots**: one per star, in index order. -/
noncomputable def GShape.cells (hG : GShape (rootPlacement Γ 0) Ψ) : List (CellNets.PCell GSig) :=
  (occList Ψ hG.bound).map (hG.cellAt (rootPlacement_apart Γ 0))

/-- **The cells of a G-net at the roots**: one per star, in index order. -/
noncomputable def GNet.cells (N : GNet (rootPlacement Γ 0)) : List (CellNets.PCell GSig) :=
  N.toGShape.cells

/-- **The cells cover the leaves of the roots**, each once. -/
theorem GShape.cells_cover (hG : GShape (rootPlacement Γ 0) Ψ) :
    (hG.cells.flatMap CellNets.PCell.leaves).Perm
      (CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs 0 Γ.length))) := by
  have hΘ := rootPlacement_apart Γ 0
  unfold GShape.cells
  rw [List.perm_ext_iff_of_nodup (hG.cellLeaves_nodup hΘ _ (occList_nodup _ _))
    (nodup_of_map (leaves_nodup Γ 0))]
  rintro ⟨L, a⟩
  rw [mem_leaves_iff]
  constructor
  · intro h
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hc
    rw [hG.leaves_cellAt] at hx
    obtain ⟨p, hp⟩ := List.mem_ofFn.mp hx
    obtain ⟨v, z, L', hL', hx'⟩ := hG.ray_spec hΘ (rayRef_starAt o p)
    rw [hx', rayLeaf_siteRay hΘ hL'] at hp
    cases hp
    rwa [toVertex_vertexToAddr]
  · intro h
    obtain ⟨k, p, t, hk⟩ := hG.cover _ (placedSites_of_placedLiteral h)
    let o : Ψ.Occurrence := ⟨k, RawConstellation.isSome_of_rayRef hk⟩
    obtain ⟨hp, e⟩ := (rayRef_starAt_iff o).mp hk
    obtain ⟨z, rfl⟩ := hG.vars hk
    refine List.mem_flatMap.mpr ⟨hG.cellAt hΘ o,
      List.mem_map.mpr ⟨o, mem_occList hG.supportBelow o, rfl⟩, ?_⟩
    rw [hG.leaves_cellAt]
    refine List.mem_ofFn.mpr ⟨⟨p, hp⟩, ?_⟩
    rw [e, placedSign_eq_literalSign hΘ h, rayLeaf_siteRay hΘ h, vertexToAddr_toVertex]

/-- **The cells of a G-net cover the leaves of the roots**, each once. -/
theorem GNet.cells_cover (N : GNet (rootPlacement Γ 0)) :
    (N.cells.flatMap CellNets.PCell.leaves).Perm
      (CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs 0 Γ.length))) :=
  N.toGShape.cells_cover

/-- **A G-shaped constellation at the roots, as a cell net** (§4.2): one cell per star, its entries
the sign, the atom index at the site and the variable of each ray, at the rays' addresses. -/
noncomputable def GShape.toCNet (hG : GShape (rootPlacement Γ 0) Ψ) :
    CellNets.CNet GSig (Γ.zip (CellNets.rootAddrs 0 Γ.length)) where
  cells := hG.cells
  length_eq c hc := by
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hc
    simp [GShape.cellAt, GSig, GAxiom.sequent]
  cover := hG.cells_cover

/-- **A correct G-net at the roots, as a cell net** (§4.2): one cell per star, its entries the
sign, the atom index at the site and the variable of each ray, at the rays' addresses. -/
noncomputable def GNet.toCNet (N : GNet (rootPlacement Γ 0)) :
    CellNets.CNet GSig (Γ.zip (CellNets.rootAddrs 0 Γ.length)) :=
  N.toGShape.toCNet

/-- **The star of the cell of a star is the star.** -/
theorem GShape.netBlockStar_cellAt (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (o : Ψ.Occurrence) :
    netBlockStar (toBlock (hG.cellAt hΘ o)) = Ψ.starAt o := by
  conv => rhs; rw [← ProbeResidual.listStar_ofFn (Ψ.starAt o)]
  simp only [netBlockStar, toBlock, GShape.cellAt, zip_ofFn, List.map_ofFn]
  congr 1
  congr 1
  funext p
  obtain ⟨v, z, L, -, hx⟩ := hG.ray_spec hΘ (rayRef_starAt o p)
  simp only [Function.comp_apply, hx, rayEntry_siteRay, rayAddr_siteRay, toVertex_vertexToAddr]

/-- **The star of the cell of a star of a G-net is the star.** -/
theorem GNet.netBlockStar_cellAt (hΘ : PlacedApart Θ) (N : GNet Θ) (o : N.stars.Occurrence) :
    netBlockStar (toBlock (N.cellAt hΘ o)) = N.stars.starAt o :=
  N.toGShape.netBlockStar_cellAt hΘ o

/-- **A G-shaped constellation is the stars of its cells**, up to presentation (§4.2). -/
theorem GShape.toCNet_stars (hG : GShape (rootPlacement Γ 0) Ψ) :
    Ψ.PresentationEquivalent
      (RawConstellation.ofList (hG.toCNet.cells.map fun c => netBlockStar (toBlock c))) := by
  have e : hG.toCNet.cells.map (fun c => netBlockStar (toBlock c)) =
      (occList Ψ hG.bound).map Ψ.starAt := by
    simp only [GShape.toCNet, GShape.cells, List.map_map]
    exact List.map_congr_left fun o _ => hG.netBlockStar_cellAt _ o
  rw [e]
  exact ⟨presentationEquiv_ofList _ _ (occList_nodup _ _) (mem_occList hG.supportBelow)⟩

/-- **The stars of a G-net are the stars of its cells**, up to presentation (§4.2). -/
theorem GNet.toCNet_stars (N : GNet (rootPlacement Γ 0)) :
    N.stars.PresentationEquivalent
      (RawConstellation.ofList (N.toCNet.cells.map fun c => netBlockStar (toBlock c))) :=
  N.toGShape.toCNet_stars

end CellNet

/-! ## The star partition of a G-net, as cells -/

section StarPartition

/-- **The leaf sites of placed cells**, cell by cell: the sites at their addresses. -/
def cellSites {S : CellNets.CellSig} (cells : List (CellNets.PCell S)) : List StableSite :=
  cells.flatMap fun c => c.addrs.map fun a => .address a.toVertex

/-- **The name of the cell holding a site**: layer 2's `holder`, at the site's address. -/
def siteCell {S : CellNets.CellSig} (cells : List (CellNets.PCell S)) :
    StableSite → CellNets.Addr
  | .address v => (CellNets.holder cells (vertexToAddr v)).1
  | .position _ => (0, [])

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
        flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem pairwise_of_mem_ne {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, h, a, b, ha, hb, hne => by
      obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with h₁ | h₁ <;> rcases List.mem_cons.mp hb with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hne
      · subst h₁
        exact .inl (hx b h₂)
      · subst h₂
        exact .inr (hx a h₁)
      · exact pairwise_of_mem_ne hl h₁ h₂ hne

variable {S : CellNets.CellSig} {Θc : CellNets.Plc}

/-- **The addresses of a cell net are distinct** when those of the leaves are. -/
theorem CNet.addrs_nodup (N : CellNets.CNet S Θc) (h : (Θc.leaves.map Prod.snd).Nodup) :
    (N.cells.flatMap fun c => c.addrs).Nodup := by
  have e : (N.cells.flatMap CellNets.PCell.leaves).map Prod.snd =
      N.cells.flatMap fun c => c.addrs := by
    rw [List.map_flatMap]
    exact flatMap_congr_mem fun c hc =>
      List.map_snd_zip (by rw [N.length_eq c hc]; exact Nat.le_refl _)
  rw [← e]
  exact (N.cover.map Prod.snd).nodup_iff.mpr h

/-- **The holder of an address is its cell**, when the addresses are distinct. -/
theorem holder_fst {cells : List (CellNets.PCell S)} (hnd : (cells.flatMap fun c => c.addrs).Nodup)
    {c : CellNets.PCell S} (hc : c ∈ cells) {a : CellNets.Addr} (ha : a ∈ c.addrs) :
    (CellNets.holder cells a).1 = c.name := by
  unfold CellNets.holder
  split
  · next c' hf =>
    have hc' := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    have ha' : a ∈ c'.addrs := List.contains_iff_mem.mp hp
    by_cases e : c' = c
    · rw [e]
    · have hp := List.pairwise_flatMap.mp hnd
      rcases pairwise_of_mem_ne hp.2 hc' hc e with h | h
      · exact absurd rfl (h a ha' a ha)
      · exact absurd rfl (h a ha a ha')
  · next hf =>
    exact absurd (List.contains_iff_mem.mpr ha) (List.find?_eq_none.mp hf c hc)

theorem mem_cellSites_iff {cells : List (CellNets.PCell S)} {ℓ : StableSite} :
    ℓ ∈ cellSites cells ↔ ∃ c ∈ cells, ∃ a ∈ c.addrs, ℓ = .address a.toVertex := by
  simp only [cellSites, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, a, ha, rfl⟩
    exact ⟨c, hc, a, ha, rfl⟩
  · rintro ⟨c, hc, a, ha, rfl⟩
    exact ⟨c, hc, a, ha, rfl⟩

/-- **The cell of a site at an address of a cell is that cell.** -/
theorem siteCell_of_mem {cells : List (CellNets.PCell S)}
    (hnd : (cells.flatMap fun c => c.addrs).Nodup) {c : CellNets.PCell S} (hc : c ∈ cells)
    {a : CellNets.Addr} (ha : a ∈ c.addrs) : siteCell cells (.address a.toVertex) = c.name := by
  show (CellNets.holder cells (vertexToAddr a.toVertex)).1 = c.name
  rw [vertexToAddr_toVertex]
  exact holder_fst hnd hc ha

variable {Θ : Placement} {Ψ : RawConstellation signature}

/-- **A star of a G-shaped constellation holds exactly the sites of its cell.** -/
theorem GShape.holdsSite_iff (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (o : Ψ.Occurrence)
    (ℓ : StableSite) : HoldsSite Ψ (placedSign Θ) o.val ℓ ↔
      ∃ a ∈ (hG.cellAt hΘ o).addrs, ℓ = .address a.toVertex := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hp, e⟩ := (rayRef_starAt_iff o).mp h
    obtain ⟨v, z, L, -, hx⟩ := hG.ray_spec hΘ h
    obtain ⟨-, rfl, -⟩ := siteRay_inj hx
    refine ⟨rayAddr ((Ψ.starAt o).2 ⟨p, hp⟩), List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩, ?_⟩
    rw [e, hx, rayAddr_siteRay, toVertex_vertexToAddr]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨v, z, L, hL, hx⟩ := hG.ray_spec hΘ (rayRef_starAt o p)
    have h := rayRef_starAt o p
    rw [hx] at h ⊢
    rw [rayAddr_siteRay, toVertex_vertexToAddr]
    exact ⟨p.val, .var z, by rw [h, placedSign_eq_literalSign hΘ hL]⟩

/-- **A star of a G-net holds exactly the sites of its cell.** -/
theorem GNet.holdsSite_iff (hΘ : PlacedApart Θ) (N : GNet Θ) (o : N.stars.Occurrence)
    (ℓ : StableSite) : HoldsSite N.stars (placedSign Θ) o.val ℓ ↔
      ∃ a ∈ (N.cellAt hΘ o).addrs, ℓ = .address a.toVertex :=
  N.toGShape.holdsSite_iff hΘ o ℓ

theorem headD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (h : 0 < n) :
    (List.ofFn f).headD d = f ⟨0, h⟩ := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n =>
      rw [List.ofFn_succ]
      rfl

/-- **The name of the cell of a star is the address of its first ray.** -/
theorem GShape.name_cellAt (hΘ : PlacedApart Θ) (hG : GShape Θ Ψ) (o : Ψ.Occurrence) :
    ∃ h : 0 < (Ψ.starAt o).1, (hG.cellAt hΘ o).name = rayAddr ((Ψ.starAt o).2 ⟨0, h⟩) := by
  obtain ⟨p, p', b, ℓ, ℓ', z, h, -⟩ := hG.polar o.val o.property
  obtain ⟨hp, -⟩ := (rayRef_starAt_iff o).mp h
  have h0 : 0 < (Ψ.starAt o).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  exact ⟨h0, headD_ofFn _ _ h0⟩

/-- **The name of the cell of a star of a G-net is the address of its first ray.** -/
theorem GNet.name_cellAt (hΘ : PlacedApart Θ) (N : GNet Θ) (o : N.stars.Occurrence) :
    ∃ h : 0 < (N.stars.starAt o).1,
      (N.cellAt hΘ o).name = rayAddr ((N.stars.starAt o).2 ⟨0, h⟩) :=
  N.toGShape.name_cellAt hΘ o

variable {Γ : List Formula}

theorem GShape.toCNet_addrs_nodup (hG : GShape (rootPlacement Γ 0) Ψ) :
    (hG.toCNet.cells.flatMap fun c => c.addrs).Nodup :=
  CNet.addrs_nodup hG.toCNet (leaves_nodup Γ 0)

theorem GNet.toCNet_addrs_nodup (N : GNet (rootPlacement Γ 0)) :
    (N.toCNet.cells.flatMap fun c => c.addrs).Nodup :=
  N.toGShape.toCNet_addrs_nodup

/-- **The star partition of a G-shaped constellation is the kernel of the name of a leaf's cell**,
on the leaves (§4.2). -/
theorem GShape.starPartition_iff (hG : GShape (rootPlacement Γ 0) Ψ) (x y : StableSite) :
    starPartition Ψ (placedSign (rootPlacement Γ 0)) x y ↔
      x ∈ cellSites hG.toCNet.cells ∧ y ∈ cellSites hG.toCNet.cells ∧
        siteCell hG.toCNet.cells x = siteCell hG.toCNet.cells y := by
  have hΘ := rootPlacement_apart Γ 0
  have hnd := hG.toCNet_addrs_nodup
  constructor
  · rintro ⟨k, hx, hy⟩
    let o : Ψ.Occurrence := ⟨k, by
      obtain ⟨p, t, h⟩ := hx
      exact RawConstellation.isSome_of_rayRef h⟩
    have hc : hG.cellAt hΘ o ∈ hG.toCNet.cells :=
      List.mem_map.mpr ⟨o, mem_occList hG.supportBelow o, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hG.holdsSite_iff hΘ o x).mp hx
    obtain ⟨b, hb, rfl⟩ := (hG.holdsSite_iff hΘ o y).mp hy
    refine ⟨mem_cellSites_iff.mpr ⟨_, hc, a, ha, rfl⟩,
      mem_cellSites_iff.mpr ⟨_, hc, b, hb, rfl⟩, ?_⟩
    rw [siteCell_of_mem hnd hc ha, siteCell_of_mem hnd hc hb]
  · rintro ⟨hx, hy, he⟩
    obtain ⟨c, hc, a, ha, rfl⟩ := mem_cellSites_iff.mp hx
    obtain ⟨c', hc', b, hb, rfl⟩ := mem_cellSites_iff.mp hy
    rw [siteCell_of_mem hnd hc ha, siteCell_of_mem hnd hc' hb] at he
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨o', -, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨h₀, e₀⟩ := hG.name_cellAt hΘ o
    obtain ⟨h₀', e₀'⟩ := hG.name_cellAt hΘ o'
    rw [e₀, e₀'] at he
    obtain ⟨hk, -⟩ := hG.rayAddr_inj hΘ (rayRef_starAt o ⟨0, h₀⟩) (rayRef_starAt o' ⟨0, h₀'⟩) he
    obtain rfl : o = o' := Subtype.ext hk
    exact ⟨o.val, (hG.holdsSite_iff hΘ o _).mpr ⟨a, ha, rfl⟩,
      (hG.holdsSite_iff hΘ o _).mpr ⟨b, hb, rfl⟩⟩

/-- **The star partition of a G-net is the kernel of the name of a leaf's cell**, on the leaves
(§4.2). -/
theorem GNet.starPartition_iff (N : GNet (rootPlacement Γ 0)) (x y : StableSite) :
    starPartition N.stars (placedSign (rootPlacement Γ 0)) x y ↔
      x ∈ cellSites N.toCNet.cells ∧ y ∈ cellSites N.toCNet.cells ∧
        siteCell N.toCNet.cells x = siteCell N.toCNet.cells y :=
  N.toGShape.starPartition_iff x y

end StarPartition

end TranscendentalSyntax.MLL.ProbeMultiplicative
