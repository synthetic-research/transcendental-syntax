import Experiments.LocalisedStellar.LinearTests

/-!
# The localised stellar model: the linear sector is closed under the wired cut

**M2.8, by a charge count** (`linMember_wiredCut`). For linear members `Φ` of `(A, w) :: Γ` and
`Ψ` of `(A^⊥, v) :: Δ`, at an apart placement, the wired cut is a linear member of `Γ ++ Δ`. The
wired cut is sign-tested (`signTested_wiredCut`). For its classes, the proof goes through C = E
(`CompositionExecution.fuseBlocks_presents_comp`): the G-net of the wired cut is presented by the
static fusion of the blocks of the two G-nets along the cut's wires (`IsFusion`).
- **The charge of each output class is zero** (`fusion_count_balanced`). The output class of a
  name `n` in a component holds the entries of that component's classes with name `n`, off the
  wire ends. Each input class is one positive and one negative entry, so the classes of the
  component balance (`compAll_balanced`); each wire joins two entries of one class of the
  component, of opposite signs (`wire_signs_opposite`), so the wire ends balance
  (`compAll_ends_balanced`); the difference balances.
- **An output class has at most one positive entry** (by (c) for the stars of `GNet.comp`, the
  G-net of the wired cut), and it has an entry. With charge zero it is one positive and one
  negative entry (`linClasses_blockNet_of_balanced`).
- **No acyclicity is used.** A class of a component whose entries are all wire ends, such as a
  cycle of classes and wires, leaves no output class, and the count never asks for acyclicity.

The wired cut executes, so `linMember_wiredCut` takes `hMGU`; the counts do not.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.LinearTests`, `LocalisedStellar.CompositionExecution` (C = E),
`LocalisedStellar.StaticFusion` and `LocalisedStellar.SignTestedCut`, through their theorems; item
1 [H3]: the library's ray-injective execution, under `hMGU`, for the wired cut.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/LinearCut.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- the probe's `atEnd_cutWires` is not ported: it states what `StaticFusion.atEnd_cutWires`
  states, and its uses call that one;
- the probe's `lt_of_mem_getD`, the instance at lists of blocks of `StaticFusion.lt_of_mem_getD`,
  is not ported either: the proof of `compAll_ends_balanced` calls the general lemma;
- one name: the probe's `compEntries_eq` is `compEntries_eq_compAll`, since
  `StaticFusion.compEntries_eq` states another equation for `compEntries`, and the two short names
  would be visible together wherever `StaticFusion` is open;
- not ported, as no promoted result uses it: `no_output_class_of_all_ends`, that a component whose
  entries with a name are all wire ends leaves no output class with that name;
- the header is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open CompositionExecution

open Classical

/-! ## Counting positions -/

section Positions

variable {α : Type}

/-- **One position at most**: when the positions satisfying `P` are one, `P` counts one at most. -/
theorem countP_le_one_of_positions {P : α → Bool} : ∀ {l : List α},
    (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), P l[i] = true → P l[j] = true →
      i = j) → l.countP P ≤ 1
  | [], _ => Nat.zero_le _
  | a :: t, h => by
      rw [List.countP_cons]
      by_cases ha : P a = true
      · have h0 : t.countP P = 0 := List.countP_eq_zero.mpr fun x hx hPx => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have := h 0 (j + 1) (by simp) (by simp; omega) ha (by simpa using hPx)
          omega
        simp [ha, h0]
      · have ih := countP_le_one_of_positions (P := P) (l := t) fun i j hi hj hPi hPj => by
          have := h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using hPi)
            (by simpa using hPj)
          omega
        simp [ha]
        omega

/-- **Counting one at most makes the positions one.** -/
theorem positions_eq_of_countP_le_one {P : α → Bool} : ∀ {l : List α}, l.countP P ≤ 1 →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), P l[i] = true → P l[j] = true →
      i = j
  | [], _, i, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, h, i, j, hi, hj, hPi, hPj => by
      rw [List.countP_cons] at h
      have pos : ∀ {k : Nat} (hk : k + 1 < (a :: t).length), P (a :: t)[k + 1] = true →
          0 < t.countP P := fun {k} hk hPk =>
        List.countP_pos_iff.mpr ⟨_, List.getElem_mem (by simp at hk; omega), by simpa using hPk⟩
      have ht : t.countP P ≤ 1 := by
        split at h <;> omega
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              have h1 := pos hj hPj
              have ha : P a = true := by simpa using hPi
              rw [ite_eq_left ha] at h
              omega
      | succ i =>
          cases j with
          | zero =>
              have h1 := pos hi hPi
              have ha : P a = true := by simpa using hPj
              rw [ite_eq_left ha] at h
              omega
          | succ j =>
              have := positions_eq_of_countP_le_one ht i j (by simp at hi; omega)
                (by simp at hj; omega) (by simpa using hPi) (by simpa using hPj)
              omega

/-- **Splitting a count by a second predicate.** -/
theorem countP_split (P Q : α → Bool) : ∀ l : List α,
    l.countP P = l.countP (fun a => Q a && P a) + l.countP (fun a => !Q a && P a)
  | [] => rfl
  | a :: t => by
      rw [List.countP_cons, List.countP_cons, List.countP_cons, countP_split P Q t]
      cases P a <;> cases Q a <;> simp <;> omega

end Positions

/-! ## Linear blocks -/

section Blocks

/-- **The blocks of a linear block net are linear**: in a block, the entries with the variable of
an entry are that entry and one entry of the opposite sign. -/
theorem blocks_lin {bs : List Block} (hl : LinClasses (blockNet bs)) {k p : Nat}
    {c : Bool × SequentVertex × Nat} (h : entryAt bs k p = some c) :
    ∃ p' c', entryAt bs k p' = some c' ∧ c'.1 = !c.1 ∧ c'.2.2 = c.2.2 ∧
      ∀ q c'', entryAt bs k q = some c'' → c''.2.2 = c.2.2 → q = p ∨ q = p' := by
  have hr : (blockNet bs).rayRef k p = some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
    rw [blockNet_rayRef, h]
    rfl
  obtain ⟨p', ℓ', hr', huniq⟩ := hl hr
  rw [blockNet_rayRef] at hr'
  obtain ⟨c', hc', he⟩ := Option.map_eq_some_iff.mp hr'
  obtain ⟨e₁, -, e₃⟩ := siteRay_inj he
  refine ⟨p', c', hc', e₁, Term.var.inj e₃, fun q c'' hq hz => huniq (b' := c''.1)
    (ℓ'' := .address c''.2.1) ?_⟩
  rw [blockNet_rayRef, hq]
  show some (siteRay c''.1 (.address c''.2.1) (.var c''.2.2)) = _
  rw [hz]

/-- **The block net of two lists is linear when both are.** -/
theorem linClasses_blockNet_append {F G : List Block} (hF : LinClasses (blockNet F))
    (hG : LinClasses (blockNet G)) : LinClasses (blockNet (F ++ G)) := by
  intro k p b ℓ z hr
  rw [blockNet_rayRef] at hr
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hr
  rcases entryAt_append hc with ⟨hk, hc'⟩ | ⟨hk, hc'⟩
  · have hr' : (blockNet F).rayRef k p = some (siteRay b ℓ (.var z)) := by
      rw [blockNet_rayRef, hc']
      exact congrArg some he
    obtain ⟨p', ℓ', h', hu⟩ := hF hr'
    refine ⟨p', ℓ', ?_, fun {q b' ℓ''} hq => hu (b' := b') (ℓ'' := ℓ'') ?_⟩
    · rw [blockNet_rayRef] at h' ⊢
      unfold entryAt at h' ⊢
      rwa [List.getElem?_append_left hk]
    · rw [blockNet_rayRef] at hq ⊢
      unfold entryAt at hq ⊢
      rwa [List.getElem?_append_left hk] at hq
  · have hr' : (blockNet G).rayRef (k - F.length) p = some (siteRay b ℓ (.var z)) := by
      rw [blockNet_rayRef, hc']
      exact congrArg some he
    obtain ⟨p', ℓ', h', hu⟩ := hG hr'
    refine ⟨p', ℓ', ?_, fun {q b' ℓ''} hq => hu (b' := b') (ℓ'' := ℓ'') ?_⟩
    · rw [blockNet_rayRef] at h' ⊢
      unfold entryAt at h' ⊢
      rwa [List.getElem?_append_right hk]
    · rw [blockNet_rayRef] at hq ⊢
      unfold entryAt at hq ⊢
      rwa [List.getElem?_append_right hk] at hq

end Blocks

/-! ## The entries of a component -/

section Components

/-- **The entries of the blocks of component `i`**, each with its block. -/
def compAll (bs : List Block) (f : Nat → Nat) (i : Nat) :
    List (Nat × (Bool × SequentVertex × Nat)) :=
  ((List.range bs.length).filter fun k => f k == i).flatMap fun k =>
    (bs.getD k []).map fun c => (k, c)

theorem mem_compAll {bs : List Block} {f : Nat → Nat} {i : Nat}
    {kc : Nat × (Bool × SequentVertex × Nat)} :
    kc ∈ compAll bs f i ↔ kc.1 < bs.length ∧ f kc.1 = i ∧ kc.2 ∈ bs.getD kc.1 [] := by
  unfold compAll
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hm⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_filter, List.mem_range] at hk
    exact ⟨hk.1, by simpa using hk.2, hc⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨kc.1, List.mem_filter.mpr ⟨List.mem_range.mpr h₁, by simpa using h₂⟩,
      List.mem_map.mpr ⟨kc.2, h₃, rfl⟩⟩

/-- **Tagged lists over distinct tags have no duplicates.** -/
theorem nodup_flatMap_tag {β : Type} : ∀ {ks : List Nat}, ks.Nodup → ∀ {g : Nat → List β},
    (∀ k, (g k).Nodup) → (ks.flatMap fun k => (g k).map fun c => (k, c)).Nodup
  | [], _, _, _ => List.nodup_nil
  | k :: ks, hks, g, hg => by
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨List.pairwise_map.mpr ((hg k).imp fun hne e => hne (congrArg Prod.snd e)),
        nodup_flatMap_tag (List.nodup_cons.mp hks).2 hg, ?_⟩
      intro a ha b hb e
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k', hk', hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨c', -, rfl⟩ := List.mem_map.mp hb'
      have : k = k' := congrArg Prod.fst e
      exact (List.nodup_cons.mp hks).1 (this ▸ hk')

theorem compAll_nodup {bs : List Block} {f : Nat → Nat} {i : Nat}
    (hnd : ∀ k, (bs.getD k []).Nodup) : (compAll bs f i).Nodup :=
  nodup_flatMap_tag (List.Nodup.sublist List.filter_sublist List.nodup_range) hnd

/-- **The output entries of a component** are its entries off the wire ends, renamed. -/
theorem compEntries_eq_compAll (bs : List Block) (W : List Wire) (f : Nat → Nat)
    (ν : Nat × Nat → Nat) (i : Nat) : compEntries bs W f ν i =
      ((compAll bs f i).filter fun kc => !AtEnd W kc.2.2.1).map
        fun kc => (kc.2.1, kc.2.2.1, ν (kc.1, kc.2.2.2)) := by
  unfold compEntries compAll
  rw [List.filter_flatMap, List.map_flatMap]
  congr 1
  funext k
  rw [List.filter_map, List.map_map]
  rfl

end Components

/-! ## The charge count -/

section Count

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
  (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G)

include hap e₁ e₂ in
/-- **The two ends of a cut wire carry opposite signs**: the members' signs at the leaf `w·π` of
`A` and at the leaf `v·π` of `A^⊥` are opposite (`cutSign_left`, `cutSign_right`), and an entry
carries the members' sign at its address (`entry_sign`). -/
theorem wire_signs_opposite {π : List Branch} (hπ : π ∈ A.leafRoutes) {k k' p p' : Nat}
    {c c' : Bool × SequentVertex × Nat} (h : entryAt (F ++ G) k p = some c)
    (hc : c.2.1 = (w.1, w.2 ++ π)) (h' : entryAt (F ++ G) k' p' = some c')
    (hc' : c'.2.1 = (v.1, v.2 ++ π)) : c'.1 = !c.1 := by
  rw [entry_sign hap e₁ e₂ h, entry_sign hap e₁ e₂ h', hc, hc', cutSign_left hap hπ,
    cutSign_right hap hπ, Bool.not_not]

theorem entryAt_getElem {bs : List Block} {k p : Nat} (hk : k < bs.length)
    (hp : p < bs[k].length) : entryAt bs k p = some bs[k][p] := by
  unfold entryAt
  rw [List.getElem?_eq_getElem hk]
  simp [List.getElem?_eq_getElem hp]

include hap e₁ e₂ in
/-- **The entries of a block are distinct**: they are at distinct addresses. -/
theorem blocks_nodup (k : Nat) : ((F ++ G).getD k []).Nodup := by
  rcases Nat.lt_or_ge k (F ++ G).length with hk | hk
  · rw [getD_eq_getElem_of_lt hk]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij e => ?_
    have h₁ := entryAt_getElem hk hi
    have h₂ := entryAt_getElem hk hj
    rw [e] at h₁
    have := (entry_unique hap e₁ e₂ h₁ h₂ rfl).2
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    exact List.nodup_nil

/-- **The entry of the opposite sign with the variable of `c`, in the block `k`**, chosen. -/
noncomputable def mateEntry (bs : List Block) (k : Nat) (c : Bool × SequentVertex × Nat) :
    Bool × SequentVertex × Nat :=
  Classical.epsilon fun c' => c' ∈ bs.getD k [] ∧ c'.1 = !c.1 ∧ c'.2.2 = c.2.2

theorem mateEntry_spec {bs : List Block} (hl : LinClasses (blockNet bs)) {k : Nat}
    {c : Bool × SequentVertex × Nat} (hc : c ∈ bs.getD k []) :
    mateEntry bs k c ∈ bs.getD k [] ∧ (mateEntry bs k c).1 = !c.1 ∧
      (mateEntry bs k c).2.2 = c.2.2 := by
  obtain ⟨p, hp⟩ := mem_getD_iff_entryAt.mp hc
  obtain ⟨p', c', hc', e1, e2, -⟩ := blocks_lin hl hp
  exact Classical.epsilon_spec (p := fun c' => c' ∈ bs.getD k [] ∧ c'.1 = !c.1 ∧ c'.2.2 = c.2.2)
    ⟨c', mem_getD_iff_entryAt.mpr ⟨p', hc'⟩, e1, e2⟩

/-- **Two entries of one sign with one variable in a linear block are one entry.** -/
theorem eq_of_lin {bs : List Block} (hl : LinClasses (blockNet bs)) {k : Nat}
    {c c' : Bool × SequentVertex × Nat} (hc : c ∈ bs.getD k []) (hc' : c' ∈ bs.getD k [])
    (hs : c.1 = c'.1) (hz : c.2.2 = c'.2.2) : c = c' := by
  obtain ⟨p, hp⟩ := mem_getD_iff_entryAt.mp hc
  obtain ⟨q, hq⟩ := mem_getD_iff_entryAt.mp hc'
  obtain ⟨p', c'', hc'', e1, -, hu⟩ := blocks_lin hl hp
  rcases hu q c' hq hz.symm with rfl | rfl
  · exact Option.some.inj (hp.symm.trans hq)
  · rw [hc''] at hq
    obtain rfl := Option.some.inj hq
    rw [e1] at hs
    cases hc1 : c.1 <;> rw [hc1] at hs <;> simp at hs

include hap e₁ e₂ in
/-- **The classes of a component balance**: the class mate is an injection from the positive
entries with a name to the negative ones, and back. -/
theorem compAll_balanced (hl : LinClasses (blockNet (F ++ G))) (f : Nat → Nat)
    (ν : Nat × Nat → Nat) (i n : Nat) :
    (compAll (F ++ G) f i).countP (fun kc => kc.2.1 = true ∧ ν (kc.1, kc.2.2.2) = n) =
      (compAll (F ++ G) f i).countP (fun kc => kc.2.1 = false ∧ ν (kc.1, kc.2.2.2) = n) := by
  have hnd := compAll_nodup (f := f) (i := i) (blocks_nodup hap e₁ e₂)
  have le : ∀ s : Bool,
      (compAll (F ++ G) f i).countP (fun kc => kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n) ≤
        (compAll (F ++ G) f i).countP (fun kc => kc.2.1 = !s ∧ ν (kc.1, kc.2.2.2) = n) := by
    intro s
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    refine length_le_of_injOn (List.Nodup.sublist List.filter_sublist hnd)
      (fun kc => (kc.1, mateEntry (F ++ G) kc.1 kc.2)) (fun kc hkc => ?_)
      (fun kc hkc kc' hkc' e => ?_)
    · rw [List.mem_filter] at hkc ⊢
      obtain ⟨hmem, hP⟩ := hkc
      obtain ⟨h1, h2, h3⟩ := mem_compAll.mp hmem
      obtain ⟨m1, m2, m3⟩ := mateEntry_spec hl h3
      simp at hP
      refine ⟨mem_compAll.mpr ⟨h1, h2, m1⟩, ?_⟩
      simp [m2, m3, hP.1, hP.2]
    · rw [List.mem_filter] at hkc hkc'
      obtain ⟨hmem, hP⟩ := hkc
      obtain ⟨hmem', hP'⟩ := hkc'
      simp at hP hP'
      obtain ⟨-, -, h3⟩ := mem_compAll.mp hmem
      obtain ⟨-, -, h3'⟩ := mem_compAll.mp hmem'
      simp only [Prod.mk.injEq] at e
      obtain ⟨ek, em⟩ := e
      rw [← ek] at h3' em
      obtain ⟨-, -, m3⟩ := mateEntry_spec hl h3
      obtain ⟨-, -, m3'⟩ := mateEntry_spec hl h3'
      have hc := eq_of_lin hl h3 h3' (hP.1.trans hP'.1.symm) (m3.symm.trans (em ▸ m3'))
      exact Prod.ext ek hc
  have h1 := le true
  have h2 := le false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  omega

/-- **The other end of the cut wire at `u`**, chosen. -/
noncomputable def otherEnd (A : Formula) (w v u : SequentVertex) : SequentVertex :=
  Classical.epsilon fun u' => ∃ π ∈ A.leafRoutes,
    (u = (w.1, w.2 ++ π) ∧ u' = (v.1, v.2 ++ π)) ∨ (u = (v.1, v.2 ++ π) ∧ u' = (w.1, w.2 ++ π))

theorem otherEnd_spec {u : SequentVertex} (h : AtEnd (cutWires A w v) u) :
    ∃ π ∈ A.leafRoutes, (u = (w.1, w.2 ++ π) ∧ otherEnd A w v u = (v.1, v.2 ++ π)) ∨
      (u = (v.1, v.2 ++ π) ∧ otherEnd A w v u = (w.1, w.2 ++ π)) := by
  obtain ⟨π, hπ, hu⟩ := StaticFusion.atEnd_cutWires.mp h
  refine Classical.epsilon_spec (p := fun u' => ∃ π ∈ A.leafRoutes,
    (u = (w.1, w.2 ++ π) ∧ u' = (v.1, v.2 ++ π)) ∨ (u = (v.1, v.2 ++ π) ∧ u' = (w.1, w.2 ++ π)))
    ?_
  rcases hu with hu | hu
  · exact ⟨_, π, hπ, .inl ⟨hu, rfl⟩⟩
  · exact ⟨_, π, hπ, .inr ⟨hu, rfl⟩⟩

/-- **The entry at the other end of a wire**, with its block, chosen. -/
noncomputable def endPartner (A : Formula) (w v : SequentVertex) (bs : List Block)
    (kc : Nat × (Bool × SequentVertex × Nat)) : Nat × (Bool × SequentVertex × Nat) :=
  Classical.epsilon fun kc' => kc'.2 ∈ bs.getD kc'.1 [] ∧ kc'.2.2.1 = otherEnd A w v kc.2.2.1

include e₁ e₂ in
theorem endPartner_spec {kc : Nat × (Bool × SequentVertex × Nat)}
    (h : AtEnd (cutWires A w v) kc.2.2.1) :
    (endPartner A w v (F ++ G) kc).2 ∈ (F ++ G).getD (endPartner A w v (F ++ G) kc).1 [] ∧
      (endPartner A w v (F ++ G) kc).2.2.1 = otherEnd A w v kc.2.2.1 := by
  refine Classical.epsilon_spec (p := fun kc' : Nat × (Bool × SequentVertex × Nat) =>
    kc'.2 ∈ (F ++ G).getD kc'.1 [] ∧ kc'.2.2.1 = otherEnd A w v kc.2.2.1) ?_
  obtain ⟨π, hπ, ⟨-, ho⟩ | ⟨-, ho⟩⟩ := otherEnd_spec h
  · obtain ⟨k, p, c, hc, hu, -⟩ := cover_right e₂ (F := F) hπ
    exact ⟨(k, c), mem_getD_iff_entryAt.mpr ⟨p, hc⟩, hu.trans ho.symm⟩
  · obtain ⟨k, p, c, hc, hu, -⟩ := cover_left e₁ (G := G) hπ
    exact ⟨(k, c), mem_getD_iff_entryAt.mpr ⟨p, hc⟩, hu.trans ho.symm⟩

include hap e₁ e₂ in
/-- **The wire ends of a component balance**: the entry at the other end of the wire is in the
component, at an end, with the same name and the opposite sign, and the map is injective. -/
theorem compAll_ends_balanced {f : Nat → Nat} {ν : Nat × Nat → Nat}
    (h3 : ∀ k < (F ++ G).length, ∀ k' < (F ++ G).length,
      f k = f k' ↔ BlockJoin (F ++ G) (cutWires A w v) k k')
    (h4 : ∀ a c : Nat × Nat, a.1 < (F ++ G).length → c.1 < (F ++ G).length → f a.1 = f c.1 →
      (ν a = ν c ↔ EqvGen' (BlockWireLink (F ++ G) (cutWires A w v)) a c))
    (i n : Nat) :
    (compAll (F ++ G) f i).countP
        (fun kc => AtEnd (cutWires A w v) kc.2.2.1 ∧ kc.2.1 = true ∧ ν (kc.1, kc.2.2.2) = n) =
      (compAll (F ++ G) f i).countP
        (fun kc => AtEnd (cutWires A w v) kc.2.2.1 ∧ kc.2.1 = false ∧ ν (kc.1, kc.2.2.2) = n) := by
  have hnd := compAll_nodup (f := f) (i := i) (blocks_nodup hap e₁ e₂)
  -- the partner of an entry at an end
  have partner : ∀ kc, kc ∈ compAll (F ++ G) f i → AtEnd (cutWires A w v) kc.2.2.1 →
      endPartner A w v (F ++ G) kc ∈ compAll (F ++ G) f i ∧
        AtEnd (cutWires A w v) (endPartner A w v (F ++ G) kc).2.2.1 ∧
        (endPartner A w v (F ++ G) kc).2.1 = !kc.2.1 ∧
        ν ((endPartner A w v (F ++ G) kc).1, (endPartner A w v (F ++ G) kc).2.2.2) =
          ν (kc.1, kc.2.2.2) := by
    intro kc hkc hend
    obtain ⟨h1, h2, h3'⟩ := mem_compAll.mp hkc
    obtain ⟨m1, m2⟩ := endPartner_spec e₁ e₂ hend
    have hm1 := StaticFusion.lt_of_mem_getD m1
    obtain ⟨p, hp⟩ := mem_getD_iff_entryAt.mp h3'
    obtain ⟨p', hp'⟩ := mem_getD_iff_entryAt.mp m1
    obtain ⟨π, hπ, ⟨hu, ho⟩ | ⟨hu, ho⟩⟩ := otherEnd_spec hend
    · -- the entry is at `w·π`, its partner at `v·π`
      have hlink : BlockWireLink (F ++ G) (cutWires A w v) (kc.1, kc.2.2.2)
          ((endPartner A w v (F ++ G) kc).1, (endPartner A w v (F ++ G) kc).2.2.2) :=
        blockWireLink_cutWires_iff.mpr ⟨π, hπ, kc.2.1, (endPartner A w v (F ++ G) kc).2.1,
          by rw [← hu]; exact h3', by rw [← ho, ← m2]; exact m1⟩
      have hf : f kc.1 = f (endPartner A w v (F ++ G) kc).1 :=
        (h3 _ h1 _ hm1).mpr (.rel ⟨_, _, hlink⟩)
      refine ⟨mem_compAll.mpr ⟨hm1, hf.symm.trans h2, m1⟩, ?_, ?_, ?_⟩
      · exact StaticFusion.atEnd_cutWires.mpr ⟨π, hπ, .inr (m2.trans ho)⟩
      · exact wire_signs_opposite hap e₁ e₂ hπ hp hu hp' (m2.trans ho)
      · exact ((h4 _ _ h1 hm1 hf).mpr (.rel hlink)).symm
    · -- the entry is at `v·π`, its partner at `w·π`
      have hlink : BlockWireLink (F ++ G) (cutWires A w v)
          ((endPartner A w v (F ++ G) kc).1, (endPartner A w v (F ++ G) kc).2.2.2)
          (kc.1, kc.2.2.2) :=
        blockWireLink_cutWires_iff.mpr ⟨π, hπ, (endPartner A w v (F ++ G) kc).2.1, kc.2.1,
          by rw [← ho, ← m2]; exact m1, by rw [← hu]; exact h3'⟩
      have hf : f (endPartner A w v (F ++ G) kc).1 = f kc.1 :=
        (h3 _ hm1 _ h1).mpr (.rel ⟨_, _, hlink⟩)
      refine ⟨mem_compAll.mpr ⟨hm1, hf.trans h2, m1⟩, ?_, ?_, ?_⟩
      · exact StaticFusion.atEnd_cutWires.mpr ⟨π, hπ, .inl (m2.trans ho)⟩
      · have := wire_signs_opposite hap e₁ e₂ hπ hp' (m2.trans ho) hp hu
        rw [this, Bool.not_not]
      · exact (h4 _ _ hm1 h1 hf).mpr (.rel hlink)
  -- the partner map is injective on the ends
  have inj : ∀ kc kc', kc ∈ compAll (F ++ G) f i → kc' ∈ compAll (F ++ G) f i →
      AtEnd (cutWires A w v) kc.2.2.1 → AtEnd (cutWires A w v) kc'.2.2.1 →
      endPartner A w v (F ++ G) kc = endPartner A w v (F ++ G) kc' → kc = kc' := by
    intro kc kc' hkc hkc' hend hend' e
    have ho : otherEnd A w v kc.2.2.1 = otherEnd A w v kc'.2.2.1 :=
      (endPartner_spec e₁ e₂ hend).2.symm.trans (e ▸ (endPartner_spec e₁ e₂ hend').2)
    have hu : kc.2.2.1 = kc'.2.2.1 := by
      obtain ⟨π, hπ, ⟨hu, h⟩ | ⟨hu, h⟩⟩ := otherEnd_spec hend <;>
        obtain ⟨π', hπ', ⟨hu', h'⟩ | ⟨hu', h'⟩⟩ := otherEnd_spec hend'
      · rw [h, h'] at ho
        simp only [Prod.mk.injEq, List.append_cancel_left_eq] at ho
        rw [hu, hu', ho.2]
      · rw [h, h'] at ho
        exact absurd ho.symm (left_ne_right hap hπ' hπ)
      · rw [h, h'] at ho
        exact absurd ho (left_ne_right hap hπ hπ')
      · rw [h, h'] at ho
        simp only [Prod.mk.injEq, List.append_cancel_left_eq] at ho
        rw [hu, hu', ho.2]
    obtain ⟨-, -, hm⟩ := mem_compAll.mp hkc
    obtain ⟨-, -, hm'⟩ := mem_compAll.mp hkc'
    obtain ⟨ek, ec⟩ := mem_unique hap e₁ e₂ hm hm' hu
    exact Prod.ext ek ec
  have le : ∀ s : Bool,
      (compAll (F ++ G) f i).countP
          (fun kc => AtEnd (cutWires A w v) kc.2.2.1 ∧ kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n) ≤
        (compAll (F ++ G) f i).countP
          (fun kc => AtEnd (cutWires A w v) kc.2.2.1 ∧ kc.2.1 = !s ∧ ν (kc.1, kc.2.2.2) = n) := by
    intro s
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    refine length_le_of_injOn (List.Nodup.sublist List.filter_sublist hnd)
      (endPartner A w v (F ++ G)) (fun kc hkc => ?_) (fun kc hkc kc' hkc' e => ?_)
    · rw [List.mem_filter] at hkc ⊢
      obtain ⟨hmem, hP⟩ := hkc
      simp at hP
      obtain ⟨p1, p2, p3, p4⟩ := partner kc hmem hP.1
      refine ⟨p1, ?_⟩
      simp [p2, p3, p4, hP.2.1, hP.2.2]
    · rw [List.mem_filter] at hkc hkc'
      obtain ⟨hmem, hP⟩ := hkc
      obtain ⟨hmem', hP'⟩ := hkc'
      simp at hP hP'
      exact inj kc kc' hmem hmem' hP.1 hP'.1 e
  have h1 := le true
  have h2 := le false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  omega

include hap e₁ e₂ in
/-- **The charge of each output class is zero**: the classes of the component balance, the wire
ends balance, and the output class is the difference. -/
theorem fusion_count_balanced (hl : LinClasses (blockNet (F ++ G))) {out : List Block}
    (hfus : IsFusion (cutWires A w v) (F ++ G) out) {i : Nat} (hi : i < out.length) (n : Nat) :
    out[i].countP (fun e => e.1 = true ∧ e.2.2 = n) =
      out[i].countP (fun e => e.1 = false ∧ e.2.2 = n) := by
  obtain ⟨f, ν, -, -, h3, h4, h5⟩ := hfus
  have key : ∀ s : Bool, out[i].countP (fun e => e.1 = s ∧ e.2.2 = n) +
      (compAll (F ++ G) f i).countP
        (fun kc => AtEnd (cutWires A w v) kc.2.2.1 ∧ kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n) =
      (compAll (F ++ G) f i).countP (fun kc => kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n) := by
    intro s
    rw [(h5 i hi).countP_eq, compEntries_eq_compAll, List.countP_map, List.countP_filter,
      countP_split (fun kc => kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n)
        (fun kc => AtEnd (cutWires A w v) kc.2.2.1) (compAll (F ++ G) f i)]
    have e₃ : (compAll (F ++ G) f i).countP
        (fun kc => AtEnd (cutWires A w v) kc.2.2.1 ∧ kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n) =
        (compAll (F ++ G) f i).countP (fun kc => (AtEnd (cutWires A w v) kc.2.2.1 : Bool) &&
          (kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n : Bool)) :=
      List.countP_congr fun x _ => by simp
    have e₄ : (compAll (F ++ G) f i).countP (fun kc =>
        ((fun e : Bool × SequentVertex × Nat => (e.1 = s ∧ e.2.2 = n : Bool)) ∘
          fun kc : Nat × (Bool × SequentVertex × Nat) => (kc.2.1, kc.2.2.1, ν (kc.1, kc.2.2.2)))
          kc && !(AtEnd (cutWires A w v) kc.2.2.1 : Bool)) =
        (compAll (F ++ G) f i).countP (fun kc => !(AtEnd (cutWires A w v) kc.2.2.1 : Bool) &&
          (kc.2.1 = s ∧ ν (kc.1, kc.2.2.2) = n : Bool)) :=
      List.countP_congr fun x _ => by simp [Bool.and_comm]
    rw [e₃, e₄]
    omega
  have hb := compAll_balanced hap e₁ e₂ hl f ν i n
  have he := compAll_ends_balanced hap e₁ e₂ h3 h4 i n
  have kt := key true
  have kf := key false
  omega

end Count

/-! ## Balanced classes with one positive entry are linear -/

section Output

/-- **Balanced classes with at most one positive entry are linear**: every class of a block list
whose charge is zero, and whose positive entries are at one position, is one positive and one
negative entry. -/
theorem linClasses_blockNet_of_balanced {out : List Block}
    (hbal : ∀ (i : Nat) (hi : i < out.length) (n : Nat),
      out[i].countP (fun e => e.1 = true ∧ e.2.2 = n) =
        out[i].countP (fun e => e.1 = false ∧ e.2.2 = n))
    (hpos : ∀ {k p p' : Nat} {c c' : Bool × SequentVertex × Nat}, entryAt out k p = some c →
      entryAt out k p' = some c' → c.1 = true → c'.1 = true → c.2.2 = c'.2.2 → p = p') :
    LinClasses (blockNet out) := by
  intro k p b ℓ z hr
  rw [blockNet_rayRef] at hr
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨rfl, rfl, ez⟩ := siteRay_inj he
  have hz : c.2.2 = z := Term.var.inj ez
  have hk : k < out.length := lt_of_entryAt hc
  have entry : ∀ q (hq : q < out[k].length), entryAt out k q = some out[k][q] :=
    fun q hq => entryAt_getElem hk hq
  have hp : p < out[k].length := by
    unfold entryAt at hc
    rw [List.getElem?_eq_getElem hk, Option.bind_some] at hc
    exact (List.getElem?_eq_some_iff.mp hc).1
  have hcp : out[k][p] = c := Option.some.inj ((entry p hp).symm.trans hc)
  -- the positions with a sign and the variable `z` are one, for both signs
  have one_true : out[k].countP (fun e => e.1 = true ∧ e.2.2 = z) ≤ 1 :=
    countP_le_one_of_positions fun q₁ q₂ h₁ h₂ hP₁ hP₂ => by
      simp at hP₁ hP₂
      exact hpos (entry q₁ h₁) (entry q₂ h₂) hP₁.1 hP₂.1 (hP₁.2.trans hP₂.2.symm)
  have one : ∀ s : Bool, ∀ (q₁ q₂ : Nat) (h₁ : q₁ < out[k].length) (h₂ : q₂ < out[k].length),
      out[k][q₁].1 = s → out[k][q₁].2.2 = z → out[k][q₂].1 = s → out[k][q₂].2.2 = z →
        q₁ = q₂ := by
    intro s q₁ q₂ h₁ h₂ hs₁ hz₁ hs₂ hz₂
    cases s with
    | true =>
        exact positions_eq_of_countP_le_one one_true q₁ q₂ h₁ h₂ (by simp [hs₁, hz₁])
          (by simp [hs₂, hz₂])
    | false =>
        have : out[k].countP (fun e => e.1 = false ∧ e.2.2 = z) ≤ 1 := by
          rw [← hbal k hk z]
          exact one_true
        exact positions_eq_of_countP_le_one this q₁ q₂ h₁ h₂ (by simp [hs₁, hz₁])
          (by simp [hs₂, hz₂])
  -- an entry of the opposite sign with the variable `z`
  have pos : 0 < out[k].countP (fun e => e.1 = !c.1 ∧ e.2.2 = z) := by
    have h₀ : 0 < out[k].countP (fun e => e.1 = c.1 ∧ e.2.2 = z) :=
      List.countP_pos_iff.mpr ⟨c, hcp ▸ List.getElem_mem hp, by simp [hz]⟩
    cases hb : c.1 with
    | true =>
        rw [hb] at h₀
        have := hbal k hk z
        simp only [Bool.not_true]
        omega
    | false =>
        rw [hb] at h₀
        have := hbal k hk z
        simp only [Bool.not_false]
        omega
  obtain ⟨c', hc', hP'⟩ := List.countP_pos_iff.mp pos
  simp at hP'
  obtain ⟨p', hp', rfl⟩ := List.getElem_of_mem hc'
  refine ⟨p', .address out[k][p'].2.1, ?_, fun {q b' ℓ''} hq => ?_⟩
  · rw [blockNet_rayRef, entry p' hp']
    show some (siteRay out[k][p'].1 (.address out[k][p'].2.1) (.var out[k][p'].2.2)) = _
    rw [hP'.1, hP'.2]
  · rw [blockNet_rayRef] at hq
    obtain ⟨c'', hc'', he''⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨rfl, -, ez''⟩ := siteRay_inj he''
    have hq' : q < out[k].length := by
      unfold entryAt at hc''
      rw [List.getElem?_eq_getElem hk, Option.bind_some] at hc''
      exact (List.getElem?_eq_some_iff.mp hc'').1
    have hcq : out[k][q] = c'' := Option.some.inj ((entry q hq').symm.trans hc'')
    have hz'' : c''.2.2 = z := Term.var.inj ez''
    by_cases hs : c''.1 = c.1
    · exact .inl (one c.1 q p hq' hp (by rw [hcq, hs]) (by rw [hcq, hz''])
        (by rw [hcp]) (by rw [hcp, hz]))
    · have hs' : c''.1 = !c.1 := by
        generalize c''.1 = x at hs ⊢
        generalize c.1 = y at hs ⊢
        cases x <;> cases y <;> simp at hs ⊢
      exact .inr (one (!c.1) q p' hq' hp' (by rw [hcq, hs']) (by rw [hcq, hz'']) hP'.1 hP'.2)

end Output

/-! ## M2.8: the linear members are closed under the wired cut -/

section WiredCut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **A placed site is an address.** -/
theorem exists_address_of_placedSites {Θ : Placement} {ℓ : StableSite} (h : placedSites Θ ℓ) :
    ∃ u, ℓ = .address u := by
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp (mem_leafList.mpr h)
  exact ⟨u, rfl⟩

/-- **A G-net is presented by the blocks of its stars.** -/
theorem exists_blocks {Θ : Placement} (N : GNet Θ) :
    ∃ F, N.stars.PresentationEquivalent (blockNet F) := by
  obtain ⟨M, hM⟩ := N.side.support
  refine ⟨decodeBlocks N.stars M,
    presentationEquivalent_symm (decodeBlocks_presentationEquivalent hM fun {k p y} hy => ?_)⟩
  obtain ⟨ℓ, t, hℓ, -, rfl⟩ := N.side.side.isSiteRay hy
  obtain ⟨z, rfl⟩ := N.side.vars hy
  obtain ⟨u, rfl⟩ := exists_address_of_placedSites hℓ
  exact ⟨(placedSign Θ (.address u), u, z), rfl⟩

/-- **M2.8: the linear members are closed under the wired cut**, at every apart placement. The
wired cut is sign-tested (`signTested_wiredCut`). Its classes: C = E presents it by the static
fusion of the operands' blocks (`fuseBlocks_presents_comp`); every output class there has charge
zero (`fusion_count_balanced`) and at most one positive entry (by (c) for the composite G-net), so
it is one positive and one negative entry (`linClasses_blockNet_of_balanced`). -/
theorem linMember_wiredCut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (h₁ : LinMember ((A, w) :: Γ) Φ) (h₂ : LinMember ((A.dual, v) :: Δ) Ψ) :
    LinMember (Γ ++ Δ) (wiredCut hMGU A w v Φ Ψ) := by
  have hΘ₁ := placedApart_cutLeft hap
  have hΘ₂ := placedApart_cutRight hap
  refine ⟨signTested_wiredCut hMGU hap h₁.1.1 h₂.1.1 h₁.1.2 h₂.1.2, ?_⟩
  obtain ⟨F, hF⟩ := exists_blocks (GNet.ofSignTested hΘ₁ h₁.1)
  obtain ⟨G, hG⟩ := exists_blocks (GNet.ofSignTested hΘ₂ h₂.1)
  let N₁ := (GNet.ofSignTested hΘ₁ h₁.1).ofPresentationEquivalent hF
  let N₂ := (GNet.ofSignTested hΘ₂ h₂.1).ofPresentationEquivalent hG
  have e₁ : N₁.stars = blockNet F := rfl
  have e₂ : N₂.stars = blockNet G := rfl
  have hl₁ : LinClasses (blockNet F) := LinClasses.of_presentationEquivalent h₁.2 hF
  have hl₂ : LinClasses (blockNet G) := LinClasses.of_presentationEquivalent h₂.2 hG
  have hl : LinClasses (blockNet (F ++ G)) := linClasses_blockNet_append hl₁ hl₂
  have hpres := fuseBlocks_presents_comp hMGU hap e₁ e₂
  have hvc : VariableClasses (Γ ++ Δ) (blockNet (fuseBlocks (cutWires A w v) (F ++ G))) :=
    VariableClasses.of_presentationEquivalent (GNet.comp hMGU hap N₁ N₂).classes
      (presentationEquivalent_symm hpres)
  have hpos : ∀ {k p p' : Nat} {c c' : Bool × SequentVertex × Nat},
      entryAt (fuseBlocks (cutWires A w v) (F ++ G)) k p = some c →
        entryAt (fuseBlocks (cutWires A w v) (F ++ G)) k p' = some c' → c.1 = true →
          c'.1 = true → c.2.2 = c'.2.2 → p = p' := by
    intro k p p' c c' hc hc' h1 h1' hz
    have hr : (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).rayRef k p =
        some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
      rw [blockNet_rayRef, hc]
      rfl
    have hr' : (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).rayRef k p' =
        some (siteRay c'.1 (.address c'.2.1) (.var c.2.2)) := by
      rw [blockNet_rayRef, hc', hz]
      rfl
    exact (hvc hr hr').2 h1 h1'
  have hlo : LinClasses (blockNet (fuseBlocks (cutWires A w v) (F ++ G))) :=
    linClasses_blockNet_of_balanced
      (fun _ hi n => fusion_count_balanced hap e₁ e₂ hl (isFusion_fuseBlocks _ _) hi n) hpos
  have hcomp : LinClasses (GNet.comp hMGU hap N₁ N₂).stars :=
    LinClasses.of_presentationEquivalent hlo hpres
  have hE : ErasedEquivalent (GNet.comp hMGU hap N₁ N₂).stars (wiredCut hMGU A w v Φ Ψ) := by
    refine (GNet.comp_erasedEquivalent hMGU hap N₁ N₂).trans (erasedEquivalent_wiredCut hMGU ?_ ?_)
    · exact (ErasedEquivalent.of_equivalent (presentationEquivalent_symm hF)).trans
        (erasedEquivalent_erasePlain Φ).symm
    · exact (ErasedEquivalent.of_equivalent (presentationEquivalent_symm hG)).trans
        (erasedEquivalent_erasePlain Ψ).symm
  have hcomp' : LinClasses (erasePlain (GNet.comp hMGU hap N₁ N₂).stars) := by
    rw [(GNet.comp hMGU hap N₁ N₂).erased]
    exact hcomp
  exact @LinClasses.of_erasedEquivalent _ _ hcomp' hE

end WiredCut

end TranscendentalSyntax.MLL.LocalisedStellar
