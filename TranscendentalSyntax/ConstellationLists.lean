import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.Diagrams

/-!
# Lists of stars, and `mapM` in `Option`

General helpers about constellations given by lists of stars (`RawConstellation.ofList`)
and about `List.mapM` in `Option`, which the translations of proof-structures use. They were
extracted from `ProofStructureAxiomCut` (#212), `ProofStructureTensorPar` (#213) and
`ProofStructureTests` (#198), as the reviews of #212, #213, #217 and #221 asked, so that a
module needing them no longer imports those large modules. Every declaration keeps its name
and its statement: those that came from the proof-structure modules keep their names in the
`MLL` namespace.

- **Lists of stars.**
  - `RawConstellation.ofList L` has an occurrence exactly below the length of `L`
    (`RawConstellation.ofList_isSome_iff`, and `MLL.ofList_isSome_iff`), with the list's
    entry there (`RawConstellation.ofList_starAt`).
  - The constellation of `L₁ ++ L₂` is the union of those of `L₁` and `L₂`, up to
    equivalence of presentations (`RawConstellation.ofListAppend`).
  - Permuted lists give equivalent presentations (`RawConstellation.ofList_perm`), and so
    does moving a star to the end as a variant of it (`MLL.ofList_moveToEnd`).
  - A ray of the constellation of a list is a ray of one of its stars
    (`MLL.RawConstellation.ofList_ray`).
- **`mapM` in `Option`.**
  - On a list with a head (`List.mapM_cons_eq_some`).
  - It follows a permutation (`List.Perm.mapM_some`).
  - What it returns comes from the list, entry by entry, and holds a value of every member
    (`MLL.List.exists_of_mapM_eq_some`, `MLL.List.mem_of_mapM_some`,
    `MLL.List.mapM_some_of_mem`).
  - Functions that agree on the list give the same result (`MLL.List.mapM_congr_mem`).
- **`find?` after `erase`** of an element without the property
  (`MLL.List.find?_erase_of_false`).

The selection lemmas that `ProofStructureAxiomCut` also held, such as `hasSelectedColour_or`,
moved to `PartialExecutionUnion`, next to `NoSelectedRay`, which they need.

Scope: general facts about lists and constellations, with no source statement.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Lists of stars -/

section Lists

theorem RawConstellation.ofList_isSome_iff {L : List (RawStar σ)} {i : Nat} :
    (RawConstellation.ofList L i).isSome ↔ i < L.length := by
  simp [RawConstellation.ofList]

theorem RawConstellation.ofList_starAt {L : List (RawStar σ)}
    (o : (RawConstellation.ofList L).Occurrence) :
    (RawConstellation.ofList L).starAt o =
      L[o.val]'(RawConstellation.ofList_isSome_iff.mp o.property) :=
  Option.get_of_eq_some _ (List.getElem?_eq_getElem _)

/-- The occurrences of the constellation of `L₁ ++ L₂`: those of `L₁`, then those of
`L₂`. -/
def RawConstellation.ofListAppendOccurrences (L₁ L₂ : List (RawStar σ)) :
    IndexBijection (RawConstellation.ofList (L₁ ++ L₂)).Occurrence
      ((RawConstellation.ofList L₁).Occurrence ⊕ (RawConstellation.ofList L₂).Occurrence) where
  forward o := if h : o.val < L₁.length then .inl ⟨o.val, RawConstellation.ofList_isSome_iff.mpr h⟩
    else .inr ⟨o.val - L₁.length, RawConstellation.ofList_isSome_iff.mpr (by
      have := RawConstellation.ofList_isSome_iff.mp o.property
      simp only [List.length_append] at this
      omega)⟩
  backward
    | .inl o => ⟨o.val, RawConstellation.ofList_isSome_iff.mpr (by
        have := RawConstellation.ofList_isSome_iff.mp o.property
        simp only [List.length_append]
        omega)⟩
    | .inr o => ⟨o.val + L₁.length, RawConstellation.ofList_isSome_iff.mpr (by
        have := RawConstellation.ofList_isSome_iff.mp o.property
        simp only [List.length_append]
        omega)⟩
  leftInv o := by
    apply Subtype.ext
    by_cases h : o.val < L₁.length
    · simp [h]
    · simp [h]
      omega
  rightInv s := by
    cases s with
    | inl o =>
        have h : o.val < L₁.length := RawConstellation.ofList_isSome_iff.mp o.property
        simp [h]
    | inr o =>
        have h : ¬ o.val + L₁.length < L₁.length := by omega
        simp [h]

/-- **The constellation of `L₁ ++ L₂` is the union of those of `L₁` and `L₂`**, up to
equivalence of presentations. -/
noncomputable def RawConstellation.ofListAppend (L₁ L₂ : List (RawStar σ)) :
    (RawConstellation.ofList (L₁ ++ L₂)).PresentationEquiv
      ((RawConstellation.ofList L₁).disjointUnion (RawConstellation.ofList L₂)) :=
  RawConstellation.PresentationEquiv.viaIndex (RawConstellation.ofListAppendOccurrences L₁ L₂)
    (RawConstellation.disjointUnionOccurrences _ _)
    (Sum.elim (RawConstellation.ofList L₁).starAt (RawConstellation.ofList L₂).starAt)
    (fun o => by
      rw [RawConstellation.ofList_starAt]
      by_cases h : o.val < L₁.length
      · have hf : (RawConstellation.ofListAppendOccurrences L₁ L₂).forward o =
            .inl ⟨o.val, RawConstellation.ofList_isSome_iff.mpr h⟩ := by
          simp [RawConstellation.ofListAppendOccurrences, h]
        rw [hf, Sum.elim_inl, RawConstellation.ofList_starAt]
        exact List.getElem_append_left h
      · have hf : (RawConstellation.ofListAppendOccurrences L₁ L₂).forward o =
            .inr ⟨o.val - L₁.length, RawConstellation.ofList_isSome_iff.mpr (by
              have := RawConstellation.ofList_isSome_iff.mp o.property
              simp only [List.length_append] at this
              omega)⟩ := by
          simp [RawConstellation.ofListAppendOccurrences, h]
        rw [hf, Sum.elim_inr, RawConstellation.ofList_starAt]
        exact List.getElem_append_right (by omega))
    (fun o => RawConstellation.disjointUnion_starAt _ _ o)

/-- Two stars in either order. -/
noncomputable def RawConstellation.ofListSwap (a b : RawStar σ) :
    (RawConstellation.ofList [a, b]).PresentationEquiv (RawConstellation.ofList [b, a]) :=
  (RawConstellation.ofListAppend [a] [b]).trans
    ((RawConstellation.disjointUnion_comm _ _).trans (RawConstellation.ofListAppend [b] [a]).symm)

/-- **Permuted lists give equivalent presentations.** -/
theorem RawConstellation.ofList_perm {L L' : List (RawStar σ)} (h : L.Perm L') :
    (RawConstellation.ofList L).PresentationEquivalent (RawConstellation.ofList L') := by
  induction h with
  | nil => exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | cons x _ ih =>
      obtain ⟨e⟩ := ih
      exact ⟨(RawConstellation.ofListAppend [x] _).trans
        (((RawConstellation.PresentationEquiv.refl _).disjointUnion e).trans
          (RawConstellation.ofListAppend [x] _).symm)⟩
  | swap x y l =>
      exact ⟨(RawConstellation.ofListAppend [y, x] l).trans
        (((RawConstellation.ofListSwap y x).disjointUnion
            (RawConstellation.PresentationEquiv.refl _)).trans
          (RawConstellation.ofListAppend [x, y] l).symm)⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨e₁⟩ := ih₁
      obtain ⟨e₂⟩ := ih₂
      exact ⟨e₁.trans e₂⟩

/-- `mapM` in `Option` on a list with a head. -/
theorem List.mapM_cons_eq_some {α β : Type} {f : α → Option β} {a : α} {l : List α}
    {M : List β} :
    (a :: l).mapM f = some M ↔ ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ M = b :: bs := by
  rw [List.mapM_cons]
  cases h₁ : f a <;> cases h₂ : l.mapM f <;> simp [eq_comm]

/-- **`mapM` in `Option` follows a permutation**: on a permuted list it gives a
permuted result. -/
theorem List.Perm.mapM_some {α β : Type} {f : α → Option β} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : ∀ {M₁ : List β}, l₁.mapM f = some M₁ →
      ∃ M₂, l₂.mapM f = some M₂ ∧ M₁.Perm M₂ := by
  induction h with
  | nil =>
      intro M₁ hM
      exact ⟨M₁, hM, List.Perm.refl _⟩
  | cons x _ ih =>
      intro M₁ hM
      obtain ⟨b, bs, hb, hbs, rfl⟩ := List.mapM_cons_eq_some.mp hM
      obtain ⟨bs', hbs', hp⟩ := ih hbs
      exact ⟨b :: bs', List.mapM_cons_eq_some.mpr ⟨b, bs', hb, hbs', rfl⟩, hp.cons b⟩
  | swap x y l =>
      intro M₁ hM
      obtain ⟨b, bs, hb, hbs, rfl⟩ := List.mapM_cons_eq_some.mp hM
      obtain ⟨a, cs, ha, hcs, rfl⟩ := List.mapM_cons_eq_some.mp hbs
      exact ⟨a :: b :: cs, List.mapM_cons_eq_some.mpr ⟨a, b :: cs, ha,
        List.mapM_cons_eq_some.mpr ⟨b, cs, hb, hcs, rfl⟩, rfl⟩, List.Perm.swap a b cs⟩
  | trans _ _ ih₁ ih₂ =>
      intro M₁ hM
      obtain ⟨M₂, hM₂, hp₁⟩ := ih₁ hM
      obtain ⟨M₃, hM₃, hp₂⟩ := ih₂ hM₂
      exact ⟨M₃, hM₃, hp₁.trans hp₂⟩

end Lists


end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Constellations of lists of stars -/

/-- A ray of a constellation given by a list of stars is a ray of one of them. -/
theorem RawConstellation.ofList_ray {σ : Signature} {L : List (RawStar σ)} {i : Nat}
    (r : IndexedRay (RawConstellation.ofList L) i) : ∃ s ∈ L, ∃ k, r.value = s.2 k :=
  ⟨⟨r.count, r.star⟩, List.mem_of_getElem? r.found, r.index, rfl⟩

/-- What `List.mapM` returns in `Option` comes from the list, entry by entry. -/
theorem List.exists_of_mapM_eq_some {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {L' : List β}, L.mapM f = some L' → ∀ b ∈ L', ∃ a ∈ L, f a = some b
  | [], L', h, b, hb => by
      simp only [List.mapM_nil] at h
      cases h
      cases hb
  | a :: as, L', h, b, hb => by
      rw [List.mapM_cons] at h
      cases hfa : f a with
      | none => simp [hfa] at h
      | some b₀ =>
          cases hrest : as.mapM f with
          | none => simp [hfa, hrest] at h
          | some bs =>
              have h' : b₀ :: bs = L' := by simpa [hfa, hrest] using h
              subst h'
              rcases List.mem_cons.mp hb with rfl | hb
              · exact ⟨a, List.mem_cons_self .., hfa⟩
              · obtain ⟨a', ha', hfa'⟩ := List.exists_of_mapM_eq_some hrest b hb
                exact ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩

/-- `mapM` with functions that agree on the list. -/
theorem List.mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, g a = f a) → l.mapM g = l.mapM f
  | [], _ => rfl
  | a :: l, h => by
      rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
        List.mapM_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- What `mapM` returns in `Option` holds a value of every member. -/
theorem List.mapM_some_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → ∀ {a : α}, a ∈ l → ∃ b, f a = some b
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | a₀ :: l, M, h, a, ha => by
      obtain ⟨b, bs, hb, hbs, -⟩ := SourceStellar.List.mapM_cons_eq_some.mp h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨b, hb⟩
      · exact List.mapM_some_of_mem hbs ha'

/-- And every value it returns comes from a member. -/
theorem List.mem_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → ∀ {b : β}, b ∈ M → ∃ a ∈ l, f a = some b
  | [], M, h, b, hb => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact absurd hb List.not_mem_nil
  | a₀ :: l, M, h, b, hb => by
      obtain ⟨b₀, bs, hb₀, hbs, rfl⟩ := SourceStellar.List.mapM_cons_eq_some.mp h
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨a₀, List.mem_cons_self, hb₀⟩
      · obtain ⟨a, ha, hfa⟩ := List.mem_of_mapM_some hbs hb'
        exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

/-- An element without the property, erased, leaves the first with it alone. -/
theorem List.find?_erase_of_false {α : Type} [BEq α] [LawfulBEq α] {P : α → Bool} {a : α}
    (ha : P a = false) : ∀ l : List α, (l.erase a).find? P = l.find? P
  | [] => rfl
  | b :: l => by
      rw [List.erase_cons]
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hb
        simp only [hba, Bool.false_eq_true, ite_false, List.find?_cons]
        rw [List.find?_erase_of_false ha l]

/-! ### Lists of stars -/

theorem ofList_isSome_iff {σ : Signature} (L : List (RawStar σ)) (i : Nat) :
    ((RawConstellation.ofList L) i).isSome = true ↔ i < L.length := by
  show (L[i]?).isSome = true ↔ _
  cases h : L[i]? with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Nat.not_lt]
      exact List.getElem?_eq_none_iff.mp h
  | some s =>
      simp only [Option.isSome_some, true_iff]
      exact Nat.lt_of_not_le fun hle => by
        rw [List.getElem?_eq_none hle] at h
        cases h

/-- Stars found at two occurrences of the same entry are equal. -/
theorem starAt_eq_of_eq {σ : Signature} {Φ Ψ : RawConstellation σ} {o : Φ.Occurrence}
    {o' : Ψ.Occurrence} (h : Φ o.val = Ψ o'.val) : Φ.starAt o = Ψ.starAt o' :=
  Option.get_of_eq_some _ (h.trans (Option.some_get o'.property).symm)

/-- The star at an occurrence of a constellation is the one found there. -/
theorem starAt_of_eq_some {σ : Signature} {Φ : RawConstellation σ} {o : Φ.Occurrence}
    {s : RawStar σ} (h : Φ o.val = some s) : Φ.starAt o = s :=
  Option.get_of_eq_some _ h

/-- Where a move to the end sends a position: before `m` it stays, `m` goes to `len`, and
after `m` it moves back by one. -/
private def moveFwd (m len i : Nat) : Nat := if i < m then i else if i = m then len else i - 1

/-- And back. -/
private def moveBwd (m len j : Nat) : Nat := if j < m then j else if j = len then m else j + 1

/-- **Moving a star of a list to the end**, as a variant of it, is an equivalence of
presentations. -/
noncomputable def ofList_moveToEnd {σ : Signature} (A B : List (RawStar σ)) {a b : RawStar σ}
    (h : a.VariantMap b) :
    (RawConstellation.ofList (A ++ a :: B)).PresentationEquiv
      (RawConstellation.ofList (A ++ B ++ [b])) where
  occurrence :=
    { forward := fun o => ⟨moveFwd A.length (A.length + B.length) o.val, by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_cons] at ho
        refine (ofList_isSome_iff _ _).mpr ?_
        simp only [List.length_append, List.length_singleton, moveFwd]
        split
        · omega
        · split <;> omega⟩
      backward := fun o => ⟨moveBwd A.length (A.length + B.length) o.val, by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_singleton] at ho
        refine (ofList_isSome_iff _ _).mpr ?_
        simp only [List.length_append, List.length_cons, moveBwd]
        split
        · omega
        · split <;> omega⟩
      leftInv := fun o => Subtype.ext (by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_cons] at ho
        show moveBwd A.length (A.length + B.length) (moveFwd A.length (A.length + B.length) o.val) =
          o.val
        unfold moveFwd moveBwd
        by_cases h₁ : o.val < A.length
        · simp [h₁]
        · by_cases h₂ : o.val = A.length
          · have h₃ : ¬ A.length + B.length < A.length := by omega
            simp only [h₂, h₃, Nat.lt_irrefl, ↓reduceIte]
          · have h₃ : ¬ o.val - 1 < A.length := by omega
            have h₄ : ¬ o.val - 1 = A.length + B.length := by omega
            simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
            omega)
      rightInv := fun o => Subtype.ext (by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_singleton] at ho
        show moveFwd A.length (A.length + B.length) (moveBwd A.length (A.length + B.length) o.val) =
          o.val
        unfold moveFwd moveBwd
        by_cases h₁ : o.val < A.length
        · simp [h₁]
        · by_cases h₂ : o.val = A.length + B.length
          · have h₄ : ¬ A.length + B.length < A.length := by omega
            simp only [h₂, h₄, Nat.lt_irrefl, ↓reduceIte]
          · have h₃ : ¬ o.val + 1 < A.length := by omega
            have h₄ : ¬ o.val + 1 = A.length := by omega
            simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
            omega) }
  star o :=
    if h₁ : o.val < A.length then
      RawStar.VariantMap.ofEq (starAt_eq_of_eq (by
        show (A ++ a :: B)[o.val]? = (A ++ B ++ [b])[moveFwd A.length (A.length + B.length) o.val]?
        rw [show moveFwd A.length (A.length + B.length) o.val = o.val by simp [moveFwd, h₁],
          List.getElem?_append_left h₁, List.append_assoc, List.getElem?_append_left h₁]))
    else if h₂ : o.val = A.length then
      (RawStar.VariantMap.ofEq (starAt_of_eq_some (by
          show (A ++ a :: B)[o.val]? = some a
          rw [h₂, List.getElem?_append_right (Nat.le_refl _)]
          simp))).trans
        (h.trans (RawStar.VariantMap.ofEq (starAt_of_eq_some (by
          show (A ++ B ++ [b])[moveFwd A.length (A.length + B.length) o.val]? = some b
          rw [show moveFwd A.length (A.length + B.length) o.val = A.length + B.length by
              simp [moveFwd, h₂],
            List.getElem?_append_right (by simp)]
          simp)).symm))
    else
      RawStar.VariantMap.ofEq (starAt_eq_of_eq (by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_cons] at ho
        show (A ++ a :: B)[o.val]? = (A ++ B ++ [b])[moveFwd A.length (A.length + B.length) o.val]?
        rw [show moveFwd A.length (A.length + B.length) o.val = o.val - 1 by
            simp [moveFwd, h₁, h₂],
          List.getElem?_append_right (by omega), List.append_assoc,
          List.getElem?_append_right (by omega),
          show o.val - A.length = (o.val - 1 - A.length) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega)]))

end TranscendentalSyntax.MLL
