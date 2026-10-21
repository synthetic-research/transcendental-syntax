import TranscendentalSyntax.ConstellationIdentity

/-!
# The union of constellations

ES2022 Notation 2.10 writes `Φ ⊎ Ψ` for the disjoint union of two constellations:
its index set is the disjoint union of theirs, and each index carries its side's
star. So it keeps every star of both, as separate occurrences even when equal,
since constellations are families of stars (Def 2.6). With constellations indexed
by numbers, the union interleaves the two families' indices
(`RawConstellation.disjointUnion`): `Φ`'s star at `i` is at `2i`, and `Ψ`'s at
`2i + 1`.
- Its occurrences are the disjoint sum of the two families'
  (`RawConstellation.disjointUnionOccurrences`), with the same stars
  (`RawConstellation.disjointUnion_starAt_inl`, `_inr`).
- It descends to constellations (`Constellation.disjointUnion`,
  `quotientOfRaw_disjointUnion`).
- It respects equivalence of presentations on each side
  (`RawConstellation.PresentationEquiv.disjointUnion`,
  `Constellation.PresentationEquivalent.disjointUnion`).
- It is commutative and associative up to equivalence of presentations
  (`RawConstellation.disjointUnion_comm`, `RawConstellation.disjointUnion_assoc`),
  with the constellation with no star as its unit
  (`RawConstellation.disjointUnion_empty_left`, `_right`), and so are the unions
  of constellations (`Constellation.disjointUnion_comm`, `_assoc`,
  `_empty_left`, `_empty_right`): the interleaving is a choice of presentation,
  as the disjoint union of index sets is commutative and associative only up to a
  bijection.

Also `RawConstellation.ofList`, a list of stars as a constellation. Both were in
`ProofStructureVehicle` (#159), whose review suggested this neutral module; #135's
gate 5 uses the union.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- A list of stars as a constellation, indexed by their positions in the list. -/
def RawConstellation.ofList (stars : List (RawStar σ)) : RawConstellation σ :=
  fun i => stars[i]?

/-- The **disjoint union** `Φ ⊎ Ψ` of two constellations, interleaving their
indices. -/
def RawConstellation.disjointUnion (Φ Ψ : RawConstellation σ) : RawConstellation σ :=
  fun k => if k % 2 = 0 then Φ (k / 2) else Ψ (k / 2)

namespace RawConstellation

variable (Φ Ψ Χ : RawConstellation σ)

theorem disjointUnion_even (i : Nat) : Φ.disjointUnion Ψ (2 * i) = Φ i := by
  unfold disjointUnion
  rw [show 2 * i / 2 = i by omega]
  simp

theorem disjointUnion_odd (i : Nat) : Φ.disjointUnion Ψ (2 * i + 1) = Ψ i := by
  unfold disjointUnion
  rw [show (2 * i + 1) / 2 = i by omega]
  simp [Nat.add_mod]

private theorem even_isSome {k : Nat} (h : k % 2 = 0) (hk : (Φ.disjointUnion Ψ k).isSome) :
    (Φ (k / 2)).isSome := by
  simpa [disjointUnion, h] using hk

private theorem odd_isSome {k : Nat} (h : ¬ k % 2 = 0) (hk : (Φ.disjointUnion Ψ k).isSome) :
    (Ψ (k / 2)).isSome := by
  simpa [disjointUnion, h] using hk

/-- **The occurrences of a union are those of its two constellations.** -/
def disjointUnionOccurrences :
    IndexBijection (Φ.disjointUnion Ψ).Occurrence (Φ.Occurrence ⊕ Ψ.Occurrence) where
  forward o := if h : o.val % 2 = 0 then .inl ⟨o.val / 2, even_isSome Φ Ψ h o.property⟩
    else .inr ⟨o.val / 2, odd_isSome Φ Ψ h o.property⟩
  backward
    | .inl o => ⟨2 * o.val, by rw [disjointUnion_even]; exact o.property⟩
    | .inr o => ⟨2 * o.val + 1, by rw [disjointUnion_odd]; exact o.property⟩
  leftInv o := by
    by_cases h : o.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (by change 2 * (o.val / 2) = o.val; omega)
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (by change 2 * (o.val / 2) + 1 = o.val; omega)
  rightInv s := by
    cases s with
    | inl o =>
        have h : (2 * o.val) % 2 = 0 := by omega
        change (if h : (2 * o.val) % 2 = 0 then _ else _) = _
        rw [dite_eq_left h]
        exact congrArg Sum.inl (Subtype.ext (by change 2 * o.val / 2 = o.val; omega))
    | inr o =>
        have h : ¬ (2 * o.val + 1) % 2 = 0 := by omega
        change (if h : (2 * o.val + 1) % 2 = 0 then _ else _) = _
        rw [dite_eq_right h]
        exact congrArg Sum.inr (Subtype.ext (by change (2 * o.val + 1) / 2 = o.val; omega))

theorem disjointUnion_starAt_inl (o : Φ.Occurrence) :
    (Φ.disjointUnion Ψ).starAt ((disjointUnionOccurrences Φ Ψ).backward (.inl o)) = Φ.starAt o :=
  Option.get_of_eq_some _ ((disjointUnion_even Φ Ψ o.val).trans (Option.some_get o.property).symm)

theorem disjointUnion_starAt_inr (o : Ψ.Occurrence) :
    (Φ.disjointUnion Ψ).starAt ((disjointUnionOccurrences Φ Ψ).backward (.inr o)) = Ψ.starAt o :=
  Option.get_of_eq_some _ ((disjointUnion_odd Φ Ψ o.val).trans (Option.some_get o.property).symm)

/-- The star at an occurrence of a union is the star at the corresponding
occurrence of its side. -/
theorem disjointUnion_starAt (o : (Φ.disjointUnion Ψ).Occurrence) :
    (Φ.disjointUnion Ψ).starAt o =
      Sum.elim Φ.starAt Ψ.starAt ((disjointUnionOccurrences Φ Ψ).forward o) := by
  have key : ∀ s, (Φ.disjointUnion Ψ).starAt ((disjointUnionOccurrences Φ Ψ).backward s) =
      Sum.elim Φ.starAt Ψ.starAt s := by
    intro s
    cases s with
    | inl o₁ => exact disjointUnion_starAt_inl Φ Ψ o₁
    | inr o₂ => exact disjointUnion_starAt_inr Φ Ψ o₂
  have h := key ((disjointUnionOccurrences Φ Ψ).forward o)
  rwa [(disjointUnionOccurrences Φ Ψ).leftInv] at h

end RawConstellation

/-! ## Equivalences of presentations -/

namespace RawConstellation.PresentationEquiv

variable {Φ Φ' : RawConstellation σ}

/-- An equivalence that moves each occurrence to one with an equal star. -/
def ofOccurrences (b : IndexBijection Φ.Occurrence Φ'.Occurrence)
    (h : ∀ o, Φ.starAt o = Φ'.starAt (b.forward o)) : Φ.PresentationEquiv Φ' where
  occurrence := b
  star o := RawStar.VariantMap.ofEq (h o)

/-- Sums of bijections. -/
def sumBijection {α β γ δ : Type} (f : IndexBijection α γ) (g : IndexBijection β δ) :
    IndexBijection (α ⊕ β) (γ ⊕ δ) where
  forward := Sum.map f.forward g.forward
  backward := Sum.map f.backward g.backward
  leftInv s := by cases s <;> simp [Sum.map, f.leftInv, g.leftInv]
  rightInv s := by cases s <;> simp [Sum.map, f.rightInv, g.rightInv]

end RawConstellation.PresentationEquiv

namespace RawConstellation

variable {Φ Φ' Ψ Ψ' : RawConstellation σ}

open PresentationEquiv in
/-- **The union respects equivalence of presentations on each side.** -/
noncomputable def PresentationEquiv.disjointUnion (e : Φ.PresentationEquiv Φ')
    (f : Ψ.PresentationEquiv Ψ') :
    (Φ.disjointUnion Ψ).PresentationEquiv (Φ'.disjointUnion Ψ') where
  occurrence := ((disjointUnionOccurrences Φ Ψ).trans (sumBijection e.occurrence f.occurrence)).trans
    (disjointUnionOccurrences Φ' Ψ').symm
  star o := by
    have hstar := disjointUnion_starAt Φ Ψ o
    generalize hs : (disjointUnionOccurrences Φ Ψ).forward o = s at hstar
    change (Φ.disjointUnion Ψ).starAt o |>.VariantMap
      ((Φ'.disjointUnion Ψ').starAt ((disjointUnionOccurrences Φ' Ψ').backward
        (Sum.map e.occurrence.forward f.occurrence.forward
          ((disjointUnionOccurrences Φ Ψ).forward o))))
    rw [hs]
    cases s with
    | inl o₁ =>
        exact (RawStar.VariantMap.ofEq hstar).trans ((e.star o₁).trans
          (RawStar.VariantMap.ofEq (disjointUnion_starAt_inl Φ' Ψ' _).symm))
    | inr o₂ =>
        exact (RawStar.VariantMap.ofEq hstar).trans ((f.star o₂).trans
          (RawStar.VariantMap.ofEq (disjointUnion_starAt_inr Φ' Ψ' _).symm))

variable (Φ Ψ Χ : RawConstellation σ)

private def sumSwap {α β : Type} : IndexBijection (α ⊕ β) (β ⊕ α) where
  forward := Sum.swap
  backward := Sum.swap
  leftInv s := by cases s <;> rfl
  rightInv s := by cases s <;> rfl

private def sumAssoc {α β γ : Type} : IndexBijection ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ)) where
  forward
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl b)
    | .inr c => .inr (.inr c)
  backward
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr c) => .inr c
  leftInv s := by rcases s with (a | b) | c <;> rfl
  rightInv s := by rcases s with a | b | c <;> rfl

/-- **The union is commutative**, up to equivalence of presentations. -/
noncomputable def disjointUnion_comm : (Φ.disjointUnion Ψ).PresentationEquiv (Ψ.disjointUnion Φ) :=
  PresentationEquiv.ofOccurrences
    (((disjointUnionOccurrences Φ Ψ).trans sumSwap).trans (disjointUnionOccurrences Ψ Φ).symm)
    fun o => by
      rw [disjointUnion_starAt Φ Ψ o]
      cases h : (disjointUnionOccurrences Φ Ψ).forward o with
      | inl o₁ =>
          change Φ.starAt o₁ = (Ψ.disjointUnion Φ).starAt ((disjointUnionOccurrences Ψ Φ).backward
            (Sum.swap ((disjointUnionOccurrences Φ Ψ).forward o)))
          rw [h]
          exact (disjointUnion_starAt_inr Ψ Φ o₁).symm
      | inr o₂ =>
          change Ψ.starAt o₂ = (Ψ.disjointUnion Φ).starAt ((disjointUnionOccurrences Ψ Φ).backward
            (Sum.swap ((disjointUnionOccurrences Φ Ψ).forward o)))
          rw [h]
          exact (disjointUnion_starAt_inl Ψ Φ o₂).symm

/-- Two constellations whose occurrences correspond to one index type, with the
same star at corresponding occurrences, are equivalent presentations. -/
noncomputable def PresentationEquiv.viaIndex {Φ₁ Φ₂ : RawConstellation σ} {ι : Type}
    (b₁ : IndexBijection Φ₁.Occurrence ι) (b₂ : IndexBijection Φ₂.Occurrence ι)
    (s : ι → RawStar σ) (h₁ : ∀ o, Φ₁.starAt o = s (b₁.forward o))
    (h₂ : ∀ o, Φ₂.starAt o = s (b₂.forward o)) : Φ₁.PresentationEquiv Φ₂ :=
  PresentationEquiv.ofOccurrences (b₁.trans b₂.symm) fun o =>
    (h₁ o).trans ((congrArg s (b₂.rightInv (b₁.forward o))).symm.trans (h₂ _).symm)

/-- **The union is associative**, up to equivalence of presentations. -/
noncomputable def disjointUnion_assoc :
    ((Φ.disjointUnion Ψ).disjointUnion Χ).PresentationEquiv (Φ.disjointUnion (Ψ.disjointUnion Χ)) :=
  PresentationEquiv.viaIndex
    (((disjointUnionOccurrences (Φ.disjointUnion Ψ) Χ).trans
      (PresentationEquiv.sumBijection (disjointUnionOccurrences Φ Ψ)
        (IndexBijection.identity _))).trans sumAssoc)
    ((disjointUnionOccurrences Φ (Ψ.disjointUnion Χ)).trans
      (PresentationEquiv.sumBijection (IndexBijection.identity _) (disjointUnionOccurrences Ψ Χ)))
    (Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt))
    (fun o => by
      rw [disjointUnion_starAt (Φ.disjointUnion Ψ) Χ o]
      cases h : (disjointUnionOccurrences (Φ.disjointUnion Ψ) Χ).forward o with
      | inl o₁ =>
          change (Φ.disjointUnion Ψ).starAt o₁ = Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt)
            (sumAssoc.forward (Sum.map (disjointUnionOccurrences Φ Ψ).forward id
              ((disjointUnionOccurrences (Φ.disjointUnion Ψ) Χ).forward o)))
          rw [h, disjointUnion_starAt Φ Ψ o₁]
          change Sum.elim Φ.starAt Ψ.starAt ((disjointUnionOccurrences Φ Ψ).forward o₁) =
            Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt)
              (sumAssoc.forward (Sum.inl ((disjointUnionOccurrences Φ Ψ).forward o₁)))
          cases (disjointUnionOccurrences Φ Ψ).forward o₁ <;> rfl
      | inr o₂ =>
          change Χ.starAt o₂ = Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt)
            (sumAssoc.forward (Sum.map (disjointUnionOccurrences Φ Ψ).forward id
              ((disjointUnionOccurrences (Φ.disjointUnion Ψ) Χ).forward o)))
          rw [h]
          rfl)
    (fun o => by
      rw [disjointUnion_starAt Φ (Ψ.disjointUnion Χ) o]
      cases h : (disjointUnionOccurrences Φ (Ψ.disjointUnion Χ)).forward o with
      | inl o₁ =>
          change Φ.starAt o₁ = Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt)
            (Sum.map id (disjointUnionOccurrences Ψ Χ).forward
              ((disjointUnionOccurrences Φ (Ψ.disjointUnion Χ)).forward o))
          rw [h]
          rfl
      | inr o₂ =>
          change (Ψ.disjointUnion Χ).starAt o₂ = Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt)
            (Sum.map id (disjointUnionOccurrences Ψ Χ).forward
              ((disjointUnionOccurrences Φ (Ψ.disjointUnion Χ)).forward o))
          rw [h, disjointUnion_starAt Ψ Χ o₂]
          change Sum.elim Ψ.starAt Χ.starAt ((disjointUnionOccurrences Ψ Χ).forward o₂) =
            Sum.elim Φ.starAt (Sum.elim Ψ.starAt Χ.starAt)
              (Sum.inr ((disjointUnionOccurrences Ψ Χ).forward o₂))
          cases (disjointUnionOccurrences Ψ Χ).forward o₂ <;> rfl)

private theorem emptyConstellation_no_occurrence (o : (emptyConstellation σ).Occurrence) : False :=
  absurd o.property (by simp [emptyConstellation])

private def sumEmptyLeft {α β : Type} (h : α → False) : IndexBijection (α ⊕ β) β where
  forward
    | .inl a => (h a).elim
    | .inr b => b
  backward := .inr
  leftInv s := by cases s with
    | inl a => exact (h a).elim
    | inr _ => rfl
  rightInv _ := rfl

private def sumEmptyRight {α β : Type} (h : β → False) : IndexBijection (α ⊕ β) α where
  forward
    | .inl a => a
    | .inr b => (h b).elim
  backward := .inl
  leftInv s := by cases s with
    | inl _ => rfl
    | inr b => exact (h b).elim
  rightInv _ := rfl

/-- **The empty constellation is a unit of the union**, on the left, up to
equivalence of presentations. -/
noncomputable def disjointUnion_empty_left :
    ((emptyConstellation σ).disjointUnion Φ).PresentationEquiv Φ :=
  PresentationEquiv.ofOccurrences
    ((disjointUnionOccurrences (emptyConstellation σ) Φ).trans
      (sumEmptyLeft emptyConstellation_no_occurrence))
    fun o => by
      rw [disjointUnion_starAt (emptyConstellation σ) Φ o]
      cases h : (disjointUnionOccurrences (emptyConstellation σ) Φ).forward o with
      | inl o₁ => exact (emptyConstellation_no_occurrence o₁).elim
      | inr o₂ =>
          change Φ.starAt o₂ = Φ.starAt ((sumEmptyLeft emptyConstellation_no_occurrence).forward
            ((disjointUnionOccurrences (emptyConstellation σ) Φ).forward o))
          rw [h]
          rfl

/-- **And on the right.** -/
noncomputable def disjointUnion_empty_right :
    (Φ.disjointUnion (emptyConstellation σ)).PresentationEquiv Φ :=
  PresentationEquiv.ofOccurrences
    ((disjointUnionOccurrences Φ (emptyConstellation σ)).trans
      (sumEmptyRight emptyConstellation_no_occurrence))
    fun o => by
      rw [disjointUnion_starAt Φ (emptyConstellation σ) o]
      cases h : (disjointUnionOccurrences Φ (emptyConstellation σ)).forward o with
      | inl o₁ =>
          change Φ.starAt o₁ = Φ.starAt ((sumEmptyRight emptyConstellation_no_occurrence).forward
            ((disjointUnionOccurrences Φ (emptyConstellation σ)).forward o))
          rw [h]
          rfl
      | inr o₂ => exact (emptyConstellation_no_occurrence o₂).elim

end RawConstellation

/-! ## Constellations -/

/-- The **disjoint union** of two constellations, interleaving their indices. -/
def Constellation.disjointUnion (Ψ₁ Ψ₂ : Constellation σ) : Constellation σ :=
  fun k => if k % 2 = 0 then Ψ₁ (k / 2) else Ψ₂ (k / 2)

/-- The union of presentations presents the union of the constellations. -/
theorem quotientOfRaw_disjointUnion (Φ Ψ : RawConstellation σ) :
    quotientOfRaw (Φ.disjointUnion Ψ) = (quotientOfRaw Φ).disjointUnion (quotientOfRaw Ψ) := by
  funext k
  unfold quotientOfRaw RawConstellation.disjointUnion Constellation.disjointUnion
  split <;> rfl

/-- **The union respects equivalent presentations** of each side. -/
theorem Constellation.PresentationEquivalent.disjointUnion {Ψ₁ Ψ₁' Ψ₂ Ψ₂' : Constellation σ}
    (h₁ : Ψ₁.PresentationEquivalent Ψ₁') (h₂ : Ψ₂.PresentationEquivalent Ψ₂') :
    (Ψ₁.disjointUnion Ψ₂).PresentationEquivalent (Ψ₁'.disjointUnion Ψ₂') := by
  obtain ⟨Φ₁, Φ₁', hΦ₁, hΦ₁', ⟨e₁⟩⟩ := h₁
  obtain ⟨Φ₂, Φ₂', hΦ₂, hΦ₂', ⟨e₂⟩⟩ := h₂
  exact ⟨Φ₁.disjointUnion Φ₂, Φ₁'.disjointUnion Φ₂',
    by rw [quotientOfRaw_disjointUnion, hΦ₁, hΦ₂], by rw [quotientOfRaw_disjointUnion, hΦ₁', hΦ₂'],
    ⟨e₁.disjointUnion e₂⟩⟩

/-- **The union of constellations is commutative**, up to equivalence of
presentations. -/
theorem Constellation.disjointUnion_comm (Ψ₁ Ψ₂ : Constellation σ) :
    (Ψ₁.disjointUnion Ψ₂).PresentationEquivalent (Ψ₂.disjointUnion Ψ₁) :=
  ⟨_, _, by simp only [quotientOfRaw_disjointUnion, quotientOfRaw_chosen],
    by simp only [quotientOfRaw_disjointUnion, quotientOfRaw_chosen],
    ⟨RawConstellation.disjointUnion_comm (chooseRawConstellation Ψ₁) (chooseRawConstellation Ψ₂)⟩⟩

/-- **It is associative**, up to equivalence of presentations. -/
theorem Constellation.disjointUnion_assoc (Ψ₁ Ψ₂ Ψ₃ : Constellation σ) :
    ((Ψ₁.disjointUnion Ψ₂).disjointUnion Ψ₃).PresentationEquivalent
      (Ψ₁.disjointUnion (Ψ₂.disjointUnion Ψ₃)) :=
  ⟨_, _, by simp only [quotientOfRaw_disjointUnion, quotientOfRaw_chosen],
    by simp only [quotientOfRaw_disjointUnion, quotientOfRaw_chosen],
    ⟨RawConstellation.disjointUnion_assoc (chooseRawConstellation Ψ₁) (chooseRawConstellation Ψ₂)
      (chooseRawConstellation Ψ₃)⟩⟩

/-- **The constellation with no star is a unit**, on the left, up to equivalence of
presentations. -/
theorem Constellation.disjointUnion_empty_left (Ψ : Constellation σ) :
    ((quotientOfRaw (emptyConstellation σ)).disjointUnion Ψ).PresentationEquivalent Ψ :=
  ⟨_, _, by simp only [quotientOfRaw_disjointUnion, quotientOfRaw_chosen], quotientOfRaw_chosen Ψ,
    ⟨RawConstellation.disjointUnion_empty_left (chooseRawConstellation Ψ)⟩⟩

/-- **And on the right.** -/
theorem Constellation.disjointUnion_empty_right (Ψ : Constellation σ) :
    (Ψ.disjointUnion (quotientOfRaw (emptyConstellation σ))).PresentationEquivalent Ψ :=
  ⟨_, _, by simp only [quotientOfRaw_disjointUnion, quotientOfRaw_chosen], quotientOfRaw_chosen Ψ,
    ⟨RawConstellation.disjointUnion_empty_right (chooseRawConstellation Ψ)⟩⟩

end TranscendentalSyntax.SourceStellar
