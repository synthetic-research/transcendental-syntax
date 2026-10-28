import TranscendentalSyntax.ProofStructures

/-!
# What cut elimination keeps of a proof-structure

ES2022 Def 4.1 asks three things of a proof-structure: every link joins live
positions, each position is the target of exactly one link and the source of at
most one, and each cut joins the conclusion of a par link to that of a tensor
link, or two atoms (`ProofStructure.WellFormed`, `ProofStructure.wellFormed_iff`).
Figure 21d's two cut-elimination steps (`CutStep`) act on such structures.
Lemma 4.18 is stated for a proof-structure `R` with `R ↝ S`, and the ax/cut case
of its proof calls `S` "a new proof-structure".

- **The ax/cut step keeps well-formedness**, with no typing
  (`ProofStructure.reduceAxiom_wellFormed`).
- **Every step keeps a typing** (`CutStep.wellTyped`): `ProofStructure.WellTyped`,
  the typing that Figure 24's translation gives to sequent proofs whose axioms
  are atomic (Def 4.5 labels positions).
- **On a well-typed structure the ⊗/⅋ step keeps well-formedness**
  (`ProofStructure.reduceTensorPar_wellFormed`), so every step from a
  well-typed structure gives a well-formed one (`CutStep.wellFormed`). The two
  new cuts join dual formulas, and in a well-typed structure the formula at a
  position says which link introduces it.
- **Every step keeps the conclusions** (`CutStep.conclusions`), in order.

Without a typing, the ⊗/⅋ step can break Def 4.1's constraint on cuts: it cuts
the tensor's premises against the par's, whatever links introduce them
(`Calibration.ProofStructureExamples.untypable₁_not_wellFormed`). So the ⊗/⅋
reduct of an unlabelled proof-structure need not be a proof-structure, although
Lemma 4.18 reads `R ↝ S` between proof-structures. The reduct of a well-typed
one is. The translations (Figure 24) of sequent proofs with atomic axioms are
well typed. A proof with a compound axiom is not, and its ⊗/⅋ step can cut a
tensor conclusion against an axiom conclusion, which Def 4.1 forbids
(`CompoundAxiomExamples.compoundStep_not_wellFormed`, `Calibration`, #250). The
translation itself is not formalised.

Not here: termination and confluence of cut elimination, and the correctness
criterion's preservation. Lemma 4.18, on the execution of the translations, is in
`ProofStructureAxiomCut` and `ProofStructureTensorPar` (#212, #213), for the
ray-injective execution under `hMGU`: its ax/cut case as sets of entries, its ⊗/⅋
case as an equivalence of presentations.
-/

namespace TranscendentalSyntax.MLL

variable {n : Nat}

namespace ProofStructure

/-! ## Links, as propositions -/

theorem isAtom_iff (p : ProofStructure n) (v : Fin n) :
    p.IsAtom v = true ↔ ∃ e ∈ p.axioms, e.1 = v ∨ e.2 = v := by
  simp only [IsAtom, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]

theorem isTensorConclusion_iff (p : ProofStructure n) (v : Fin n) :
    p.IsTensorConclusion v = true ↔ ∃ l ∈ p.tensors, l.principal = v := by
  simp only [IsTensorConclusion, List.any_eq_true, beq_iff_eq]

theorem isParConclusion_iff (p : ProofStructure n) (v : Fin n) :
    p.IsParConclusion v = true ↔ ∃ l ∈ p.pars, l.principal = v := by
  simp only [IsParConclusion, List.any_eq_true, beq_iff_eq]

/-- **A typing, stated as propositions.** -/
theorem wellTyped_iff (p : ProofStructure n) (label : Fin n → Formula) :
    p.WellTyped label = true ↔
      (∀ e ∈ p.axioms, (label e.1).IsAtomic = true ∧ label e.2 = (label e.1).dual) ∧
      (∀ l ∈ p.tensors, label l.principal = .tensor (label l.left) (label l.right)) ∧
      (∀ l ∈ p.pars, label l.principal = .par (label l.left) (label l.right)) ∧
      (∀ e ∈ p.cuts, label e.2 = (label e.1).dual) := by
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, and_assoc]

/-! ## Counting link ends -/

/-- A link counts once at each of its ends. -/
private theorem endCount_orient {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (w : Fin n) : endCount w e = (if a = w then 1 else 0) + (if b = w then 1 else 0) := by
  rcases h with rfl | rfl
  · rfl
  · simp only [endCount]
    omega

/-- The counting constraints of Def 4.1 at a live position, as sums. -/
private theorem live_counts {p : ProofStructure n} (hWF : p.WellFormed = true) {w : Fin n}
    (hw : w ∈ p.live) :
    (p.axioms.map (endCount w)).sum + (p.tensors.map (principalCount w)).sum +
        (p.pars.map (principalCount w)).sum = 1 ∧
      (p.tensors.map (premiseCount w)).sum + (p.pars.map (premiseCount w)).sum +
        (p.cuts.map (endCount w)).sum ≤ 1 := by
  have h := counts_of_live hWF hw
  rw [introCount_eq_sum, useCount_eq_sum, List.map_append, List.sum_append] at h
  exact h

/-! ## Ends of a link, in either order -/

private theorem two_le_endCount_of_eq {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (hab : a = b) : 2 ≤ endCount a e := by
  rw [endCount_orient h, hab]
  simp

private theorem endCount_eq_zero {e : Edge n} {a b w : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (ha : a ≠ w) (hb : b ≠ w) : endCount w e = 0 := by
  rw [endCount_orient h]
  simp [ha, hb]

private theorem end_of_one_le_endCount {e : Edge n} {a b w : Fin n}
    (h : e = (a, b) ∨ e = (b, a)) (hw : 1 ≤ endCount w e) : a = w ∨ b = w := by
  rw [endCount_orient h] at hw
  by_cases ha : a = w
  · exact Or.inl ha
  · by_cases hb : b = w
    · exact Or.inr hb
    · simp [ha, hb] at hw

private theorem mem_of_mem_eraseUndirectedEdge {es : List (Edge n)} {a b : Fin n} {e : Edge n}
    (h : e ∈ eraseUndirectedEdge es a b) : e ∈ es := by
  unfold eraseUndirectedEdge at h
  split at h <;> exact List.mem_of_mem_erase h

/-- Erasing an element the filter drops does not change the filter. -/
private theorem filter_erase_of_false {α : Type} [BEq α] [LawfulBEq α] {P : α → Bool}
    {a : α} (ha : P a = false) (l : List α) : (l.erase a).filter P = l.filter P := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [List.erase_cons]
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hb
        simp only [hba, Bool.false_eq_true, ite_false, List.filter_cons, ih]

/-! ## Typing -/

private theorem isAtomic_dual (a : Formula) : a.dual.IsAtomic = a.IsAtomic := by
  cases a <;> rfl

/-- An axiom with ends `a` and `b`, in either order, joins an atomic formula at `a`
to its dual at `b`. -/
private theorem typed_axiom {p : ProofStructure n} {label : Fin n → Formula}
    (hTyped : p.WellTyped label = true) {e : Edge n} {a b : Fin n} (he : e ∈ p.axioms)
    (ho : e = (a, b) ∨ e = (b, a)) :
    (label a).IsAtomic = true ∧ label b = (label a).dual := by
  have h := ((wellTyped_iff p label).mp hTyped).1 e he
  rcases ho with rfl | rfl
  · exact h
  · obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · change (label a).IsAtomic = true
      rw [h2, isAtomic_dual]
      exact h1
    · change label b = (label a).dual
      rw [h2, Formula.dual_dual]

/-- A cut with ends `a` and `b`, in either order, joins dual formulas. -/
private theorem typed_cut {p : ProofStructure n} {label : Fin n → Formula}
    (hTyped : p.WellTyped label = true) {e : Edge n} {a b : Fin n} (he : e ∈ p.cuts)
    (ho : e = (a, b) ∨ e = (b, a)) : label b = (label a).dual := by
  have h := ((wellTyped_iff p label).mp hTyped).2.2.2 e he
  rcases ho with rfl | rfl
  · exact h
  · change label a = (label b).dual at h
    rw [h, Formula.dual_dual]

/-- In a well-formed, well-typed structure, the formula at a live position says
which link introduces it. -/
private theorem introducer {p : ProofStructure n} {label : Fin n → Formula}
    (hWF : p.WellFormed = true) (hTyped : p.WellTyped label = true) {w : Fin n}
    (hw : w ∈ p.live) :
    ((label w).IsAtomic = true → p.IsAtom w = true) ∧
      (∀ a b, label w = .tensor a b → p.IsTensorConclusion w = true) ∧
      (∀ a b, label w = .par a b → p.IsParConclusion w = true) := by
  obtain ⟨hax, hten, hpar, -⟩ := (wellTyped_iff p label).mp hTyped
  have hc := (live_counts hWF hw).1
  have hcases : (∃ e ∈ p.axioms, e.1 = w ∨ e.2 = w) ∨
      (∃ l ∈ p.tensors, l.principal = w) ∨ (∃ l ∈ p.pars, l.principal = w) := by
    by_cases h1 : 1 ≤ (p.axioms.map (endCount w)).sum
    · obtain ⟨e, he, hpos⟩ := exists_of_sum_pos h1
      exact Or.inl ⟨e, he, end_of_endCount_pos hpos⟩
    · by_cases h2 : 1 ≤ (p.tensors.map (principalCount w)).sum
      · obtain ⟨l, hl, hpos⟩ := exists_of_sum_pos h2
        exact Or.inr (Or.inl ⟨l, hl, eq_of_principalCount_pos hpos⟩)
      · have h3 : 1 ≤ (p.pars.map (principalCount w)).sum := by omega
        obtain ⟨l, hl, hpos⟩ := exists_of_sum_pos h3
        exact Or.inr (Or.inr ⟨l, hl, eq_of_principalCount_pos hpos⟩)
  rcases hcases with ⟨e, he, hew⟩ | ⟨l, hl, hlw⟩ | ⟨l, hl, hlw⟩
  · have hatom : (label w).IsAtomic = true := by
      obtain ⟨h1, h2⟩ := hax e he
      rcases hew with rfl | rfl
      · exact h1
      · rw [h2, isAtomic_dual]
        exact h1
    refine ⟨fun _ => (isAtom_iff p w).mpr ⟨e, he, hew⟩, fun a b h => ?_, fun a b h => ?_⟩
    · rw [h] at hatom
      simp [Formula.IsAtomic] at hatom
    · rw [h] at hatom
      simp [Formula.IsAtomic] at hatom
  · have hlab : label w = .tensor (label l.left) (label l.right) := hlw ▸ hten l hl
    refine ⟨fun h => ?_, fun _ _ _ => (isTensorConclusion_iff p w).mpr ⟨l, hl, hlw⟩,
      fun a b h => ?_⟩
    · rw [hlab] at h
      simp [Formula.IsAtomic] at h
    · rw [hlab] at h
      cases h
  · have hlab : label w = .par (label l.left) (label l.right) := hlw ▸ hpar l hl
    refine ⟨fun h => ?_, fun a b h => ?_,
      fun _ _ _ => (isParConclusion_iff p w).mpr ⟨l, hl, hlw⟩⟩
    · rw [hlab] at h
      simp [Formula.IsAtomic] at h
    · rw [hlab] at h
      cases h

/-! ## The ax/cut step -/

/-- **The ax/cut step keeps well-formedness**, with no typing. The cut `(x, y)`
and its two axioms go, with the positions `x` and `y`; the axiom `(u, v)` that
replaces them introduces `u` and `v` once each, and no other link touched `x` or
`y`. -/
theorem reduceAxiom_wellFormed (p : ProofStructure n) (x u y v : Fin n)
    (hWF : p.WellFormed = true)
    (hLeft : hasUndirectedEdge p.axioms x u = true)
    (hRight : hasUndirectedEdge p.axioms y v = true)
    (hCut : hasUndirectedEdge p.cuts x y = true) (hCircle : u ≠ y) :
    (p.reduceAxiom x u y v).WellFormed = true := by
  obtain ⟨hnodup, hax, hbin, hcut, -⟩ := (wellFormed_iff p).mp hWF
  obtain ⟨C, hC, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
  obtain ⟨A₁, hA₁, hA₁o, hE₁⟩ := eraseUndirectedEdge_spec hLeft
  have hxl : x ∈ p.live := by
    rcases hCo with rfl | rfl
    · exact (hcut _ hC).1
    · exact (hcut _ hC).2.1
  have hyl : y ∈ p.live := by
    rcases hCo with rfl | rfl
    · exact (hcut _ hC).2.1
    · exact (hcut _ hC).1
  have hul : u ∈ p.live := by
    rcases hA₁o with rfl | rfl
    · exact (hax _ hA₁).2
    · exact (hax _ hA₁).1
  -- The cut is the only use of `x` and of `y`.
  have ux := (live_counts hWF hxl).2
  have uy := (live_counts hWF hyl).2
  rw [sum_map_erase _ hC] at ux uy
  have hCx := one_le_endCount_left hCo
  have hCy := one_le_endCount_right hCo
  have hxy : x ≠ y := fun h => by
    have := two_le_endCount_of_eq hCo h
    omega
  -- The second axiom is not the first.
  obtain ⟨A₂', hA₂', hA₂'o, -⟩ := eraseUndirectedEdge_spec hRight
  have hA₂'ne : A₂' ≠ A₁ := by
    intro h
    have hy : 1 ≤ endCount y A₁ := h ▸ one_le_endCount_left hA₂'o
    rcases end_of_one_le_endCount hA₁o hy with h' | h'
    · exact hxy h'
    · exact hCircle h'
  obtain ⟨A₂, hA₂, hA₂o, hE₂⟩ := eraseUndirectedEdge_spec
    (hasUndirectedEdge_of_mem ((List.mem_erase_of_ne hA₂'ne).mpr hA₂') hA₂'o)
  have hA₂ax : A₂ ∈ p.axioms := List.mem_of_mem_erase hA₂
  have hvl : v ∈ p.live := by
    rcases hA₂o with rfl | rfl
    · exact (hax _ hA₂ax).2
    · exact (hax _ hA₂ax).1
  -- Each of `x`, `u`, `y`, `v` is introduced by its axiom and by nothing else.
  have ix := (live_counts hWF hxl).1
  have iu := (live_counts hWF hul).1
  have iy := (live_counts hWF hyl).1
  have iv := (live_counts hWF hvl).1
  rw [sum_map_erase _ hA₁, sum_map_erase _ hA₂] at ix iu iy iv
  have hA₁x := one_le_endCount_left hA₁o
  have hA₁u := one_le_endCount_right hA₁o
  have hA₂y := one_le_endCount_left hA₂o
  have hA₂v := one_le_endCount_right hA₂o
  have hux : u ≠ x := fun h => by
    have := two_le_endCount_of_eq hA₁o h.symm
    omega
  have hvy : v ≠ y := fun h => by
    have := two_le_endCount_of_eq hA₂o h.symm
    omega
  have hvx : v ≠ x := fun h => by
    have : 1 ≤ endCount x A₂ := h ▸ hA₂v
    omega
  -- The reduct.
  let r := p.reduceAxiom x u y v
  have hlive : r.live = (p.live.erase x).erase y := rfl
  have haxioms : r.axioms = (p.axioms.erase A₁).erase A₂ ++ [(u, v)] := by
    show eraseUndirectedEdge (eraseUndirectedEdge p.axioms x u) y v ++ [(u, v)] = _
    rw [hE₁, hE₂]
  have hcuts' : r.cuts = p.cuts.erase C := hcuts
  have htensors : r.tensors = p.tensors := rfl
  have hpars : r.pars = p.pars := rfl
  have hmem : ∀ w, w ∈ r.live ↔ w ≠ y ∧ w ≠ x ∧ w ∈ p.live := fun w => by
    rw [hlive, (hnodup.erase x).mem_erase_iff, hnodup.mem_erase_iff]
  -- An atom other than `x` and `y` stays one.
  have atom : ∀ w, x ≠ w → y ≠ w → p.IsAtom w = true → r.IsAtom w = true := by
    intro w hxw hyw hw
    obtain ⟨a, ha, haw⟩ := (isAtom_iff p w).mp hw
    rw [isAtom_iff, haxioms]
    by_cases h1 : a = A₁
    · rw [h1] at haw
      rcases end_of_one_le_endCount hA₁o (endCount_pos haw) with h | h
      · exact absurd h hxw
      · exact ⟨(u, v), by simp, Or.inl h⟩
    · by_cases h2 : a = A₂
      · rw [h2] at haw
        rcases end_of_one_le_endCount hA₂o (endCount_pos haw) with h | h
        · exact absurd h hyw
        · exact ⟨(u, v), by simp, Or.inr h⟩
      · exact ⟨a, List.mem_append_left _
          ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr ha)), haw⟩
  refine (wellFormed_iff r).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hnodup.erase x).erase y
  · intro e he
    rw [haxioms, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · have he₀ : e ∈ p.axioms := List.mem_of_mem_erase (List.mem_of_mem_erase he)
      have ex : endCount x e ≤ (((p.axioms.erase A₁).erase A₂).map (endCount x)).sum :=
        le_sum_map_of_mem (endCount x) he
      have ey : endCount y e ≤ (((p.axioms.erase A₁).erase A₂).map (endCount y)).sum :=
        le_sum_map_of_mem (endCount y) he
      obtain ⟨hex1, hex2⟩ := ne_of_endCount_eq_zero (by omega : endCount x e = 0)
      obtain ⟨hey1, hey2⟩ := ne_of_endCount_eq_zero (by omega : endCount y e = 0)
      exact ⟨(hmem _).mpr ⟨hey1, hex1, (hax e he₀).1⟩,
        (hmem _).mpr ⟨hey2, hex2, (hax e he₀).2⟩⟩
    · exact ⟨(hmem _).mpr ⟨hCircle, hux, hul⟩, (hmem _).mpr ⟨hvy, hvx, hvl⟩⟩
  · intro l hl
    have hl' : l ∈ p.tensors ++ p.pars := hl
    obtain ⟨hlp, hll, hlr⟩ := hbin l hl'
    have hne : ∀ w, w ∈ p.live → (w = x → False) → (w = y → False) → w ∈ r.live :=
      fun w hw hx hy => (hmem w).mpr ⟨hy, hx, hw⟩
    have hprem : ∀ w, (p.tensors.map (premiseCount w)).sum = 0 →
        (p.pars.map (premiseCount w)).sum = 0 → l.left ≠ w ∧ l.right ≠ w := by
      intro w ht hp
      apply ne_of_premiseCount_eq_zero
      rcases List.mem_append.mp hl' with h | h
      · have : premiseCount w l ≤ (p.tensors.map (premiseCount w)).sum :=
          le_sum_map_of_mem (premiseCount w) h
        omega
      · have : premiseCount w l ≤ (p.pars.map (premiseCount w)).sum :=
          le_sum_map_of_mem (premiseCount w) h
        omega
    have hhead : ∀ w, (p.tensors.map (principalCount w)).sum = 0 →
        (p.pars.map (principalCount w)).sum = 0 → l.principal ≠ w := by
      intro w ht hp h
      rcases List.mem_append.mp hl' with h' | h'
      · have : principalCount w l ≤ (p.tensors.map (principalCount w)).sum :=
          le_sum_map_of_mem (principalCount w) h'
        rw [principalCount_of_eq h] at this
        omega
      · have : principalCount w l ≤ (p.pars.map (principalCount w)).sum :=
          le_sum_map_of_mem (principalCount w) h'
        rw [principalCount_of_eq h] at this
        omega
    obtain ⟨hlx1, hlx2⟩ := hprem x (by omega) (by omega)
    obtain ⟨hly1, hly2⟩ := hprem y (by omega) (by omega)
    exact ⟨hne _ hlp (hhead x (by omega) (by omega)) (hhead y (by omega) (by omega)),
      hne _ hll hlx1 hly1, hne _ hlr hlx2 hly2⟩
  · intro e he
    rw [hcuts'] at he
    have he₀ : e ∈ p.cuts := List.mem_of_mem_erase he
    obtain ⟨h1, h2, htyp⟩ := hcut e he₀
    have ex : endCount x e ≤ ((p.cuts.erase C).map (endCount x)).sum :=
      le_sum_map_of_mem (endCount x) he
    have ey : endCount y e ≤ ((p.cuts.erase C).map (endCount y)).sum :=
      le_sum_map_of_mem (endCount y) he
    obtain ⟨hex1, hex2⟩ := ne_of_endCount_eq_zero (by omega : endCount x e = 0)
    obtain ⟨hey1, hey2⟩ := ne_of_endCount_eq_zero (by omega : endCount y e = 0)
    refine ⟨(hmem _).mpr ⟨hey1, hex1, h1⟩, (hmem _).mpr ⟨hey2, hex2, h2⟩, ?_⟩
    rcases htyp with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr (Or.inl ⟨h3, h4⟩)
    · exact Or.inr (Or.inr ⟨atom _ (Ne.symm hex1) (Ne.symm hey1) h3,
        atom _ (Ne.symm hex2) (Ne.symm hey2) h4⟩)
  · intro w hw
    obtain ⟨hwy, hwx, hwl⟩ := (hmem w).mp hw
    have hc := live_counts hWF hwl
    rw [sum_map_erase _ hA₁, sum_map_erase _ hA₂, sum_map_erase _ hC] at hc
    have hends : endCount w A₁ + endCount w A₂ = endCount w (u, v) := by
      rw [endCount_orient hA₁o, endCount_orient hA₂o]
      simp [endCount, Ne.symm hwx, Ne.symm hwy]
    have hCw : endCount w C = 0 := endCount_eq_zero hCo (Ne.symm hwx) (Ne.symm hwy)
    rw [introCount_eq_sum, useCount_eq_sum, haxioms, hcuts', htensors, hpars]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

/-! ## The ⊗/⅋ step -/

/-- **On a well-typed structure, the ⊗/⅋ step keeps well-formedness.** The cut
between the tensor's and the par's conclusions goes, with both links and both
conclusions; the two new cuts join premises with dual formulas, and in a
well-typed structure dual formulas sit at a par and a tensor conclusion, or at
two atoms. -/
theorem reduceTensorPar_wellFormed (p : ProofStructure n) (t q : BinaryLink n)
    {label : Fin n → Formula} (hWF : p.WellFormed = true) (hTyped : p.WellTyped label = true)
    (hTensor : t ∈ p.tensors) (hPar : q ∈ p.pars)
    (hCut : hasUndirectedEdge p.cuts t.principal q.principal = true) :
    (p.reduceTensorPar t q).WellFormed = true := by
  obtain ⟨hnodup, hax, hbin, hcut, -⟩ := (wellFormed_iff p).mp hWF
  obtain ⟨-, hten, hpar, -⟩ := (wellTyped_iff p label).mp hTyped
  obtain ⟨C, hC, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
  have htb : t ∈ p.tensors ++ p.pars := List.mem_append_left _ hTensor
  have hqb : q ∈ p.tensors ++ p.pars := List.mem_append_right _ hPar
  obtain ⟨hTl, hL₁l, hR₁l⟩ := hbin t htb
  obtain ⟨hPl, hL₂l, hR₂l⟩ := hbin q hqb
  -- The tensor and the par introduce their conclusions, and nothing else does.
  have iT := (live_counts hWF hTl).1
  have iP := (live_counts hWF hPl).1
  rw [sum_map_erase _ hTensor, sum_map_erase _ hPar] at iT iP
  have htT : principalCount t.principal t = 1 := principalCount_of_eq rfl
  have hqP : principalCount q.principal q = 1 := principalCount_of_eq rfl
  have hTP : t.principal ≠ q.principal := fun h => by
    have : principalCount t.principal q = 1 := principalCount_of_eq h.symm
    omega
  -- The cut is the only use of each conclusion.
  have uT := (live_counts hWF hTl).2
  have uP := (live_counts hWF hPl).2
  rw [sum_map_erase _ hC] at uT uP
  have hCT := one_le_endCount_left hCo
  have hCP := one_le_endCount_right hCo
  -- So no premise of the two links is either conclusion.
  have premT : ∀ l ∈ p.tensors ++ p.pars, l.left ≠ t.principal ∧ l.right ≠ t.principal := by
    intro l hl
    apply ne_of_premiseCount_eq_zero
    rcases List.mem_append.mp hl with h | h
    · have : premiseCount t.principal l ≤ (p.tensors.map (premiseCount t.principal)).sum :=
        le_sum_map_of_mem (premiseCount t.principal) h
      omega
    · have : premiseCount t.principal l ≤ (p.pars.map (premiseCount t.principal)).sum :=
        le_sum_map_of_mem (premiseCount t.principal) h
      omega
  have premP : ∀ l ∈ p.tensors ++ p.pars, l.left ≠ q.principal ∧ l.right ≠ q.principal := by
    intro l hl
    apply ne_of_premiseCount_eq_zero
    rcases List.mem_append.mp hl with h | h
    · have : premiseCount q.principal l ≤ (p.tensors.map (premiseCount q.principal)).sum :=
        le_sum_map_of_mem (premiseCount q.principal) h
      omega
    · have : premiseCount q.principal l ≤ (p.pars.map (premiseCount q.principal)).sum :=
        le_sum_map_of_mem (premiseCount q.principal) h
      omega
  -- The premises' formulas are dual, left to left and right to right.
  have hdual : label q.left = (label t.left).dual ∧ label q.right = (label t.right).dual := by
    have h := typed_cut hTyped hC hCo
    rw [hpar q hPar, hten t hTensor] at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  -- The reduct.
  let r := p.reduceTensorPar t q
  have hlive : r.live = (p.live.erase t.principal).erase q.principal := rfl
  have hcuts' : r.cuts = p.cuts.erase C ++ [(t.left, q.left), (t.right, q.right)] := by
    show eraseUndirectedEdge p.cuts t.principal q.principal ++ _ = _
    rw [hcuts]
  have hmem : ∀ w, w ∈ r.live ↔ w ≠ q.principal ∧ w ≠ t.principal ∧ w ∈ p.live := fun w => by
    rw [hlive, (hnodup.erase t.principal).mem_erase_iff, hnodup.mem_erase_iff]
  -- Conclusions other than these two keep their links.
  have tensorConclusion : ∀ w, w ≠ t.principal → p.IsTensorConclusion w = true →
      r.IsTensorConclusion w = true := by
    intro w hw h
    obtain ⟨l, hl, hlw⟩ := (isTensorConclusion_iff p w).mp h
    have hlt : l ≠ t := fun h' => hw (h' ▸ hlw.symm)
    exact (isTensorConclusion_iff r w).mpr ⟨l, (List.mem_erase_of_ne hlt).mpr hl, hlw⟩
  have parConclusion : ∀ w, w ≠ q.principal → p.IsParConclusion w = true →
      r.IsParConclusion w = true := by
    intro w hw h
    obtain ⟨l, hl, hlw⟩ := (isParConclusion_iff p w).mp h
    have hlq : l ≠ q := fun h' => hw (h' ▸ hlw.symm)
    exact (isParConclusion_iff r w).mpr ⟨l, (List.mem_erase_of_ne hlq).mpr hl, hlw⟩
  -- A new cut joins a par and a tensor conclusion, or two atoms.
  have newCut : ∀ a b, a ∈ p.live → b ∈ p.live → a ≠ t.principal → a ≠ q.principal →
      b ≠ t.principal → b ≠ q.principal → label b = (label a).dual →
      (r.IsParConclusion a = true ∧ r.IsTensorConclusion b = true) ∨
        (r.IsTensorConclusion a = true ∧ r.IsParConclusion b = true) ∨
        (r.IsAtom a = true ∧ r.IsAtom b = true) := by
    intro a b ha hb haT haP hbT hbP hab
    obtain ⟨atomA, tensorA, parA⟩ := introducer hWF hTyped ha
    obtain ⟨atomB, tensorB, parB⟩ := introducer hWF hTyped hb
    cases hla : label a with
    | atom i =>
        rw [hla] at hab
        exact Or.inr (Or.inr ⟨atomA (by rw [hla]; rfl), atomB (by rw [hab]; rfl)⟩)
    | negAtom i =>
        rw [hla] at hab
        exact Or.inr (Or.inr ⟨atomA (by rw [hla]; rfl), atomB (by rw [hab]; rfl)⟩)
    | tensor c d =>
        rw [hla] at hab
        exact Or.inr (Or.inl ⟨tensorConclusion a haT (tensorA c d hla),
          parConclusion b hbP (parB _ _ hab)⟩)
    | par c d =>
        rw [hla] at hab
        exact Or.inl ⟨parConclusion a haP (parA c d hla),
          tensorConclusion b hbT (tensorB _ _ hab)⟩
  obtain ⟨hL₁T, hR₁T⟩ := premT t htb
  obtain ⟨hL₁P, hR₁P⟩ := premP t htb
  obtain ⟨hL₂T, hR₂T⟩ := premT q hqb
  obtain ⟨hL₂P, hR₂P⟩ := premP q hqb
  refine (wellFormed_iff r).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hnodup.erase t.principal).erase q.principal
  · intro e he
    have he' : e ∈ p.axioms := he
    have eT : endCount t.principal e ≤ (p.axioms.map (endCount t.principal)).sum :=
      le_sum_map_of_mem (endCount t.principal) he'
    have eP : endCount q.principal e ≤ (p.axioms.map (endCount q.principal)).sum :=
      le_sum_map_of_mem (endCount q.principal) he'
    obtain ⟨heT1, heT2⟩ := ne_of_endCount_eq_zero (by omega : endCount t.principal e = 0)
    obtain ⟨heP1, heP2⟩ := ne_of_endCount_eq_zero (by omega : endCount q.principal e = 0)
    exact ⟨(hmem _).mpr ⟨heP1, heT1, (hax e he').1⟩, (hmem _).mpr ⟨heP2, heT2, (hax e he').2⟩⟩
  · intro l hl
    have hl' : l ∈ p.tensors.erase t ++ p.pars.erase q := hl
    have hl₀ : l ∈ p.tensors ++ p.pars := by
      rcases List.mem_append.mp hl' with h | h
      · exact List.mem_append_left _ (List.mem_of_mem_erase h)
      · exact List.mem_append_right _ (List.mem_of_mem_erase h)
    obtain ⟨hlp, hll, hlr⟩ := hbin l hl₀
    obtain ⟨hlT1, hlT2⟩ := premT l hl₀
    obtain ⟨hlP1, hlP2⟩ := premP l hl₀
    have hlT : l.principal ≠ t.principal := by
      intro h
      rcases List.mem_append.mp hl' with h' | h'
      · have := le_sum_map_of_mem (principalCount t.principal) h'
        rw [principalCount_of_eq h] at this
        omega
      · have := le_sum_map_of_mem (principalCount t.principal) h'
        rw [principalCount_of_eq h] at this
        omega
    have hlP : l.principal ≠ q.principal := by
      intro h
      rcases List.mem_append.mp hl' with h' | h'
      · have := le_sum_map_of_mem (principalCount q.principal) h'
        rw [principalCount_of_eq h] at this
        omega
      · have := le_sum_map_of_mem (principalCount q.principal) h'
        rw [principalCount_of_eq h] at this
        omega
    exact ⟨(hmem _).mpr ⟨hlP, hlT, hlp⟩, (hmem _).mpr ⟨hlP1, hlT1, hll⟩,
      (hmem _).mpr ⟨hlP2, hlT2, hlr⟩⟩
  · intro e he
    rw [hcuts', List.mem_append] at he
    rcases he with he | he
    · have he₀ : e ∈ p.cuts := List.mem_of_mem_erase he
      obtain ⟨h1, h2, htyp⟩ := hcut e he₀
      have eT : endCount t.principal e ≤ ((p.cuts.erase C).map (endCount t.principal)).sum :=
        le_sum_map_of_mem (endCount t.principal) he
      have eP : endCount q.principal e ≤ ((p.cuts.erase C).map (endCount q.principal)).sum :=
        le_sum_map_of_mem (endCount q.principal) he
      obtain ⟨heT1, heT2⟩ := ne_of_endCount_eq_zero (by omega : endCount t.principal e = 0)
      obtain ⟨heP1, heP2⟩ := ne_of_endCount_eq_zero (by omega : endCount q.principal e = 0)
      refine ⟨(hmem _).mpr ⟨heP1, heT1, h1⟩, (hmem _).mpr ⟨heP2, heT2, h2⟩, ?_⟩
      rcases htyp with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨parConclusion _ heP1 h3, tensorConclusion _ heT2 h4⟩
      · exact Or.inr (Or.inl ⟨tensorConclusion _ heT1 h3, parConclusion _ heP2 h4⟩)
      · exact Or.inr (Or.inr ⟨h3, h4⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨(hmem _).mpr ⟨hL₁P, hL₁T, hL₁l⟩, (hmem _).mpr ⟨hL₂P, hL₂T, hL₂l⟩,
          newCut _ _ hL₁l hL₂l hL₁T hL₁P hL₂T hL₂P hdual.1⟩
      · exact ⟨(hmem _).mpr ⟨hR₁P, hR₁T, hR₁l⟩, (hmem _).mpr ⟨hR₂P, hR₂T, hR₂l⟩,
          newCut _ _ hR₁l hR₂l hR₁T hR₁P hR₂T hR₂P hdual.2⟩
  · intro w hw
    obtain ⟨hwP, hwT, hwl⟩ := (hmem w).mp hw
    have hc := live_counts hWF hwl
    rw [sum_map_erase _ hTensor, sum_map_erase _ hPar, sum_map_erase _ hTensor,
      sum_map_erase _ hPar, sum_map_erase _ hC] at hc
    have htw : principalCount w t = 0 := by simp [principalCount, Ne.symm hwT]
    have hqw : principalCount w q = 0 := by simp [principalCount, Ne.symm hwP]
    have hCw : endCount w C = 0 := endCount_eq_zero hCo (Ne.symm hwT) (Ne.symm hwP)
    have hprem : premiseCount w t + premiseCount w q =
        endCount w (t.left, q.left) + endCount w (t.right, q.right) := by
      simp only [premiseCount, endCount]
      omega
    rw [introCount_eq_sum, useCount_eq_sum, hcuts']
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    change (p.axioms.map (endCount w)).sum + ((p.tensors.erase t).map (principalCount w)).sum +
        ((p.pars.erase q).map (principalCount w)).sum = 1 ∧
      ((p.tensors.erase t).map (premiseCount w)).sum +
          ((p.pars.erase q).map (premiseCount w)).sum +
          (((p.cuts.erase C).map (endCount w)).sum +
            (endCount w (t.left, q.left) + (endCount w (t.right, q.right) + 0))) ≤ 1
    omega

end ProofStructure

/-! ## Every cut step -/

open ProofStructure in
/-- **Every cut step keeps a typing**: the ax/cut step's new axiom joins the
other endCount two of axioms cut against each other, which carry an atom and its
dual; the ⊗/⅋ step's new cuts join the premises of a tensor and a par cut against
each other, which carry dual formulas. -/
theorem CutStep.wellTyped {p q : ProofStructure n} (h : CutStep p q) {label : Fin n → Formula}
    (hTyped : p.WellTyped label = true) : q.WellTyped label = true := by
  obtain ⟨hax, hten, hpar, hcut⟩ := (wellTyped_iff p label).mp hTyped
  cases h with
  | axiomCut x u y v _ hLeft hRight hCut _ =>
      obtain ⟨A₁, hA₁, hA₁o, -⟩ := eraseUndirectedEdge_spec hLeft
      obtain ⟨A₂, hA₂, hA₂o, -⟩ := eraseUndirectedEdge_spec hRight
      obtain ⟨C, hC, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
      obtain ⟨hx, hux⟩ := typed_axiom hTyped hA₁ hA₁o
      obtain ⟨-, hvy⟩ := typed_axiom hTyped hA₂ hA₂o
      have hyx := typed_cut hTyped hC hCo
      refine (wellTyped_iff _ label).mpr ⟨?_, hten, hpar, ?_⟩
      · intro e he
        change e ∈ eraseUndirectedEdge (eraseUndirectedEdge p.axioms x u) y v ++ [(u, v)] at he
        rcases List.mem_append.mp he with he | he
        · exact hax e (mem_of_mem_eraseUndirectedEdge (mem_of_mem_eraseUndirectedEdge he))
        · rw [List.mem_singleton] at he
          subst he
          refine ⟨?_, ?_⟩
          · change (label u).IsAtomic = true
            rw [hux, isAtomic_dual]
            exact hx
          · change label v = (label u).dual
            rw [hvy, hyx, Formula.dual_dual, hux, Formula.dual_dual]
      · intro e he
        change e ∈ eraseUndirectedEdge p.cuts x y at he
        exact hcut e (mem_of_mem_eraseUndirectedEdge he)
  | tensorPar t s _ hTensor hPar hCut =>
      obtain ⟨C, hC, hCo, -⟩ := eraseUndirectedEdge_spec hCut
      have hd := typed_cut hTyped hC hCo
      rw [hpar s hPar, hten t hTensor] at hd
      injection hd with hL hR
      refine (wellTyped_iff _ label).mpr ⟨hax, fun l hl => hten l (List.mem_of_mem_erase hl),
        fun l hl => hpar l (List.mem_of_mem_erase hl), ?_⟩
      intro e he
      change e ∈ eraseUndirectedEdge p.cuts t.principal s.principal ++
        [(t.left, s.left), (t.right, s.right)] at he
      rcases List.mem_append.mp he with he | he
      · exact hcut e (mem_of_mem_eraseUndirectedEdge he)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hL
        · exact hR

open ProofStructure in
/-- **Every cut step from a well-typed structure gives a well-formed one**: the
ax/cut step needs no typing (`ProofStructure.reduceAxiom_wellFormed`), and the
⊗/⅋ step needs it (`ProofStructure.reduceTensorPar_wellFormed`). -/
theorem CutStep.wellFormed {p q : ProofStructure n} (h : CutStep p q) {label : Fin n → Formula}
    (hTyped : p.WellTyped label = true) : q.WellFormed = true := by
  cases h with
  | axiomCut x u y v hWF hLeft hRight hCut hCircle =>
      exact reduceAxiom_wellFormed p x u y v hWF hLeft hRight hCut hCircle
  | tensorPar t s hWF hTensor hPar hCut =>
      exact reduceTensorPar_wellFormed p t s hWF hTyped hTensor hPar hCut

open ProofStructure in
/-- **Every cut step keeps the conclusions**, in order: it removes two positions
that a cut uses, and every other position keeps its number of uses. -/
theorem CutStep.conclusions {p q : ProofStructure n} (h : CutStep p q) :
    q.conclusions = p.conclusions := by
  cases h with
  | axiomCut x u y v hWF _ _ hCut _ =>
      obtain ⟨hnodup, -⟩ := (wellFormed_iff p).mp hWF
      obtain ⟨C, hC, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
      have hCx : 1 ≤ endCount x C := one_le_endCount_left hCo
      have hCy : 1 ≤ endCount y C := one_le_endCount_right hCo
      have used : ∀ w, 1 ≤ endCount w C → (p.useCount w == 0) = false := by
        intro w hw
        rw [useCount_eq_sum, sum_map_erase _ hC]
        simp only [beq_eq_false_iff_ne]
        omega
      unfold ProofStructure.conclusions
      rw [List.filter_congr (q := fun w => p.useCount w == 0)]
      · change ((p.live.erase x).erase y).filter _ = _
        rw [filter_erase_of_false (P := fun w => p.useCount w == 0) (a := y) (used y hCy),
          filter_erase_of_false (P := fun w => p.useCount w == 0) (a := x) (used x hCx)]
      · intro w hw
        change w ∈ (p.live.erase x).erase y at hw
        rw [(hnodup.erase x).mem_erase_iff, hnodup.mem_erase_iff] at hw
        have hCw : endCount w C = 0 := endCount_eq_zero hCo (Ne.symm hw.2.1) (Ne.symm hw.1)
        rw [useCount_eq_sum, useCount_eq_sum, sum_map_erase _ hC]
        change (((p.tensors ++ p.pars).map (premiseCount w)).sum +
            ((eraseUndirectedEdge p.cuts x y).map (endCount w)).sum == 0) = _
        rw [hcuts, hCw, Nat.zero_add]
  | tensorPar t s hWF hTensor hPar hCut =>
      obtain ⟨hnodup, -⟩ := (wellFormed_iff p).mp hWF
      obtain ⟨C, hC, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
      have hCT : 1 ≤ endCount t.principal C := one_le_endCount_left hCo
      have hCP : 1 ≤ endCount s.principal C := one_le_endCount_right hCo
      have used : ∀ w, 1 ≤ endCount w C → (p.useCount w == 0) = false := by
        intro w hw
        rw [useCount_eq_sum, sum_map_erase _ hC]
        simp only [beq_eq_false_iff_ne]
        omega
      unfold ProofStructure.conclusions
      rw [List.filter_congr (q := fun w => p.useCount w == 0)]
      · change ((p.live.erase t.principal).erase s.principal).filter _ = _
        rw [filter_erase_of_false (P := fun w => p.useCount w == 0) (a := s.principal)
            (used _ hCP),
          filter_erase_of_false (P := fun w => p.useCount w == 0) (a := t.principal)
            (used _ hCT)]
      · intro w hw
        change w ∈ (p.live.erase t.principal).erase s.principal at hw
        rw [(hnodup.erase t.principal).mem_erase_iff, hnodup.mem_erase_iff] at hw
        have hCw : endCount w C = 0 := endCount_eq_zero hCo (Ne.symm hw.2.1) (Ne.symm hw.1)
        have hprem : premiseCount w t + premiseCount w s =
            endCount w (t.left, s.left) + endCount w (t.right, s.right) := by
          simp only [premiseCount, endCount]
          omega
        simp only [useCount_eq_sum, List.map_append, List.sum_append]
        rw [sum_map_erase _ hTensor, sum_map_erase _ hPar, sum_map_erase _ hC]
        change (((p.tensors.erase t).map (premiseCount w)).sum +
            ((p.pars.erase s).map (premiseCount w)).sum +
            ((eraseUndirectedEdge p.cuts t.principal s.principal ++
              [(t.left, s.left), (t.right, s.right)]).map (endCount w)).sum == 0) = _
        rw [hcuts]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        congr 1
        omega

end TranscendentalSyntax.MLL
