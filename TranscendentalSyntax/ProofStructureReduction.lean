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

/-- The sum of `w` over a list. -/
private def total {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + total w as

private theorem total_append {α : Type} (w : α → Nat) (l l' : List α) :
    total w (l ++ l') = total w l + total w l' := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

private theorem total_erase {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat) {l : List α}
    {a : α} (h : a ∈ l) : total w l = w a + total w (l.erase a) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
      rw [List.erase_cons]
      by_cases hb : b = a
      · subst hb
        simp only [beq_self_eq_true, ite_true, total]
      · have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hb
        simp only [hba, Bool.false_eq_true, ite_false, total]
        rw [ih (List.mem_of_ne_of_mem (Ne.symm hb) h)]
        omega

private theorem le_total {α : Type} (w : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    w a ≤ total w l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      cases h with
      | head => simp only [total]; omega
      | tail _ h => have := ih h; simp only [total]; omega

private theorem exists_of_total_pos {α : Type} (w : α → Nat) {l : List α}
    (h : 1 ≤ total w l) : ∃ a ∈ l, 1 ≤ w a := by
  induction l with
  | nil => simp [total] at h
  | cons b l ih =>
      by_cases hb : 1 ≤ w b
      · exact ⟨b, List.mem_cons_self, hb⟩
      · have : 1 ≤ total w l := by simp only [total] at h; omega
        obtain ⟨a, ha, hwa⟩ := ih this
        exact ⟨a, List.mem_cons_of_mem _ ha, hwa⟩

/-- The ends of the link `e` at `v`. -/
private def ends (e : Edge n) (v : Fin n) : Nat :=
  (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

/-- The premises of the link `l` at `v`. -/
private def premises (l : BinaryLink n) (v : Fin n) : Nat :=
  (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)

/-- Whether the link `l` concludes at `v`. -/
private def heads (l : BinaryLink n) (v : Fin n) : Nat :=
  if l.principal = v then 1 else 0

private theorem foldl_ends (es : List (Edge n)) (v : Fin n) (k : Nat) :
    es.foldl (fun k e => k + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) k =
      k + total (fun e => ends e v) es := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
      rw [List.foldl_cons, ih]
      simp only [total, ends]
      omega

private theorem foldl_premises (ls : List (BinaryLink n)) (v : Fin n) (k : Nat) :
    ls.foldl (fun k l => k + (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)) k =
      k + total (fun l => premises l v) ls := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih =>
      rw [List.foldl_cons, ih]
      simp only [total, premises]
      omega

private theorem length_filter_heads (ls : List (BinaryLink n)) (v : Fin n) :
    (ls.filter (fun l => l.principal == v)).length = total (fun l => heads l v) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      by_cases h : l.principal = v
      · simp [h, total, heads, ih]
        omega
      · simp [h, total, heads, ih]

private theorem introCount_eq (p : ProofStructure n) (v : Fin n) :
    p.introCount v = total (fun e => ends e v) p.axioms + total (fun l => heads l v) p.tensors +
      total (fun l => heads l v) p.pars := by
  unfold introCount
  rw [foldl_ends, length_filter_heads, length_filter_heads, Nat.zero_add]

private theorem useCount_eq (p : ProofStructure n) (v : Fin n) :
    p.useCount v = total (fun l => premises l v) p.tensors +
      total (fun l => premises l v) p.pars + total (fun e => ends e v) p.cuts := by
  unfold useCount
  rw [foldl_premises, foldl_ends, total_append, Nat.zero_add, Nat.zero_add]

/-- A link counts once at each of its ends. -/
private theorem ends_orient {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (w : Fin n) : ends e w = (if a = w then 1 else 0) + (if b = w then 1 else 0) := by
  rcases h with rfl | rfl
  · rfl
  · simp only [ends]
    omega

private theorem ends_pos {e : Edge n} {w : Fin n} (h : e.1 = w ∨ e.2 = w) : 1 ≤ ends e w := by
  rcases h with h | h <;> simp [ends, h]

private theorem not_end_of_ends_zero {e : Edge n} {w : Fin n} (h : ends e w = 0) :
    e.1 ≠ w ∧ e.2 ≠ w := by
  constructor <;> intro h' <;> simp [ends, h'] at h

private theorem not_premise_of_premises_zero {l : BinaryLink n} {w : Fin n}
    (h : premises l w = 0) : l.left ≠ w ∧ l.right ≠ w := by
  constructor <;> intro h' <;> simp [premises, h'] at h

private theorem heads_of_principal {l : BinaryLink n} {w : Fin n} (h : l.principal = w) :
    heads l w = 1 := by
  simp [heads, h]

/-- The link of a list with ends `a` and `b`, in either order, and the list
without it. -/
private theorem eraseUndirectedEdge_spec {es : List (Edge n)} {a b : Fin n}
    (h : hasUndirectedEdge es a b = true) :
    ∃ e ∈ es, (e = (a, b) ∨ e = (b, a)) ∧ eraseUndirectedEdge es a b = es.erase e := by
  unfold eraseUndirectedEdge
  by_cases hab : (a, b) ∈ es
  · exact ⟨(a, b), hab, Or.inl rfl, by simp [hab]⟩
  · have hba : (b, a) ∈ es := by
      unfold hasUndirectedEdge at h
      simpa [hab] using h
    exact ⟨(b, a), hba, Or.inr rfl, by simp [hab]⟩

private theorem hasUndirectedEdge_of_mem {es : List (Edge n)} {e : Edge n} {a b : Fin n}
    (h : e ∈ es) (ho : e = (a, b) ∨ e = (b, a)) : hasUndirectedEdge es a b = true := by
  unfold hasUndirectedEdge
  rcases ho with rfl | rfl
  · simp [h]
  · simp [h]

/-- The counting constraints of Def 4.1 at a live position. -/
private theorem live_counts {p : ProofStructure n} (hWF : p.WellFormed = true) {w : Fin n}
    (hw : w ∈ p.live) :
    total (fun e => ends e w) p.axioms + total (fun l => heads l w) p.tensors +
        total (fun l => heads l w) p.pars = 1 ∧
      total (fun l => premises l w) p.tensors + total (fun l => premises l w) p.pars +
        total (fun e => ends e w) p.cuts ≤ 1 := by
  have h := ((wellFormed_iff p).mp hWF).2.2.2.2 w hw
  rw [introCount_eq, useCount_eq] at h
  exact h

/-! ## Ends of a link, in either order -/

private theorem one_le_ends_left {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    1 ≤ ends e a := by
  rw [ends_orient h]
  simp

private theorem one_le_ends_right {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    1 ≤ ends e b := by
  rw [ends_orient h]
  simp

private theorem two_le_ends_of_eq {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (hab : a = b) : 2 ≤ ends e a := by
  rw [ends_orient h, hab]
  simp

private theorem ends_eq_zero {e : Edge n} {a b w : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (ha : a ≠ w) (hb : b ≠ w) : ends e w = 0 := by
  rw [ends_orient h]
  simp [ha, hb]

private theorem end_of_one_le_ends {e : Edge n} {a b w : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (hw : 1 ≤ ends e w) : a = w ∨ b = w := by
  rw [ends_orient h] at hw
  by_cases ha : a = w
  · exact Or.inl ha
  · by_cases hb : b = w
    · exact Or.inr hb
    · simp [ha, hb] at hw

private theorem end_of_ends_pos {e : Edge n} {w : Fin n} (hw : 1 ≤ ends e w) :
    e.1 = w ∨ e.2 = w := by
  by_cases h1 : e.1 = w
  · exact Or.inl h1
  · by_cases h2 : e.2 = w
    · exact Or.inr h2
    · simp [ends, h1, h2] at hw

private theorem principal_of_heads_pos {l : BinaryLink n} {w : Fin n} (hw : 1 ≤ heads l w) :
    l.principal = w := by
  by_cases h : l.principal = w
  · exact h
  · simp [heads, h] at hw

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
    by_cases h1 : 1 ≤ total (fun e => ends e w) p.axioms
    · obtain ⟨e, he, hpos⟩ := exists_of_total_pos _ h1
      exact Or.inl ⟨e, he, end_of_ends_pos hpos⟩
    · by_cases h2 : 1 ≤ total (fun l => heads l w) p.tensors
      · obtain ⟨l, hl, hpos⟩ := exists_of_total_pos _ h2
        exact Or.inr (Or.inl ⟨l, hl, principal_of_heads_pos hpos⟩)
      · have h3 : 1 ≤ total (fun l => heads l w) p.pars := by omega
        obtain ⟨l, hl, hpos⟩ := exists_of_total_pos _ h3
        exact Or.inr (Or.inr ⟨l, hl, principal_of_heads_pos hpos⟩)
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
  rw [total_erase _ hC] at ux uy
  have hCx := one_le_ends_left hCo
  have hCy := one_le_ends_right hCo
  have hxy : x ≠ y := fun h => by
    have := two_le_ends_of_eq hCo h
    omega
  -- The second axiom is not the first.
  obtain ⟨A₂', hA₂', hA₂'o, -⟩ := eraseUndirectedEdge_spec hRight
  have hA₂'ne : A₂' ≠ A₁ := by
    intro h
    have hy : 1 ≤ ends A₁ y := h ▸ one_le_ends_left hA₂'o
    rcases end_of_one_le_ends hA₁o hy with h' | h'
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
  rw [total_erase _ hA₁, total_erase _ hA₂] at ix iu iy iv
  have hA₁x := one_le_ends_left hA₁o
  have hA₁u := one_le_ends_right hA₁o
  have hA₂y := one_le_ends_left hA₂o
  have hA₂v := one_le_ends_right hA₂o
  have hux : u ≠ x := fun h => by
    have := two_le_ends_of_eq hA₁o h.symm
    omega
  have hvy : v ≠ y := fun h => by
    have := two_le_ends_of_eq hA₂o h.symm
    omega
  have hvx : v ≠ x := fun h => by
    have : 1 ≤ ends A₂ x := h ▸ hA₂v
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
      rcases end_of_one_le_ends hA₁o (ends_pos haw) with h | h
      · exact absurd h hxw
      · exact ⟨(u, v), by simp, Or.inl h⟩
    · by_cases h2 : a = A₂
      · rw [h2] at haw
        rcases end_of_one_le_ends hA₂o (ends_pos haw) with h | h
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
      have ex : ends e x ≤ total (fun e => ends e x) ((p.axioms.erase A₁).erase A₂) :=
        le_total (fun e => ends e x) he
      have ey : ends e y ≤ total (fun e => ends e y) ((p.axioms.erase A₁).erase A₂) :=
        le_total (fun e => ends e y) he
      obtain ⟨hex1, hex2⟩ := not_end_of_ends_zero (by omega : ends e x = 0)
      obtain ⟨hey1, hey2⟩ := not_end_of_ends_zero (by omega : ends e y = 0)
      exact ⟨(hmem _).mpr ⟨hey1, hex1, (hax e he₀).1⟩,
        (hmem _).mpr ⟨hey2, hex2, (hax e he₀).2⟩⟩
    · exact ⟨(hmem _).mpr ⟨hCircle, hux, hul⟩, (hmem _).mpr ⟨hvy, hvx, hvl⟩⟩
  · intro l hl
    have hl' : l ∈ p.tensors ++ p.pars := hl
    obtain ⟨hlp, hll, hlr⟩ := hbin l hl'
    have hne : ∀ w, w ∈ p.live → (w = x → False) → (w = y → False) → w ∈ r.live :=
      fun w hw hx hy => (hmem w).mpr ⟨hy, hx, hw⟩
    have hprem : ∀ w, total (fun l => premises l w) p.tensors = 0 →
        total (fun l => premises l w) p.pars = 0 → l.left ≠ w ∧ l.right ≠ w := by
      intro w ht hp
      apply not_premise_of_premises_zero
      rcases List.mem_append.mp hl' with h | h
      · have : premises l w ≤ total (fun l => premises l w) p.tensors :=
          le_total (fun l => premises l w) h
        omega
      · have : premises l w ≤ total (fun l => premises l w) p.pars :=
          le_total (fun l => premises l w) h
        omega
    have hhead : ∀ w, total (fun l => heads l w) p.tensors = 0 →
        total (fun l => heads l w) p.pars = 0 → l.principal ≠ w := by
      intro w ht hp h
      rcases List.mem_append.mp hl' with h' | h'
      · have : heads l w ≤ total (fun l => heads l w) p.tensors :=
          le_total (fun l => heads l w) h'
        rw [heads_of_principal h] at this
        omega
      · have : heads l w ≤ total (fun l => heads l w) p.pars :=
          le_total (fun l => heads l w) h'
        rw [heads_of_principal h] at this
        omega
    obtain ⟨hlx1, hlx2⟩ := hprem x (by omega) (by omega)
    obtain ⟨hly1, hly2⟩ := hprem y (by omega) (by omega)
    exact ⟨hne _ hlp (hhead x (by omega) (by omega)) (hhead y (by omega) (by omega)),
      hne _ hll hlx1 hly1, hne _ hlr hlx2 hly2⟩
  · intro e he
    rw [hcuts'] at he
    have he₀ : e ∈ p.cuts := List.mem_of_mem_erase he
    obtain ⟨h1, h2, htyp⟩ := hcut e he₀
    have ex : ends e x ≤ total (fun e => ends e x) (p.cuts.erase C) :=
      le_total (fun e => ends e x) he
    have ey : ends e y ≤ total (fun e => ends e y) (p.cuts.erase C) :=
      le_total (fun e => ends e y) he
    obtain ⟨hex1, hex2⟩ := not_end_of_ends_zero (by omega : ends e x = 0)
    obtain ⟨hey1, hey2⟩ := not_end_of_ends_zero (by omega : ends e y = 0)
    refine ⟨(hmem _).mpr ⟨hey1, hex1, h1⟩, (hmem _).mpr ⟨hey2, hex2, h2⟩, ?_⟩
    rcases htyp with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr (Or.inl ⟨h3, h4⟩)
    · exact Or.inr (Or.inr ⟨atom _ (Ne.symm hex1) (Ne.symm hey1) h3,
        atom _ (Ne.symm hex2) (Ne.symm hey2) h4⟩)
  · intro w hw
    obtain ⟨hwy, hwx, hwl⟩ := (hmem w).mp hw
    have hc := live_counts hWF hwl
    rw [total_erase _ hA₁, total_erase _ hA₂, total_erase _ hC] at hc
    have hends : ends A₁ w + ends A₂ w = ends (u, v) w := by
      rw [ends_orient hA₁o, ends_orient hA₂o]
      simp [ends, Ne.symm hwx, Ne.symm hwy]
    have hCw : ends C w = 0 := ends_eq_zero hCo (Ne.symm hwx) (Ne.symm hwy)
    rw [introCount_eq, useCount_eq, haxioms, hcuts', htensors, hpars, total_append]
    simp only [total]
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
  rw [total_erase _ hTensor, total_erase _ hPar] at iT iP
  have htT : heads t t.principal = 1 := heads_of_principal rfl
  have hqP : heads q q.principal = 1 := heads_of_principal rfl
  have hTP : t.principal ≠ q.principal := fun h => by
    have : heads q t.principal = 1 := heads_of_principal h.symm
    omega
  -- The cut is the only use of each conclusion.
  have uT := (live_counts hWF hTl).2
  have uP := (live_counts hWF hPl).2
  rw [total_erase _ hC] at uT uP
  have hCT := one_le_ends_left hCo
  have hCP := one_le_ends_right hCo
  -- So no premise of the two links is either conclusion.
  have premT : ∀ l ∈ p.tensors ++ p.pars, l.left ≠ t.principal ∧ l.right ≠ t.principal := by
    intro l hl
    apply not_premise_of_premises_zero
    rcases List.mem_append.mp hl with h | h
    · have : premises l t.principal ≤ total (fun l => premises l t.principal) p.tensors :=
        le_total (fun l => premises l t.principal) h
      omega
    · have : premises l t.principal ≤ total (fun l => premises l t.principal) p.pars :=
        le_total (fun l => premises l t.principal) h
      omega
  have premP : ∀ l ∈ p.tensors ++ p.pars, l.left ≠ q.principal ∧ l.right ≠ q.principal := by
    intro l hl
    apply not_premise_of_premises_zero
    rcases List.mem_append.mp hl with h | h
    · have : premises l q.principal ≤ total (fun l => premises l q.principal) p.tensors :=
        le_total (fun l => premises l q.principal) h
      omega
    · have : premises l q.principal ≤ total (fun l => premises l q.principal) p.pars :=
        le_total (fun l => premises l q.principal) h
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
    have eT : ends e t.principal ≤ total (fun e => ends e t.principal) p.axioms :=
      le_total (fun e => ends e t.principal) he'
    have eP : ends e q.principal ≤ total (fun e => ends e q.principal) p.axioms :=
      le_total (fun e => ends e q.principal) he'
    obtain ⟨heT1, heT2⟩ := not_end_of_ends_zero (by omega : ends e t.principal = 0)
    obtain ⟨heP1, heP2⟩ := not_end_of_ends_zero (by omega : ends e q.principal = 0)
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
      · have : heads l t.principal ≤ total (fun l => heads l t.principal) (p.tensors.erase t) :=
          le_total (fun l => heads l t.principal) h'
        rw [heads_of_principal h] at this
        omega
      · have : heads l t.principal ≤ total (fun l => heads l t.principal) (p.pars.erase q) :=
          le_total (fun l => heads l t.principal) h'
        rw [heads_of_principal h] at this
        omega
    have hlP : l.principal ≠ q.principal := by
      intro h
      rcases List.mem_append.mp hl' with h' | h'
      · have : heads l q.principal ≤ total (fun l => heads l q.principal) (p.tensors.erase t) :=
          le_total (fun l => heads l q.principal) h'
        rw [heads_of_principal h] at this
        omega
      · have : heads l q.principal ≤ total (fun l => heads l q.principal) (p.pars.erase q) :=
          le_total (fun l => heads l q.principal) h'
        rw [heads_of_principal h] at this
        omega
    exact ⟨(hmem _).mpr ⟨hlP, hlT, hlp⟩, (hmem _).mpr ⟨hlP1, hlT1, hll⟩,
      (hmem _).mpr ⟨hlP2, hlT2, hlr⟩⟩
  · intro e he
    rw [hcuts', List.mem_append] at he
    rcases he with he | he
    · have he₀ : e ∈ p.cuts := List.mem_of_mem_erase he
      obtain ⟨h1, h2, htyp⟩ := hcut e he₀
      have eT : ends e t.principal ≤ total (fun e => ends e t.principal) (p.cuts.erase C) :=
        le_total (fun e => ends e t.principal) he
      have eP : ends e q.principal ≤ total (fun e => ends e q.principal) (p.cuts.erase C) :=
        le_total (fun e => ends e q.principal) he
      obtain ⟨heT1, heT2⟩ := not_end_of_ends_zero (by omega : ends e t.principal = 0)
      obtain ⟨heP1, heP2⟩ := not_end_of_ends_zero (by omega : ends e q.principal = 0)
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
    rw [total_erase _ hTensor, total_erase _ hPar, total_erase _ hTensor, total_erase _ hPar,
      total_erase _ hC] at hc
    have htw : heads t w = 0 := by simp [heads, Ne.symm hwT]
    have hqw : heads q w = 0 := by simp [heads, Ne.symm hwP]
    have hCw : ends C w = 0 := ends_eq_zero hCo (Ne.symm hwT) (Ne.symm hwP)
    have hprem : premises t w + premises q w =
        ends (t.left, q.left) w + ends (t.right, q.right) w := by
      simp only [premises, ends]
      omega
    rw [introCount_eq, useCount_eq, hcuts', total_append]
    simp only [total]
    change total (fun e => ends e w) p.axioms + total (fun l => heads l w) (p.tensors.erase t) +
        total (fun l => heads l w) (p.pars.erase q) = 1 ∧
      total (fun l => premises l w) (p.tensors.erase t) +
          total (fun l => premises l w) (p.pars.erase q) +
          (total (fun e => ends e w) (p.cuts.erase C) +
            (ends (t.left, q.left) w + (ends (t.right, q.right) w + 0))) ≤ 1
    omega

end ProofStructure

/-! ## Every cut step -/

open ProofStructure in
/-- **Every cut step keeps a typing**: the ax/cut step's new axiom joins the
other ends of two axioms cut against each other, which carry an atom and its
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
      have hCx : 1 ≤ ends C x := one_le_ends_left hCo
      have hCy : 1 ≤ ends C y := one_le_ends_right hCo
      have used : ∀ w, 1 ≤ ends C w → (p.useCount w == 0) = false := by
        intro w hw
        rw [useCount_eq, total_erase _ hC]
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
        have hCw : ends C w = 0 := ends_eq_zero hCo (Ne.symm hw.2.1) (Ne.symm hw.1)
        rw [useCount_eq, useCount_eq, total_erase _ hC]
        change (total (fun l => premises l w) p.tensors + total (fun l => premises l w) p.pars +
            total (fun e => ends e w) (eraseUndirectedEdge p.cuts x y) == 0) = _
        rw [hcuts, hCw, Nat.zero_add]
  | tensorPar t s hWF hTensor hPar hCut =>
      obtain ⟨hnodup, -⟩ := (wellFormed_iff p).mp hWF
      obtain ⟨C, hC, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
      have hCT : 1 ≤ ends C t.principal := one_le_ends_left hCo
      have hCP : 1 ≤ ends C s.principal := one_le_ends_right hCo
      have used : ∀ w, 1 ≤ ends C w → (p.useCount w == 0) = false := by
        intro w hw
        rw [useCount_eq, total_erase _ hC]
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
        have hCw : ends C w = 0 := ends_eq_zero hCo (Ne.symm hw.2.1) (Ne.symm hw.1)
        have hprem : premises t w + premises s w =
            ends (t.left, s.left) w + ends (t.right, s.right) w := by
          simp only [premises, ends]
          omega
        rw [useCount_eq, useCount_eq, total_erase _ hTensor, total_erase _ hPar, total_erase _ hC]
        change (total (fun l => premises l w) (p.tensors.erase t) +
            total (fun l => premises l w) (p.pars.erase s) +
            total (fun e => ends e w) (eraseUndirectedEdge p.cuts t.principal s.principal ++
              [(t.left, s.left), (t.right, s.right)]) == 0) = _
        rw [hcuts, total_append]
        simp only [total]
        congr 1
        omega

end TranscendentalSyntax.MLL
