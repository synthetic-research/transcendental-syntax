import TranscendentalSyntax.ProofStructureReduction
import TranscendentalSyntax.ProofStructureTestExistence

/-!
# Cut elimination reaches a cut-free normal form

ES2022 Thm 4.19 (p. 37) reads "for an MLL+MIX proof-net `R` of normal form `S`, we have
`Ex(Φ^comp_R) = Φ^ax_S`"; it presupposes that `S` exists. Main proves the simulation along a
supplied reduction (`executionEntries_cutElimination_vehicle`, #214). This module proves that
the reduction exists, for a hypothesis on the cuts rather than on correctness, and so states
Thm 4.19 with no reduction supplied. It is a reconstruction for the library's `CutStep`
(ES2022 Figure 21d), not a printed theorem: the source does not formalise termination or
the existence of normal forms, and assumes a proof-net.

**The atom/cut graph** (#58's C3 study). An atom `a` is *cut-linked* to an atom `b`
(`ProofStructure.cutLinked`) when their addresses (Def 4.9) are `(x, π)` and `(y, π)`, with
the same route, and `x` and `y` are cut. One step `a ↦ c` of `ProofStructure.CutAxStep` is
"axiom partner after cut partner": `a` is cut-linked to some `b`, and `b` and `c` are the ends
of an axiom. On a well-formed structure this relation is the graph of a partial map (by hand;
it is only used, and proved, at the ends of a contracted cut). A structure is **`CutAcyclic`**
when no atom is a periodic point, `¬ TransGen CutAxStep a a`. A vicious circle (a cut joining
the two ends of one axiom) is a periodic point of period one.

**Results.**
- **Steps keep the hypothesis, and reflect it** (`CutStep.cutAcyclic`,
  `CutStep.cutAcyclic_of_reduct`). The ⊗/⅋ step leaves the relation unchanged, since
  addresses move with the cut (`address?_reduceTensorPar`). The ax/cut step on `Ax(x, u)`,
  the cut `(x, y)` and `Ax(y, v)` contracts the two steps `a ↦ x ↦ v` to `a ↦ v`, and
  `a ↦ y ↦ u` to `a ↦ u` (`address?_reduceAxiom`). Preservation needs the typing, so that
  every atom has an address; reflection needs no typing.
- **Termination and progress** (`CutStep.live_length_lt`, `exists_step_of_cut`): every step
  removes two live positions, and a well-formed structure with a cut and no vicious circle has
  a step (Def 4.1 allows only par/tensor and atom/atom cuts).
- **Normal forms exist** (`exists_cutFree`): a well-formed, well-typed (atomic axioms)
  `CutAcyclic` structure reduces to a cut-free one, which keeps the typing, well-formedness
  and the conclusions.
- **Otherwise none does** (`cuts_ne_nil_of_not_cutAcyclic`): with no hypothesis at all, a
  structure that is not `CutAcyclic` has no cut-free reduct. So on well-formed, well-typed
  structures `CutAcyclic` is exactly having a cut-free reduct
  (`cutAcyclic_iff_exists_cutFree`).
- **ES2022 Thm 4.19 with no supplied reduction** (`executionEntries_cutElimination_of_cutAcyclic`):
  the content of such an `R` is constructed, and the entries of its execution for `{±c}` are
  the stars of the vehicle `+c.Φ^ax_S` of a cut-free reduct `S`. The vehicles of any two
  cut-free reducts have the same entries (`vehicle_starEntries_unique`), with no confluence.

**Setting.** Sets of entries (`RawConstellation.starEntries`), for the library's ray-injective
execution under `hMGU`, as for #214's Thm 4.19. Thesis §67.10 states the same result with the
structural equivalence `≃_S`, which is closer to counting classes; that reading is not
claimed here.

**Not claimed.**
- `CorrectMIX ⇒ CutAcyclic` here. It is proved, for well-typed structures, in
  `ProofStructureCorrectReduction` (#346), through the preservation of correctness by both
  steps, so every well-typed `CorrectMIX` structure has a normal form, as ES2022 presupposes.
  The hypothesis is not correctness: Figure 29's structure is `CutAcyclic` and not `CorrectMIX`
  (`CutNormalFormExamples`, `Calibration`).
- Confluence, and the syntactic uniqueness of normal forms.
- Thm 4.19 counting classes: the ax/cut case of Lemma 4.18 is proved as sets (#191, #195).
- Anything located: the relation of `CutAcyclic` with the dependency graph of the located
  composite `P ⊎ K_A ⊎ Q`, beyond the calibration's vicious circle; Figure 24 with cuts;
  Thms 6.7 and 6.12 with cut; thesis §70.5.
- Decidability of `CutAcyclic`: the calibrations check it through a rank
  (`cutAcyclic_of_rank`), or refute it by a cycle.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Links stored either way round -/

namespace ProofStructure

theorem hasUndirectedEdge_iff {es : List (Edge n)} {a b : Fin n} :
    hasUndirectedEdge es a b = true ↔ ∃ e ∈ es, e = (a, b) ∨ e = (b, a) := by
  constructor
  · intro h
    obtain ⟨e, he, ho, -⟩ := eraseUndirectedEdge_spec h
    exact ⟨e, he, ho⟩
  · rintro ⟨e, he, ho⟩
    exact hasUndirectedEdge_of_mem he ho

theorem hasUndirectedEdge_comm {es : List (Edge n)} {a b : Fin n} :
    hasUndirectedEdge es a b = hasUndirectedEdge es b a := by
  unfold hasUndirectedEdge
  rw [Bool.or_comm]

/-- The other end of a link with a given end is determined. -/
theorem edge_other {e : Edge n} {a b c : Fin n} (h₁ : e = (a, b) ∨ e = (b, a))
    (h₂ : e = (a, c) ∨ e = (c, a)) : b = c := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

theorem edge_ends {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    (e.1 = a ∨ e.2 = a) ∧ (e.1 = b ∨ e.2 = b) := by
  rcases h with rfl | rfl <;> simp

/-- An end of a link stored either way round is one of its two ends. -/
theorem end_cases {e : Edge n} {a b z : Fin n} (h : e = (a, b) ∨ e = (b, a))
    (hz : e.1 = z ∨ e.2 = z) : z = a ∨ z = b := by
  rcases h with rfl | rfl <;> rcases hz with hz | hz <;> simp only at hz <;> subst hz <;> simp

theorem mem_or_mem_erase {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a e : α} (h : e ∈ l) :
    e = a ∨ e ∈ l.erase a := by
  by_cases he : e = a
  · exact .inl he
  · exact .inr ((List.mem_erase_of_ne he).mpr h)

theorem hasUndirectedEdge_of_erase {es : List (Edge n)} {e : Edge n} {a b : Fin n}
    (h : hasUndirectedEdge (es.erase e) a b = true) : hasUndirectedEdge es a b = true := by
  obtain ⟨e', he', ho⟩ := hasUndirectedEdge_iff.mp h
  exact hasUndirectedEdge_of_mem (List.mem_of_mem_erase he') ho

theorem isAtom_of_hasUndirectedEdge {p : ProofStructure n} {a b : Fin n}
    (h : hasUndirectedEdge p.axioms a b = true) : p.IsAtom a = true ∧ p.IsAtom b = true := by
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp h
  exact ⟨isAtom_of_mem_axioms he (edge_ends ho).1, isAtom_of_mem_axioms he (edge_ends ho).2⟩

/-! ## The atom/cut graph -/

/-- **`a` is cut-linked to `b`**: their addresses (ES2022 Def 4.9) are `(x, π)` and `(y, π)`,
with the same route, and the roots `x` and `y` are cut. -/
def cutLinked (p : ProofStructure n) (a b : Fin n) : Bool :=
  match p.address? a, p.address? b with
  | some (x, π), some (y, ρ) => decide (π = ρ) && hasUndirectedEdge p.cuts x y
  | _, _ => false

theorem cutLinked_iff {p : ProofStructure n} {a b : Fin n} :
    p.cutLinked a b = true ↔ ∃ x y π, p.address? a = some (x, π) ∧
      p.address? b = some (y, π) ∧ hasUndirectedEdge p.cuts x y = true := by
  constructor
  · intro h
    unfold cutLinked at h
    cases ha : p.address? a with
    | none => simp [ha] at h
    | some xπ =>
        cases hb : p.address? b with
        | none => simp [ha, hb] at h
        | some yρ =>
            obtain ⟨x, π⟩ := xπ
            obtain ⟨y, ρ⟩ := yρ
            simp only [ha, hb, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨rfl, h⟩ := h
            exact ⟨x, y, π, rfl, rfl, h⟩
  · rintro ⟨x, y, π, ha, hb, h⟩
    unfold cutLinked
    rw [ha, hb]
    simp [h]

/-- **One step of "axiom partner after cut partner"**: `a` is cut-linked to some `b`, and `b`
and `c` are the ends of an axiom. -/
def CutAxStep (p : ProofStructure n) (a c : Fin n) : Prop :=
  ∃ b, p.cutLinked a b = true ∧ hasUndirectedEdge p.axioms b c = true

instance (p : ProofStructure n) (a c : Fin n) : Decidable (p.CutAxStep a c) := by
  unfold CutAxStep
  infer_instance

/-- **The atom/cut graph is acyclic**: no atom is a periodic point of "axiom partner after cut
partner" (#58's C3 study, its (I-b)). -/
def CutAcyclic (p : ProofStructure n) : Prop :=
  ∀ a, ¬ Relation.TransGen p.CutAxStep a a

/-- **A rank that every step lowers certifies acyclicity**: how the calibrations check it. -/
theorem cutAcyclic_of_rank {p : ProofStructure n} (f : Fin n → Nat)
    (h : ∀ a c, p.CutAxStep a c → f c < f a) : p.CutAcyclic := by
  have key : ∀ a c, Relation.TransGen p.CutAxStep a c → f c < f a := by
    intro a c hac
    induction hac with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact Nat.lt_trans (h _ _ h') ih
  intro a ha
  exact Nat.lt_irrefl _ (key a a ha)

theorem not_cutAxStep_of_cuts_nil {p : ProofStructure n} (hS : p.cuts = []) (a c : Fin n) :
    ¬ p.CutAxStep a c := by
  rintro ⟨b, hb, -⟩
  obtain ⟨x, y, π, -, -, h⟩ := cutLinked_iff.mp hb
  rw [hS] at h
  simp [hasUndirectedEdge] at h

/-- **A cut-free structure is `CutAcyclic`.** -/
theorem cutAcyclic_of_cuts_nil {p : ProofStructure n} (hS : p.cuts = []) : p.CutAcyclic := by
  intro a h
  cases h with
  | single h => exact not_cutAxStep_of_cuts_nil hS _ _ h
  | tail _ h => exact not_cutAxStep_of_cuts_nil hS _ _ h

/-- **No vicious circle**: no cut joins the two ends of one axiom (the stuck shape of ES2022
Example 4.21's reduct, and the condition `u ≠ y` of the ax/cut step). -/
def NoViciousCircle (p : ProofStructure n) : Prop :=
  ∀ x u y : Fin n, hasUndirectedEdge p.axioms x u = true → hasUndirectedEdge p.cuts x y = true →
    u ≠ y

/-- **An atom that a cut uses has the address `(a, [])`.** -/
theorem address?_of_cut_atom {p : ProofStructure n} (hwf : p.WellFormed = true) {a b : Fin n}
    (hat : p.IsAtom a = true) (hcut : hasUndirectedEdge p.cuts a b = true) :
    p.address? a = some (a, []) := by
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp hcut
  unfold address?
  simp only [hat, ite_true]
  exact climb_of_root (parent?_eq_none_of_mem_cuts hwf he (edge_ends ho).1) n []

/-- **Two atoms cut against each other are cut-linked.** -/
theorem cutLinked_of_atoms {p : ProofStructure n} (hwf : p.WellFormed = true) {a b : Fin n}
    (ha : p.IsAtom a = true) (hb : p.IsAtom b = true) (hcut : hasUndirectedEdge p.cuts a b = true) :
    p.cutLinked a b = true :=
  cutLinked_iff.mpr ⟨a, b, [], address?_of_cut_atom hwf ha hcut,
    address?_of_cut_atom hwf hb (hasUndirectedEdge_comm.trans hcut), hcut⟩

/-- **`CutAcyclic` excludes vicious circles**: one is a periodic point of period one. -/
theorem noViciousCircle_of_cutAcyclic {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hA : p.CutAcyclic) : p.NoViciousCircle := by
  intro x u y hax hcut huy
  subst huy
  have hat := isAtom_of_hasUndirectedEdge hax
  exact hA x (.single ⟨u, cutLinked_of_atoms hwf hat.1 hat.2 hcut,
    hasUndirectedEdge_comm.trans hax⟩)

end ProofStructure

open ProofStructure

/-! ## The ax/cut step -/

section AxiomCut

variable {p : ProofStructure n} {x u y v : Fin n}
  (hwf : p.WellFormed = true) (r : AxiomCutRedex p x u y v) (hCircle : u ≠ y)

include r in
/-- `x` is an atom, `y` too. -/
theorem AxiomCutRedex.isAtom_x : p.IsAtom x = true :=
  isAtom_of_mem_axioms r.mem₁ (edge_ends r.or₁).1

include r in
theorem AxiomCutRedex.isAtom_y : p.IsAtom y = true :=
  isAtom_of_mem_axioms (List.mem_of_mem_erase r.mem₂) (edge_ends r.or₂).1

include hwf r in
theorem AxiomCutRedex.cutLinked_x_y : p.cutLinked x y = true :=
  cutLinked_of_atoms hwf (r.isAtom_x) (r.isAtom_y) (hasUndirectedEdge_of_mem r.mem₃ r.or₃)

include hwf r in
theorem AxiomCutRedex.cutLinked_y_x : p.cutLinked y x = true :=
  cutLinked_of_atoms hwf (r.isAtom_y) (r.isAtom_x)
    (hasUndirectedEdge_comm.trans (hasUndirectedEdge_of_mem r.mem₃ r.or₃))

include r in
theorem AxiomCutRedex.axiom_u_x : hasUndirectedEdge p.axioms u x = true :=
  hasUndirectedEdge_comm.trans (hasUndirectedEdge_of_mem r.mem₁ r.or₁)

include r in
theorem AxiomCutRedex.axiom_v_y : hasUndirectedEdge p.axioms v y = true :=
  hasUndirectedEdge_comm.trans (hasUndirectedEdge_of_mem (List.mem_of_mem_erase r.mem₂) r.or₂)

include hwf r in
/-- **The cut's only partner**: a cut with the end `x` is the redex's, to `y`. -/
theorem AxiomCutRedex.cut_x {b : Fin n} (h : hasUndirectedEdge p.cuts x b = true) : b = y := by
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp h
  rcases mem_or_mem_erase (a := r.e₃) he with rfl | he'
  · exact edge_other ho r.or₃
  · exact absurd (edge_ends ho).1 (by have := r.cut_not_xy hwf he'; omega)

include hwf r in
theorem AxiomCutRedex.cut_y {b : Fin n} (h : hasUndirectedEdge p.cuts y b = true) : b = x := by
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp h
  rcases mem_or_mem_erase (a := r.e₃) he with rfl | he'
  · rcases r.or₃ with h₃ | h₃
    · exact edge_other ho (.inr h₃)
    · exact edge_other ho (.inl h₃)
  · exact absurd (edge_ends ho).1 (by have := r.cut_not_xy hwf he'; omega)

include hwf r in
/-- **The axiom at `y` goes to `v`.** -/
theorem AxiomCutRedex.axiom_y (hCircle : u ≠ y) {c : Fin n}
    (h : hasUndirectedEdge p.axioms y c = true) : c = v := by
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp h
  rcases mem_or_mem_erase (a := r.e₁) he with rfl | he₁
  · rcases r.or₁ with h₁ | h₁ <;> rw [h₁] at ho <;> rcases ho with h | h <;>
      simp only [Prod.mk.injEq] at h
    · exact absurd h.1 (r.x_ne_y hwf)
    · exact absurd h.2 hCircle
    · exact absurd h.1 hCircle
    · exact absurd h.2 (r.x_ne_y hwf)
  · rcases mem_or_mem_erase (a := r.e₂) he₁ with rfl | he₂
    · exact edge_other ho r.or₂
    · exact absurd (edge_ends ho).1 (by have := r.not_xy_of_mem hwf he₂; omega)

include hwf r in
/-- **The axiom at `x` goes to `u`.** -/
theorem AxiomCutRedex.axiom_x {c : Fin n} (h : hasUndirectedEdge p.axioms x c = true) : c = u := by
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp h
  rcases mem_or_mem_erase (a := r.e₁) he with rfl | he₁
  · exact edge_other ho r.or₁
  · exact absurd (edge_ends ho).1 (by have := r.not_x_of_mem hwf he₁; omega)

include hwf r in
/-- **The step is deterministic at `x`**: `x ↦ v`. -/
theorem AxiomCutRedex.cutAxStep_x (hCircle : u ≠ y) {c : Fin n} (h : p.CutAxStep x c) :
    c = v := by
  obtain ⟨b, hb, hbc⟩ := h
  obtain ⟨w, w', π, hx, hb', hcut⟩ := cutLinked_iff.mp hb
  rw [address?_of_cut_atom hwf (r.isAtom_x) (hasUndirectedEdge_of_mem r.mem₃ r.or₃)] at hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have hw' := eq_of_address_nil hb'
  subst hw'
  have := r.cut_x hwf hcut
  subst this
  exact r.axiom_y hwf hCircle hbc

include hwf r in
/-- **The step is deterministic at `y`**: `y ↦ u`. -/
theorem AxiomCutRedex.cutAxStep_y {c : Fin n} (h : p.CutAxStep y c) : c = u := by
  obtain ⟨b, hb, hbc⟩ := h
  obtain ⟨w, w', π, hy, hb', hcut⟩ := cutLinked_iff.mp hb
  rw [address?_of_cut_atom hwf (r.isAtom_y)
    (hasUndirectedEdge_comm.trans (hasUndirectedEdge_of_mem r.mem₃ r.or₃))] at hy
  simp only [Option.some.injEq, Prod.mk.injEq] at hy
  obtain ⟨rfl, rfl⟩ := hy
  have hw' := eq_of_address_nil hb'
  subst hw'
  have := r.cut_y hwf hcut
  subst this
  exact r.axiom_x hwf hbc

include hwf r hCircle in
/-- **The atoms of the reduct** are those of `p` other than `x` and `y`. -/
theorem AxiomCutRedex.isAtom_reduceAxiom {a : Fin n}
    (h : (p.reduceAxiom x u y v).IsAtom a = true) : p.IsAtom a = true ∧ a ≠ x ∧ a ≠ y := by
  obtain ⟨e, he, hea⟩ := (isAtom_iff _ a).mp h
  rw [r.axioms_eq] at he
  rcases List.mem_append.mp he with he | he
  · have := r.not_xy_of_mem hwf he
    refine ⟨isAtom_of_mem_axioms (List.mem_of_mem_erase (List.mem_of_mem_erase he)) hea, ?_, ?_⟩ <;>
      omega
  · rw [List.mem_singleton] at he
    subst he
    rcases hea with rfl | rfl
    · exact ⟨isAtom_of_mem_axioms r.mem₁ (edge_ends r.or₁).2, r.u_ne_x hwf, hCircle⟩
    · exact ⟨isAtom_of_mem_axioms (List.mem_of_mem_erase r.mem₂) (edge_ends r.or₂).2,
        r.v_ne_x hwf, r.v_ne_y hwf⟩

include r in
theorem AxiomCutRedex.isAtom_reduceAxiom_of {a : Fin n} (h : p.IsAtom a = true) (hx : a ≠ x)
    (hy : a ≠ y) : (p.reduceAxiom x u y v).IsAtom a = true := by
  obtain ⟨e, he, hea⟩ := (isAtom_iff _ a).mp h
  have hu : hasUndirectedEdge (p.reduceAxiom x u y v).axioms u v = true := by
    rw [r.axioms_eq]
    exact hasUndirectedEdge_of_mem (List.mem_append_right _ (List.mem_singleton_self _)) (.inl rfl)
  rcases mem_or_mem_erase (a := r.e₁) he with rfl | he₁
  · have : a = u := by
      rcases r.or₁ with h₁ | h₁ <;> rw [h₁] at hea <;> rcases hea with h | h <;>
        first | exact absurd h.symm hx | exact h.symm
    subst this
    exact (isAtom_of_hasUndirectedEdge hu).1
  · rcases mem_or_mem_erase (a := r.e₂) he₁ with rfl | he₂
    · have : a = v := by
        rcases r.or₂ with h₂ | h₂ <;> rw [h₂] at hea <;> rcases hea with h | h <;>
          first | exact absurd h.symm hy | exact h.symm
      subst this
      exact (isAtom_of_hasUndirectedEdge hu).2
    · refine (isAtom_iff _ a).mpr ⟨e, ?_, hea⟩
      rw [r.axioms_eq]
      exact List.mem_append_left _ he₂

include hwf r hCircle in
/-- **A link of the reduct is one of `p`.** -/
theorem AxiomCutRedex.cutLinked_of_reduceAxiom {a b : Fin n}
    (h : (p.reduceAxiom x u y v).cutLinked a b = true) : p.cutLinked a b = true := by
  obtain ⟨w, w', π, ha, hb, hcut⟩ := cutLinked_iff.mp h
  have ea := address?_reduceAxiom (isAtom_of_address ha)
    (r.isAtom_reduceAxiom hwf hCircle (isAtom_of_address ha)).1
  have eb := address?_reduceAxiom (isAtom_of_address hb)
    (r.isAtom_reduceAxiom hwf hCircle (isAtom_of_address hb)).1
  rw [ea] at ha
  rw [eb] at hb
  rw [r.cuts_eq] at hcut
  exact cutLinked_iff.mpr ⟨w, w', π, ha, hb, hasUndirectedEdge_of_erase hcut⟩

include hwf r hCircle in
/-- **A link of `p` from an atom other than `x` and `y` is one of the reduct**, and its other
end is neither. -/
theorem AxiomCutRedex.cutLinked_reduceAxiom {a b : Fin n} (h : p.cutLinked a b = true)
    (hx : a ≠ x) (hy : a ≠ y) :
    b ≠ x ∧ b ≠ y ∧ (p.reduceAxiom x u y v).cutLinked a b = true := by
  obtain ⟨w, w', π, ha, hb, hcut⟩ := cutLinked_iff.mp h
  obtain ⟨hwx, hwy⟩ := r.root_ne hwf ha hx hy
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp hcut
  have he' : e ∈ p.cuts.erase r.e₃ := by
    rcases mem_or_mem_erase (a := r.e₃) he with rfl | he'
    · rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at ho <;> rcases ho with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
    · exact he'
  have hne := r.cut_not_xy hwf he'
  have hw'x : w' ≠ x := by rcases (edge_ends ho).2 with h | h <;> omega
  have hw'y : w' ≠ y := by rcases (edge_ends ho).2 with h | h <;> omega
  have hbx : b ≠ x := by
    rintro rfl
    rw [address?_of_cut_atom hwf (r.isAtom_x) (hasUndirectedEdge_of_mem r.mem₃ r.or₃)] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    exact hw'x hb.1.symm
  have hby : b ≠ y := by
    rintro rfl
    rw [address?_of_cut_atom hwf (r.isAtom_y)
      (hasUndirectedEdge_comm.trans (hasUndirectedEdge_of_mem r.mem₃ r.or₃))] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    exact hw'y hb.1.symm
  have qa := r.isAtom_reduceAxiom_of (isAtom_of_address ha) hx hy
  have qb := r.isAtom_reduceAxiom_of (isAtom_of_address hb) hbx hby
  refine ⟨hbx, hby, cutLinked_iff.mpr ⟨w, w', π, ?_, ?_, ?_⟩⟩
  · rw [address?_reduceAxiom qa (isAtom_of_address ha), ha]
  · rw [address?_reduceAxiom qb (isAtom_of_address hb), hb]
  · rw [r.cuts_eq]
    exact hasUndirectedEdge_of_mem he' ho

include hwf r hCircle in
/-- **A step of the reduct is one or two steps of `p`**: `a ↦ v` lifts to `a ↦ x ↦ v`, and
`a ↦ u` to `a ↦ y ↦ u`. -/
theorem AxiomCutRedex.transGen_of_reduceAxiom {a c : Fin n}
    (h : (p.reduceAxiom x u y v).CutAxStep a c) : Relation.TransGen p.CutAxStep a c := by
  obtain ⟨b, hb, hbc⟩ := h
  have hb' := r.cutLinked_of_reduceAxiom hwf hCircle hb
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp hbc
  rw [r.axioms_eq] at he
  rcases List.mem_append.mp he with he | he
  · exact .single ⟨b, hb', hasUndirectedEdge_of_mem
      (List.mem_of_mem_erase (List.mem_of_mem_erase he)) ho⟩
  · rw [List.mem_singleton] at he
    subst he
    rcases ho with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h₁, h₂⟩ := h <;>
      subst h₁ <;> subst h₂
    · exact .tail (.single ⟨_, hb', r.axiom_u_x⟩) ⟨y, r.cutLinked_x_y hwf,
        hasUndirectedEdge_of_mem (List.mem_of_mem_erase r.mem₂) r.or₂⟩
    · exact .tail (.single ⟨_, hb', r.axiom_v_y⟩) ⟨x, r.cutLinked_y_x hwf,
        hasUndirectedEdge_of_mem r.mem₁ r.or₁⟩

include hwf r hCircle in
/-- **A step of `p` from an atom other than `x` and `y` is one of the reduct**, contracted
through `x` or `y`. -/
theorem AxiomCutRedex.cutAxStep_reduceAxiom {a c : Fin n} (h : p.CutAxStep a c) (hx : a ≠ x)
    (hy : a ≠ y) :
    (c ≠ x → c ≠ y → (p.reduceAxiom x u y v).CutAxStep a c) ∧
      (c = x → (p.reduceAxiom x u y v).CutAxStep a v) ∧
      (c = y → (p.reduceAxiom x u y v).CutAxStep a u) := by
  obtain ⟨b, hb, hbc⟩ := h
  obtain ⟨hbx, hby, hq⟩ := r.cutLinked_reduceAxiom hwf hCircle hb hx hy
  have huv : hasUndirectedEdge (p.reduceAxiom x u y v).axioms u v = true := by
    rw [r.axioms_eq]
    exact hasUndirectedEdge_of_mem (List.mem_append_right _ (List.mem_singleton_self _)) (.inl rfl)
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp hbc
  refine ⟨fun hcx hcy => ⟨b, hq, ?_⟩, fun hcx => ⟨b, hq, ?_⟩, fun hcy => ⟨b, hq, ?_⟩⟩
  · rw [r.axioms_eq]
    refine hasUndirectedEdge_of_mem (List.mem_append_left _ ?_) ho
    have h₁ : e ≠ r.e₁ := by
      rintro rfl
      rcases end_cases ho (edge_ends r.or₁).1 with h | h
      · exact hbx h.symm
      · exact hcx h.symm
    have h₂ : e ≠ r.e₂ := by
      rintro rfl
      rcases end_cases ho (edge_ends r.or₂).1 with h | h
      · exact hby h.symm
      · exact hcy h.symm
    exact (List.mem_erase_of_ne h₂).mpr ((List.mem_erase_of_ne h₁).mpr he)
  · subst hcx
    have : b = u := r.axiom_x hwf (hasUndirectedEdge_comm.trans hbc)
    subst this
    exact huv
  · subst hcy
    have : b = v := r.axiom_y hwf hCircle (hasUndirectedEdge_comm.trans hbc)
    subst this
    exact hasUndirectedEdge_comm.trans huv

end AxiomCut

/-! ## The ⊗/⅋ step -/

section TensorPar

variable {p : ProofStructure n} {t s : BinaryLink n}
  (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hs : s ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal s.principal = true)

/-- The cuts of the ⊗/⅋ reduct: the redex's erased, the two new ones appended. -/
theorem cuts_reduceTensorPar : (p.reduceTensorPar t s).cuts =
    p.cuts.erase (p.redexCut t s) ++ [(t.left, s.left), (t.right, s.right)] := by
  show eraseUndirectedEdge p.cuts t.principal s.principal ++ _ = _
  rw [eraseUndirectedEdge_eq_erase]

include hwf ht hs hcut in
/-- **A link of `p` is one of the ⊗/⅋ reduct**: the addresses move with the redex's cut. -/
theorem cutLinked_reduceTensorPar {a b : Fin n} (h : p.cutLinked a b = true) :
    (p.reduceTensorPar t s).cutLinked a b = true := by
  obtain ⟨w, w', π, ha, hb, hc⟩ := cutLinked_iff.mp h
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp hc
  have hne := tensor_principal_ne_par_principal hwf ht hs
  rcases mem_or_mem_erase (a := p.redexCut t s) he with rfl | he'
  · have key : ∀ {a b : Fin n} {π : List Branch}, p.address? a = some (t.principal, π) →
        p.address? b = some (s.principal, π) →
        (p.reduceTensorPar t s).cutLinked a b = true ∧
          (p.reduceTensorPar t s).cutLinked b a = true := by
      intro a b π ha hb
      rcases address?_reduceTensorPar hwf ht hs hcut ha with
        ⟨-, β, ρ, rfl, ha'⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · rcases address?_reduceTensorPar hwf ht hs hcut hb with
          ⟨h2, -⟩ | ⟨-, β', ρ', h2, hb'⟩ | ⟨-, h2, -⟩
        · exact absurd h2.symm hne
        · simp only [List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have hmem : hasUndirectedEdge (p.reduceTensorPar t s).cuts (t.premise β)
              (s.premise β) = true := by
            rw [cuts_reduceTensorPar]
            cases β
            · exact hasUndirectedEdge_of_mem (List.mem_append_right _ (by simp [BinaryLink.premise])) (.inl rfl)
            · exact hasUndirectedEdge_of_mem (List.mem_append_right _ (by simp [BinaryLink.premise]))
                (.inl rfl)
          exact ⟨cutLinked_iff.mpr ⟨_, _, _, ha', hb', hmem⟩,
            cutLinked_iff.mpr ⟨_, _, _, hb', ha', hasUndirectedEdge_comm.trans hmem⟩⟩
        · exact absurd rfl h2
      · exact absurd h1 hne
      · exact absurd rfl h1
    rcases redexCut_cases p t s with h3 | h3 <;> rw [h3] at ho <;> rcases ho with h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;> subst h1 <;> subst h2 <;>
      first | exact (key ha hb).1 | exact (key hb ha).2
  · have hnot : ∀ z, (z = t.principal ∨ z = s.principal) → (e.1 = z ∨ e.2 = z) → False := by
      intro z hz hez
      rcases hz with rfl | rfl
      · exact not_mem_erase_redexCut hwf hcut he' (mem_redexCut_left p t s) hez
      · exact not_mem_erase_redexCut hwf hcut he' (mem_redexCut_right p t s) hez
    have fwd : ∀ {a w : Fin n} {π : List Branch}, p.address? a = some (w, π) →
        (e.1 = w ∨ e.2 = w) → (p.reduceTensorPar t s).address? a = some (w, π) := by
      intro a w π ha hw
      rcases address?_reduceTensorPar hwf ht hs hcut ha with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h'⟩
      · exact (hnot w (.inl h1) hw).elim
      · exact (hnot w (.inr h1) hw).elim
      · exact h'
    refine cutLinked_iff.mpr ⟨w, w', π, fwd ha (edge_ends ho).1, fwd hb (edge_ends ho).2, ?_⟩
    rw [cuts_reduceTensorPar]
    exact hasUndirectedEdge_of_mem (List.mem_append_left _ he') ho

include hwf ht hs hcut in
/-- **Addresses of the ⊗/⅋ reduct, read back in `p`**, when every atom of `p` has one. -/
theorem address?_of_reduceTensorPar
    (hAddr : ∀ a, p.IsAtom a = true → (p.address? a).isSome) {a z : Fin n} {ρ : List Branch}
    (h : (p.reduceTensorPar t s).address? a = some (z, ρ)) :
    (∃ β, z = t.premise β ∧ p.address? a = some (t.principal, β :: ρ)) ∨
      (∃ β, z = s.premise β ∧ p.address? a = some (s.principal, β :: ρ)) ∨
      p.address? a = some (z, ρ) := by
  have hat : p.IsAtom a = true := isAtom_of_address (p := p.reduceTensorPar t s) h
  obtain ⟨⟨w, π⟩, hp⟩ := Option.isSome_iff_exists.mp (hAddr a hat)
  rcases address?_reduceTensorPar hwf ht hs hcut hp with
    ⟨rfl, β, ρ', rfl, hq⟩ | ⟨rfl, β, ρ', rfl, hq⟩ | ⟨-, -, hq⟩ <;>
    rw [hq] at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact .inl ⟨β, rfl, hp⟩
  · exact .inr (.inl ⟨β, rfl, hp⟩)
  · exact .inr (.inr hp)

include hwf ht hs hcut in
/-- **A link of the ⊗/⅋ reduct is one of `p`**, when every atom of `p` has an address. -/
theorem cutLinked_of_reduceTensorPar
    (hAddr : ∀ a, p.IsAtom a = true → (p.address? a).isSome) {a b : Fin n}
    (h : (p.reduceTensorPar t s).cutLinked a b = true) : p.cutLinked a b = true := by
  obtain ⟨z, z', ρ, ha, hb, hc⟩ := cutLinked_iff.mp h
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp hc
  rw [cuts_reduceTensorPar] at he
  have back : ∀ {a z : Fin n} {ρ : List Branch},
      (p.reduceTensorPar t s).address? a = some (z, ρ) → (∃ e ∈ p.cuts, e.1 = z ∨ e.2 = z) →
      p.address? a = some (z, ρ) := by
    intro a z ρ h ⟨e, he, hz⟩
    have hroot := parent?_eq_none_of_mem_cuts hwf he hz
    rcases address?_of_reduceTensorPar hwf ht hs hcut hAddr h with
      ⟨β, rfl, -⟩ | ⟨β, rfl, -⟩ | h'
    · rw [parent?_premise hwf (tensor_mem_links ht) β] at hroot
      cases hroot
    · rw [parent?_premise hwf (par_mem_links hs) β] at hroot
      cases hroot
    · exact h'
  have tback : ∀ {a : Fin n} {β : Branch} {ρ : List Branch},
      (p.reduceTensorPar t s).address? a = some (t.premise β, ρ) →
      p.address? a = some (t.principal, β :: ρ) := by
    intro a β ρ h
    rcases address?_of_reduceTensorPar hwf ht hs hcut hAddr h with
      ⟨β', h1, h'⟩ | ⟨β', h1, -⟩ | h'
    · rw [tensor_premise_inj hwf ht h1]
      exact h'
    · exact absurd h1 (tensor_premise_ne_par_premise hwf ht hs β β')
    · have := parent?_of_address h'
      rw [parent?_premise hwf (tensor_mem_links ht) β] at this
      cases this
  have sback : ∀ {a : Fin n} {β : Branch} {ρ : List Branch},
      (p.reduceTensorPar t s).address? a = some (s.premise β, ρ) →
      p.address? a = some (s.principal, β :: ρ) := by
    intro a β ρ h
    rcases address?_of_reduceTensorPar hwf ht hs hcut hAddr h with
      ⟨β', h1, -⟩ | ⟨β', h1, h'⟩ | h'
    · exact absurd h1.symm (tensor_premise_ne_par_premise hwf ht hs β' β)
    · rw [par_premise_inj hwf hs h1]
      exact h'
    · have := parent?_of_address h'
      rw [parent?_premise hwf (par_mem_links hs) β] at this
      cases this
  have hcut' := hasUndirectedEdge_comm.trans hcut
  rcases List.mem_append.mp he with he | he
  · have he₀ := List.mem_of_mem_erase he
    exact cutLinked_iff.mpr ⟨z, z', ρ, back ha ⟨e, he₀, (edge_ends ho).1⟩,
      back hb ⟨e, he₀, (edge_ends ho).2⟩, hasUndirectedEdge_of_mem he₀ ho⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases ho with h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨h1, h2⟩ := h <;> subst h1 <;> subst h2
    · exact cutLinked_iff.mpr ⟨_, _, _, tback (β := .left) ha, sback (β := .left) hb, hcut⟩
    · exact cutLinked_iff.mpr ⟨_, _, _, sback (β := .left) ha, tback (β := .left) hb, hcut'⟩
    · exact cutLinked_iff.mpr ⟨_, _, _, tback (β := .right) ha, sback (β := .right) hb, hcut⟩
    · exact cutLinked_iff.mpr ⟨_, _, _, sback (β := .right) ha, tback (β := .right) hb, hcut'⟩

end TensorPar

/-! ## Steps keep and reflect `CutAcyclic` -/

theorem transGen_exists_head {α : Type} {r : α → α → Prop} {a c : α}
    (h : Relation.TransGen r a c) : ∃ b, r a b ∧ (b = c ∨ Relation.TransGen r b c) := by
  induction h with
  | single h => exact ⟨_, h, .inl rfl⟩
  | tail _ hbc ih =>
      obtain ⟨b', h1, h2⟩ := ih
      refine ⟨b', h1, .inr ?_⟩
      rcases h2 with rfl | h2
      · exact .single hbc
      · exact h2.tail hbc

/-- In a well-typed structure every atom has an address. -/
theorem address?_isSome_of_isAtom {p : ProofStructure n} (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {a : Fin n}
    (ha : p.IsAtom a = true) : (p.address? a).isSome := by
  obtain ⟨e, he, hea⟩ := (isAtom_iff p a).mp ha
  exact address?_isSome_of_wellTyped hwf hty (mem_live_of_mem_axioms hwf he hea) ha

/-- **A step of the reduct is one or more steps of `p`**, for a well-typed `p`. -/
theorem CutStep.transGen_of_cutAxStep {p q : ProofStructure n} (h : CutStep p q)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {a c : Fin n}
    (hq : q.CutAxStep a c) : Relation.TransGen p.CutAxStep a c := by
  cases h with
  | axiomCut x u y v hwf hLeft hRight hCut hCircle =>
      obtain ⟨r⟩ := AxiomCutRedex.exists hwf hLeft hRight hCut hCircle
      exact r.transGen_of_reduceAxiom hwf hCircle hq
  | tensorPar t s hwf ht hs hcut =>
      obtain ⟨b, hb, hbc⟩ := hq
      exact .single ⟨b, cutLinked_of_reduceTensorPar hwf ht hs hcut
        (fun _ ha => address?_isSome_of_isAtom hwf hty ha) hb, hbc⟩

theorem CutStep.transGen_of_transGen {p q : ProofStructure n} (h : CutStep p q)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {a c : Fin n}
    (hq : Relation.TransGen q.CutAxStep a c) : Relation.TransGen p.CutAxStep a c := by
  induction hq with
  | single h' => exact h.transGen_of_cutAxStep hty h'
  | tail _ h' ih => exact ih.trans (h.transGen_of_cutAxStep hty h')

/-- **Cut steps keep `CutAcyclic`**, on well-typed structures: a periodic point of the reduct
is one of `p`. -/
theorem CutStep.cutAcyclic {p q : ProofStructure n} (h : CutStep p q) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) (hA : p.CutAcyclic) : q.CutAcyclic :=
  fun a ha => hA a (h.transGen_of_transGen hty ha)

/-- **Cut steps reflect `CutAcyclic`**, with no typing: a periodic point of `p` gives one of the
reduct. The ⊗/⅋ step keeps every step of the relation; the ax/cut step contracts the steps
through the cut's ends, and a cycle through them also passes elsewhere. -/
theorem CutStep.cutAcyclic_of_reduct {p q : ProofStructure n} (h : CutStep p q)
    (hA : q.CutAcyclic) : p.CutAcyclic := by
  cases h with
  | tensorPar t s hwf ht hs hcut =>
      have lift : ∀ {a c : Fin n}, Relation.TransGen p.CutAxStep a c →
          Relation.TransGen (p.reduceTensorPar t s).CutAxStep a c := by
        intro a c hac
        have step : ∀ {a c : Fin n}, p.CutAxStep a c → (p.reduceTensorPar t s).CutAxStep a c :=
          fun ⟨b, hb, hbc⟩ => ⟨b, cutLinked_reduceTensorPar hwf ht hs hcut hb, hbc⟩
        induction hac with
        | single h' => exact .single (step h')
        | tail _ h' ih => exact .tail ih (step h')
      exact fun a ha => hA a (lift ha)
  | axiomCut x u y v hwf hLeft hRight hCut hCircle =>
      obtain ⟨r⟩ := AxiomCutRedex.exists hwf hLeft hRight hCut hCircle
      have gen : ∀ {a c : Fin n}, a ≠ x → a ≠ y → Relation.TransGen p.CutAxStep a c →
          (c ≠ x → c ≠ y → Relation.TransGen (p.reduceAxiom x u y v).CutAxStep a c) ∧
            (c = x → Relation.TransGen (p.reduceAxiom x u y v).CutAxStep a v) ∧
            (c = y → Relation.TransGen (p.reduceAxiom x u y v).CutAxStep a u) := by
        intro a c hx hy hac
        induction hac with
        | single h' =>
            obtain ⟨h1, h2, h3⟩ := r.cutAxStep_reduceAxiom hwf hCircle h' hx hy
            exact ⟨fun c1 c2 => .single (h1 c1 c2), fun e => .single (h2 e),
              fun e => .single (h3 e)⟩
        | @tail b c _ hbc ih =>
            obtain ⟨i1, i2, i3⟩ := ih
            by_cases hbx : b = x
            · rw [hbx] at hbc
              have hcv : c = v := r.cutAxStep_x hwf hCircle hbc
              subst hcv
              exact ⟨fun _ _ => i2 hbx, fun hc => absurd hc (r.v_ne_x hwf),
                fun hc => absurd hc (r.v_ne_y hwf)⟩
            by_cases hby : b = y
            · rw [hby] at hbc
              have hcu : c = u := r.cutAxStep_y hwf hbc
              subst hcu
              exact ⟨fun _ _ => i3 hby, fun hc => absurd hc (r.u_ne_x hwf),
                fun hc => absurd hc hCircle⟩
            have tb := i1 hbx hby
            obtain ⟨j1, j2, j3⟩ := r.cutAxStep_reduceAxiom hwf hCircle hbc hbx hby
            exact ⟨fun c1 c2 => tb.tail (j1 c1 c2), fun e => tb.tail (j2 e),
              fun e => tb.tail (j3 e)⟩
      intro a ha
      by_cases hax : a = x
      · rw [hax] at ha
        obtain ⟨b, hb, hrest⟩ := transGen_exists_head ha
        have hbv : b = v := r.cutAxStep_x hwf hCircle hb
        subst hbv
        rcases hrest with h' | h'
        · exact r.v_ne_x hwf h'
        · exact hA _ ((gen (r.v_ne_x hwf) (r.v_ne_y hwf) (h'.tail hb)).1
            (r.v_ne_x hwf) (r.v_ne_y hwf))
      by_cases hay : a = y
      · rw [hay] at ha
        obtain ⟨b, hb, hrest⟩ := transGen_exists_head ha
        have hbu : b = u := r.cutAxStep_y hwf hb
        subst hbu
        rcases hrest with h' | h'
        · exact hCircle h'
        · exact hA _ ((gen (r.u_ne_x hwf) hCircle (h'.tail hb)).1 (r.u_ne_x hwf) hCircle)
      exact hA a ((gen hax hay ha).1 hax hay)

/-! ## Termination and progress -/

/-- An end of a cut is live, for a well-formed structure. -/
theorem cut_end_live {p : ProofStructure n} (hwf : p.WellFormed = true) {x y : Fin n}
    (h : hasUndirectedEdge p.cuts x y = true) : x ∈ p.live := by
  obtain ⟨-, -, -, hcut, -⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨e, he, ho⟩ := hasUndirectedEdge_iff.mp h
  rcases ho with rfl | rfl
  · exact (hcut _ he).1
  · exact (hcut _ he).2.1

theorem length_erase_erase_lt {l : List (Fin n)} {x y : Fin n} (hx : x ∈ l) :
    ((l.erase x).erase y).length < l.length := by
  have h1 : (l.erase x).length = l.length - 1 := List.length_erase_of_mem hx
  have h2 : ((l.erase x).erase y).length ≤ (l.erase x).length := List.length_erase_le
  have h3 : 0 < l.length := List.length_pos_of_mem hx
  omega

/-- **Termination**: every cut step shortens the list of live positions. -/
theorem CutStep.live_length_lt {p q : ProofStructure n} (h : CutStep p q) :
    q.live.length < p.live.length := by
  cases h with
  | axiomCut x u y v hwf _ _ hCut _ => exact length_erase_erase_lt (cut_end_live hwf hCut)
  | tensorPar t s hwf _ _ hCut => exact length_erase_erase_lt (cut_end_live hwf hCut)

/-- **Every structure reduces to an irreducible one**, with no hypothesis. -/
theorem exists_irreducible_reduct (p : ProofStructure n) :
    ∃ q, CutStep.Reduces p q ∧ ∀ r, ¬ CutStep q r := by
  by_cases h : ∃ r, CutStep p r
  · obtain ⟨r, hr⟩ := h
    have := hr.live_length_lt
    obtain ⟨q, hq, hirr⟩ := exists_irreducible_reduct r
    exact ⟨q, .head hr hq, hirr⟩
  · exact ⟨p, .refl p, fun r hr => h ⟨r, hr⟩⟩
termination_by p.live.length

/-- **Progress**: a well-formed structure with a cut and no vicious circle has a step. Def 4.1
allows only par/tensor and atom/atom cuts. -/
theorem exists_step_of_cut {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hnv : p.NoViciousCircle) {e : Edge n} (he : e ∈ p.cuts) : ∃ q, CutStep p q := by
  obtain ⟨-, -, -, hcut, -⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨-, -, hk⟩ := hcut e he
  rcases hk with ⟨hp, ht⟩ | ⟨ht, hp⟩ | ⟨ha, hb⟩
  · obtain ⟨q, hq, hq'⟩ := (isParConclusion_iff p _).mp hp
    obtain ⟨t, ht, ht'⟩ := (isTensorConclusion_iff p _).mp ht
    refine ⟨_, .tensorPar p t q hwf ht hq (hasUndirectedEdge_of_mem he (.inr ?_))⟩
    rw [ht', hq']
  · obtain ⟨q, hq, hq'⟩ := (isParConclusion_iff p _).mp hp
    obtain ⟨t, ht, ht'⟩ := (isTensorConclusion_iff p _).mp ht
    refine ⟨_, .tensorPar p t q hwf ht hq (hasUndirectedEdge_of_mem he (.inl ?_))⟩
    rw [ht', hq']
  · obtain ⟨a, ha, hae⟩ := (isAtom_iff p _).mp ha
    obtain ⟨b, hb, hbe⟩ := (isAtom_iff p _).mp hb
    have hA : ∃ u, hasUndirectedEdge p.axioms e.1 u = true := by
      rcases hae with h | h
      · exact ⟨a.2, hasUndirectedEdge_of_mem ha (.inl (by rw [← h]))⟩
      · exact ⟨a.1, hasUndirectedEdge_of_mem ha (.inr (by rw [← h]))⟩
    have hB : ∃ v, hasUndirectedEdge p.axioms e.2 v = true := by
      rcases hbe with h | h
      · exact ⟨b.2, hasUndirectedEdge_of_mem hb (.inl (by rw [← h]))⟩
      · exact ⟨b.1, hasUndirectedEdge_of_mem hb (.inr (by rw [← h]))⟩
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ := hB
    have hc : hasUndirectedEdge p.cuts e.1 e.2 = true := hasUndirectedEdge_of_mem he (.inl rfl)
    exact ⟨_, .axiomCut p e.1 u e.2 v hwf hu hv hc (hnv _ _ _ hu hc)⟩

/-- **Irreducible, well formed and with no vicious circle means cut-free.** -/
theorem cuts_nil_of_irreducible {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hnv : p.NoViciousCircle) (hirr : ∀ r, ¬ CutStep p r) : p.cuts = [] := by
  cases hc : p.cuts with
  | nil => rfl
  | cons e es =>
      obtain ⟨q, hq⟩ := exists_step_of_cut hwf hnv (e := e) (by rw [hc]; exact .head _)
      exact absurd hq (hirr q)

/-- An invariant of steps is kept along a reduction. -/
theorem CutStep.Reduces.invariant {I : ProofStructure n → Prop}
    (hpres : ∀ p q, I p → CutStep p q → I q) {p q : ProofStructure n}
    (h : CutStep.Reduces p q) (hp : I p) : I q := by
  induction h with
  | refl => exact hp
  | head hs _ ih => exact ih (hpres _ _ hp hs)

/-- **Reductions keep the conclusions**, in order. -/
theorem CutStep.Reduces.conclusions {p q : ProofStructure n} (h : CutStep.Reduces p q) :
    q.conclusions = p.conclusions := by
  induction h with
  | refl => rfl
  | head hs _ ih => exact ih.trans hs.conclusions

/-- **A cut-free normal form under any invariant** that steps keep and that gives
well-formedness and no vicious circle. -/
theorem exists_cutFree_of_invariant {I : ProofStructure n → Prop}
    (hpres : ∀ p q, I p → CutStep p q → I q)
    (hgood : ∀ p, I p → p.WellFormed = true ∧ p.NoViciousCircle)
    {p : ProofStructure n} (hp : I p) :
    ∃ S, CutStep.Reduces p S ∧ S.cuts = [] ∧ I S := by
  obtain ⟨S, hS, hirr⟩ := exists_irreducible_reduct p
  have hI := hS.invariant hpres hp
  obtain ⟨hwf, hnv⟩ := hgood S hI
  exact ⟨S, hS, cuts_nil_of_irreducible hwf hnv hirr, hI⟩

/-! ## Normal forms -/

/-- **Cut elimination reaches a cut-free normal form** (#58, C3): a well-formed, well-typed
(atomic axioms) structure whose atom/cut graph is acyclic reduces to a cut-free structure, which
is well formed, keeps the typing and keeps the conclusions in order. A reconstruction: ES2022
presupposes the normal form of a proof-net (Thm 4.19); correctness is not assumed here.
`CorrectMIX ⇒ CutAcyclic` is `cutAcyclic_of_correctMIX` (`ProofStructureCorrectReduction`). -/
theorem exists_cutFree {R : ProofStructure n} (hwf : R.WellFormed = true)
    {label : Fin n → Formula} (hty : R.WellTyped label = true) (hA : R.CutAcyclic) :
    ∃ S, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.WellFormed = true ∧
      S.WellTyped label = true ∧ S.conclusions = R.conclusions := by
  obtain ⟨S, hRS, hS, hwfS, htyS, -⟩ := exists_cutFree_of_invariant
    (I := fun p => p.WellFormed = true ∧ p.WellTyped label = true ∧ p.CutAcyclic)
    (fun _ _ ⟨_, ht, hA⟩ hs => ⟨hs.wellFormed ht, hs.wellTyped ht, hs.cutAcyclic ht hA⟩)
    (fun _ ⟨hw, _, hA⟩ => ⟨hw, noViciousCircle_of_cutAcyclic hw hA⟩) ⟨hwf, hty, hA⟩
  exact ⟨S, hRS, hS, hwfS, htyS, hRS.conclusions⟩

/-- Reductions reflect `CutAcyclic`. -/
theorem CutStep.Reduces.cutAcyclic_of_reduct {p q : ProofStructure n}
    (h : CutStep.Reduces p q) (hq : q.CutAcyclic) : p.CutAcyclic := by
  induction h with
  | refl => exact hq
  | head hs _ ih => exact hs.cutAcyclic_of_reduct (ih hq)

/-- **Without `CutAcyclic`, no reduct is cut-free**, with no hypothesis at all: a periodic
point survives every step, and a cut-free structure has none. ES2022 Example 4.21 is such a
structure (`CutNormalFormExamples`, `Calibration`). -/
theorem cuts_ne_nil_of_not_cutAcyclic {R S : ProofStructure n} (hA : ¬ R.CutAcyclic)
    (h : CutStep.Reduces R S) : S.cuts ≠ [] :=
  fun hS => hA (h.cutAcyclic_of_reduct (cutAcyclic_of_cuts_nil hS))

/-- **On well-formed, well-typed structures, `CutAcyclic` is having a cut-free reduct.** -/
theorem cutAcyclic_iff_exists_cutFree {R : ProofStructure n} (hwf : R.WellFormed = true)
    {label : Fin n → Formula} (hty : R.WellTyped label = true) :
    R.CutAcyclic ↔ ∃ S, CutStep.Reduces R S ∧ S.cuts = [] := by
  constructor
  · intro hA
    obtain ⟨S, hRS, hS, -⟩ := exists_cutFree hwf hty hA
    exact ⟨S, hRS, hS⟩
  · rintro ⟨S, hRS, hS⟩
    exact hRS.cutAcyclic_of_reduct (cutAcyclic_of_cuts_nil hS)

/-! ## ES2022 Thm 4.19 with no supplied reduction -/

section Execution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.19, `Ex(Φ^comp_R) = Φ^ax_S`, with the normal form constructed**, as sets of
entries, for the library's ray-injective execution under `hMGU`: for a well-formed, well-typed
(atomic axioms) `CutAcyclic` structure `R`, the computational content of `R` (Def 4.17) is
constructed, `R` reduces to a cut-free `S` with the same typing and conclusions, and the entries
of the execution of `R`'s content for `{±c}` are the stars of `S`'s vehicle `+c.Φ^ax_S`.
ES2022 assumes an MLL+MIX proof-net; here the hypothesis is `CutAcyclic`, which correctness
gives on well-typed structures (`executionEntries_cutElimination_of_correctMIX`). Thesis §67.10 states the result with `≃_S`; counting
classes is not claimed. -/
theorem executionEntries_cutElimination_of_cutAcyclic {R : ProofStructure n}
    (hwf : R.WellFormed = true) {label : Fin n → Formula} (hty : R.WellTyped label = true)
    (hA : R.CutAcyclic) :
    ∃ ΦR S V, R.computationalContent? = some ΦR ∧ CutStep.Reduces R S ∧ S.cuts = [] ∧
      S.WellTyped label = true ∧ S.conclusions = R.conclusions ∧ S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries := by
  obtain ⟨ΦR, hΦ⟩ := Option.isSome_iff_exists.mp (computationalContent?_isSome_of_wellTyped hwf hty)
  obtain ⟨S, hRS, hS, -, htyS, hc⟩ := exists_cutFree hwf hty hA
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ hRS hS
  exact ⟨ΦR, S, V, hΦ, hRS, hS, htyS, hc, hV, e⟩

include hMGU in
/-- **Normal forms agree semantically**, as sets of entries, with no confluence: two cut-free
reducts of a structure with constructed content have vehicles with the same entries. -/
theorem vehicle_starEntries_unique {R S S' : ProofStructure n} {ΦR : RawConstellation signature}
    (hΦ : R.computationalContent? = some ΦR) (h : CutStep.Reduces R S)
    (h' : CutStep.Reduces R S') (hS : S.cuts = []) (hS' : S'.cuts = [])
    {V V' : RawConstellation signature} (hV : S.vehicle? = some V) (hV' : S'.vehicle? = some V') :
    V.starEntries = V'.starEntries := by
  obtain ⟨W, hW, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ h hS
  obtain ⟨W', hW', e'⟩ := executionEntries_cutElimination_vehicle hMGU hΦ h' hS'
  rw [hV] at hW
  rw [hV'] at hW'
  cases hW
  cases hW'
  exact e.symm.trans e'

include hMGU in
/-- **The normal form's vehicle is unique on sets of entries**, for a well-formed, well-typed
structure: any two cut-free reducts have vehicles, and their entries agree. -/
theorem normalForm_starEntries_unique {R S S' : ProofStructure n} (hwf : R.WellFormed = true)
    {label : Fin n → Formula} (hty : R.WellTyped label = true) (h : CutStep.Reduces R S)
    (h' : CutStep.Reduces R S') (hS : S.cuts = []) (hS' : S'.cuts = []) :
    ∃ V V', S.vehicle? = some V ∧ S'.vehicle? = some V' ∧ V.starEntries = V'.starEntries := by
  obtain ⟨ΦR, hΦ⟩ := Option.isSome_iff_exists.mp (computationalContent?_isSome_of_wellTyped hwf hty)
  obtain ⟨V, hV, -⟩ := executionEntries_cutElimination_vehicle hMGU hΦ h hS
  obtain ⟨V', hV', -⟩ := executionEntries_cutElimination_vehicle hMGU hΦ h' hS'
  exact ⟨V, V', hV, hV', vehicle_starEntries_unique hMGU hΦ h h' hS hS' hV hV'⟩

end Execution

end TranscendentalSyntax.MLL
