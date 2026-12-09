import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Interactions.Variants

/-!
# Executions do not depend on how a programme is presented

A programme is a family of clauses, and the same clauses can be presented by different index
types, in a different order, with the items of each clause permuted and its variables renamed.
This module proves that such presentations have the same execution.

* **Reindexing.** If `e : ι → ι'` has an inverse and `Q (e i) = P i`, relabelling the instances
  of an interaction by `e` carries the accepted interactions over `P` to those over `Q`,
  preserves isomorphism, and preserves resolvents exactly (`Interaction.reindex`,
  `Correspondence.reindex`).
* **Variants of clauses.** If `Q i` is a variant of `P i` for every `i` (`Clause.Variant`: each is,
  up to the order of its items, an instance of the other), then `Q i` is `P i` with its items
  permuted and its variables renamed (`Clause.Variant.renaming`, by a size argument: a clause
  instantiated to a permutation of itself is renamed). Moving each link to the permuted
  positions carries the accepted interactions over `P` to those over `Q`, and preserves
  resolvents up to variants (`Correspondence.ofRenaming`).
* **Correspondences.** Both constructions are `Correspondence`s: maps of interactions in both
  directions that preserve acceptance and isomorphism, are inverse up to isomorphism and preserve
  resolvents up to variants. A correspondence gives mutually inverse maps between the executions
  (`Correspondence.execution`, `Correspondence.executionInv`), and carries the observations
  `Execution.FiniteClasses` and `Execution.OneClass` across.

The purpose is to replace a first-stage execution, inside a staged programme, by an explicit list
of clauses.

Sources: an execution is a collection of classes of interactions, each with its resolvent (ES2022,
Definition 2.27; the paper's Definition 2.8). That a constellation is a multiset of stars, each up
to renaming, is ES2022's convention (Section 2.1); this module proves that the execution respects
it. No source states these results.
-/

namespace TranscendentalSyntax

universe u u' u'' v

namespace Interaction

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {Symbol : Type v}

/-! ## Facts about interactions used below -/

theorem item_eq_bind (P : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) :
    δ.item P o = δ.instances[o.inst]?.bind fun i => (P i)[o.pos]? := rfl

theorem mem_endpoints {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.endpoints ↔ ∃ l ∈ δ.links, l.1 = o ∨ l.2 = o := by
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨l, hl, h | h⟩
    · exact ⟨l, hl, Or.inl h.symm⟩
    · exact ⟨l, hl, Or.inr h.symm⟩
  · rintro ⟨l, hl, h | h⟩
    · exact ⟨l, hl, Or.inl h.symm⟩
    · exact ⟨l, hl, Or.inr h.symm⟩

theorem mem_occurrences {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.occurrences P ↔ ∃ x, δ.item P o = some x := by
  obtain ⟨n, k⟩ := o
  simp only [occurrences, List.mem_flatMap, List.mem_range, item_eq_bind]
  constructor
  · rintro ⟨m, hm, h⟩
    cases hi : δ.instances[m]? with
    | none => simp [hi] at h
    | some i =>
      simp only [hi, List.mem_map, List.mem_range, Occurrence.mk.injEq] at h
      obtain ⟨k', hk', rfl, rfl⟩ := h
      simp [hi, hk']
  · rintro ⟨x, hx⟩
    cases hi : δ.instances[n]? with
    | none => simp [hi] at hx
    | some i =>
      simp only [hi, Option.bind_some] at hx
      have hk : k < (P i).length := by
        rcases Nat.lt_or_ge k (P i).length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hx
      have hn : n < δ.instances.length := by
        rcases Nat.lt_or_ge n δ.instances.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hi
      exact ⟨n, hn, by simp [hi, hk]⟩

theorem nodup_occurrences (P : ι → Clause Symbol) (δ : Interaction ι) :
    (δ.occurrences P).Nodup := by
  unfold occurrences
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, ?_⟩
  · cases δ.instances[n]? with
    | none => exact List.Pairwise.nil
    | some i =>
      simp only
      rw [List.pairwise_map]
      exact (List.nodup_range).imp fun h e => h (by cases e; rfl)
  · refine (List.nodup_range).imp ?_
    intro n m hnm x hx y hy hxy
    subst hxy
    cases hn : δ.instances[n]? with
    | none => simp [hn] at hx
    | some i =>
      cases hm : δ.instances[m]? with
      | none => simp [hm] at hy
      | some j =>
        simp only [hn, List.mem_map, List.mem_range] at hx
        simp only [hm, List.mem_map, List.mem_range] at hy
        obtain ⟨k, -, rfl⟩ := hx
        obtain ⟨k', -, hk'⟩ := hy
        cases hk'
        exact hnm rfl

theorem mem_unlinked {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.unlinked P ↔ (∃ x, δ.item P o = some x) ∧ o ∉ δ.endpoints := by
  simp [unlinked, List.mem_filter, mem_occurrences]

theorem nodup_unlinked (P : ι → Clause Symbol) (δ : Interaction ι) : (δ.unlinked P).Nodup :=
  (nodup_occurrences P δ).sublist List.filter_sublist

theorem reaches_iff_of_links {δ : Interaction ι} {δ' : Interaction ι'} (h : δ.links = δ'.links)
    {n m : Nat} :
    δ.Reaches n m ↔ δ'.Reaches n m := by
  constructor
  · intro hr
    induction hr with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih (by simpa [Adjacent, h] using ha)
  · intro hr
    induction hr with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih (by simpa [Adjacent, h] using ha)

/-- The principal unifier of a list of equations, computed by the certified unifier. -/
def solveEquations [DecidableEq Symbol] (eqs : List (FiniteUnification.Equation Symbol)) :
    Option (Nat → Term Symbol) :=
  match TotalExecutableUnifier.solve eqs with
  | .solved μ _ => some μ
  | .impossible _ => none

theorem unifier_eq_solveEquations [DecidableEq Symbol] (P : ι → Clause Symbol)
    (δ : Interaction ι) : δ.unifier P = solveEquations (δ.equations P) := by
  unfold unifier solveEquations
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [h]

/-- The unifier depends only on the equations. -/
theorem unifier_congr [DecidableEq Symbol] {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {δ : Interaction ι} {δ' : Interaction ι'} (h : δ.equations P = δ'.equations Q) :
    δ.unifier P = δ'.unifier Q := by
  rw [unifier_eq_solveEquations, unifier_eq_solveEquations, h]

/-! ## Reindexing -/

/-- Relabel the instances of an interaction by a map of indices; the links do not change. -/
def reindex (e : ι → ι') (δ : Interaction ι) : Interaction ι' where
  instances := δ.instances.map e
  links := δ.links

@[simp] theorem reindex_instances (e : ι → ι') (δ : Interaction ι) :
    (δ.reindex e).instances = δ.instances.map e := rfl

@[simp] theorem reindex_links (e : ι → ι') (δ : Interaction ι) :
    (δ.reindex e).links = δ.links := rfl

theorem reindex_reindex (e : ι → ι') (e' : ι' → ι'') (δ : Interaction ι) :
    (δ.reindex e).reindex e' = δ.reindex (e' ∘ e) := by
  simp [reindex, List.map_map]

theorem reindex_of_leftInverse {e : ι → ι'} {e' : ι' → ι} (h : ∀ i, e' (e i) = i)
    (δ : Interaction ι) : (δ.reindex e).reindex e' = δ := by
  have : e' ∘ e = id := funext h
  rw [reindex_reindex, this]
  cases δ
  simp [reindex]

section Reindex

variable {P : ι → Clause Symbol} {Q : ι' → Clause Symbol} {e : ι → ι'}

theorem item_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) (o : Occurrence) :
    (δ.reindex e).item Q o = δ.item P o := by
  simp only [item_eq_bind, reindex_instances, List.getElem?_map]
  cases δ.instances[o.inst]? <;> simp [he]

theorem literal_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) (o : Occurrence) :
    (δ.reindex e).literal Q o = δ.literal P o := by
  simp [literal, item_reindex he]

theorem occurrences_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).occurrences Q = δ.occurrences P := by
  simp only [occurrences, reindex_instances, List.length_map, List.getElem?_map]
  congr 1
  funext n
  cases δ.instances[n]? <;> simp [he]

theorem unlinked_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).unlinked Q = δ.unlinked P := by
  simp [unlinked, occurrences_reindex he, endpoints, reindex_links]

theorem equations_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).equations Q = δ.equations P := by
  simp [equations, argument, literal_reindex he]

theorem solvable_reindex_iff (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).Solvable Q ↔ δ.Solvable P := by
  simp [Solvable, equations_reindex he]

theorem unifier_reindex [DecidableEq Symbol] (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).unifier Q = δ.unifier P :=
  unifier_congr (equations_reindex he δ)

theorem resolvent_reindex [DecidableEq Symbol] (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).resolvent Q = δ.resolvent P := by
  rw [resolvent, resolvent, unifier_reindex he]
  simp [resolventWith, unlinked_reindex he, item_reindex he]

theorem admissible_reindex_iff (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop)
    (δ : Interaction ι) : (δ.reindex e).Admissible Q A ↔ δ.Admissible P A := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.disjoint, ?_⟩
    · intro hδ
      exact h.nonempty (by simp [hδ])
    · intro l hl
      simpa [literal_reindex he] using h.complementary l hl
    · intro n hn
      exact (reaches_iff_of_links (δ := δ.reindex e) (δ' := δ) rfl).1
        (h.connected n (by simpa using hn))
  · intro h
    refine ⟨?_, ?_, h.disjoint, ?_⟩
    · simpa using h.nonempty
    · intro l hl
      simpa [literal_reindex he] using h.complementary l hl
    · intro n hn
      exact (reaches_iff_of_links (δ := δ) (δ' := δ.reindex e) rfl).1
        (h.connected n (by simpa using hn))

theorem hasPartner_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (a : Literal Symbol) : HasPartner Q a ↔ HasPartner P a := by
  constructor
  · rintro ⟨i', k, b, hb, hab⟩
    obtain ⟨i, rfl⟩ := hs i'
    exact ⟨i, k, b, by rwa [← he i], hab⟩
  · rintro ⟨i, k, b, hb, hab⟩
    exact ⟨e i, k, b, by rwa [he i], hab⟩

theorem requires_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (A : Symbol → Prop) (c : Completion) (a : Literal Symbol) :
    c.Requires Q A a ↔ c.Requires P A a := by
  cases c <;> simp [Completion.Requires, hasPartner_reindex_iff he hs]

theorem complete_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (A : Symbol → Prop) (c : Completion) (δ : Interaction ι) :
    (δ.reindex e).Complete Q A c ↔ δ.Complete P A c := by
  simp only [Complete, literal_reindex he, requires_reindex_iff he hs]
  rfl

theorem accepted_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (A : Symbol → Prop) (c : Completion) (δ : Interaction ι) :
    (δ.reindex e).Accepted Q A c ↔ δ.Accepted P A c := by
  constructor
  · intro h
    exact ⟨(admissible_reindex_iff he A δ).1 h.admissible, (solvable_reindex_iff he δ).1 h.solvable,
      (complete_reindex_iff he hs A c δ).1 h.complete⟩
  · intro h
    exact ⟨(admissible_reindex_iff he A δ).2 h.admissible, (solvable_reindex_iff he δ).2 h.solvable,
      (complete_reindex_iff he hs A c δ).2 h.complete⟩

end Reindex

/-- Reindexing carries an isomorphism to an isomorphism, with the same maps of instances. -/
def Iso.reindex (e : ι → ι') {δ δ' : Interaction ι} (f : Iso δ δ') :
    Iso (δ.reindex e) (δ'.reindex e) where
  toFun := f.toFun
  invFun := f.invFun
  toFun_lt n hn := by simpa using f.toFun_lt n (by simpa using hn)
  invFun_lt m hm := by simpa using f.invFun_lt m (by simpa using hm)
  left_inv n hn := f.left_inv n (by simpa using hn)
  right_inv m hm := f.right_inv m (by simpa using hm)
  label n hn := by simp [f.label n (by simpa using hn)]
  links_fwd := f.links_fwd
  links_bwd := f.links_bwd

theorem Isomorphic.reindex (e : ι → ι') {δ δ' : Interaction ι} (h : δ.Isomorphic δ') :
    (δ.reindex e).Isomorphic (δ'.reindex e) :=
  h.elim fun f => ⟨f.reindex e⟩

end Interaction

namespace Execution

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {Symbol : Type v}

/-- An accepted interaction covers the classes of a list when it is isomorphic to one of them.
Finitely many classes can always be represented by accepted interactions. -/
theorem finiteClasses_iff_accepted (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    FiniteClasses P A c ↔ ∃ L : List (Interaction ι), (∀ δ ∈ L, δ.Accepted P A c) ∧
      ∀ δ : Interaction ι, δ.Accepted P A c → ∃ δ' ∈ L, δ.Isomorphic δ' := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    let pick : Interaction ι → Option (Interaction ι) := fun δ₀ =>
      if h : ∃ δ : Interaction ι, δ.Accepted P A c ∧ δ.Isomorphic δ₀ then some (Classical.choose h)
      else none
    refine ⟨L.filterMap pick, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨δ₀, -, hpick⟩ := List.mem_filterMap.1 hδ
      simp only [pick] at hpick
      split at hpick
      · rename_i h
        cases hpick
        exact (Classical.choose_spec h).1
      · cases hpick
    · intro δ hδ
      obtain ⟨δ₀, hδ₀, hiso⟩ := hL δ hδ
      have h : ∃ δ' : Interaction ι, δ'.Accepted P A c ∧ δ'.Isomorphic δ₀ := ⟨δ, hδ, hiso⟩
      refine ⟨Classical.choose h, List.mem_filterMap.2 ⟨δ₀, hδ₀, by simp [pick, h]⟩, ?_⟩
      exact hiso.trans (Classical.choose_spec h).2.symm
  · rintro ⟨L, -, hL⟩
    exact ⟨L, hL⟩

/-- A correspondence between the executions of two programmes, on the same symbols and with the
same completion: maps of interactions in both directions that preserve acceptance and
isomorphism, are inverse to each other up to isomorphism on accepted interactions, and preserve
resolvents up to variants. -/
structure Correspondence [DecidableEq Symbol] (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (A : Symbol → Prop) (c : Completion) where
  /-- The map from interactions over `P` to interactions over `Q`. -/
  toFun : Interaction ι → Interaction ι'
  /-- The map back. -/
  invFun : Interaction ι' → Interaction ι
  accepted_toFun : ∀ δ, δ.Accepted P A c → (toFun δ).Accepted Q A c
  accepted_invFun : ∀ δ, δ.Accepted Q A c → (invFun δ).Accepted P A c
  isomorphic_toFun : ∀ δ δ', δ.Accepted P A c → δ'.Accepted P A c → δ.Isomorphic δ' →
    (toFun δ).Isomorphic (toFun δ')
  isomorphic_invFun : ∀ δ δ', δ.Accepted Q A c → δ'.Accepted Q A c → δ.Isomorphic δ' →
    (invFun δ).Isomorphic (invFun δ')
  invFun_toFun : ∀ δ, δ.Accepted P A c → (invFun (toFun δ)).Isomorphic δ
  toFun_invFun : ∀ δ, δ.Accepted Q A c → (toFun (invFun δ)).Isomorphic δ
  resolvent_toFun : ∀ δ, δ.Accepted P A c →
    Clause.Variant ((toFun δ).resolvent Q) (δ.resolvent P)
  resolvent_invFun : ∀ δ, δ.Accepted Q A c →
    Clause.Variant ((invFun δ).resolvent P) (δ.resolvent Q)

namespace Correspondence

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
  {R : ι'' → Clause Symbol} {A : Symbol → Prop} {c : Completion}

/-- The identity correspondence. -/
def refl (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    Correspondence P P A c where
  toFun := id
  invFun := id
  accepted_toFun _ h := h
  accepted_invFun _ h := h
  isomorphic_toFun _ _ _ _ h := h
  isomorphic_invFun _ _ _ _ h := h
  invFun_toFun δ _ := Interaction.Isomorphic.refl δ
  toFun_invFun δ _ := Interaction.Isomorphic.refl δ
  resolvent_toFun _ _ := Clause.Variant.refl _
  resolvent_invFun _ _ := Clause.Variant.refl _

/-- The inverse correspondence. -/
def symm (C : Correspondence P Q A c) : Correspondence Q P A c where
  toFun := C.invFun
  invFun := C.toFun
  accepted_toFun := C.accepted_invFun
  accepted_invFun := C.accepted_toFun
  isomorphic_toFun := C.isomorphic_invFun
  isomorphic_invFun := C.isomorphic_toFun
  invFun_toFun := C.toFun_invFun
  toFun_invFun := C.invFun_toFun
  resolvent_toFun := C.resolvent_invFun
  resolvent_invFun := C.resolvent_toFun

/-- The composite of two correspondences. -/
def trans (C : Correspondence P Q A c) (D : Correspondence Q R A c) : Correspondence P R A c where
  toFun δ := D.toFun (C.toFun δ)
  invFun δ := C.invFun (D.invFun δ)
  accepted_toFun δ h := D.accepted_toFun _ (C.accepted_toFun δ h)
  accepted_invFun δ h := C.accepted_invFun _ (D.accepted_invFun δ h)
  isomorphic_toFun δ δ' h h' hi :=
    D.isomorphic_toFun _ _ (C.accepted_toFun δ h) (C.accepted_toFun δ' h')
      (C.isomorphic_toFun δ δ' h h' hi)
  isomorphic_invFun δ δ' h h' hi :=
    C.isomorphic_invFun _ _ (D.accepted_invFun δ h) (D.accepted_invFun δ' h')
      (D.isomorphic_invFun δ δ' h h' hi)
  invFun_toFun δ h := by
    have h₁ := C.accepted_toFun δ h
    exact (C.isomorphic_invFun _ _ (D.accepted_invFun _ (D.accepted_toFun _ h₁)) h₁
      (D.invFun_toFun _ h₁)).trans (C.invFun_toFun δ h)
  toFun_invFun δ h := by
    have h₁ := D.accepted_invFun δ h
    exact (D.isomorphic_toFun _ _ (C.accepted_toFun _ (C.accepted_invFun _ h₁)) h₁
      (C.toFun_invFun _ h₁)).trans (D.toFun_invFun δ h)
  resolvent_toFun δ h :=
    (D.resolvent_toFun _ (C.accepted_toFun δ h)).trans (C.resolvent_toFun δ h)
  resolvent_invFun δ h :=
    (C.resolvent_invFun _ (D.accepted_invFun δ h)).trans (D.resolvent_invFun δ h)

/-- The map of executions a correspondence induces. -/
def execution (C : Correspondence P Q A c) : Execution P A c → Execution Q A c :=
  Quotient.lift (fun δ => Execution.mk Q A c (C.toFun δ.1) (C.accepted_toFun δ.1 δ.2))
    (fun δ δ' h => Quotient.sound (C.isomorphic_toFun δ.1 δ'.1 δ.2 δ'.2 h))

/-- The inverse map of executions. -/
def executionInv (C : Correspondence P Q A c) : Execution Q A c → Execution P A c :=
  C.symm.execution

theorem execution_mk (C : Correspondence P Q A c) (δ : Interaction ι) (h : δ.Accepted P A c) :
    C.execution (Execution.mk P A c δ h) = Execution.mk Q A c (C.toFun δ) (C.accepted_toFun δ h) :=
  rfl

theorem executionInv_execution (C : Correspondence P Q A c) (κ : Execution P A c) :
    C.executionInv (C.execution κ) = κ := by
  induction κ using Quotient.inductionOn with
  | h δ => exact Quotient.sound (C.invFun_toFun δ.1 δ.2)

theorem execution_executionInv (C : Correspondence P Q A c) (κ : Execution Q A c) :
    C.execution (C.executionInv κ) = κ := by
  induction κ using Quotient.inductionOn with
  | h δ => exact Quotient.sound (C.toFun_invFun δ.1 δ.2)

theorem execution_injective (C : Correspondence P Q A c) : Function.Injective C.execution :=
  fun κ κ' h => by rw [← C.executionInv_execution κ, h, C.executionInv_execution]

theorem execution_surjective (C : Correspondence P Q A c) : Function.Surjective C.execution :=
  fun κ => ⟨C.executionInv κ, C.execution_executionInv κ⟩

/-- A correspondence carries finitely many classes across. -/
theorem finiteClasses (C : Correspondence P Q A c) (h : FiniteClasses P A c) :
    FiniteClasses Q A c := by
  obtain ⟨L, hacc, hL⟩ := (finiteClasses_iff_accepted P A c).1 h
  refine ⟨L.map C.toFun, fun δ hδ => ?_⟩
  obtain ⟨δ₀, hδ₀, hiso⟩ := hL _ (C.accepted_invFun δ hδ)
  refine ⟨C.toFun δ₀, List.mem_map_of_mem hδ₀, ?_⟩
  exact (C.toFun_invFun δ hδ).symm.trans
    (C.isomorphic_toFun _ _ (C.accepted_invFun δ hδ) (hacc δ₀ hδ₀) hiso)

theorem finiteClasses_iff (C : Correspondence P Q A c) :
    FiniteClasses P A c ↔ FiniteClasses Q A c :=
  ⟨C.finiteClasses, C.symm.finiteClasses⟩

/-- A correspondence carries exactly one class across. -/
theorem oneClass (C : Correspondence P Q A c) (h : OneClass P A c) : OneClass Q A c := by
  obtain ⟨δ, hδ, hall⟩ := h
  refine ⟨C.toFun δ, C.accepted_toFun δ hδ, fun δ' hδ' => ?_⟩
  exact (C.isomorphic_toFun _ _ hδ (C.accepted_invFun δ' hδ') (hall _ (C.accepted_invFun δ' hδ'))).trans
    (C.toFun_invFun δ' hδ')

theorem oneClass_iff (C : Correspondence P Q A c) : OneClass P A c ↔ OneClass Q A c :=
  ⟨C.oneClass, C.symm.oneClass⟩

/-- **Reindexing.** A bijection of index types that carries one programme to the other gives a
correspondence, which preserves resolvents exactly. -/
def reindex (e : ι → ι') (e' : ι' → ι) (h₁ : ∀ i, e' (e i) = i) (h₂ : ∀ i', e (e' i') = i')
    (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop) (c : Completion) : Correspondence P Q A c :=
  have he' : ∀ i', P (e' i') = Q i' := fun i' => by rw [← he, h₂]
  have hs : ∀ i', ∃ i, e i = i' := fun i' => ⟨e' i', h₂ i'⟩
  have hs' : ∀ i, ∃ i', e' i' = i := fun i => ⟨e i, h₁ i⟩
  { toFun := Interaction.reindex e
    invFun := Interaction.reindex e'
    accepted_toFun := fun δ h => (Interaction.accepted_reindex_iff he hs A c δ).2 h
    accepted_invFun := fun δ h => (Interaction.accepted_reindex_iff he' hs' A c δ).2 h
    isomorphic_toFun := fun _ _ _ _ h => h.reindex e
    isomorphic_invFun := fun _ _ _ _ h => h.reindex e'
    invFun_toFun := fun δ _ => by
      rw [Interaction.reindex_of_leftInverse h₁]
      exact Interaction.Isomorphic.refl δ
    toFun_invFun := fun δ _ => by
      rw [Interaction.reindex_of_leftInverse h₂]
      exact Interaction.Isomorphic.refl δ
    resolvent_toFun := fun δ _ => by
      rw [Interaction.resolvent_reindex he]
      exact Clause.Variant.refl _
    resolvent_invFun := fun δ _ => by
      rw [Interaction.resolvent_reindex he']
      exact Clause.Variant.refl _ }

end Correspondence

end Execution

end TranscendentalSyntax
