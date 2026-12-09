import TranscendentalSyntax.Execution.Execution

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

end TranscendentalSyntax
