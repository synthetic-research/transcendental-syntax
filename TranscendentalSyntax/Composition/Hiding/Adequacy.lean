import TranscendentalSyntax.Composition.Expansion
import TranscendentalSyntax.Composition.Hiding.Enriched

/-!
# Hiding adequacy: the expansion of classes

This module builds the map `q` of the paper's Theorem `thm:HA` (hiding adequacy, F46) and
proves that it is well defined and preserves resolvents. Fix an enriched object `X`, selections
`A ⊆ B` and a context `W`. Each class of `X` for `A` is a piece: its fixed representative
(`EnrichedExecution.rep`), whose residual is a labelled clause of `Hide_A(X)`. The values of
`W ⊎ Hide_A(X)` are then the staged programme of `Composition/Staging.lean` with these pieces
(`EnrichedObject.values_union_hide`), and an interaction over it expands to an interaction over
`W ⊎ X` (`Staging.expand`).

* **Labels.** The label at an occurrence of an interaction over `W ⊎ Hide_A(X)` is the label at
  its image in the expansion (`EnrichedObject.item_labels_image`): position `p` of a residual is
  the `p`-th unlinked occurrence of the representative, whose label the residual keeps.
* **Acceptance.** The expansion of an accepted interaction is accepted
  (`EnrichedObject.accepted_expand`). Admissibility and solvability come from the staged
  programme (`Staging.admissible_expand`, `Staging.solvable_expand_iff`). Completeness holds
  because each unlinked occurrence of the expansion is the image of an unlinked occurrence
  (`Staging.perm_unlinked_expand`) with the same label, and hiding keeps the obligations
  (`EnrichedObject.obligation_union_hide`).
* **The map `q`.** Isomorphic interactions have isomorphic expansions
  (`Staging.Isomorphic.expand`), so expansion is a map of classes
  (`EnrichedObject.expansionClass`). The resolvent of the image of a class is a variant of the
  resolvent of the class (`EnrichedObject.resolvent_expansionClass`, from
  `Staging.variant_resolvent_expand`).

This direction needs no hypothesis on `W`. The paper's assumption that no symbol of `A` occurs
in `W` serves the converse, contraction.

Source: the paper's Theorem `thm:HA` (F46), item 1: the map `q` and its preservation of entries.
Not proved here: that `q` is onto, which needs contraction; that it preserves labelled entries;
and items 2 and 3.
-/

namespace TranscendentalSyntax

universe u v

namespace EnrichedObject

open Staging

variable {Symbol : Type v}

/-! ## Labels at the occurrences of an expansion -/

/-- A list mapped by a function defined on each of its elements is read position by
position. -/
private theorem getElem?_filterMap_of_isSome {α β : Type _} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∀ p : Nat, (l.filterMap f)[p]? = l[p]?.bind f
  | [], _, p => by simp
  | a :: l, h, p => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self ..))
      rw [List.filterMap_cons, hb]
      cases p with
      | zero => simp [hb]
      | succ p =>
          simp only [List.getElem?_cons_succ]
          exact getElem?_filterMap_of_isSome (fun a ha => h a (List.mem_cons_of_mem _ ha)) p

section Expand

variable {ι ι' K : Type u} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {ε : Interaction (ι' ⊕ K)}

/-- The item of an expansion at the block of an instance of the rest, for any programme. -/
private theorem item_expand_inl_of (Q : ι' ⊕ ι → Clause Symbol) {n : Nat} {j : ι'}
    (hs : ε.instances[n]? = some (.inl j)) (p : Nat) :
    (expand Ψ rep ε).item Q ⟨offset rep ε n, p⟩ = (Q (.inl j))[p]? := by
  show ((expand Ψ rep ε).instances[offset rep ε n]?).bind (fun i => (Q i)[p]?) = _
  rw [getElem?_expand_inl hs]
  rfl

/-- The item of an expansion in the copy of a piece, for any programme. -/
private theorem item_expand_inr_of (Q : ι' ⊕ ι → Clause Symbol) {n : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {u : Occurrence}
    (hu : u.inst < (rep k).instances.length) :
    (expand Ψ rep ε).item Q (u.relabel (offset rep ε n + ·)) =
      (rep k).item (fun i => Q (.inr i)) u := by
  simp only [Interaction.item, Occurrence.relabel_inst, Occurrence.relabel_pos,
    getElem?_expand_inr hs hu]
  cases (rep k).instances[u.inst]? <;> rfl

end Expand

variable {ι κ : Type u}

/-- An occurrence holds a label exactly when it holds a value. -/
theorem isSome_item_labels (X : EnrichedObject ι Symbol) (δ : Interaction ι) (o : Occurrence) :
    (δ.item X.labels o).isSome = (δ.item X.values o).isSome := by
  rw [item_labels, item_values, Option.isSome_map, Option.isSome_map]

/-- The labels of a residual are the labels at the unlinked occurrences. -/
theorem labels_residualWith (X : EnrichedObject ι Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) :
    (X.residualWith δ μ).labels = (δ.unlinked X.values).filterMap (δ.item X.labels) := by
  unfold residualWith LabelledClause.labels
  rw [List.map_filterMap]
  congr 1
  funext o
  rw [Option.map_map, item_labels]
  rfl

/-- The label at position `p` of a residual is the label at the `p`-th unlinked occurrence. -/
theorem getElem?_labels_residualWith (X : EnrichedObject ι Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) (p : Nat) :
    (X.residualWith δ μ).labels[p]? = ((δ.unlinked X.values)[p]?).bind (δ.item X.labels) := by
  rw [labels_residualWith]
  refine getElem?_filterMap_of_isSome (fun o ho => ?_) p
  rw [isSome_item_labels]
  obtain ⟨x, hx⟩ := Interaction.mem_occurrences_iff.mp (Interaction.mem_unlinked.mp ho).1
  rw [hx]
  rfl

/-! ## The hiding as a staged programme -/

variable [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (A : Symbol → Prop)

/-- The values of `W ⊎ Hide_A(X)` are the staged programme whose pieces are the fixed
representatives of the classes of `X` for `A`. -/
theorem values_union_hide (W : EnrichedObject κ Symbol) :
    (W.union (X.hide A)).values = staged W.values X.values (EnrichedExecution.rep X A) := by
  funext s
  cases s with
  | inl j => rfl
  | inr c => exact residual_values (EnrichedExecution.rep X A c)

omit [DecidableEq Symbol] in
/-- The values of `W ⊎ X` are the direct programme. -/
theorem values_union_eq_direct (W : EnrichedObject κ Symbol) :
    (W.union X).values = direct W.values X.values :=
  union_values

/-- Hiding keeps the obligations, so the union with a context does too. -/
theorem obligation_union_hide {W : EnrichedObject κ Symbol} {a : Literal Symbol} :
    (W.union (X.hide A)).Obligation a ↔ (W.union X).Obligation a := by
  rw [obligation_union, obligation_union, obligation_hide]

theorem linkable_union_hide {W : EnrichedObject κ Symbol} {B : Symbol → Prop}
    {a : Literal Symbol} : (W.union (X.hide A)).Linkable B a ↔ (W.union X).Linkable B a := by
  unfold Linkable
  constructor
  · rintro ⟨hB, b, hb, hab⟩
    exact ⟨hB, b, (obligation_union_hide X A).mp hb, hab⟩
  · rintro ⟨hB, b, hb, hab⟩
    exact ⟨hB, b, (obligation_union_hide X A).mpr hb, hab⟩

omit [DecidableEq Symbol] in
/-- Each piece, the fixed representative of a class, has its links on existing instances. -/
theorem rep_endpoints_lt (c : EnrichedExecution X A) :
    ∀ u ∈ (EnrichedExecution.rep X A c).endpoints,
      u.inst < (EnrichedExecution.rep X A c).instances.length :=
  fun _ hu => (EnrichedExecution.rep_accepted X A c).admissible.inst_lt_of_mem_endpoints hu

variable {X A}

/-- **Labels are carried by expansion.** The label at an occurrence of an interaction over
`W ⊎ Hide_A(X)` is the label at its image in the expansion over `W ⊎ X`: position `p` of a
residual is the `p`-th unlinked occurrence of the class's representative, whose label the
residual keeps. -/
theorem item_labels_image {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (W.union (X.hide A)).labels o = some x) :
    (expand X.values (EnrichedExecution.rep X A) ε).item (W.union X).labels
      (image X.values (EnrichedExecution.rep X A) ε o) = some x := by
  obtain ⟨s, hs, hx'⟩ := Interaction.item_eq_some.mp hx
  obtain ⟨n, p⟩ := o
  cases s with
  | inl j =>
      rw [image_inl hs p, item_expand_inl_of _ hs p]
      exact hx'
  | inr c =>
      have hl : (X.residualWith (EnrichedExecution.rep X A c)
          (((EnrichedExecution.rep X A c).unifier X.values).getD Term.var)).labels[p]? =
          some x := hx'
      rw [getElem?_labels_residualWith] at hl
      obtain ⟨u, hu, hux⟩ := Option.bind_eq_some_iff.mp hl
      rw [image_inr hs hu,
        item_expand_inr_of _ hs (Interaction.inst_lt_of_mem_unlinked (List.mem_of_getElem? hu))]
      exact hux

/-! ## Expansion of accepted interactions -/

variable {B : Symbol → Prop}

theorem admissible_staged {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    ε.Admissible (staged W.values X.values (EnrichedExecution.rep X A)) B := by
  rw [← values_union_hide]
  exact hε.admissible

theorem solvable_staged {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    ε.Solvable (staged W.values X.values (EnrichedExecution.rep X A)) := by
  rw [← values_union_hide]
  exact hε.solvable

/-- **Completeness is carried by expansion.** An unlinked occurrence of the expansion is the
image of an unlinked occurrence of the interaction, with the same label, and the obligations
of `W ⊎ Hide_A(X)` are those of `W ⊎ X`. -/
theorem complete_expand {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    (W.union X).Complete B (expand X.values (EnrichedExecution.rep X A) ε) := by
  intro o' a ha hlink
  refine Classical.byContradiction fun hno => ?_
  have hεa := admissible_staged hε
  have hitem := Interaction.literal_eq_some.mp ha
  have hocc : o' ∈ (expand X.values (EnrichedExecution.rep X A) ε).occurrences
      (direct W.values X.values) := by
    rw [Interaction.mem_occurrences_iff, ← values_union_eq_direct]
    have h1 := isSome_item_labels (W.union X) (expand X.values (EnrichedExecution.rep X A) ε) o'
    rw [hitem] at h1
    exact Option.isSome_iff_exists.mp h1.symm
  have hun := Interaction.mem_unlinked.mpr ⟨hocc, hno⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ((perm_unlinked_expand
    (fun _ ho => hεa.exists_item ho) (rep_endpoints_lt X A)).mem_iff.mp hun)
  rw [← values_union_hide] at ho
  obtain ⟨hocc', hnot⟩ := Interaction.mem_unlinked.mp ho
  obtain ⟨y, hy⟩ := Interaction.mem_occurrences_iff.mp hocc'
  have h1 := isSome_item_labels (W.union (X.hide A)) ε o
  rw [hy] at h1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
  have hz' := item_labels_image hz
  rw [hitem] at hz'
  cases hz'
  exact hnot (hε.complete o a (Interaction.literal_eq_some.mpr hz)
    ((linkable_union_hide X A).mpr hlink))

/-- **Expansion preserves acceptance.** For `A ⊆ B`, the expansion of an accepted interaction
over `W ⊎ Hide_A(X)` is accepted over `W ⊎ X`. -/
theorem accepted_expand (hAB : ∀ s, A s → B s) {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    (W.union X).Accepted B (expand X.values (EnrichedExecution.rep X A) ε) := by
  have hεa := admissible_staged hε
  refine ⟨?_, ?_, complete_expand hε⟩
  · rw [values_union_eq_direct]
    exact admissible_expand hAB hεa fun c => (EnrichedExecution.rep_accepted X A c).admissible
  · rw [values_union_eq_direct]
    exact (solvable_expand_iff (fun _ ho => hεa.exists_item ho)
      (fun c => (EnrichedExecution.rep_accepted X A c).solvable)
      (rep_endpoints_lt X A)).mpr (solvable_staged hε)

/-! ## The map of classes -/

variable (X A)

/-- **The expansion map `q`** of the paper's Theorem `thm:HA`: the class of an accepted
interaction over `W ⊎ Hide_A(X)` goes to the class of its expansion over `W ⊎ X`. Isomorphic
interactions have isomorphic expansions, so the map is well defined. -/
noncomputable def expansionClass (W : EnrichedObject κ Symbol) (B : Symbol → Prop)
    (hAB : ∀ s, A s → B s) :
    EnrichedExecution (W.union (X.hide A)) B → EnrichedExecution (W.union X) B :=
  Quotient.lift
    (fun ε => EnrichedExecution.mk (W.union X) B
      (expand X.values (EnrichedExecution.rep X A) ε.1) (accepted_expand hAB ε.2))
    (fun ε ε' (h : Interaction.Isomorphic ε.1 ε'.1) =>
      Quotient.sound (show Interaction.Isomorphic _ _ from
        Staging.Isomorphic.expand (admissible_staged ε.2) (admissible_staged ε'.2)
          (fun c => (EnrichedExecution.rep_accepted X A c).admissible) h))

variable {X A}

theorem expansionClass_mk {W : EnrichedObject κ Symbol} (hAB : ∀ s, A s → B s)
    (ε : Interaction (κ ⊕ EnrichedExecution X A)) (hε : (W.union (X.hide A)).Accepted B ε) :
    expansionClass X A W B hAB (EnrichedExecution.mk _ B ε hε) =
      EnrichedExecution.mk (W.union X) B (expand X.values (EnrichedExecution.rep X A) ε)
        (accepted_expand hAB hε) :=
  rfl

/-- **Expansion preserves resolvents** (the paper's Theorem `thm:HA`, item 1, entries): the
resolvent of the image of a class is a variant of the resolvent of the class. -/
theorem resolvent_expansionClass {W : EnrichedObject κ Symbol} (hAB : ∀ s, A s → B s)
    (c : EnrichedExecution (W.union (X.hide A)) B) :
    Clause.Variant (EnrichedExecution.resolvent (W.union X) B (expansionClass X A W B hAB c))
      (EnrichedExecution.resolvent (W.union (X.hide A)) B c) := by
  obtain ⟨ε, hε, rfl⟩ := EnrichedExecution.exists_mk _ B c
  rw [expansionClass_mk]
  have hεa := admissible_staged hε
  have h1 := (EnrichedExecution.resolvent_mk (W.union X) B _ (accepted_expand hAB hε)).symm
  have h2 := variant_resolvent_expand (fun _ ho => hεa.exists_item ho)
    (fun c => (EnrichedExecution.rep_accepted X A c).solvable) (rep_endpoints_lt X A)
    (solvable_staged hε)
  have h3 := EnrichedExecution.resolvent_mk (W.union (X.hide A)) B ε hε
  rw [values_union_eq_direct] at h1
  rw [values_union_hide] at h3
  exact h1.trans (h2.trans h3)

end EnrichedObject

end TranscendentalSyntax
