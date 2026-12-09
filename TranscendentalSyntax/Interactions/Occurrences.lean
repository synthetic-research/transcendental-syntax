import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Variants

/-!
# Occurrences, unlinked occurrences and the items of a resolvent

Bookkeeping facts about an interaction over a family of clauses:

* an occurrence is listed among the occurrences exactly when it names an item
  (`mem_occurrences`), and no occurrence is listed twice (`nodup_occurrences`);
* an occurrence is unlinked exactly when it names an item and no link joins it
  (`mem_unlinked`), and no unlinked occurrence is listed twice
  (`nodup_unlinked`);
* the `p`-th item of a resolvent comes from the `p`-th unlinked occurrence
  (`getElem?_resolventWith`), so a resolvent has one item per unlinked
  occurrence (`length_resolventWith`);
* applying a substitution to a resolvent is computing the resolvent with the
  composite substitution (`subst_resolventWith`).

These facts serve expansion and contraction (`Composition/`); they are not
results of the sources.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-- An occurrence is an endpoint exactly when it is one end of a link. -/
theorem mem_endpoints {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.endpoints ↔ ∃ l ∈ δ.links, o = l.1 ∨ o = l.2 := by
  simp [endpoints]

/-- The item at an occurrence, unfolded. -/
theorem item_eq_some_iff {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence}
    {x : Item Symbol} :
    δ.item P o = some x ↔ ∃ i, δ.instances[o.inst]? = some i ∧ (P i)[o.pos]? = some x := by
  simp [item, Option.bind_eq_some_iff]

/-- The literal at an occurrence, unfolded. -/
theorem literal_eq_some_iff {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence}
    {a : Literal Symbol} : δ.literal P o = some a ↔ δ.item P o = some (.literal a) := by
  unfold literal
  constructor
  · intro h
    obtain ⟨x, hx, hxa⟩ := Option.bind_eq_some_iff.1 h
    cases x with
    | term t => simp at hxa
    | literal b =>
        simp only [Item.literal?_literal, Option.some.injEq] at hxa
        rw [hx, hxa]
  · intro h
    rw [h]
    rfl

/-- An occurrence is listed exactly when it names an item. -/
theorem mem_occurrences {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.occurrences P ↔ ∃ x, δ.item P o = some x := by
  unfold occurrences
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨n, -, ho⟩
    cases hi : δ.instances[n]? with
    | none => simp [hi] at ho
    | some i =>
        simp only [hi, List.mem_map, List.mem_range] at ho
        obtain ⟨k, hk, rfl⟩ := ho
        exact ⟨(P i)[k], item_eq_some_iff.2 ⟨i, hi, by simp [hk]⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi, hk⟩ := item_eq_some_iff.1 hx
    refine ⟨o.inst, (List.getElem?_eq_some_iff.1 hi).1, ?_⟩
    simp only [hi, List.mem_map, List.mem_range]
    exact ⟨o.pos, (List.getElem?_eq_some_iff.1 hk).1, rfl⟩

/-- No occurrence is listed twice. -/
theorem nodup_occurrences (P : ι → Clause Symbol) (δ : Interaction ι) :
    (δ.occurrences P).Nodup := by
  unfold occurrences
  have hinst : ∀ n, ∀ o ∈ (match δ.instances[n]? with
      | some i => (List.range (P i).length).map fun k => (⟨n, k⟩ : Occurrence)
      | none => []), o.inst = n := by
    intro n o ho
    split at ho
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ho
      rfl
    · simp at ho
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, ?_⟩
  · split
    · exact List.Pairwise.map _ (fun a b hab h => hab (by cases h; rfl)) List.nodup_range
    · exact List.Pairwise.nil
  · refine List.pairwise_lt_range.imp ?_
    intro a b hab x hx y hy hxy
    have := hinst a x hx
    have := hinst b y hy
    subst hxy
    omega

/-- An occurrence is unlinked exactly when it names an item and no link joins it. -/
theorem mem_unlinked {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.unlinked P ↔ (∃ x, δ.item P o = some x) ∧ o ∉ δ.endpoints := by
  unfold unlinked
  simp [mem_occurrences]

/-- No unlinked occurrence is listed twice. -/
theorem nodup_unlinked (P : ι → Clause Symbol) (δ : Interaction ι) :
    (δ.unlinked P).Nodup :=
  (nodup_occurrences P δ).filter _

/-- Mapping a list by a function that is defined on each of its members keeps one
value per member, in order. -/
private theorem getElem?_filterMap_of_isSome {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) →
      ∀ p : Nat, (l.filterMap f)[p]? = l[p]?.bind f
  | [], _, p => by simp
  | a :: l, h, p => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      have ih := getElem?_filterMap_of_isSome f l (fun a' ha' => h a' (by simp [ha']))
      cases p with
      | zero => simp [hb]
      | succ p => simp [hb, ih p]

/-- Mapping a list by a function that is defined on each of its members keeps one
value per member. -/
private theorem length_filterMap_of_isSome {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      have ih := length_filterMap_of_isSome f l (fun a' ha' => h a' (by simp [ha']))
      simp [hb, ih]

/-- The item that the resolvent computes from an occurrence: the item there, renamed
by its instance, with the substitution applied. -/
theorem resolventWith_def (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) :
    δ.resolventWith P μ = (δ.unlinked P).filterMap fun o =>
      (δ.item P o).map fun x => (x.rename (slot o.inst)).subst μ := rfl

/-- The `p`-th item of a resolvent comes from the `p`-th unlinked occurrence. -/
theorem getElem?_resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) (p : Nat) :
    (δ.resolventWith P μ)[p]? = (δ.unlinked P)[p]?.bind fun o =>
      (δ.item P o).map fun x => (x.rename (slot o.inst)).subst μ := by
  apply getElem?_filterMap_of_isSome
  intro o ho
  obtain ⟨x, hx⟩ := (mem_unlinked.1 ho).1
  simp [hx]

/-- A resolvent has one item for each unlinked occurrence. -/
theorem length_resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) : (δ.resolventWith P μ).length = (δ.unlinked P).length := by
  apply length_filterMap_of_isSome
  intro o ho
  obtain ⟨x, hx⟩ := (mem_unlinked.1 ho).1
  simp [hx]

/-- Applying a substitution to a resolvent is computing it with the composite
substitution. -/
theorem subst_resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ θ : Nat → Term Symbol) :
    (δ.resolventWith P μ).subst θ = δ.resolventWith P (fun x => (μ x).subst θ) := by
  unfold resolventWith Clause.subst
  rw [List.map_filterMap]
  congr 1
  funext o
  cases δ.item P o with
  | none => rfl
  | some x => simp [Item.rename, Item.subst_comp]

end Interaction

end TranscendentalSyntax
