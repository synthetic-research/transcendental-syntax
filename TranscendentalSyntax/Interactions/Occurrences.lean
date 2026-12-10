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
  composite substitution (`subst_resolventWith`);
* a solution of one interaction's equations gives a solution of another's when
  each link of the second has a link of the first whose ends show the same items
  (`solves_of_links`), and two resolvents agree up to the order of their items
  when their unlinked occurrences correspond item by item
  (`perm_resolventWith_of_unlinked`).

These facts serve expansion and contraction (`Composition/`); they are not
results of the sources.
-/

namespace TranscendentalSyntax

universe u u' v

namespace Interaction

open FiniteUnification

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

/-- The item at an occurrence as a resolvent computed with `ρ` shows it: renamed by
its instance, with `ρ` applied. -/
def itemWith (P : ι → Clause Symbol) (δ : Interaction ι) (ρ : Nat → Term Symbol)
    (o : Occurrence) : Option (Item Symbol) :=
  (δ.item P o).map fun x => (x.rename (slot o.inst)).subst ρ

/-- A resolvent lists the items its unlinked occurrences show. -/
theorem resolventWith_eq (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) :
    δ.resolventWith P μ = (δ.unlinked P).filterMap (δ.itemWith P μ) := rfl

/-- The `p`-th item of a resolvent comes from the `p`-th unlinked occurrence. -/
theorem getElem?_resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) (p : Nat) :
    (δ.resolventWith P μ)[p]? = (δ.unlinked P)[p]?.bind (δ.itemWith P μ) := by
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

/-- An occurrence that names an item lies in an instance of the interaction. -/
theorem inst_lt_of_item {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence}
    {x : Item Symbol} (h : δ.item P o = some x) : o.inst < δ.instances.length := by
  obtain ⟨i, hi, -⟩ := item_eq_some_iff.1 h
  exact (List.getElem?_eq_some_iff.1 hi).1

/-- An unlinked occurrence lies in an instance of the interaction. -/
theorem inst_lt_of_mem_unlinked {P : ι → Clause Symbol} {δ : Interaction ι}
    {o : Occurrence} (h : o ∈ δ.unlinked P) : o.inst < δ.instances.length := by
  obtain ⟨x, hx⟩ := (mem_unlinked.1 h).1
  exact inst_lt_of_item hx

/-- In an admissible interaction, both ends of a link hold literals. -/
theorem Admissible.exists_literal {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {o : Occurrence} (ho : o ∈ δ.endpoints) :
    ∃ a, δ.literal P o = some a := by
  obtain ⟨l, hl, rfl | rfl⟩ := mem_endpoints.1 ho
  · obtain ⟨a, -, ha, -⟩ := h.complementary l hl
    exact ⟨a, ha⟩
  · obtain ⟨-, b, -, hb, -⟩ := h.complementary l hl
    exact ⟨b, hb⟩

/-- In an admissible interaction, both ends of a link are occurrences. -/
theorem Admissible.exists_item {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {o : Occurrence} (ho : o ∈ δ.endpoints) :
    ∃ x, δ.item P o = some x := by
  obtain ⟨a, ha⟩ := h.exists_literal ho
  exact ⟨_, literal_eq_some_iff.1 ha⟩

/-- The argument at an occurrence, with a substitution applied, read off the item that
a resolvent computed with that substitution shows there. -/
theorem argument_map_subst (P : ι → Clause Symbol) (δ : Interaction ι)
    (ρ : Nat → Term Symbol) (o : Occurrence) :
    (δ.argument P o).map (Term.subst ρ) =
      (δ.itemWith P ρ o).bind fun x => x.literal?.map Literal.arg := by
  unfold argument itemWith literal
  cases δ.item P o with
  | none => rfl
  | some x =>
      cases x with
      | term t => rfl
      | literal a => simp [Item.rename, Item.subst, Literal.subst, Term.rename]

/-- The equations of an interaction, one per link whose ends hold literals. -/
theorem mem_equations {P : ι → Clause Symbol} {δ : Interaction ι} {e : Equation Symbol} :
    e ∈ δ.equations P ↔
      ∃ l ∈ δ.links, δ.argument P l.1 = some e.1 ∧ δ.argument P l.2 = some e.2 := by
  unfold equations
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    refine ⟨l, hl, ?_⟩
    split at he
    · rename_i s t hs ht
      cases he
      exact ⟨hs, ht⟩
    · cases he
  · rintro ⟨l, hl, hs, ht⟩
    refine ⟨l, hl, ?_⟩
    rw [hs, ht]

/-- A substitution solves an interaction's equations exactly when it unifies the
arguments at the ends of each link. -/
theorem solves_equations_iff {P : ι → Clause Symbol} {δ : Interaction ι}
    {ρ : Nat → Term Symbol} :
    Solves (δ.equations P) ρ ↔ ∀ l ∈ δ.links, ∀ s t, δ.argument P l.1 = some s →
      δ.argument P l.2 = some t → s.subst ρ = t.subst ρ := by
  constructor
  · intro h l hl s t hs ht
    exact h (s, t) (mem_equations.2 ⟨l, hl, hs, ht⟩)
  · intro h e he
    obtain ⟨l, hl, hs, ht⟩ := mem_equations.1 he
    exact h l hl e.1 e.2 hs ht

/-- The equation of a link `l₂` of `δ₂` is solved by `ρ₂` when a link `l₁` of `δ₁`,
whose ends show under `ρ₁` the items that the ends of `l₂` show under `ρ₂`, has its
equation solved by `ρ₁`. -/
theorem link_solved_of_link {ι₂ : Type u'} {P₁ : ι → Clause Symbol}
    {P₂ : ι₂ → Clause Symbol} {δ₁ : Interaction ι} {δ₂ : Interaction ι₂}
    {ρ₁ ρ₂ : Nat → Term Symbol} {l₁ l₂ : Link}
    (h₁ : ∀ s t, δ₁.argument P₁ l₁.1 = some s → δ₁.argument P₁ l₁.2 = some t →
      s.subst ρ₁ = t.subst ρ₁)
    (e₁ : δ₂.itemWith P₂ ρ₂ l₂.1 = δ₁.itemWith P₁ ρ₁ l₁.1)
    (e₂ : δ₂.itemWith P₂ ρ₂ l₂.2 = δ₁.itemWith P₁ ρ₁ l₁.2) :
    ∀ s t, δ₂.argument P₂ l₂.1 = some s → δ₂.argument P₂ l₂.2 = some t →
      s.subst ρ₂ = t.subst ρ₂ := by
  have key : ∀ (o o' : Occurrence) (s : Term Symbol),
      δ₂.itemWith P₂ ρ₂ o = δ₁.itemWith P₁ ρ₁ o' → δ₂.argument P₂ o = some s →
      ∃ s', δ₁.argument P₁ o' = some s' ∧ s'.subst ρ₁ = s.subst ρ₂ := by
    intro o o' s heq hs
    have h2 := argument_map_subst P₂ δ₂ ρ₂ o
    have h1 := argument_map_subst P₁ δ₁ ρ₁ o'
    rw [heq, ← h1, hs] at h2
    cases hs' : δ₁.argument P₁ o' with
    | none => rw [hs'] at h2; cases h2
    | some s' =>
        rw [hs'] at h2
        exact ⟨s', rfl, (Option.some.inj h2).symm⟩
  intro s t hs ht
  obtain ⟨s', hs', es⟩ := key _ _ s e₁ hs
  obtain ⟨t', ht', et⟩ := key _ _ t e₂ ht
  rw [← es, ← et]
  exact h₁ s' t' hs' ht'

/-- A solution transfers along links whose ends show the same items: if each link of
`δ₂` has a link of `δ₁` whose ends show, under `ρ₁`, the items that its own ends show
under `ρ₂`, and `ρ₁` solves `δ₁`, then `ρ₂` solves `δ₂`. -/
theorem solves_of_links {ι₂ : Type u'} {P₁ : ι → Clause Symbol} {P₂ : ι₂ → Clause Symbol}
    {δ₁ : Interaction ι} {δ₂ : Interaction ι₂} {ρ₁ ρ₂ : Nat → Term Symbol}
    (h₁ : Solves (δ₁.equations P₁) ρ₁)
    (h : ∀ l ∈ δ₂.links, ∃ l' ∈ δ₁.links, δ₂.itemWith P₂ ρ₂ l.1 = δ₁.itemWith P₁ ρ₁ l'.1 ∧
      δ₂.itemWith P₂ ρ₂ l.2 = δ₁.itemWith P₁ ρ₁ l'.2) :
    Solves (δ₂.equations P₂) ρ₂ := by
  refine solves_equations_iff.2 fun l hl => ?_
  obtain ⟨l', hl', e1, e2⟩ := h l hl
  exact link_solved_of_link (solves_equations_iff.1 h₁ l' hl') e1 e2

/-- Mapping a list by two functions that agree on its members. -/
private theorem filterMap_congr {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
        filterMap_congr (fun a' ha' => h a' (by simp [ha']))]

/-- Two resolvents agree up to the order of their items when the unlinked occurrences
of one are, up to order, the images of the unlinked occurrences of the other, each
showing the same item. -/
theorem perm_resolventWith_of_unlinked {ι₂ : Type u'} {P₁ : ι → Clause Symbol}
    {P₂ : ι₂ → Clause Symbol} {δ₁ : Interaction ι} {δ₂ : Interaction ι₂}
    {ρ₁ ρ₂ : Nat → Term Symbol} (f : Occurrence → Occurrence)
    (hperm : (δ₂.unlinked P₂).Perm ((δ₁.unlinked P₁).map f))
    (hitem : ∀ o ∈ δ₁.unlinked P₁, δ₂.itemWith P₂ ρ₂ (f o) = δ₁.itemWith P₁ ρ₁ o) :
    (δ₂.resolventWith P₂ ρ₂).Perm (δ₁.resolventWith P₁ ρ₁) := by
  rw [resolventWith_eq, resolventWith_eq]
  refine (hperm.filterMap _).trans ?_
  rw [List.filterMap_map]
  exact List.Perm.of_eq (filterMap_congr hitem)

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
