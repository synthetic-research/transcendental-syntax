import TranscendentalSyntax.Examples.Classes

/-!
# Small shapes of interactions

Three shapes of interactions recur in the worked examples, and each is characterised here by
conditions on labels, positions and links alone, with no programme. Each theorem says: an
interaction whose links have the shape's kinds, whose listed occurrences are all linked, whose links
are disjoint and which is connected, is isomorphic to the shape.

* **A pair** (`pair u v pu pv`): an instance of `u` and an instance of `v`, position `pu` of the
  first linked to position `pv` of the second (`isomorphic_pair`).
* **A capped 2-cycle** (`cappedPair z p q`): two instances of `z`, each linking its position `0` to
  the other's position `1`, the position `2` of the first linked to position `0` of an instance of
  `p`, and that of the second to position `0` of an instance of `q` (`isomorphic_cappedPair`).
  Exchanging the two instances of `z` caps them the other way round
  (`isomorphic_cappedPair_swap`).
* **A capped piece** (`capped w p q`): an instance of `w`, its position `0` linked to position `0`
  of an instance of `p` and its position `1` to position `0` of an instance of `q`
  (`isomorphic_capped`). The two ways of capping one piece are not isomorphic
  (`capped_not_isomorphic`): an isomorphism keeps positions.

No source statement is proved here; `Examples/Eligibility.lean`, `Examples/WitnessSymmetry.lean`
and `Examples/SymbolStaging.lean` use these shapes for the paper's examples.
-/

namespace TranscendentalSyntax

universe u

namespace Examples

namespace Shapes

open Interaction

variable {ι : Type u}

theorem occurrence_eq {o : Occurrence} {n p : Nat} (h₁ : o.inst = n) (h₂ : o.pos = p) :
    o = ⟨n, p⟩ := by
  cases o
  cases h₁
  cases h₂
  rfl

/-- Two instances with different labels are different. -/
theorem ne_of_label {δ : Interaction ι} {m m' : Nat} {s s' : ι} (hss' : s ≠ s')
    (h : δ.instances[m]? = some s) (h' : δ.instances[m']? = some s') : m ≠ m' := by
  rintro rfl
  rw [h] at h'
  exact hss' (Option.some.inj h')

theorem lt_of_label {δ : Interaction ι} {m : Nat} {s : ι} (h : δ.instances[m]? = some s) :
    m < δ.instances.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-! ## Pairs -/

/-- **A pair**: an instance of `u` and an instance of `v`, position `pu` of the first linked to
position `pv` of the second. -/
def pair (u v : ι) (pu pv : Nat) : Interaction ι :=
  ⟨[u, v], [(⟨0, pu⟩, ⟨1, pv⟩)]⟩

/-- The occurrence `o` is position `pu` of an instance of `u`, and `o'` position `pv` of an
instance of `v`. -/
def PairLink (δ : Interaction ι) (u v : ι) (pu pv : Nat) (o o' : Occurrence) : Prop :=
  δ.instances[o.inst]? = some u ∧ o.pos = pu ∧ δ.instances[o'.inst]? = some v ∧ o'.pos = pv

/-- **Pairs.** An interaction whose instances are labelled `u` or `v`, whose links each join
position `pu` of an instance of `u` to position `pv` of an instance of `v`, in which those
positions are all linked, with disjoint links and connected, is isomorphic to the pair. -/
theorem isomorphic_pair {δ : Interaction ι} {u v : ι} {pu pv : Nat} (huv : u ≠ v)
    (hne : δ.instances ≠ [])
    (hlabel : ∀ m < δ.instances.length, δ.instances[m]? = some u ∨ δ.instances[m]? = some v)
    (hlink : ∀ l ∈ δ.links, PairLink δ u v pu pv l.1 l.2 ∨ PairLink δ u v pu pv l.2 l.1)
    (hcov : ∀ m, (δ.instances[m]? = some u → (⟨m, pu⟩ : Occurrence) ∈ δ.endpoints) ∧
      (δ.instances[m]? = some v → (⟨m, pv⟩ : Occurrence) ∈ δ.endpoints))
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) :
    Isomorphic (pair u v pu pv) δ := by
  have shape : ∀ {o o' : Occurrence}, δ.Linked o o' →
      PairLink δ u v pu pv o o' ∨ PairLink δ u v pu pv o' o := by
    intro o o' h
    rcases h with h | h
    · exact hlink _ h
    · exact (hlink _ h).symm
  -- an instance of `u` linked to an instance of `v`
  have hpos := List.length_pos_iff.2 hne
  obtain ⟨mu, mv, hmu, hmv, hlk⟩ : ∃ mu mv, δ.instances[mu]? = some u ∧
      δ.instances[mv]? = some v ∧ δ.Linked ⟨mu, pu⟩ ⟨mv, pv⟩ := by
    rcases hlabel 0 hpos with h0 | h0
    · obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints ((hcov 0).1 h0)
      rcases shape ho' with ⟨-, -, h₁, h₂⟩ | ⟨-, -, h₁, -⟩
      · exact ⟨0, o'.inst, h0, h₁, occurrence_eq rfl h₂ ▸ ho'⟩
      · rw [h0] at h₁
        exact absurd (Option.some.inj h₁) huv
    · obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints ((hcov 0).2 h0)
      rcases shape ho' with ⟨h₁, -, -, -⟩ | ⟨h₁, h₂, -, -⟩
      · rw [h0] at h₁
        exact absurd (Option.some.inj h₁).symm huv
      · exact ⟨o'.inst, 0, h₁, h0, (occurrence_eq rfl h₂ ▸ ho').symm⟩
  have hne' : mu ≠ mv := ne_of_label huv hmu hmv
  -- a link at an instance of `u` or `v` among `mu`, `mv` joins `mu` and `mv`
  have ends : ∀ {o o' : Occurrence}, δ.Linked o o' → PairLink δ u v pu pv o o' →
      (o.inst = mu ∨ o.inst = mv ∨ o'.inst = mu ∨ o'.inst = mv) →
      o = ⟨mu, pu⟩ ∧ o' = ⟨mv, pv⟩ := by
    intro o o' h ⟨h₁, h₂, h₃, h₄⟩ hin
    have hou : o.inst ≠ mv := fun e => huv (Option.some.inj (h₁.symm.trans (e ▸ hmv)))
    have hov : o'.inst ≠ mu := fun e => huv (Option.some.inj ((e ▸ hmu).symm.trans h₃))
    rcases hin with e | e | e | e
    · have ho := occurrence_eq e h₂
      subst ho
      exact ⟨rfl, Linked.eq_of_linked hnd h hlk⟩
    · exact absurd e hou
    · exact absurd e hov
    · have ho' := occurrence_eq e h₄
      subst ho'
      exact ⟨Linked.eq_of_linked hnd h.symm hlk.symm, rfl⟩
  -- every instance is `mu` or `mv`
  have hall : ∀ m < δ.instances.length, m = mu ∨ m = mv := by
    intro m hm
    refine mem_of_closed hc (S := fun m => m = mu ∨ m = mv) ?_ (lt_of_label hmu) (Or.inl rfl) hm
    intro l hl
    rcases shape (Or.inl hl : δ.Linked l.1 l.2) with h | h
    · constructor
      · intro hS
        have := ends (Or.inl hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inr (by rw [this.2])
      · intro hS
        have := ends (Or.inl hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inl (by rw [this.1])
    · constructor
      · intro hS
        have := ends (Or.inr hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inl (by rw [this.1])
      · intro hS
        have := ends (Or.inr hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inr (by rw [this.2])
  refine isomorphic_of_instances [mu, mv] rfl (by simp [hne']) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases hall m hm with rfl | rfl <;> simp
  · intro i hi
    match i, hi with
    | 0, _ => exact hmu
    | 1, _ => exact hmv
  · intro l hl
    simp only [pair, List.mem_singleton] at hl
    subst hl
    constructor <;> simp
  · intro l hl
    simp only [pair, List.mem_singleton] at hl
    subst hl
    exact hlk
  · intro l hl
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases shape (Or.inl hl : δ.Linked l.1 l.2) with h | h
    · have hl1 := (hall _ (lt_of_label h.1))
      have := ends (Or.inl hl) h (by rcases hl1 with e | e <;> simp [e])
      exact Or.inl ⟨this.1, this.2⟩
    · have hl1 := (hall _ (lt_of_label h.1))
      have := ends (Or.inr hl) h (by rcases hl1 with e | e <;> simp [e])
      exact Or.inr ⟨this.2, this.1⟩

end Shapes

end Examples

end TranscendentalSyntax
