import TranscendentalSyntax.Interactions.PortTuple
import TranscendentalSyntax.Composition.Hiding.Enriched

/-!
# Symmetric templates

An independent finite-hom groupoid of templates, with finite port sets and
a port action. Arrows are not permutations by definition: distinct arrows
may act identically on ports, including on an empty port set. Nor are
arrows inferred from equality of decorated values.

Values have joint alpha-equivalence; labels have independent alpha-equivalence.
Obligations are alpha-closed predicates of items (term obligations are inert).
The existing labelled item supplies W1 without introducing a new notion of
instantiation. We store representatives of decorations and impose preservation
as propositions, rather than choosing coherent variable-renaming witnesses.

No interaction or expansion definitions are used in the groupoid or action
records. The ordinary embedding below uses the original enriched clauses.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Item

variable {Symbol : Type v}

/-- Independent alpha-equivalence for one item. -/
def Alpha (a b : Item Symbol) : Prop :=
  ∃ r s : Nat → Nat, a.rename r = b ∧ b.rename s = a

theorem Alpha.refl (a : Item Symbol) : Alpha a a :=
  ⟨id, id, rename_id_alpha a, rename_id_alpha a⟩

theorem Alpha.symm {a b : Item Symbol} (h : Alpha a b) : Alpha b a := by
  obtain ⟨r, s, hr, hs⟩ := h
  exact ⟨s, r, hs, hr⟩

theorem Alpha.trans {a b c : Item Symbol} (h : Alpha a b) (h' : Alpha b c) :
    Alpha a c := by
  obtain ⟨r, s, hr, hs⟩ := h
  obtain ⟨r', s', hr', hs'⟩ := h'
  refine ⟨fun x => r' (r x), fun x => s (s' x), ?_, ?_⟩
  · rw [← rename_comp_alpha, hr, hr']
  · rw [← rename_comp_alpha, hs', hs]

end Item

namespace Symmetric

/-- An independent groupoid on a type of templates, with finite hom-sets.
Finiteness is propositional and no enumeration is part of arrow identity. -/
structure Groupoid (C : Type u) where
  hom : C → C → Type w
  id : (c : C) → hom c c
  comp : {c d e : C} → hom c d → hom d e → hom c e
  inv : {c d : C} → hom c d → hom d c
  id_comp : ∀ {c d} (h : hom c d), comp (id c) h = h
  comp_id : ∀ {c d} (h : hom c d), comp h (id d) = h
  assoc : ∀ {c d e f} (h : hom c d) (k : hom d e) (l : hom e f),
    comp (comp h k) l = comp h (comp k l)
  comp_inv : ∀ {c d} (h : hom c d), comp h (inv h) = id c
  inv_comp : ∀ {c d} (h : hom c d), comp (inv h) h = id d
  finite_hom : ∀ c d, ∃ L : List (hom c d), ∀ h, h ∈ L

namespace Groupoid

private theorem discreteHom_eq {C : Type u} {c d : C}
    (a b : {_x : Unit // c = d}) : a = b := by
  cases a with
  | mk x hx =>
    cases b with
    | mk y hy =>
      cases x
      cases y
      rfl

/-- The discrete groupoid preserves the identity of indices, even when
distinct indices carry equal decorated clauses. -/
def discrete (C : Type u) : Groupoid.{u, 0} C where
  hom c d := {_x : Unit // c = d}
  id _ := ⟨(), rfl⟩
  comp h k := ⟨(), h.property.trans k.property⟩
  inv h := ⟨(), h.property.symm⟩
  id_comp _ := discreteHom_eq _ _
  comp_id _ := discreteHom_eq _ _
  assoc _ _ _ := discreteHom_eq _ _
  comp_inv _ := discreteHom_eq _ _
  inv_comp _ := discreteHom_eq _ _
  finite_hom c d := by
    classical
    by_cases h : c = d
    · refine ⟨[⟨(), h⟩], fun k => ?_⟩
      exact List.mem_singleton.mpr (discreteHom_eq _ _)
    · exact ⟨[], fun k => (h k.property).elim⟩

end Groupoid

/-- Finite port action and decorated templates. The arrow type is the
groupoid's own hom, not the image of its port action. -/
structure Object (C : Type u) (Symbol : Type v) where
  groupoid : Groupoid.{u, w} C
  port : C → Type z
  finite_port : ∀ c, ∃ L : List (port c), ∀ p, p ∈ L
  portMap : {c d : C} → groupoid.hom c d → port c → port d
  port_id : ∀ c p, portMap (groupoid.id c) p = p
  port_comp : ∀ {c d e} (h : groupoid.hom c d) (k : groupoid.hom d e) p,
    portMap (groupoid.comp h k) p = portMap k (portMap h p)
  item : (c : C) → port c → LabelledItem Symbol
  value_alpha : ∀ {c d} (h : groupoid.hom c d),
    PortTuple.Alpha (fun p => some (item c p).value)
      (fun p => some (item d (portMap h p)).value)
  label_alpha : ∀ {c d} (h : groupoid.hom c d) p,
    Item.Alpha (item c p).label (item d (portMap h p)).label
  obligation : Item Symbol → Prop
  obligation_alpha : ∀ {a b}, Item.Alpha a b → obligation a → obligation b
  label_obligation : ∀ c p, obligation (item c p).label

namespace Object

variable {C : Type u} {Symbol : Type v} (X : Object.{u, v, w, z} C Symbol)

theorem port_inv_apply {c d : C} (h : X.groupoid.hom c d) (p : X.port c) :
    X.portMap (X.groupoid.inv h) (X.portMap h p) = p := by
  rw [← X.port_comp, X.groupoid.comp_inv, X.port_id]

theorem port_apply_inv {c d : C} (h : X.groupoid.hom c d) (p : X.port d) :
    X.portMap h (X.portMap (X.groupoid.inv h) p) = p := by
  rw [← X.port_comp, X.groupoid.inv_comp, X.port_id]

/-- Port maps are bijections as a consequence of the action laws, not an
additional choice of inverse data on each arrow. -/
theorem port_bijective {c d : C} (h : X.groupoid.hom c d) :
    (∀ p q : X.port c, X.portMap h p = X.portMap h q → p = q) ∧
      ∀ q : X.port d, ∃ p : X.port c, X.portMap h p = q := by
  constructor
  · intro p q hpq
    have he := congrArg (X.portMap (X.groupoid.inv h)) hpq
    rwa [X.port_inv_apply, X.port_inv_apply] at he
  · intro q
    exact ⟨X.portMap (X.groupoid.inv h) q, X.port_apply_inv h q⟩

/-- Local freeness is a property, not an axiom of a symmetric object.
It is vacuous for empty boundaries, so closed isotropy is retained. -/
def LocallyFree : Prop :=
  ∀ c (h : X.groupoid.hom c c) (p : X.port c),
    X.portMap h p = p → h = X.groupoid.id c

end Object

/-- The raw obligations of an old enriched object, including its inert term
labels. The embedding takes their alpha closure. -/
def ordinaryObligation {C : Type u} {Symbol : Type v}
    (X : EnrichedObject C Symbol) (a : Item Symbol) : Prop :=
  (∃ c, a ∈ X.labels c) ∨ ∃ b, X.support b ∧ a = .literal b

/-- Embed ordinary enriched clauses with ordinal ports and no local symmetry.
The obligation predicate is the alpha saturation of labels plus support. -/
def ofEnriched {C : Type u} {Symbol : Type v}
    (X : EnrichedObject C Symbol) : Object.{u, v, 0, 0} C Symbol where
  groupoid := Groupoid.discrete C
  port c := Fin (X.clauses c).length
  finite_port c := ⟨List.finRange (X.clauses c).length, fun p => by simp⟩
  portMap h p := ⟨p.val, by
    have he : _ = _ := h.property
    cases he
    exact p.isLt⟩
  port_id _ _ := rfl
  port_comp _ _ _ := rfl
  item c p := (X.clauses c)[p.val]
  value_alpha := by
    intro c d h
    have he := h.property
    cases he
    exact PortTuple.Alpha.refl _
  label_alpha := by
    intro c d h p
    have he := h.property
    cases he
    exact Item.Alpha.refl _
  obligation a := ∃ b, ordinaryObligation X b ∧ Item.Alpha b a
  obligation_alpha := by
    intro a b hab ha
    obtain ⟨x, hx, hxa⟩ := ha
    exact ⟨x, hx, hxa.trans hab⟩
  label_obligation c p := by
    refine ⟨_, Or.inl ⟨c, ?_⟩, Item.Alpha.refl _⟩
    unfold EnrichedObject.labels LabelledClause.labels
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩

theorem ofEnriched_locallyFree {C : Type u} {Symbol : Type v}
    (X : EnrichedObject C Symbol) : (ofEnriched X).LocallyFree := by
  intro c h p _
  exact Groupoid.discreteHom_eq _ _

end Symmetric

end TranscendentalSyntax
