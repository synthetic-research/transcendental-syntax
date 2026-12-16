import TranscendentalSyntax.Composition.Hiding.SymmetricBlockIndex
import TranscendentalSyntax.Composition.Hiding.SymmetricPresentations

/-!
# Two-layer matching expansion

First work with a tagged family of presentations over one leaf object.
An outer matching acts only on the disjoint union of their boundaries.
Expand by retaining the inner links and adding these outer links.
The flat family uses the existing finite block encoding.

This construction is combinatorial: it does not yet identify the
outer matching with a presentation over hide(A)(X)+W, or assert
acceptance, selected-label preservation or staged unification.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation.Blocks

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol} {n : Nat}

/-- Tagged occurrences, retaining the original block and leaf identity. -/
abbrev Ports (B : Fin n → Presentation X) :=
  (i : Fin n) × Family.Ports X (B i).family

abbrev FlatFamily (B : Fin n → Presentation X) :=
  Family.flatten (fun i => (B i).family)

abbrev FlatPorts (B : Fin n → Presentation X) :=
  Family.Ports X (FlatFamily B)

private theorem sigma_snd_heq {I : Type u} {T : I → Type z}
    {p q : Sigma T} (h : p = q) : HEq p.2 q.2 := by
  cases h
  rfl

/-- Decode a flat occurrence into its original block and local port. -/
def unpack (B : Fin n → Presentation X) (p : FlatPorts B) : Ports B :=
  let q := (BlockIndex.encoding (fun i => (B i).family.size)).decode p.1
  ⟨q.1, ⟨q.2, p.2⟩⟩

theorem unpack_injective (B : Fin n → Presentation X)
    (p q : FlatPorts B) (h : unpack B p = unpack B q) : p = q := by
  have hv : p.1 = q.1 := by
    apply BlockIndex.decode_injective
    exact congrArg (fun r : Ports B =>
      (⟨r.1, r.2.1⟩ : BlockIndex.Leaf (fun i => (B i).family.size))) h
  cases p with
  | mk i a =>
    cases q with
    | mk j b =>
      change i = j at hv
      subst j
      have hp : HEq (unpack B ⟨i, a⟩).2 (unpack B ⟨i, b⟩).2 :=
        sigma_snd_heq h
      have he := eq_of_heq hp
      have ha : a = b := eq_of_heq (sigma_snd_heq he)
      subst b
      rfl

/-- Encode a tagged occurrence by the inverse ordinal transport. -/
def pack (B : Fin n → Presentation X) (p : Ports B) : FlatPorts B :=
  let q : BlockIndex.Leaf (fun i => (B i).family.size) := ⟨p.1, p.2.1⟩
  ⟨(BlockIndex.encoding (fun i => (B i).family.size)).encode q,
    cast (congrArg X.port
      (Family.flatten_template_encode (fun i => (B i).family) q).symm) p.2.2⟩

private theorem transported_port {I : Type} {T : I → Type z}
    {i j : I} (h : i = j) (p : T j) :
    (⟨i, cast (congrArg T h.symm) p⟩ : Sigma T) = ⟨j, p⟩ := by
  cases h
  rfl

theorem unpack_pack (B : Fin n → Presentation X) (p : Ports B) :
    unpack B (pack B p) = p := by
  let q : BlockIndex.Leaf (fun i => (B i).family.size) := ⟨p.1, p.2.1⟩
  let e := BlockIndex.encoding (fun i => (B i).family.size)
  let T := fun r : BlockIndex.Leaf (fun i => (B i).family.size) =>
    X.port ((B r.1).family.template r.2)
  have he := transported_port (T := T) (e.decode_encode q) p.2.2
  exact congrArg (fun r : Sigma T => (⟨r.1.1, ⟨r.1.2, r.2⟩⟩ : Ports B)) he

theorem pack_unpack (B : Fin n → Presentation X) (p : FlatPorts B) :
    pack B (unpack B p) = p :=
  unpack_injective B _ _ (unpack_pack B _)

/-- Inner links lie entirely within one block. -/
def inner (B : Fin n → Presentation X) (p q : Ports B) : Prop :=
  ∃ r : Family.Ports X (B p.1).family,
    (B p.1).linked p.2 r ∧ q = ⟨p.1, r⟩

theorem inner_symmetric (B : Fin n → Presentation X) {p q : Ports B}
    (h : inner B p q) : inner B q p := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨p.2, (B p.1).symmetric hr, rfl⟩

theorem inner_irreflexive (B : Fin n → Presentation X) (p : Ports B) :
    ¬ inner B p p := by
  rintro ⟨r, hr, he⟩
  have h : p.2 = r := eq_of_heq (sigma_snd_heq he)
  exact (B p.1).irreflexive p.2 (h.symm ▸ hr)

theorem inner_unique (B : Fin n → Presentation X) {p q r : Ports B}
    (hq : inner B p q) (hr : inner B p r) : q = r := by
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨b, hb, rfl⟩ := hr
  exact congrArg (fun t => Sigma.mk p.1 t) ((B p.1).unique_partner ha hb)

theorem inner_same_block (B : Fin n → Presentation X) {p q : Ports B}
    (h : inner B p q) : p.1 = q.1 := by
  obtain ⟨r, _, rfl⟩ := h
  rfl

/-- The inner boundary before the outer matching is imposed. -/
def Free (B : Fin n → Presentation X) (p : Ports B) : Prop :=
  ∀ q, ¬ inner B p q

theorem free_iff (B : Fin n → Presentation X) (p : Ports B) :
    Free B p ↔ ∀ q, ¬ (B p.1).linked p.2 q := by
  constructor
  · intro h q hq
    exact h ⟨p.1, q⟩ ⟨q, hq, rfl⟩
  · intro h q hq
    obtain ⟨r, hr, _⟩ := hq
    exact h r hr

abbrev OuterPorts (B : Fin n → Presentation X) := {p : Ports B // Free B p}

/-- An outer matching on the actual inner boundary only. -/
structure Outer (B : Fin n → Presentation X) where
  linked : OuterPorts B → OuterPorts B → Prop
  symmetric : ∀ {p q}, linked p q → linked q p
  irreflexive : ∀ p, ¬ linked p p
  unique_partner : ∀ {p q r}, linked p q → linked p r → q = r

variable {B : Fin n → Presentation X}

/-- Lift an outer link to tagged occurrences, forgetting boundary proofs. -/
def outerLink (O : Outer B) (p q : Ports B) : Prop :=
  ∃ (hp : Free B p) (hq : Free B q), O.linked ⟨p, hp⟩ ⟨q, hq⟩

/-- No inner edge can share an endpoint with an outer edge. -/
theorem inner_outer_disjoint (O : Outer B) {p q r : Ports B}
    (hi : inner B p q) (ho : outerLink O p r) : False := by
  obtain ⟨hp, _, _⟩ := ho
  exact hp q hi

def expandedLink (O : Outer B) (p q : Ports B) : Prop :=
  inner B p q ∨ outerLink O p q

theorem expanded_symmetric (O : Outer B) {p q : Ports B}
    (h : expandedLink O p q) : expandedLink O q p := by
  rcases h with hi | ⟨hp, hq, ho⟩
  · exact Or.inl (inner_symmetric B hi)
  · exact Or.inr ⟨hq, hp, O.symmetric ho⟩

theorem expanded_irreflexive (O : Outer B) (p : Ports B) :
    ¬ expandedLink O p p := by
  rintro (hi | ⟨hp, _, ho⟩)
  · exact inner_irreflexive B p hi
  · exact O.irreflexive ⟨p, hp⟩ ho

theorem expanded_unique (O : Outer B) {p q r : Ports B}
    (hq : expandedLink O p q) (hr : expandedLink O p r) : q = r := by
  rcases hq with hi | ho
  · rcases hr with hj | hj
    · exact inner_unique B hi hj
    · exact (inner_outer_disjoint O hi hj).elim
  · rcases hr with hj | hj
    · exact (inner_outer_disjoint O hj ho).elim
    · obtain ⟨hp, hq, h1⟩ := ho
      obtain ⟨_, hr, h2⟩ := hj
      exact congrArg Subtype.val
        (O.unique_partner (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) (r := ⟨r, hr⟩) h1 h2)

/-- The flattened presentation is an actual matching, not merely a graph
of potential links. -/
def expand (O : Outer B) : Presentation X where
  family := FlatFamily B
  linked p q := expandedLink O (unpack B p) (unpack B q)
  symmetric h := expanded_symmetric O h
  irreflexive p := expanded_irreflexive O (unpack B p)
  unique_partner hq hr := unpack_injective B _ _ (expanded_unique O hq hr)

/-- A tagged occurrence is free after expansion iff it was free inside
and has no outer partner. -/
theorem expanded_free_iff (O : Outer B) (p : Ports B) :
    (∀ q, ¬ expandedLink O p q) ↔
      ∃ hp : Free B p, ∀ q : OuterPorts B, ¬ O.linked ⟨p, hp⟩ q := by
  constructor
  · intro h
    have hp : Free B p := fun q hi => h q (Or.inl hi)
    exact ⟨hp, fun q ho => h q.val (Or.inr ⟨hp, q.property, ho⟩)⟩
  · rintro ⟨hp, h⟩ q (hi | ⟨_, hq, ho⟩)
    · exact hp q hi
    · exact h ⟨q, hq⟩ ho

/-- The surviving outer boundary and the direct flat boundary have
the same actual ports. -/
abbrev OuterBoundary (O : Outer B) :=
  {p : OuterPorts B // ∀ q, ¬ O.linked p q}

def boundaryToFlat (O : Outer B) (p : OuterBoundary O) :
    Boundary (expand O) :=
  ⟨pack B p.val.val, by
    intro q h
    change expandedLink O (unpack B (pack B p.val.val)) (unpack B q) at h
    rw [unpack_pack] at h
    exact ((expanded_free_iff O p.val.val).mpr ⟨p.val.property, p.property⟩) _ h⟩

def boundaryFromFlat (O : Outer B) (p : Boundary (expand O)) :
    OuterBoundary O :=
  let h : ∀ q, ¬ expandedLink O (unpack B p.val) q := by
    intro q hq
    apply p.property (pack B q)
    change expandedLink O (unpack B p.val) (unpack B (pack B q))
    rwa [unpack_pack]
  let hp : Free B (unpack B p.val) := fun q hi => h q (Or.inl hi)
  ⟨⟨unpack B p.val, hp⟩, fun q ho => h q.val (Or.inr ⟨hp, q.property, ho⟩)⟩

theorem boundaryFromFlat_toFlat (O : Outer B) (p : OuterBoundary O) :
    boundaryFromFlat O (boundaryToFlat O p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  exact unpack_pack B _

theorem boundaryToFlat_fromFlat (O : Outer B) (p : Boundary (expand O)) :
    boundaryToFlat O (boundaryFromFlat O p) = p := by
  apply Subtype.ext
  exact pack_unpack B _

end Symmetric.Presentation.Blocks

end TranscendentalSyntax
