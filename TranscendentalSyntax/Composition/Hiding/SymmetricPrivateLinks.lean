import TranscendentalSyntax.Composition.Hiding.SymmetricMatchingExpansion
import TranscendentalSyntax.Composition.Hiding.SymmetricBlockComponents
import TranscendentalSyntax.Composition.Hiding.SymmetricBlockIsomorphism

/-!
# Intrinsic recognition of private links

A private edge is a matching edge whose source label is a literal
with head in A. Alpha-renaming preserves this predicate. For a
two-layer matching whose inner edges are private and whose outer
edges are not, the private graph recovers the original inner graph.

The hypotheses are deliberately stated on the generic two-layer
construction. Their discharge for an actual staged hiding object
is a separate step, using selected labels and contextual normality.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol}

/-- A label has a selected head, independently of its arguments. -/
def HasHead (A : Symbol → Prop) (a : Item Symbol) : Prop :=
  ∃ b : Literal Symbol, a = .literal b ∧ A b.symbol

theorem hasHead_of_alpha {A : Symbol → Prop} {a b : Item Symbol}
    (h : Item.Alpha a b) (ha : HasHead A a) : HasHead A b := by
  obtain ⟨c, rfl, hc⟩ := ha
  obtain ⟨r, _, hr, _⟩ := h
  exact ⟨c.rename r, hr.symm, hc⟩

def PrivateLink (D : Presentation X) (A : Symbol → Prop)
    (p q : Family.Ports X D.family) : Prop :=
  D.linked p q ∧ HasHead A (D.label p)

namespace Iso

variable {D E : Presentation X}

theorem privateLink_map (f : Iso D E) {A : Symbol → Prop}
    {p q : Family.Ports X D.family} (h : D.PrivateLink A p q) :
    E.PrivateLink A (Family.Map.portMap X f.familyIso.forward p)
      (Family.Map.portMap X f.familyIso.forward q) :=
  ⟨(f.linked_iff p q).mp h.1, hasHead_of_alpha (f.label_alpha p) h.2⟩

end Iso

namespace Blocks

variable {n m : Nat} {B : Fin n → Presentation X} {D : Fin m → Presentation X}

/-- The label of a tagged occurrence is its original leaf label. -/
def taggedLabel (p : Ports B) : Item Symbol :=
  (B p.1).label p.2

theorem taggedLabel_unpack (O : Outer B) (p : FlatPorts B) :
    taggedLabel (unpack B p) = (expand O).label p := rfl

/-- Every inner edge is private, and every outer edge is nonprivate.
Only heads are used for classification, not the value substitutions. -/
structure Separates (O : Outer B) (A : Symbol → Prop) : Prop where
  inner_head : ∀ p q, inner B p q → HasHead A (taggedLabel p)
  outer_not_head : ∀ p q, outerLink O p q → ¬ HasHead A (taggedLabel p)

/-- The hypothesis on inner edges follows from local selectedness. -/
theorem inner_head_of_selected (A : Symbol → Prop)
    (hs : ∀ i, (B i).Selected A) {p q : Ports B} (h : inner B p q) :
    HasHead A (taggedLabel p) := by
  obtain ⟨r, hr, _⟩ := h
  obtain ⟨a, _, ha, _, hA, _⟩ := hs p.1 p.2 r hr
  exact ⟨a, ha, hA⟩

/-- Recognize inner links in the flattened matching by their labels. -/
theorem privateLink_iff_inner (O : Outer B) (A : Symbol → Prop)
    (h : Separates O A) (p q : FlatPorts B) :
    (expand O).PrivateLink A p q ↔ inner B (unpack B p) (unpack B q) := by
  constructor
  · rintro ⟨hl, hh⟩
    change expandedLink O (unpack B p) (unpack B q) at hl
    rcases hl with hi | ho
    · exact hi
    · exact (h.outer_not_head _ _ ho hh).elim
  · intro hi
    exact ⟨Or.inl hi, h.inner_head _ _ hi⟩

/-- Project a tagged occurrence to its tagged leaf. -/
def portLeaf (p : Ports B) : Leaf B := ⟨p.1, p.2.1⟩

theorem portLeaf_unpack (p : FlatPorts B) :
    portLeaf (unpack B p) =
      (BlockIndex.encoding (fun i => (B i).family.size)).decode p.1 := rfl

theorem innerAdjacent_iff_ports (p q : Leaf B) :
    InnerAdjacent B p q ↔ ∃ a b : Ports B,
      inner B a b ∧ portLeaf a = p ∧ portLeaf b = q := by
  constructor
  · rintro ⟨i, j, k, rfl, rfl, h⟩
    obtain ⟨a, b, hab, ha, hb⟩ := h
    exact ⟨⟨i, a⟩, ⟨i, b⟩, ⟨b, hab, rfl⟩,
      congrArg (fun t => Sigma.mk i t) ha,
      congrArg (fun t => Sigma.mk i t) hb⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    obtain ⟨r, hr, rfl⟩ := h
    exact ⟨a.1, a.2.1, r.1, rfl, rfl, ⟨a.2, r, hr, rfl, rfl⟩⟩

/-- Private adjacency in the flat presentation is exactly inner
adjacency on the decoded leaf indices. -/
theorem innerAdjacent_iff_private (O : Outer B) (A : Symbol → Prop)
    (h : Separates O A) (p q : Leaf B) :
    InnerAdjacent B p q ↔ ∃ a b : FlatPorts B,
      (expand O).PrivateLink A a b ∧
      (BlockIndex.encoding (fun i => (B i).family.size)).decode a.1 = p ∧
      (BlockIndex.encoding (fun i => (B i).family.size)).decode b.1 = q := by
  rw [innerAdjacent_iff_ports]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    refine ⟨pack B a, pack B b, ?_, ?_, ?_⟩
    · apply (privateLink_iff_inner O A h _ _).mpr
      rwa [unpack_pack, unpack_pack]
    · rw [← portLeaf_unpack, unpack_pack]
      exact ha
    · rw [← portLeaf_unpack, unpack_pack]
      exact hb
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨unpack B a, unpack B b, (privateLink_iff_inner O A h _ _).mp hab,
      ha, hb⟩

/-- Decoding the image vertex agrees with the decoded flat vertex
function, when a port over the original leaf is given. -/
theorem decodedVertex_of_port
    (f : Family.Map X.groupoid (FlatFamily B) (FlatFamily D))
    (a : FlatPorts B) :
    (BlockIndex.encoding (fun i => (D i).family.size)).decode
      (Family.Map.portMap X f a).1 =
    Family.BlockMap.decodedVertex f
      ((BlockIndex.encoding (fun i => (B i).family.size)).decode a.1) := by
  unfold Family.BlockMap.decodedVertex
  rw [(BlockIndex.encoding (fun i => (B i).family.size)).encode_decode]
  rfl

/-- A matching isomorphism transports the intrinsically recognized
inner adjacency, with no separate block-preservation assumption. -/
theorem innerAdjacent_map_of_iso (O : Outer B) (P : Outer D)
    (A : Symbol → Prop) (hO : Separates O A) (hP : Separates P A)
    (f : Iso (expand O) (expand P)) {p q : Leaf B}
    (h : InnerAdjacent B p q) :
    InnerAdjacent D (Family.BlockMap.decodedVertex f.familyIso.forward p)
      (Family.BlockMap.decodedVertex f.familyIso.forward q) := by
  obtain ⟨a, b, hab, ha, hb⟩ := (innerAdjacent_iff_private O A hO p q).mp h
  apply (innerAdjacent_iff_private P A hP _ _).mpr
  refine ⟨Family.Map.portMap X f.familyIso.forward a,
    Family.Map.portMap X f.familyIso.forward b, f.privateLink_map hab, ?_, ?_⟩
  · exact (decodedVertex_of_port (B := B) (D := D) f.familyIso.forward a).trans
      (congrArg (Family.BlockMap.decodedVertex f.familyIso.forward) ha)
  · exact (decodedVertex_of_port (B := B) (D := D) f.familyIso.forward b).trans
      (congrArg (Family.BlockMap.decodedVertex f.familyIso.forward) hb)

/-- The forced outer block assignment of an expanded matching arrow. -/
def isoBlock (O : Outer B) (P : Outer D) (f : Iso (expand O) (expand P))
    (hn : ∀ i, 0 < (B i).family.size) : Fin n → Fin m :=
  inducedBlock (B := B) (D := D) (Family.BlockMap.decodedVertex f.familyIso.forward) hn

theorem iso_preservesBlocks (O : Outer B) (P : Outer D)
    (A : Symbol → Prop) (hO : Separates O A) (hP : Separates P A)
    (f : Iso (expand O) (expand P))
    (hn : ∀ i, 0 < (B i).family.size) (hc : ∀ i, (B i).Connected) :
    Family.BlockMap.PreservesBlocks f.familyIso.forward (isoBlock O P f hn) :=
  preservesBlocks_of_innerAdjacent f.familyIso.forward hn hc
    (fun _ _ h => innerAdjacent_map_of_iso O P A hO hP f h)

/-- Every expanded matching arrow restricts to actual local family
isomorphisms when private heads distinguish the two layers. -/
noncomputable def restrictPrivateIso (O : Outer B) (P : Outer D)
    (A : Symbol → Prop) (hO : Separates O A) (hP : Separates P A)
    (f : Iso (expand O) (expand P))
    (hn : ∀ i, 0 < (B i).family.size) (hc : ∀ i, (B i).Connected)
    (hm : ∀ j, 0 < (D j).family.size) (hd : ∀ j, (D j).Connected)
    (i : Fin n) :
    Family.Iso X.groupoid (B i).family (D (isoBlock O P f hn i)).family :=
  Family.BlockMap.restrictLocalIso f.familyIso (isoBlock O P f hn)
    (isoBlock P O f.symm hm)
    (iso_preservesBlocks O P A hO hP f hn hc)
    (iso_preservesBlocks P O A hP hO f.symm hm hd) hn hm i

/-- The outer assignments derived from private links are mutually inverse.
No independent block permutation is supplied by the caller. -/
theorem isoBlock_inverse (O : Outer B) (P : Outer D)
    (A : Symbol → Prop) (hO : Separates O A) (hP : Separates P A)
    (f : Iso (expand O) (expand P))
    (hn : ∀ i, 0 < (B i).family.size) (hc : ∀ i, (B i).Connected)
    (hm : ∀ j, 0 < (D j).family.size) (hd : ∀ j, (D j).Connected) :
    (∀ i, isoBlock P O f.symm hm (isoBlock O P f hn i) = i) ∧
      (∀ j, isoBlock O P f hn (isoBlock P O f.symm hm j) = j) :=
  Family.BlockMap.block_inverse f.familyIso (isoBlock O P f hn)
    (isoBlock P O f.symm hm)
    (iso_preservesBlocks O P A hO hP f hn hc)
    (iso_preservesBlocks P O A hP hO f.symm hm hd) hn hm

end Blocks

end Symmetric.Presentation

end TranscendentalSyntax
