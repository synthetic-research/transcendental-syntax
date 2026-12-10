import TranscendentalSyntax.Composition.Hiding.SymmetricBlockIndex
import TranscendentalSyntax.Composition.Hiding.SymmetricFamilyInverse

/-!
# Flattening maps of finite blocks

A block map is an outer instance function together with a family map
on each block. Its leaf map retains the full local template arrow,
not only the induced port permutation. Ordinal encoding is confined
to flatten; the tagged leaf formulas are independent of that encoding.

No matching or acceptance assumptions enter this construction.
-/

namespace TranscendentalSyntax

universe u w

namespace Symmetric.Family

variable {C : Type u} {n m : Nat}

abbrev Leaves (B : Fin n → Family C) :=
  BlockIndex.Leaf (fun i => (B i).size)

def leafTemplate (B : Fin n → Family C) (p : Leaves B) : C :=
  (B p.1).template p.2

/-- A map between nested instance families. -/
structure BlockMap (G : Groupoid.{u, w} C)
    (B : Fin n → Family C) (D : Fin m → Family C) where
  vertex : Fin n → Fin m
  localMap : (i : Fin n) → Map G (B i) (D (vertex i))

namespace BlockMap

variable {G : Groupoid.{u, w} C} {B : Fin n → Family C} {D : Fin m → Family C}

def leafMap (f : BlockMap G B D) (p : Leaves B) : Leaves D :=
  ⟨f.vertex p.1, (f.localMap p.1).vertex p.2⟩

def leafArrow (f : BlockMap G B D) (p : Leaves B) :
    G.hom (leafTemplate B p) (leafTemplate D (f.leafMap p)) :=
  (f.localMap p.1).atVertex p.2

/-- An outer bijection and bijections on all its blocks induce a leaf
bijection, including when some blocks are empty. -/
theorem leafMap_bijective (f : BlockMap G B D)
    (hi : ∀ i j, f.vertex i = f.vertex j → i = j)
    (hs : ∀ j, ∃ i, f.vertex i = j)
    (hli : ∀ i a b, (f.localMap i).vertex a = (f.localMap i).vertex b → a = b)
    (hls : ∀ i b, ∃ a, (f.localMap i).vertex a = b) :
    (∀ p q, f.leafMap p = f.leafMap q → p = q) ∧
      ∀ q, ∃ p, f.leafMap p = q := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he : i = j := hi i j (congrArg Sigma.fst h)
    subst j
    have h' : (f.localMap i).vertex a = (f.localMap i).vertex b := by
      have hh := Sigma.mk.inj_iff.mp h
      exact eq_of_heq hh.2
    have hab := hli i a b h'
    subst b
    rfl
  · rintro ⟨j, b⟩
    obtain ⟨i, rfl⟩ := hs j
    obtain ⟨a, rfl⟩ := hls i b
    exact ⟨⟨i, a⟩, rfl⟩

/-- Flatten a block map to an ordinary family map by conjugating its
leaf map by the two ordinal encodings. The target local arrow is
transported along the decoding/encoding equality. -/
def flatten (f : BlockMap G B D) : Map G (Family.flatten B) (Family.flatten D) where
  vertex j :=
    (BlockIndex.encoding (fun i => (D i).size)).encode
      (f.leafMap ((BlockIndex.encoding (fun i => (B i).size)).decode j))
  atVertex j :=
    let p := (BlockIndex.encoding (fun i => (B i).size)).decode j
    cast (congrArg (fun c => G.hom (leafTemplate B p) c)
      (Family.flatten_template_encode D (f.leafMap p)).symm) (f.leafArrow p)

theorem flatten_vertex_encode (f : BlockMap G B D) (p : Leaves B) :
    f.flatten.vertex ((BlockIndex.encoding (fun i => (B i).size)).encode p) =
      (BlockIndex.encoding (fun i => (D i).size)).encode (f.leafMap p) := by
  exact congrArg (fun q : Leaves B =>
    (BlockIndex.encoding (fun i => (D i).size)).encode (f.leafMap q))
    ((BlockIndex.encoding (fun i => (B i).size)).decode_encode p)

theorem flatten_vertex_bijective (f : BlockMap G B D)
    (h : (∀ p q, f.leafMap p = f.leafMap q → p = q) ∧
      ∀ q, ∃ p, f.leafMap p = q) :
    (∀ i j, f.flatten.vertex i = f.flatten.vertex j → i = j) ∧
      ∀ j, ∃ i, f.flatten.vertex i = j := by
  constructor
  · intro i j he
    apply BlockIndex.decode_injective
    apply h.1
    apply BlockIndex.encode_injective
    exact he
  · intro j
    obtain ⟨p, hp⟩ := h.2 ((BlockIndex.encoding (fun i => (D i).size)).decode j)
    refine ⟨(BlockIndex.encoding (fun i => (B i).size)).encode p, ?_⟩
    rw [flatten_vertex_encode, hp, (BlockIndex.encoding (fun i => (D i).size)).encode_decode]

/-- Flattening of bijective block maps yields a genuine family isomorphism
with the prescribed local arrows. -/
noncomputable def flattenIso (f : BlockMap G B D)
    (hi : ∀ i j, f.vertex i = f.vertex j → i = j)
    (hs : ∀ j, ∃ i, f.vertex i = j)
    (hli : ∀ i a b, (f.localMap i).vertex a = (f.localMap i).vertex b → a = b)
    (hls : ∀ i b, ∃ a, (f.localMap i).vertex a = b) :
    Iso G (Family.flatten B) (Family.flatten D) :=
  let h := f.flatten_vertex_bijective (f.leafMap_bijective hi hs hli hls)
  Iso.ofBijective f.flatten h.1 h.2

/-- The outer instance function is recoverable from the leaf action as
soon as every source block is nonempty. This condition is necessary
for recovering the outer function from leaves alone. -/
theorem vertex_eq_of_leafMap_eq {f g : BlockMap G B D}
    (hn : ∀ i, 0 < (B i).size) (h : f.leafMap = g.leafMap) :
    f.vertex = g.vertex := by
  funext i
  exact congrArg Sigma.fst (congrFun h ⟨i, ⟨0, hn i⟩⟩)

theorem leafMap_eq_of_flatten_vertex_eq {f g : BlockMap G B D}
    (h : f.flatten.vertex = g.flatten.vertex) : f.leafMap = g.leafMap := by
  funext p
  have he := congrFun h ((BlockIndex.encoding (fun i => (B i).size)).encode p)
  rw [flatten_vertex_encode, flatten_vertex_encode] at he
  exact BlockIndex.encode_injective _ _ _ he

theorem vertex_eq_of_flatten_eq {f g : BlockMap G B D}
    (hn : ∀ i, 0 < (B i).size) (h : f.flatten = g.flatten) :
    f.vertex = g.vertex :=
  vertex_eq_of_leafMap_eq hn
    (leafMap_eq_of_flatten_vertex_eq (congrArg Map.vertex h))

/-- A transport changes the type of an arrow, not the arrow itself. -/
private theorem cast_heq_original {α β : Type w} (e : α = β) (a : α) :
    HEq (cast e a) a := by
  cases e
  rfl

private theorem dependent_heq {α : Type} {T : α → Type w}
    (f : (a : α) → T a) {a b : α} (e : a = b) :
    HEq (f a) (f b) := by
  cases e
  rfl

/-- Recover the actual local arrow from the flattened arrow at the
encoded leaf, up to the endpoint transports of the encoding. -/
theorem flatten_atVertex_encode (f : BlockMap G B D) (p : Leaves B) :
    HEq (f.flatten.atVertex ((BlockIndex.encoding (fun i => (B i).size)).encode p))
      (f.leafArrow p) := by
  let e := BlockIndex.encoding (fun i => (B i).size)
  have h : HEq (f.flatten.atVertex (e.encode p))
      (f.leafArrow (e.decode (e.encode p))) :=
    cast_heq_original _ _
  exact h.trans (dependent_heq f.leafArrow (e.decode_encode p))

private theorem map_atVertex_heq {J K : Family C} {f g : Map G J K}
    (h : f = g) (i : Fin J.size) : HEq (f.atVertex i) (g.atVertex i) := by
  cases h
  rfl

/-- Equality of flattened arrows recovers ALL local arrows and the
outer instance function, provided the source blocks are nonempty. -/
theorem eq_of_flatten_eq {f g : BlockMap G B D}
    (hn : ∀ i, 0 < (B i).size) (h : f.flatten = g.flatten) : f = g := by
  have hv := vertex_eq_of_flatten_eq hn h
  have hl := leafMap_eq_of_flatten_vertex_eq (congrArg Map.vertex h)
  have ha (p : Leaves B) : HEq (f.leafArrow p) (g.leafArrow p) :=
    (f.flatten_atVertex_encode p).symm.trans
      ((map_atVertex_heq h _).trans (g.flatten_atVertex_encode p))
  cases f with
  | mk vf lf =>
    cases g with
    | mk vg lg =>
      change vf = vg at hv
      subst vg
      have he : lf = lg := by
        funext i
        apply Map.eq_of_parts
        · funext j
          have hj := congrFun hl ⟨i, j⟩
          change (⟨vf i, (lf i).vertex j⟩ : Leaves D) =
            ⟨vf i, (lg i).vertex j⟩ at hj
          exact eq_of_heq (Sigma.mk.inj_iff.mp hj).2
        · intro j
          exact ha ⟨i, j⟩
      cases he
      rfl

end BlockMap

end Symmetric.Family

end TranscendentalSyntax
