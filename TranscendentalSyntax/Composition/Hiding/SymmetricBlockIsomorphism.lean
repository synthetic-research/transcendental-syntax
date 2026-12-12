import TranscendentalSyntax.Composition.Hiding.SymmetricBlockMaps

/-!
# Block-preserving family isomorphisms

A flat isomorphism preserving the proposed block assignments in both
directions restricts to an outer bijection and local isomorphisms,
provided all blocks on both sides are nonempty. Nonemptiness is needed
to observe the outer assignments, not to recover leaf arrows.

No matching or acceptance data are used yet.
-/

namespace TranscendentalSyntax

universe u w

namespace Symmetric.Family.BlockMap

variable {C : Type u} {n m : Nat}
variable {G : Groupoid.{u, w} C} {B : Fin n → Family C} {D : Fin m → Family C}

/-- A family isomorphism induces inverse functions on the tagged leaves. -/
theorem decoded_left_inv (f : Iso G (Family.flatten B) (Family.flatten D))
    (p : Leaves B) :
    decodedVertex f.backward (decodedVertex f.forward p) = p := by
  let e := BlockIndex.encoding (fun i => (B i).size)
  let d := BlockIndex.encoding (fun i => (D i).size)
  change e.decode (f.backward.vertex
    (d.encode (d.decode (f.forward.vertex (e.encode p))))) = p
  rw [d.encode_decode, f.vertex_left_inv, e.decode_encode]

theorem decoded_right_inv (f : Iso G (Family.flatten B) (Family.flatten D))
    (q : Leaves D) :
    decodedVertex f.forward (decodedVertex f.backward q) = q :=
  decoded_left_inv f.symm q

/-- Both directions of block preservation imply that the block
assignments are inverses, by testing a leaf in every block. -/
theorem block_inverse (f : Iso G (Family.flatten B) (Family.flatten D))
    (v : Fin n → Fin m) (b : Fin m → Fin n)
    (hv : PreservesBlocks f.forward v) (hb : PreservesBlocks f.backward b)
    (hn : ∀ i, 0 < (B i).size) (hm : ∀ j, 0 < (D j).size) :
    (∀ i, b (v i) = i) ∧ (∀ j, v (b j) = j) := by
  constructor
  · intro i
    let p : Leaves B := ⟨i, ⟨0, hn i⟩⟩
    have he := congrArg Sigma.fst (decoded_left_inv f p)
    rw [hb, hv] at he
    exact he
  · intro j
    let q : Leaves D := ⟨j, ⟨0, hm j⟩⟩
    have he := congrArg Sigma.fst (decoded_right_inv f q)
    rw [hv, hb] at he
    exact he

/-- A flat isomorphism gives a bijection on leaves. -/
theorem decoded_bijective (f : Iso G (Family.flatten B) (Family.flatten D)) :
    (∀ p q, decodedVertex f.forward p = decodedVertex f.forward q → p = q) ∧
      ∀ q, ∃ p, decodedVertex f.forward p = q := by
  constructor
  · intro p q h
    have he := congrArg (decodedVertex f.backward) h
    rwa [decoded_left_inv, decoded_left_inv] at he
  · intro q
    exact ⟨decodedVertex f.backward q, decoded_right_inv f q⟩

/-- A bijective leaf map over a bijective outer function has bijective
local vertex functions. Surjectivity uses injectivity of the outer map
to locate the preimage in the correct source block. -/
theorem local_bijective_of_leaf (g : BlockMap G B D)
    (hi : ∀ i j, g.vertex i = g.vertex j → i = j)
    (hl : (∀ p q, g.leafMap p = g.leafMap q → p = q) ∧
      ∀ q, ∃ p, g.leafMap p = q) :
    (∀ i a b, (g.localMap i).vertex a = (g.localMap i).vertex b → a = b) ∧
      ∀ i b, ∃ a, (g.localMap i).vertex a = b := by
  constructor
  · intro i a b h
    have he : g.leafMap ⟨i, a⟩ = g.leafMap ⟨i, b⟩ :=
      congrArg (fun x => (⟨g.vertex i, x⟩ : Leaves D)) h
    have h' := hl.1 ⟨i, a⟩ ⟨i, b⟩ he
    apply Fin.ext
    exact congrArg (fun p : Leaves B => p.2.val) h'
  · intro i b
    obtain ⟨⟨j, a⟩, ha⟩ := hl.2 ⟨g.vertex i, b⟩
    have hji : j = i := hi j i (congrArg Sigma.fst ha)
    subst j
    refine ⟨a, ?_⟩
    apply Fin.ext
    exact congrArg (fun p : Leaves D => p.2.val) ha

/-- Invertibility of all the restrictions, with the given outer
assignments. No replacement of local template arrows occurs. -/
theorem restrict_bijective (f : Iso G (Family.flatten B) (Family.flatten D))
    (v : Fin n → Fin m) (b : Fin m → Fin n)
    (hv : PreservesBlocks f.forward v) (hb : PreservesBlocks f.backward b)
    (hn : ∀ i, 0 < (B i).size) (hm : ∀ j, 0 < (D j).size) :
    (∀ i j, v i = v j → i = j) ∧ (∀ j, ∃ i, v i = j) ∧
    (∀ i a a', ((restrict f.forward v hv).localMap i).vertex a =
      ((restrict f.forward v hv).localMap i).vertex a' → a = a') ∧
    (∀ i q, ∃ p, ((restrict f.forward v hv).localMap i).vertex p = q) := by
  have hinv := block_inverse f v b hv hb hn hm
  have hi : ∀ i j, v i = v j → i = j := by
    intro i j h
    have he := congrArg b h
    rwa [hinv.1, hinv.1] at he
  have hs : ∀ j, ∃ i, v i = j := fun j => ⟨b j, hinv.2 j⟩
  let g := restrict f.forward v hv
  have he : g.leafMap = decodedVertex f.forward :=
    funext (restrict_leafMap f.forward v hv)
  have hl := decoded_bijective f
  have hg : (∀ p q, g.leafMap p = g.leafMap q → p = q) ∧
      ∀ q, ∃ p, g.leafMap p = q := by rw [he]; exact hl
  exact ⟨hi, hs, local_bijective_of_leaf g hi hg⟩

/-- The restriction at every block is a genuine family isomorphism. -/
noncomputable def restrictLocalIso
    (f : Iso G (Family.flatten B) (Family.flatten D))
    (v : Fin n → Fin m) (b : Fin m → Fin n)
    (hv : PreservesBlocks f.forward v) (hb : PreservesBlocks f.backward b)
    (hn : ∀ i, 0 < (B i).size) (hm : ∀ j, 0 < (D j).size)
    (i : Fin n) : Iso G (B i) (D (v i)) :=
  let h := restrict_bijective f v b hv hb hn hm
  Iso.ofBijective ((restrict f.forward v hv).localMap i) (h.2.2.1 i) (h.2.2.2 i)

/-- Flattening the restricted isomorphism recovers the original flat
isomorphism by uniqueness of the inverse. -/
theorem flatten_restrict_iso
    (f : Iso G (Family.flatten B) (Family.flatten D))
    (v : Fin n → Fin m) (b : Fin m → Fin n)
    (hv : PreservesBlocks f.forward v) (hb : PreservesBlocks f.backward b)
    (hn : ∀ i, 0 < (B i).size) (hm : ∀ j, 0 < (D j).size) :
    let h := restrict_bijective f v b hv hb hn hm
    (restrict f.forward v hv).flattenIso h.1 h.2.1 h.2.2.1 h.2.2.2 = f := by
  dsimp only
  apply Iso.eq_of_forward
  exact flatten_restrict f.forward v hv

end Symmetric.Family.BlockMap

end TranscendentalSyntax
