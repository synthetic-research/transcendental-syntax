import TranscendentalSyntax.Composition.Hiding.SymmetricFamilies

/-!
# Finite block indices

The leaf indices of a finite family of finite blocks are dependent pairs.
An explicit ordinal encoding permits reuse of Family without imposing
any equality of block sizes or conflating distinct uses. Zero-sized blocks
are permitted here; nonemptiness is used separately for arrow restriction.
-/

namespace TranscendentalSyntax

universe u

namespace Symmetric

namespace BlockIndex

/-- The total number of leaves, recursively in outer instance order. -/
def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, s => s 0 + total (fun i : Fin n => s i.succ)

/-- A tagged leaf index. -/
abbrev Leaf {n : Nat} (s : Fin n → Nat) := (i : Fin n) × Fin (s i)

/-- A finite ordinal encoding of the dependent leaf set. -/
structure Encoding {n : Nat} (s : Fin n → Nat) where
  encode : Leaf s → Fin (total s)
  decode : Fin (total s) → Leaf s
  decode_encode : ∀ p, decode (encode p) = p
  encode_decode : ∀ j, encode (decode j) = j

/-- Encode the leaves in block order; within each block retain the
original ordinal order. -/
def encoding : {n : Nat} → (s : Fin n → Nat) → Encoding s
  | 0, _ => {
      encode := fun p => Fin.elim0 p.1
      decode := fun j => Fin.elim0 j
      decode_encode := fun p => Fin.elim0 p.1
      encode_decode := fun j => Fin.elim0 j }
  | n + 1, s => by
      let b := encoding (fun i : Fin n => s i.succ)
      let enc : Leaf s → Fin (total s) := fun p =>
        Fin.cases (motive := fun i => Fin (s i) → Fin (total s))
          (fun j => ⟨j.val, by
            change j.val < s 0 + total (fun i : Fin n => s i.succ)
            have := j.isLt
            omega⟩)
          (fun i j => ⟨s 0 + (b.encode ⟨i, j⟩).val, by
            change s 0 + (b.encode ⟨i, j⟩).val <
              s 0 + total (fun i : Fin n => s i.succ)
            have := (b.encode ⟨i, j⟩).isLt
            omega⟩) p.1 p.2
      let dec : Fin (total s) → Leaf s := fun j =>
        if h : j.val < s 0 then ⟨0, ⟨j.val, h⟩⟩
        else
          let k : Fin (total (fun i : Fin n => s i.succ)) :=
            ⟨j.val - s 0, by
              have hj := j.isLt
              change j.val < s 0 + total (fun i : Fin n => s i.succ) at hj
              omega⟩
          let p := b.decode k
          ⟨p.1.succ, p.2⟩
      refine ⟨enc, dec, ?_, ?_⟩
      · rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j : Fin (s i),
          dec (enc ⟨i, j⟩) = ⟨i, j⟩) ?_ (fun k => ?_) i j
        · intro j
          simp [enc, dec, j.isLt]
        · intro j
          have hnot : ¬ s 0 + (b.encode ⟨k, j⟩).val < s 0 := by omega
          have he : (⟨s 0 + (b.encode ⟨k, j⟩).val - s 0, by
              have := (b.encode ⟨k, j⟩).isLt
              omega⟩ : Fin (total (fun i : Fin n => s i.succ))) =
              b.encode ⟨k, j⟩ := by
            apply Fin.ext
            simp
          simp only [enc, Fin.cases_succ, dec, hnot, dite_false]
          change (let p := b.decode (⟨s 0 + (b.encode ⟨k, j⟩).val - s 0, by
            have := (b.encode ⟨k, j⟩).isLt
            omega⟩ : Fin (total (fun i : Fin n => s i.succ)))
            ; (⟨p.1.succ, p.2⟩ : Leaf s)) = ⟨k.succ, j⟩
          rw [he, b.decode_encode]
      · intro j
        by_cases h : j.val < s 0
        · apply Fin.ext
          simp [dec, h, enc]
        · let k : Fin (total (fun i : Fin n => s i.succ)) :=
            ⟨j.val - s 0, by
              have hj := j.isLt
              change j.val < s 0 + total (fun i : Fin n => s i.succ) at hj
              omega⟩
          change enc (dec j) = j
          simp only [dec, h, dite_false]
          change enc ⟨(b.decode k).1.succ, (b.decode k).2⟩ = j
          apply Fin.ext
          simp only [enc, Fin.cases_succ]
          rw [b.encode_decode]
          change s 0 + (j.val - s 0) = j.val
          omega

theorem encode_injective {n : Nat} (s : Fin n → Nat) (p q : Leaf s)
    (h : (encoding s).encode p = (encoding s).encode q) : p = q := by
  have he := congrArg (encoding s).decode h
  rwa [(encoding s).decode_encode, (encoding s).decode_encode] at he

theorem decode_injective {n : Nat} (s : Fin n → Nat) (i j : Fin (total s))
    (h : (encoding s).decode i = (encoding s).decode j) : i = j := by
  have he := congrArg (encoding s).encode h
  rwa [(encoding s).encode_decode, (encoding s).encode_decode] at he

end BlockIndex

namespace Family

variable {C : Type u} {n : Nat}

/-- Flatten a family of families, with the ordinal encoding used only
to present the dependent leaf set as an existing Family. -/
def flatten (B : Fin n → Family C) : Family C where
  size := BlockIndex.total (fun i => (B i).size)
  template j :=
    let p := (BlockIndex.encoding (fun i => (B i).size)).decode j
    (B p.1).template p.2

theorem flatten_template_encode (B : Fin n → Family C)
    (p : BlockIndex.Leaf (fun i => (B i).size)) :
    (flatten B).template ((BlockIndex.encoding (fun i => (B i).size)).encode p) =
      (B p.1).template p.2 := by
  change (let q := (BlockIndex.encoding (fun i => (B i).size)).decode
    ((BlockIndex.encoding (fun i => (B i).size)).encode p)
    ; (B q.1).template q.2) = (B p.1).template p.2
  rw [(BlockIndex.encoding (fun i => (B i).size)).decode_encode]

end Family

end Symmetric

end TranscendentalSyntax
