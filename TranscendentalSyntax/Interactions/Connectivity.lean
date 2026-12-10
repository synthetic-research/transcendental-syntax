import TranscendentalSyntax.Interactions.Interaction

/-!
# Connectivity

Reachability along links is an equivalence on instance numbers (`Reaches.trans`,
`Reaches.symm`). It is carried along any map of instance numbers that carries adjacency
(`Reaches.map`), in particular from an interaction to one with more links (`Reaches.mono`).
A path from a set of instances to its outside crosses it by a link (`Reaches.exists_crossing`).

No source statement is proved here.
-/

namespace TranscendentalSyntax

universe u

namespace Interaction

variable {ι : Type u} {δ δ' : Interaction ι} {n m k : Nat}

theorem Adjacent.symm (h : δ.Adjacent n m) : δ.Adjacent m n := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, hl, h.symm⟩

theorem Reaches.single (h : δ.Adjacent n m) : δ.Reaches n m :=
  .tail (.refl n) h

theorem Reaches.trans (h₁ : δ.Reaches n m) (h₂ : δ.Reaches m k) : δ.Reaches n k := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hadj ih => exact .tail ih hadj

theorem Reaches.symm (h : δ.Reaches n m) : δ.Reaches m n := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact (Reaches.single hadj.symm).trans ih

/-- Reachability is carried along a map of instance numbers that carries adjacency. -/
theorem Reaches.map (f : Nat → Nat) (hf : ∀ {a b}, δ.Adjacent a b → δ'.Adjacent (f a) (f b))
    (h : δ.Reaches n m) : δ'.Reaches (f n) (f m) := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact .tail ih (hf hadj)

/-- Reachability survives adding links. -/
theorem Reaches.mono (hsub : ∀ l ∈ δ.links, l ∈ δ'.links) (h : δ.Reaches n m) :
    δ'.Reaches n m :=
  Reaches.map id (fun ⟨l, hl, h⟩ => ⟨l, hsub l hl, h⟩) h

/-- A path from inside a set of instances to its outside crosses it by a link. -/
theorem Reaches.exists_crossing {S : Nat → Prop} (h : δ.Reaches n m) (hn : S n) (hm : ¬ S m) :
    ∃ l ∈ δ.links, (S l.1.inst ∧ ¬ S l.2.inst) ∨ (S l.2.inst ∧ ¬ S l.1.inst) := by
  induction h with
  | refl => exact absurd hn hm
  | @tail a b hab hadj ih =>
      by_cases ha : S a
      · obtain ⟨l, hl, h⟩ := hadj
        refine ⟨l, hl, ?_⟩
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁ ▸ ha, h₂ ▸ hm⟩
        · exact Or.inr ⟨h₂ ▸ ha, h₁ ▸ hm⟩
      · exact ih ha

end Interaction

end TranscendentalSyntax
