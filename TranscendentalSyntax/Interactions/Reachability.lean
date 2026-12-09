import TranscendentalSyntax.Interactions.Interaction

/-!
# Reachability between instances

Reachability along links (`Interaction.Reaches`) is an equivalence relation on
instance numbers: it is reflexive by definition, and transitive and symmetric
because adjacency is symmetric (`Reaches.trans`, `Reaches.symm`). A map of instance
numbers that sends adjacent instances to instances that reach each other sends
reachable instances to reachable instances (`Reaches.map`); this is how
connectivity passes to expansions and contractions. In a connected interaction any
two instances reach each other (`reaches_of_connected`).

These facts serve expansion and contraction (`Composition/`); they are not results
of the sources.
-/

namespace TranscendentalSyntax

universe u u'

namespace Interaction

variable {ι : Type u} {ι' : Type u'}

theorem Adjacent.symm {δ : Interaction ι} {n m : Nat} (h : δ.Adjacent n m) :
    δ.Adjacent m n := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, hl, h.symm⟩

theorem Reaches.single {δ : Interaction ι} {n m : Nat} (h : δ.Adjacent n m) :
    δ.Reaches n m :=
  .tail (.refl n) h

theorem Reaches.trans {δ : Interaction ι} {a b c : Nat} (hab : δ.Reaches a b)
    (hbc : δ.Reaches b c) : δ.Reaches a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hadj ih => exact .tail ih hadj

theorem Reaches.head {δ : Interaction ι} {a b c : Nat} (hab : δ.Adjacent a b)
    (hbc : δ.Reaches b c) : δ.Reaches a c :=
  (Reaches.single hab).trans hbc

theorem Reaches.symm {δ : Interaction ι} {a b : Nat} (h : δ.Reaches a b) :
    δ.Reaches b a := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact Reaches.head hadj.symm ih

/-- A map of instance numbers that sends adjacent instances to instances that reach
each other sends reachable instances to reachable instances. -/
theorem Reaches.map {δ : Interaction ι} {δ' : Interaction ι'} (f : Nat → Nat)
    (hf : ∀ n m, δ.Adjacent n m → δ'.Reaches (f n) (f m)) {a b : Nat}
    (h : δ.Reaches a b) : δ'.Reaches (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact ih.trans (hf _ _ hadj)

/-- In a connected interaction any two instances reach each other. -/
theorem reaches_of_connected {δ : Interaction ι}
    (h : ∀ n < δ.instances.length, δ.Reaches 0 n) {n m : Nat}
    (hn : n < δ.instances.length) (hm : m < δ.instances.length) : δ.Reaches n m :=
  (h n hn).symm.trans (h m hm)

end Interaction

end TranscendentalSyntax
