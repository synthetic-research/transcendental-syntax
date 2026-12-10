import TranscendentalSyntax.Composition.Hiding.Adequacy

/-!
# The algebra of hiding: congruence, and hiding twice

This module draws two consequences of hiding adequacy on sets
(`EnrichedObject.hiding_resolventsAgree`, the paper's Theorem `thm:HA`, item 1), with every
symbol selected in the final execution.

* **Congruence for hiding** (the paper's Theorem `thm:algebra`, item (ii), F47). If `X ≡E Y` for
  the private symbols `P`, then `Hide_A(X) ≡E Hide_A(Y)` for `P ∪ A`
  (`EnrichedObject.ContextEquivE.hide`). Against a context `W` with no symbol of `P ∪ A`, the
  execution of `W ⊎ Hide_A(X)` has the resolvents of `W ⊎ X` by hiding adequacy, which has
  those of `W ⊎ Y` by hypothesis, which has those of `W ⊎ Hide_A(Y)` by hiding adequacy. The
  paper states it for one symbol `c` (`EnrichedObject.ContextEquivE.hide_symbol`).
* **Hiding twice, on sets** (the paper's Remark `rem:adequacy-gives`, F49). Against every context
  with no symbol of `A ∪ D`, `Hide_D(Hide_A(X))` and `Hide_{A ∪ D}(X)` give executions with the
  same resolvents (`EnrichedObject.hide_hide_resolventsAgree`), by three applications of hiding
  adequacy; so the two hidings are `≡E` for `A ∪ D`
  (`EnrichedObject.hide_hide_contextEquivE`). Neither `A` and `D` disjoint nor any count is
  needed.
* `≡E` is symmetric and transitive (`EnrichedObject.ContextEquivE.symm`,
  `EnrichedObject.ContextEquivE.trans`).

Sources: the paper's Theorem `thm:algebra`, item (ii), the congruence of `≡E` for hiding (F47),
and its Remark `rem:adequacy-gives` (F49). Contexts come first in the unions, as in
`EnrichedObject.ContextEquivE`. Not proved here: the congruences for union in item (ii), the
congruence of `≡N` for hiding under rigidity, and items (i) and (iii) to (vi) of the theorem.
-/

namespace TranscendentalSyntax

universe u v

namespace EnrichedObject

variable {Symbol : Type v} [DecidableEq Symbol] {ι ι' ι'' κ : Type u}

theorem ContextEquivE.symm {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) : ContextEquivE P Y X :=
  fun κ W hW => (h κ W hW).symm

theorem ContextEquivE.trans {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} {Z : EnrichedObject ι'' Symbol} (h : ContextEquivE P X Y)
    (h' : ContextEquivE P Y Z) : ContextEquivE P X Z :=
  fun κ W hW => (h κ W hW).trans (h' κ W hW)

/-- **Congruence of `≡E` for hiding** (the paper's Theorem `thm:algebra`, item (ii), F47). If
`X ≡E Y` for the private symbols `P`, then hiding any selection `A` gives
`Hide_A(X) ≡E Hide_A(Y)` for `P ∪ A`. -/
theorem ContextEquivE.hide {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) (A : Symbol → Prop) :
    ContextEquivE (fun s => P s ∨ A s) (X.hide A) (Y.hide A) := by
  intro κ W hW
  have hWA : W.Avoids A := hW.mono fun _ hs => Or.inr hs
  have hWP : W.Avoids P := hW.mono fun _ hs => Or.inl hs
  exact (hiding_resolventsAgree (X := X) (B := fun _ => True) (fun _ _ => trivial) hWA).trans
    ((h κ W hWP).trans
      (hiding_resolventsAgree (X := Y) (B := fun _ => True) (fun _ _ => trivial) hWA).symm)

/-- The congruence for hiding one symbol `c`, as the paper states it: `Hide_c(X) ≡E Hide_c(Y)`
for `P ∪ {c}`. A selection is a set of symbols, read with both signs. -/
theorem ContextEquivE.hide_symbol {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) (c : Symbol) :
    ContextEquivE (fun s => P s ∨ s = c) (X.hide (· = c)) (Y.hide (· = c)) :=
  h.hide (· = c)

/-- **Hiding twice, on sets** (the paper's Remark `rem:adequacy-gives`, F49). Against a context
with no symbol of `A ∪ D`, with every symbol selected, `W ⊎ Hide_D(Hide_A(X))` and
`W ⊎ Hide_{A ∪ D}(X)` have executions with the same resolvents: both have those of `W ⊎ X`. -/
theorem hide_hide_resolventsAgree (X : EnrichedObject ι Symbol) (A D : Symbol → Prop)
    {W : EnrichedObject κ Symbol} (hW : W.Avoids fun s => A s ∨ D s) :
    ResolventsAgree (W.union ((X.hide A).hide D)) (fun _ => True)
      (W.union (X.hide fun s => A s ∨ D s)) (fun _ => True) := by
  have hWA : W.Avoids A := hW.mono fun _ hs => Or.inl hs
  have hWD : W.Avoids D := hW.mono fun _ hs => Or.inr hs
  exact (hiding_resolventsAgree (X := X.hide A) (A := D) (B := fun _ => True)
      (fun _ _ => trivial) hWD).trans
    ((hiding_resolventsAgree (X := X) (A := A) (B := fun _ => True) (fun _ _ => trivial)
      hWA).trans
    (hiding_resolventsAgree (X := X) (A := fun s => A s ∨ D s) (B := fun _ => True)
      (fun _ _ => trivial) hW).symm)

/-- **The two hidings are `≡E`** for `A ∪ D` (the paper's Remark `rem:adequacy-gives`, F49):
`Hide_D(Hide_A(X)) ≡E Hide_{A ∪ D}(X)`. -/
theorem hide_hide_contextEquivE (X : EnrichedObject ι Symbol) (A D : Symbol → Prop) :
    ContextEquivE (fun s => A s ∨ D s) ((X.hide A).hide D) (X.hide fun s => A s ∨ D s) :=
  fun _ _ hW => hide_hide_resolventsAgree X A D hW

end EnrichedObject

end TranscendentalSyntax
