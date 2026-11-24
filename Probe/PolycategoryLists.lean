import Probe.PolycategoryLaws

/-!
# Probe (research only, #58 C3): arrows over a list of formulas (P3b)

Track P, stage P3b. The laws of `Probe/PolycategoryLaws.lean` are for arrows over named entries. In
Shulman's `∗`-polycategories (arXiv 1806.06082, Definition 7.2, here with `X = {0} × N`) the arrows
are over lists of objects. This module has what the passage needs, for any model of the laws.

A **list arrow** over a list `Γ` of colours is a pair of a placement `Θ` with the colours `Γ` and an
arrow over `Θ`. Two are the same (`ListSame`) when a renaming sends the entries of the one, in
order, to those of the other, and the one arrow to the other.
- It is an equivalence relation (`ListSame.refl`, `ListSame.symm`, `ListSame.trans`).
- A list arrow has a representative over every placement of its colours (`exists_listSame`), and it
  is unique up to the equality of arrows (`listSame_iff`). So the list arrows over `Γ` are the
  arrows over any one placement of `Γ`, up to their equality. In the model this can be the root
  placement `(Γ_0, 0), (Γ_1, 1), …` (`exists_root_representative`).
- A permutation of the list reorders the placement and keeps the arrow, and this respects the
  equality (`ListSame.perm`).
- The composition is defined on list arrows: representatives with disjoint names exist
  (`exists_composable`) and the composite does not depend on them (`ListSame.comp`, and
  `ListSame.comp_at` for entries in any position, with the order of the entries of `∘^r_A`).
- The identity is one list arrow over `A, dual A` (`listSame_ident`).

**The passage to Definition 7.2**, with `P(; Γ)` the classes of list arrows over `Γ`, is then:
- the action of a permutation, functorial, is the reordering. The last axiom, equivariance, says
  that the composite does not see the order, which is so as the composition is of arrows;
- each other axiom is the law of that name for representatives with disjoint names. Both its sides
  are arrows over the same entries, so the permutation in it is the one that matches the names.

**Not done.** The classes, and permutations as functions on the positions of a list: the axioms of
Definition 7.2 are not stated in Lean for lists, with their permutations written out. That would
take the positions of the entries of each composite, and (EQ) to move the two or three arrows of an
axiom to names in general position; no further fact about the model.

Scope: abstract, and the localised stellar model of `Experiments/LocalisedStellar` where it is
mentioned; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)

/-! ## Arrows over a list of colours -/

section Lists

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}

/-- **Two arrows over placements of one list of colours are the same list arrow** when a renaming of
the entries sends the one to the other. -/
structure ListSame (D : CyclicOperadData Colour Name Arr Ren) (Θ : List (Colour × Name)) (f : Arr)
    (Θ' : List (Colour × Name)) (f' : Arr) : Prop where
  left : D.Over Θ f
  right : D.Over Θ' f'
  same : ∃ ρ, D.Moves ρ Θ Θ' ∧ D.Same (D.rename ρ f) f'

/-- **A moved placement has the same colours.** -/
theorem CyclicOperadData.Moves.colours {ρ : Ren} {Θ Θ' : List (Colour × Name)}
    (h : D.Moves ρ Θ Θ') : Θ.map Prod.fst = Θ'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons A _ _ ih => simp only [List.map_cons, ih]

/-- **A renaming moves an append onto the two parts.** -/
theorem CyclicOperadData.Moves.append {ρ : Ren} {Γ Γ' Δ Δ' : List (Colour × Name)}
    (h : D.Moves ρ Γ Γ') (h' : D.Moves ρ Δ Δ') : D.Moves ρ (Γ ++ Δ) (Γ' ++ Δ') := by
  induction h with
  | nil => exact h'
  | cons A hw _ ih => exact .cons A hw ih

/-- **And conversely.** -/
theorem CyclicOperadData.Moves.append_inv {ρ : Ren} : ∀ {Γ Γ' Δ Δ' : List (Colour × Name)},
    D.Moves ρ (Γ ++ Δ) (Γ' ++ Δ') → Γ.map Prod.fst = Γ'.map Prod.fst →
      D.Moves ρ Γ Γ' ∧ D.Moves ρ Δ Δ'
  | [], [], _, _, h, _ => ⟨.nil, h⟩
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | (A, w) :: Γ, (A', w') :: Γ', Δ, Δ', h, hl => by
      cases h with
      | cons _ hw t =>
        obtain ⟨h₁, h₂⟩ := CyclicOperadData.Moves.append_inv t (by
          simp only [List.map_cons, List.cons.injEq] at hl
          exact hl.2)
        exact ⟨.cons A hw h₁, h₂⟩

/-- **A renaming moves a permuted placement.** -/
theorem CyclicOperadData.Moves.perm {ρ : Ren} {Θ Θ' Ξ : List (Colour × Name)}
    (h : D.Moves ρ Θ Θ') (p : Θ.Perm Ξ) : ∃ Ξ', Θ'.Perm Ξ' ∧ D.Moves ρ Ξ Ξ' := by
  induction p generalizing Θ' with
  | nil =>
      cases h
      exact ⟨[], .nil, .nil⟩
  | cons c _ ih =>
      cases h with
      | cons A hw t =>
        obtain ⟨Ξ', q, m⟩ := ih t
        exact ⟨_, .cons _ q, .cons A hw m⟩
  | swap c d l =>
      cases h with
      | cons A hw t =>
        cases t with
        | cons B hv t => exact ⟨_, .swap _ _ _, .cons B hv (.cons A hw t)⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨Ξ₁, q₁, m₁⟩ := ih₁ h
      obtain ⟨Ξ₂, q₂, m₂⟩ := ih₂ m₁
      exact ⟨Ξ₂, q₁.trans q₂, m₂⟩

variable (L : CyclicOperadLaws D) {A : Colour} {w w' v v' : Name}
  {Θ Θ' Θ₁ Γ Γ' Δ Δ' Ξ Ξ' : List (Colour × Name)} {f f' f₁ g g' : Arr} {ρ : Ren}

include L

theorem ListSame.refl (hf : D.Over Θ f) : ListSame D Θ f Θ f := by
  obtain ⟨ι, hι⟩ := L.exists_moves rfl (L.over_disjoint hf) (L.over_disjoint hf)
  exact ⟨hf, hf, ι, hι, L.rename_id hι hf⟩

theorem ListSame.symm (h : ListSame D Θ f Θ' f') : ListSame D Θ' f' Θ f := by
  obtain ⟨hf, hf', ρ, hρ, e⟩ := h
  obtain ⟨σ, hσ⟩ := L.exists_moves hρ.colours.symm (L.over_disjoint hf') (L.over_disjoint hf)
  exact ⟨hf', hf, σ, hσ, L.trans (L.rename_congr (L.symm e)) (L.rename_back hρ hσ hf)⟩

theorem ListSame.trans (h : ListSame D Θ f Θ₁ f₁) (h' : ListSame D Θ₁ f₁ Θ' f') :
    ListSame D Θ f Θ' f' := by
  obtain ⟨hf, hf₁, ρ, hρ, e⟩ := h
  obtain ⟨-, hf', σ, hσ, e'⟩ := h'
  obtain ⟨τ, hτ⟩ := L.exists_moves (hρ.colours.trans hσ.colours) (L.over_disjoint hf)
    (L.over_disjoint hf')
  exact ⟨hf, hf', τ, hτ, L.trans (L.symm (L.rename_comp hρ hσ hτ hf))
    (L.trans (L.rename_congr e) e')⟩

/-- **Over one placement, the same list arrow is the same arrow.** -/
theorem listSame_iff (hf : D.Over Θ f) (hf' : D.Over Θ f') :
    ListSame D Θ f Θ f' ↔ D.Same f f' := by
  constructor
  · rintro ⟨-, -, ρ, hρ, e⟩
    exact L.trans (L.symm (L.rename_id hρ hf)) e
  · intro e
    obtain ⟨ι, hι⟩ := L.exists_moves rfl (L.over_disjoint hf) (L.over_disjoint hf)
    exact ⟨hf, hf', ι, hι, L.trans (L.rename_id hι hf) e⟩

/-- **A list arrow has a representative over every placement of its colours.** It is unique, by
`listSame_iff`. -/
theorem exists_listSame (hf : D.Over Θ f) (hc : Θ.map Prod.fst = Θ'.map Prod.fst)
    (hd : D.Disjoint Θ') : ∃ f', ListSame D Θ f Θ' f' := by
  obtain ⟨ρ, hρ⟩ := L.exists_moves hc (L.over_disjoint hf) hd
  exact ⟨_, hf, L.rename_over hρ hf, ρ, hρ, L.refl _⟩

/-- **Permutations**: a permutation of the list acts by reordering the placement, and keeps the
arrow. It respects the equality of list arrows: when the two placements are reordered alike, by a
renaming that sends the one to the other. -/
theorem ListSame.perm (h : ListSame D Θ f Θ' f') (p : Θ.Perm Ξ) :
    ∃ Ξ', Θ'.Perm Ξ' ∧ ListSame D Ξ f Ξ' f' := by
  obtain ⟨hf, hf', ρ, hρ, e⟩ := h
  obtain ⟨Ξ', q, m⟩ := hρ.perm p
  exact ⟨Ξ', q, L.exchange p hf, L.exchange q hf', ρ, m, e⟩

/-- **Composition is well defined on list arrows**, along the entries at the head: representatives
with disjoint names give the same list arrow. This is (EQ). -/
theorem ListSame.comp (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ' ++ Δ')))
    (hf : ListSame D ((A, w) :: Γ) f ((A, w') :: Γ') f')
    (hg : ListSame D ((D.dual A, v) :: Δ) g ((D.dual A, v') :: Δ') g') :
    ListSame D (Γ ++ Δ) (D.comp A w v f g) (Γ' ++ Δ') (D.comp A w' v' f' g') := by
  obtain ⟨f₀, f₁, ρ, hρ, e⟩ := hf
  obtain ⟨g₀, g₁, σ, hσ, e'⟩ := hg
  have c := L.comp_over hap f₀ g₀
  have c' := L.comp_over hap' f₁ g₁
  have hc : (Γ ++ Δ).map Prod.fst = (Γ' ++ Δ').map Prod.fst := by
    have h₁ := hρ.colours
    have h₂ := hσ.colours
    simp only [List.map_cons, List.cons.injEq, true_and] at h₁ h₂
    rw [List.map_append, List.map_append, h₁, h₂]
  obtain ⟨τ, hτ⟩ := L.exists_moves hc (L.over_disjoint c) (L.over_disjoint c')
  exact ⟨c, c', τ, hτ, L.trans (L.symm (L.equivariance hap hap' f₀ g₀ hρ hσ hτ))
    (L.comp_congr e e')⟩

/-- **And total**: any two list arrows have representatives with disjoint names. -/
theorem exists_composable (hf : D.Over ((A, w) :: Γ) f) (hg : D.Over ((D.dual A, v) :: Δ) g) :
    ∃ v' Δ' g', ListSame D ((D.dual A, v) :: Δ) g ((D.dual A, v') :: Δ') g' ∧
      D.Disjoint ((A, w) :: (D.dual A, v') :: (Γ ++ Δ')) := by
  obtain ⟨Ξ, hΞ, hd⟩ := L.exists_fresh (D.dual A :: Δ.map Prod.fst) (L.over_disjoint hf)
  match Ξ, hΞ with
  | (E, v') :: Δ', hΞ =>
    simp only [List.map_cons, List.cons.injEq] at hΞ
    obtain ⟨rfl, hΔ⟩ := hΞ
    have hd' : D.Disjoint ((A, w) :: (D.dual A, v') :: (Γ ++ Δ')) :=
      L.disjoint_perm (.cons _ List.perm_middle) hd
    have hd'' : D.Disjoint ((D.dual A, v') :: Δ') := CyclicOperadLaws.disjoint_of_snd_sublist (by
      simp only [List.map_cons, List.map_append]
      exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hd'
    obtain ⟨g', h⟩ := exists_listSame L hg (by simp only [List.map_cons, hΔ]) hd''
    exact ⟨v', Δ', g', h, hd'⟩

/-- **The composition in any position**, with the order of the entries of `∘^r_A` in Definition 7.2:
for `f` over `Δ₁, A, Δ₂` and `g` over `Ξ₁, dual A, Ξ₂`, the composite is over `Δ₁, Δ₂, Ξ₁, Ξ₂`. -/
theorem ListSame.comp_at {Δ₁ Δ₂ Ξ₁ Ξ₂ Δ₁' Δ₂' Ξ₁' Ξ₂' : List (Colour × Name)}
    (hΔ₁ : Δ₁.map Prod.fst = Δ₁'.map Prod.fst) (hΞ₁ : Ξ₁.map Prod.fst = Ξ₁'.map Prod.fst)
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: ((Δ₁ ++ Δ₂) ++ (Ξ₁ ++ Ξ₂))))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: ((Δ₁' ++ Δ₂') ++ (Ξ₁' ++ Ξ₂'))))
    (hf : ListSame D (Δ₁ ++ (A, w) :: Δ₂) f (Δ₁' ++ (A, w') :: Δ₂') f')
    (hg : ListSame D (Ξ₁ ++ (D.dual A, v) :: Ξ₂) g (Ξ₁' ++ (D.dual A, v') :: Ξ₂') g') :
    ListSame D ((Δ₁ ++ Δ₂) ++ (Ξ₁ ++ Ξ₂)) (D.comp A w v f g)
      ((Δ₁' ++ Δ₂') ++ (Ξ₁' ++ Ξ₂')) (D.comp A w' v' f' g') := by
  have key : ∀ {E : Colour} {y y' : Name} {Θ₁ Θ₂ Θ₁' Θ₂' : List (Colour × Name)} {k k' : Arr},
      Θ₁.map Prod.fst = Θ₁'.map Prod.fst →
      ListSame D (Θ₁ ++ (E, y) :: Θ₂) k (Θ₁' ++ (E, y') :: Θ₂') k' →
        ListSame D ((E, y) :: (Θ₁ ++ Θ₂)) k ((E, y') :: (Θ₁' ++ Θ₂')) k' := by
    intro E y y' Θ₁ Θ₂ Θ₁' Θ₂' k k' hc h
    obtain ⟨hk, hk', ρ, hρ, e⟩ := h
    obtain ⟨m₁, m₂⟩ := hρ.append_inv hc
    cases m₂ with
    | cons _ hy t =>
      exact ⟨L.exchange List.perm_middle hk, L.exchange List.perm_middle hk', ρ,
        .cons E hy (m₁.append t), e⟩
  exact ListSame.comp L hap hap' (key hΔ₁ hf) (key hΞ₁ hg)

/-- **The identity is one list arrow**, over `dual A, A`, at whatever names. -/
theorem listSame_ident {ident : Colour → Name → Name → Arr} (U : CyclicOperadUnitLaws D ident)
    {x y x' y' : Name} (h : D.apart x y) (h' : D.apart x' y') :
    ListSame D [(D.dual A, x), (A, y)] (ident A x y) [(D.dual A, x'), (A, y')] (ident A x' y') := by
  have hi := U.ident_over (A := A) h
  have hi' := U.ident_over (A := A) h'
  obtain ⟨ρ, hρ⟩ := L.exists_moves (Θ := [(D.dual A, x), (A, y)]) (Θ' := [(D.dual A, x'), (A, y')])
    rfl (L.over_disjoint hi) (L.over_disjoint hi')
  exact ⟨hi, hi', ρ, hρ, U.rename_ident hρ⟩

end Lists

/-! ## In the model -/

section Model

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Over : Placement → RawConstellation signature → Prop} {Θ : Placement}
  {f : RawConstellation signature}

/-- **Every list arrow of the model has a representative over the root placement** of its formulas,
unique up to `PlainSiteEquivalent` (`listSame_iff`). -/
theorem exists_root_representative (K : ClosedClass hMGU Over) (hf : Over Θ f) :
    ∃ f', ListSame (arrowData hMGU Over) Θ f (rootPlacement (Θ.map Prod.fst) 0) f' :=
  exists_listSame (D := arrowData hMGU Over) K.laws hf (map_fst_rootPlacement _ _).symm
    (rootPlacement_apart _ _)

end Model

end TranscendentalSyntax.MLL.ProbeMultiplicative
