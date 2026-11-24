/-!
# The localised stellar model: the laws of a coloured cyclic operad, as an interface

Records of the laws of a coloured cyclic operad with an involution on the colours, entries only and
with no quotient, of its tensors and cotensors, of arrows over lists of colours, and the arrows up
to the equality. This is an experimental interface for the model's laws: the records are the forms
in which the localised stellar model's modules ((V0) in #58, C3) state their results, and the
derived facts and the quotient exist only to state and transfer those laws, not as a general theory
of cyclic operads or polycategories. The module does not import the model; its instances are in
`LocalisedStellar.ArrowOperad` and `LocalisedStellar.ArrowTensor`. Like the model, it is in the
experiments (role X).

**The records and the definitions they transcribe.**
- `CyclicOperadData` and `CyclicOperadLaws`, without units, and `CyclicOperadUnitLaws`, with units:
  colours, names, arrows over a list of entries (each a colour at a name), an equality of arrows
  `Same`, renamings, and the composition of two arrows along an entry of colour `A` of the one and
  an entry of colour `dual A` of the other. The form (named entries, partial composition) is that of
  Curien and Obradović (arXiv 1602.07502, Definition 1), "C–O" below, who have one colour. The
  colours and their involution are those of Shulman's `X`-ary `∗`-polycategories (arXiv 1806.06082,
  Definition 7.2), here with `X = {0} × N`, the right-sided case. The fields: `dual_dual` is the
  strict involution on the objects; `refl`, `symm`, `trans`, `over_congr`, `rename_congr` and
  `comp_congr` are the equality of arrows, which is equality of elements of a set in the sources;
  `apart_symm`, `over_disjoint` and `exists_fresh` are the names; `exchange` makes the entries a set
  (C–O); `rename_over`, `rename_id`, `rename_comp` and `exists_moves` are the functor of C–O on the
  bijections of entries that keep the colours; `comp_over` is `x ∘ y` of C–O; `assoc` is (A1),
  `comm` is (CO) and `equivariance` is (EQ) of C–O; `ident_over`, `ident_symm` (Notation 1 of C–O),
  `rename_ident` (U3) and `unit` (U1) are the units.
- `IsTensor` and `IsCotensor`: Shulman's Definition 2.9, read entries-only: a tensor of `A` and `B`
  is a colour `P` with an arrow over `P, A^⊥, B^⊥` such that composition with it, from the arrows
  over `P^⊥, Λ` to those over `A^⊥, B^⊥, Λ`, is injective and surjective up to `Same`, for every
  `Λ`; a cotensor is a tensor of the duals (`isCotensor_iff`).
- `ListSame`: two arrows over placements of one list of colours are the same list arrow when a
  renaming sends the entries of the one, in order, to those of the other, and the one arrow to the
  other.
- The quotient: `Arrows Θ`, the arrows over `Θ` up to `Same` (`cls_eq_iff`), with renaming
  (`renameQ`), exchange (`permQ`), composition (`compQ`) and identities (`identQ`).

**What follows from the laws**, abstractly. The renamed arrow depends on the new entries only
(`rename_independent`, `rename_back`); (A2) (`parallel`) and (U2) (`unit_left`), as in Lemma 1 of
C–O; the composition does not depend on the names of the cut entries (`comp_independent`). A
tensor's bijection is natural in the other entries, by (A1), and in the names, by (EQ)
(`IsTensor.natural`, `IsTensor.natural_rename`), and does not depend on the names at which it is
stated (`IsTensor.rename`). List arrows form an equivalence relation, have a representative over
every placement of their colours, unique up to `Same`, and compose, whatever the representatives
(`exists_listSame`, `listSame_iff`, `ListSame.comp`, `ListSame.comp_at`, `exists_composable`). In
the quotient the laws are equalities: renaming and exchange are functorial and commute, and (A1),
(A2), (CO), (EQ), (U1), (U2) and (U3) hold (`compQ_assoc`, `compQ_parallel`, `compQ_comm`,
`compQ_renameQ`, `compQ_identQ`, `identQ_compQ`, `renameQ_identQ`), with exchanges that bring the
cut entries first and put the entries of the two sides in one order.

**What it does not say.** These are laws, not a general theory: there is no freeness, no coherence
law, no units of a tensor. Composition is partial: the names of the two cut entries and of all the
other entries must be apart, where C–O ask less and Shulman's composition is total. The entries are
lists, up to permutation, not finite sets (C–O) nor positions with permutations (Shulman);
Definition 7.2 is not instantiated literally here: its records are in
`LocalisedStellar.StarPolycategoryLaws`, its instance in `LocalisedStellar.ArrowStarPolycategory`.
As in both sources there are arrows over the empty list.

**Changes from the research proofs.** The records and their consequences are those of the probes
`Probe/PolycategoryLaws.lean`, `Probe/PolycategoryTensor.lean` (the abstract part),
`Probe/PolycategoryLists.lean` (the abstract part) and `Probe/PolycategoryQuotient.lean` (the
abstract part), of branch `research/c3-v0-formula-associativity`, unchanged, here in a module of
their own, apart from their instances: the plan put all the law records in one abstract module, and
they are in two (`LocalisedStellar.LawRecords` and this one) for size and focus.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## A coloured cyclic operad, with no quotient -/

section CyclicOperad

/-- **The data of a coloured cyclic operad** with an involution on the colours, entries only, with
no quotient: colours, names, arrows and renamings. -/
structure CyclicOperadData (Colour Name Arr Ren : Type) where
  /-- The involution on the colours. -/
  dual : Colour → Colour
  /-- Two names that may be used together. -/
  apart : Name → Name → Prop
  /-- The renaming sends the first name to the second. -/
  sends : Ren → Name → Name → Prop
  /-- The renaming of an arrow. -/
  rename : Ren → Arr → Arr
  /-- The arrow has the entries of the list, each a colour at a name. -/
  Over : List (Colour × Name) → Arr → Prop
  /-- The equality of arrows. -/
  Same : Arr → Arr → Prop
  /-- `comp A w v f g` is the composition of `f` and `g` along the entry of colour `A` at `w` of `f`
  and the entry of colour `dual A` at `v` of `g`. -/
  comp : Colour → Name → Name → Arr → Arr → Arr

namespace CyclicOperadData

variable {Colour Name Arr Ren : Type} (D : CyclicOperadData Colour Name Arr Ren)

/-- **The names of the entries are pairwise apart.** -/
def Disjoint (Θ : List (Colour × Name)) : Prop := Θ.Pairwise fun c d => D.apart c.2 d.2

/-- **A renaming moves a list of entries onto another one**: the same colours in the same order,
each name sent to the new one. -/
inductive Moves (ρ : Ren) : List (Colour × Name) → List (Colour × Name) → Prop where
  | nil : Moves ρ [] []
  | cons (A : Colour) {w w' : Name} (h : D.sends ρ w w') {Θ Θ' : List (Colour × Name)}
      (t : Moves ρ Θ Θ') : Moves ρ ((A, w) :: Θ) ((A, w') :: Θ')

end CyclicOperadData

/-- **The laws of a coloured cyclic operad without units**, with no quotient: the equality of arrows
is an equivalence relation that everything respects, and the laws hold up to it. The header says
which axiom of the sources each field is. -/
structure CyclicOperadLaws {Colour Name Arr Ren : Type} (D : CyclicOperadData Colour Name Arr Ren) :
    Prop where
  dual_dual : ∀ A, D.dual (D.dual A) = A
  apart_symm : ∀ {w v}, D.apart w v → D.apart v w
  refl : ∀ f, D.Same f f
  symm : ∀ {f g}, D.Same f g → D.Same g f
  trans : ∀ {f g h}, D.Same f g → D.Same g h → D.Same f h
  over_congr : ∀ {Θ f f'}, D.Same f f' → (D.Over Θ f ↔ D.Over Θ f')
  over_disjoint : ∀ {Θ f}, D.Over Θ f → D.Disjoint Θ
  /-- The entries are a set. -/
  exchange : ∀ {Θ Θ' f}, Θ.Perm Θ' → D.Over Θ f → D.Over Θ' f
  /-- Every bijection of entries that keeps the colours is one of a renaming. -/
  exists_moves : ∀ {Θ Θ'}, Θ.map Prod.fst = Θ'.map Prod.fst → D.Disjoint Θ → D.Disjoint Θ' →
    ∃ ρ, D.Moves ρ Θ Θ'
  /-- There are fresh names, for any list of colours. -/
  exists_fresh : ∀ {Θ} (l : List Colour), D.Disjoint Θ →
    ∃ Ξ, Ξ.map Prod.fst = l ∧ D.Disjoint (Θ ++ Ξ)
  rename_over : ∀ {ρ Θ Θ' f}, D.Moves ρ Θ Θ' → D.Over Θ f → D.Over Θ' (D.rename ρ f)
  rename_congr : ∀ {ρ f f'}, D.Same f f' → D.Same (D.rename ρ f) (D.rename ρ f')
  rename_id : ∀ {ρ Θ f}, D.Moves ρ Θ Θ → D.Over Θ f → D.Same (D.rename ρ f) f
  rename_comp : ∀ {ρ σ τ Θ Θ₁ Θ' f}, D.Moves ρ Θ Θ₁ → D.Moves σ Θ₁ Θ' → D.Moves τ Θ Θ' →
    D.Over Θ f → D.Same (D.rename σ (D.rename ρ f)) (D.rename τ f)
  comp_over : ∀ {A w v Γ Δ f g}, D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)) →
    D.Over ((A, w) :: Γ) f → D.Over ((D.dual A, v) :: Δ) g → D.Over (Γ ++ Δ) (D.comp A w v f g)
  comp_congr : ∀ {A w v f f' g g'}, D.Same f f' → D.Same g g' →
    D.Same (D.comp A w v f g) (D.comp A w v f' g')
  /-- (A1), sequential associativity. -/
  assoc : ∀ {A B w v u z Γ Δ Λ f g h},
    D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))) →
    D.Over ((A, w) :: Γ) f → D.Over ((D.dual A, v) :: (B, u) :: Δ) g →
    D.Over ((D.dual B, z) :: Λ) h →
      D.Same (D.comp B u z (D.comp A w v f g) h) (D.comp A w v f (D.comp B u z g h))
  /-- (CO), commutativity. -/
  comm : ∀ {A w v Γ Δ f g}, D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)) →
    D.Over ((A, w) :: Γ) f → D.Over ((D.dual A, v) :: Δ) g →
      D.Same (D.comp A w v f g) (D.comp (D.dual A) v w g f)
  /-- (EQ), equivariance. -/
  equivariance : ∀ {A w v w' v' Γ Δ Γ' Δ' f g σ₁ σ₂ σ},
    D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)) →
    D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ' ++ Δ')) →
    D.Over ((A, w) :: Γ) f → D.Over ((D.dual A, v) :: Δ) g →
    D.Moves σ₁ ((A, w) :: Γ) ((A, w') :: Γ') →
    D.Moves σ₂ ((D.dual A, v) :: Δ) ((D.dual A, v') :: Δ') → D.Moves σ (Γ ++ Δ) (Γ' ++ Δ') →
      D.Same (D.comp A w' v' (D.rename σ₁ f) (D.rename σ₂ g)) (D.rename σ (D.comp A w v f g))

/-- **The laws of a coloured cyclic operad with units**: the units are arrows over an entry and its
dual. -/
structure CyclicOperadUnitLaws {Colour Name Arr Ren : Type}
    (D : CyclicOperadData Colour Name Arr Ren) (ident : Colour → Name → Name → Arr) : Prop
    extends CyclicOperadLaws D where
  ident_over : ∀ {A x y}, D.apart x y → D.Over [(D.dual A, x), (A, y)] (ident A x y)
  /-- `id_{x,y} = id_{y,x}`, with the dual colour. -/
  ident_symm : ∀ A x y, D.Same (ident A x y) (ident (D.dual A) y x)
  /-- (U3). -/
  rename_ident : ∀ {ρ A x y x' y'}, D.Moves ρ [(D.dual A, x), (A, y)] [(D.dual A, x'), (A, y')] →
    D.Same (D.rename ρ (ident A x y)) (ident A x' y')
  /-- (U1). -/
  unit : ∀ {ρ A w x y Γ f}, D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ) →
    D.Over ((A, w) :: Γ) f → D.Moves ρ ((A, w) :: Γ) ((A, y) :: Γ) →
      D.Same (D.comp A w x f (ident A x y)) (D.rename ρ f)

namespace CyclicOperadLaws

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}
  (L : CyclicOperadLaws D) {A B : Colour} {w w' v v' u z : Name}
  {Γ Δ Λ Θ Θ' : List (Colour × Name)} {f g h : Arr} {ρ σ σ₁ σ₂ : Ren}

include L

/-- **Apart names, up to the order.** -/
theorem disjoint_perm (p : Θ.Perm Θ') (h : D.Disjoint Θ) : D.Disjoint Θ' :=
  (List.Perm.pairwise_iff (fun {_ _} hxy => L.apart_symm hxy) p).mp h

omit L in
/-- **Apart names, of a part of the names.** -/
theorem disjoint_of_snd_sublist (s : (Θ'.map Prod.snd).Sublist (Θ.map Prod.snd))
    (h : D.Disjoint Θ) : D.Disjoint Θ' := by
  have h' := (List.pairwise_map (f := Prod.snd) (R := D.apart) (l := Θ)).mpr h
  exact (List.pairwise_map (f := Prod.snd) (R := D.apart) (l := Θ')).mp (h'.sublist s)

/-- **The renamed arrow depends on the new entries only.** -/
theorem rename_independent (hρ : D.Moves ρ Θ Θ') (hσ : D.Moves σ Θ Θ') (hf : D.Over Θ f) :
    D.Same (D.rename ρ f) (D.rename σ f) := by
  obtain ⟨ι, hι⟩ := L.exists_moves rfl (L.over_disjoint hf) (L.over_disjoint hf)
  exact L.trans (L.rename_congr (L.symm (L.rename_id hι hf))) (L.rename_comp hι hρ hσ hf)

/-- **A renaming and one back.** -/
theorem rename_back (hρ : D.Moves ρ Θ Θ') (hσ : D.Moves σ Θ' Θ) (hf : D.Over Θ f) :
    D.Same (D.rename σ (D.rename ρ f)) f := by
  obtain ⟨ι, hι⟩ := L.exists_moves rfl (L.over_disjoint hf) (L.over_disjoint hf)
  exact L.trans (L.rename_comp hρ hσ hι hf) (L.rename_id hι hf)

/-- **(A2), parallel associativity**: from (A1) and (CO). -/
theorem parallel
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))))
    (hf : D.Over ((A, w) :: (B, u) :: Γ) f) (hg : D.Over ((D.dual A, v) :: Δ) g)
    (hh : D.Over ((D.dual B, z) :: Λ) h) :
    D.Same (D.comp B u z (D.comp A w v f g) h) (D.comp A w v (D.comp B u z f h) g) := by
  -- the entries of the four compositions
  have hap₁ : D.Disjoint ((A, w) :: (D.dual A, v) :: (((B, u) :: Γ) ++ Δ)) := by
    refine disjoint_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append, List.cons_append]
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
      (List.sublist_append_left _ _)))))
  have hap₂ : D.Disjoint ((D.dual A, v) :: (D.dual (D.dual A), w) :: (B, u) :: (D.dual B, z) ::
      (Δ ++ (Γ ++ Λ))) := by
    have p : ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))).Perm
        ((D.dual A, v) :: (A, w) :: (B, u) :: (D.dual B, z) :: (Δ ++ (Γ ++ Λ))) := by
      refine (List.Perm.swap _ _ _).trans (((List.Perm.cons _ (.cons _ ?_)).cons _).cons _)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right Λ
    refine disjoint_of_snd_sublist ?_ (L.disjoint_perm p hap)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hap₃ : D.Disjoint ((B, u) :: (D.dual B, z) :: (((A, w) :: Γ) ++ Λ)) := by
    have h₁ : D.Disjoint ((A, w) :: (B, u) :: (D.dual B, z) :: (Γ ++ Λ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ ((List.Sublist.refl _).append
        (List.sublist_append_right _ _)))))
    exact L.disjoint_perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) h₁
  have hap₄ : D.Disjoint ((A, w) :: (D.dual A, v) :: ((Γ ++ Λ) ++ Δ)) := by
    have h₁ : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ (Δ ++ Λ))) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
    refine L.disjoint_perm (.cons _ (.cons _ ?_)) h₁
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left Γ
  have hf' : D.Over ((D.dual (D.dual A), w) :: (B, u) :: Γ) f := by
    rw [L.dual_dual]
    exact hf
  have hfh : D.Over ((A, w) :: (Γ ++ Λ)) (D.comp B u z f h) :=
    L.comp_over (Γ := (A, w) :: Γ) hap₃ (L.exchange (List.Perm.swap _ _ _) hf) hh
  have e₁ := L.comp_congr (A := B) (w := u) (v := z) (L.comm hap₁ hf hg) (L.refl h)
  exact L.trans (L.trans e₁ (L.assoc hap₂ hg hf' hh)) (L.symm (L.comm hap₄ hfh hg))

/-- **The composition does not depend on the names of the cut entries**: the case of (EQ) in which
the other entries are kept. -/
theorem comp_independent (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ ++ Δ))) (hf : D.Over ((A, w) :: Γ) f)
    (hg : D.Over ((D.dual A, v) :: Δ) g) (h₁ : D.Moves σ₁ ((A, w) :: Γ) ((A, w') :: Γ))
    (h₂ : D.Moves σ₂ ((D.dual A, v) :: Δ) ((D.dual A, v') :: Δ)) :
    D.Same (D.comp A w' v' (D.rename σ₁ f) (D.rename σ₂ g)) (D.comp A w v f g) := by
  have hc := L.comp_over hap hf hg
  obtain ⟨ι, hι⟩ := L.exists_moves rfl (L.over_disjoint hc) (L.over_disjoint hc)
  exact L.trans (L.equivariance hap hap' hf hg h₁ h₂ hι) (L.rename_id hι hc)

end CyclicOperadLaws

namespace CyclicOperadUnitLaws

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}
  {ident : Colour → Name → Name → Arr} (L : CyclicOperadUnitLaws D ident) {A : Colour}
  {w x y : Name} {Γ : List (Colour × Name)} {f : Arr} {ρ : Ren}

include L

/-- **(U2)**: from (U1) and (CO). -/
theorem unit_left (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ))
    (hf : D.Over ((A, w) :: Γ) f) (hρ : D.Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    D.Same (D.comp (D.dual A) x w (ident A x y) f) (D.rename ρ f) := by
  have hxy : D.apart x y :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hap).2).1 (A, y) List.mem_cons_self
  have hap' : D.Disjoint ((A, w) :: (D.dual A, x) :: (Γ ++ [(A, y)])) :=
    L.disjoint_perm (((List.perm_append_singleton (A, y) Γ).symm.cons _).cons _) hap
  exact L.trans (L.symm (L.comm hap' hf (L.ident_over hxy))) (L.unit hap hf hρ)

end CyclicOperadUnitLaws

end CyclicOperad

/-! ## Tensors and cotensors of colours -/

section Abstract

open CyclicOperadLaws (disjoint_of_snd_sublist)

variable {Colour Name Arr Ren : Type}

/-- **A tensor of the colours `A` and `B`** (Shulman, Definition 2.9, entries only): a colour `P`
and an arrow `t` over `P` and the duals of `A` and `B`, such that the composition with it, from the
arrows over `dual P, Λ` to those over `dual A, dual B, Λ`, is injective and surjective, up to the
equality of arrows, for every `Λ`. -/
structure IsTensor (D : CyclicOperadData Colour Name Arr Ren) (A B P : Colour) (a b p : Name)
    (t : Arr) : Prop where
  over : D.Over [(P, p), (D.dual A, a), (D.dual B, b)] t
  injective : ∀ {v Λ h h'},
    D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ) →
    D.Over ((D.dual P, v) :: Λ) h → D.Over ((D.dual P, v) :: Λ) h' →
      D.Same (D.comp P p v t h) (D.comp P p v t h') → D.Same h h'
  surjective : ∀ {v Λ k},
    D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ) →
    D.Over ((D.dual A, a) :: (D.dual B, b) :: Λ) k →
      ∃ h, D.Over ((D.dual P, v) :: Λ) h ∧ D.Same (D.comp P p v t h) k

/-- **A cotensor of `A` and `B`**: an arrow `t` over `dual P` and `A` and `B`, such that the
composition with it, from the arrows over `P, Λ` to those over `A, B, Λ`, is injective and
surjective. -/
structure IsCotensor (D : CyclicOperadData Colour Name Arr Ren) (A B P : Colour) (a b p : Name)
    (t : Arr) : Prop where
  over : D.Over [(D.dual P, p), (A, a), (B, b)] t
  injective : ∀ {v Λ h h'}, D.Disjoint ((D.dual P, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    D.Over ((P, v) :: Λ) h → D.Over ((P, v) :: Λ) h' →
      D.Same (D.comp (D.dual P) p v t h) (D.comp (D.dual P) p v t h') → D.Same h h'
  surjective : ∀ {v Λ k}, D.Disjoint ((D.dual P, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    D.Over ((A, a) :: (B, b) :: Λ) k →
      ∃ h, D.Over ((P, v) :: Λ) h ∧ D.Same (D.comp (D.dual P) p v t h) k

variable {D : CyclicOperadData Colour Name Arr Ren} (L : CyclicOperadLaws D) {A B C P : Colour}
  {a b p a' b' p' v v' u z : Name} {Λ Ξ : List (Colour × Name)} {t g h : Arr} {ρ τ σ : Ren}

include L

/-- **A cotensor is a tensor of the duals.** -/
theorem isCotensor_iff :
    IsCotensor D A B P a b p t ↔ IsTensor D (D.dual A) (D.dual B) (D.dual P) a b p t := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [L.dual_dual, L.dual_dual]
      exact h₁
    · intro v Λ h h'
      rw [L.dual_dual, L.dual_dual, L.dual_dual]
      exact h₂
    · intro v Λ k
      rw [L.dual_dual, L.dual_dual, L.dual_dual]
      exact h₃
  · rintro ⟨h₁, h₂, h₃⟩
    rw [L.dual_dual, L.dual_dual] at h₁
    simp only [L.dual_dual] at h₂ h₃
    exact ⟨h₁, h₂, h₃⟩

/-- **The composition with a tensor's arrow is an arrow over the duals.** -/
theorem IsTensor.comp_over (T : IsTensor D A B P a b p t)
    (hap : D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ))
    (hh : D.Over ((D.dual P, v) :: Λ) h) :
    D.Over ((D.dual A, a) :: (D.dual B, b) :: Λ) (D.comp P p v t h) :=
  L.comp_over (Γ := [(D.dual A, a), (D.dual B, b)]) hap T.over hh

/-- **The bijection is natural in the other entries**: it commutes with the composition with any
arrow, along any entry of `Λ`. This is (A1), as the bijection is a composition. -/
theorem IsTensor.natural (T : IsTensor D A B P a b p t)
    (hap : D.Disjoint ((P, p) :: (D.dual P, v) :: (C, u) :: (D.dual C, z) ::
      ([(D.dual A, a), (D.dual B, b)] ++ (Λ ++ Ξ))))
    (hh : D.Over ((D.dual P, v) :: (C, u) :: Λ) h) (hg : D.Over ((D.dual C, z) :: Ξ) g) :
    D.Same (D.comp C u z (D.comp P p v t h) g) (D.comp P p v t (D.comp C u z h g)) :=
  L.assoc hap T.over hh hg

/-- **And in the names**: it commutes with renaming. This is (EQ). -/
theorem IsTensor.natural_rename (T : IsTensor D A B P a b p t)
    (hap : D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ))
    (hap' : D.Disjoint ((P, p') :: (D.dual P, v') :: (D.dual A, a') :: (D.dual B, b') :: Ξ))
    (hh : D.Over ((D.dual P, v) :: Λ) h)
    (hρ : D.Moves ρ [(P, p), (D.dual A, a), (D.dual B, b)]
      [(P, p'), (D.dual A, a'), (D.dual B, b')])
    (hτ : D.Moves τ ((D.dual P, v) :: Λ) ((D.dual P, v') :: Ξ))
    (hσ : D.Moves σ ((D.dual A, a) :: (D.dual B, b) :: Λ)
      ((D.dual A, a') :: (D.dual B, b') :: Ξ)) :
    D.Same (D.comp P p' v' (D.rename ρ t) (D.rename τ h)) (D.rename σ (D.comp P p v t h)) :=
  L.equivariance (Γ := [(D.dual A, a), (D.dual B, b)])
    (Γ' := [(D.dual A, a'), (D.dual B, b')]) hap hap' T.over hh hρ hτ hσ

/-- **Being a tensor's arrow respects the equality.** -/
theorem IsTensor.congr {t t' : Arr} (e : D.Same t t') (T : IsTensor D A B P a b p t) :
    IsTensor D A B P a b p t' where
  over := (L.over_congr e).mp T.over
  injective hap hh hh' e' := T.injective hap hh hh'
    (L.trans (L.comp_congr e (L.refl _)) (L.trans e' (L.comp_congr (L.symm e) (L.refl _))))
  surjective hap hk := by
    obtain ⟨h, hh, e'⟩ := T.surjective hap hk
    exact ⟨h, hh, L.trans (L.comp_congr (L.symm e) (L.refl _)) e'⟩

/-- **A fresh copy of the other entries**, apart from the entries of the tensor's arrow. -/
theorem IsTensor.exists_fresh_copy (T : IsTensor D A B P a b p t) (l : List Colour) :
    ∃ v₀ Λ₀, Λ₀.map Prod.fst = l ∧
      D.Disjoint ((P, p) :: (D.dual P, v₀) :: (D.dual A, a) :: (D.dual B, b) :: Λ₀) := by
  obtain ⟨Ξ, hΞ, hd⟩ := L.exists_fresh (D.dual P :: l) (L.over_disjoint T.over)
  match Ξ, hΞ with
  | (E, v₀) :: Λ₀, hΞ =>
    simp only [List.map_cons, List.cons.injEq] at hΞ
    obtain ⟨rfl, hΛ₀⟩ := hΞ
    refine ⟨v₀, Λ₀, hΛ₀, L.disjoint_perm (.cons _ ?_) hd⟩
    exact (List.perm_middle (a := (D.dual P, v₀)) (l₁ := [(D.dual A, a), (D.dual B, b)])
      (l₂ := Λ₀))

/-- **A tensor's arrow, renamed, is a tensor's arrow**: so it does not matter at which names the
bijection is stated. -/
theorem IsTensor.rename (T : IsTensor D A B P a b p t)
    (hρ : D.Moves ρ [(P, p), (D.dual A, a), (D.dual B, b)]
      [(P, p'), (D.dual A, a'), (D.dual B, b')]) :
    IsTensor D A B P a' b' p' (D.rename ρ t) := by
  -- a copy of the other entries that is apart from the old names, and the renamings to and fro
  have key : ∀ {v : Name} {Λ : List (Colour × Name)},
      D.Disjoint ((P, p') :: (D.dual P, v) :: (D.dual A, a') :: (D.dual B, b') :: Λ) →
      ∃ v₀ Λ₀ τ τ' σ σ', D.Disjoint ((P, p) :: (D.dual P, v₀) :: (D.dual A, a) ::
          (D.dual B, b) :: Λ₀) ∧
        D.Moves τ ((D.dual P, v₀) :: Λ₀) ((D.dual P, v) :: Λ) ∧
        D.Moves τ' ((D.dual P, v) :: Λ) ((D.dual P, v₀) :: Λ₀) ∧
        D.Moves σ ((D.dual A, a) :: (D.dual B, b) :: Λ₀)
          ((D.dual A, a') :: (D.dual B, b') :: Λ) ∧
        D.Moves σ' ((D.dual A, a') :: (D.dual B, b') :: Λ)
          ((D.dual A, a) :: (D.dual B, b) :: Λ₀) := by
    intro v Λ hap'
    obtain ⟨v₀, Λ₀, hΛ, hap⟩ := IsTensor.exists_fresh_copy L T (Λ.map Prod.fst)
    have d₁ : D.Disjoint ((D.dual P, v₀) :: Λ₀) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))) hap
    have d₂ : D.Disjoint ((D.dual P, v) :: Λ) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))) hap'
    have d₃ : D.Disjoint ((D.dual A, a) :: (D.dual B, b) :: Λ₀) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons _ (List.Sublist.refl _))) hap
    have d₄ : D.Disjoint ((D.dual A, a') :: (D.dual B, b') :: Λ) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons _ (List.Sublist.refl _))) hap'
    obtain ⟨τ, hτ⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₁ d₂
    obtain ⟨τ', hτ'⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₂ d₁
    obtain ⟨σ, hσ⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₃ d₄
    obtain ⟨σ', hσ'⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₄ d₃
    exact ⟨v₀, Λ₀, τ, τ', σ, σ', hap, hτ, hτ', hσ, hσ'⟩
  refine ⟨L.rename_over hρ T.over, ?_, ?_⟩
  · intro v Λ h h' hap' hh hh' e
    obtain ⟨v₀, Λ₀, τ, τ', σ, σ', hap, hτ, hτ', hσ, hσ'⟩ := key hap'
    have h₀ := L.rename_over hτ' hh
    have h₀' := L.rename_over hτ' hh'
    -- the two composites, as renamed composites of the copies
    have n := IsTensor.natural_rename L T hap hap' h₀ hρ hτ hσ
    have n' := IsTensor.natural_rename L T hap hap' h₀' hρ hτ hσ
    have b₁ := L.comp_congr (A := P) (w := p') (v := v) (L.refl (D.rename ρ t))
      (L.rename_back hτ' hτ hh)
    have b₁' := L.comp_congr (A := P) (w := p') (v := v) (L.refl (D.rename ρ t))
      (L.rename_back hτ' hτ hh')
    have e₁ : D.Same (D.rename σ (D.comp P p v₀ t (D.rename τ' h)))
        (D.rename σ (D.comp P p v₀ t (D.rename τ' h'))) :=
      L.trans (L.trans (L.symm n) (L.trans b₁ (L.trans e (L.symm b₁')))) n'
    have c := IsTensor.comp_over L T hap h₀
    have c' := IsTensor.comp_over L T hap h₀'
    have e₂ : D.Same (D.comp P p v₀ t (D.rename τ' h)) (D.comp P p v₀ t (D.rename τ' h')) :=
      L.trans (L.symm (L.rename_back hσ hσ' c))
        (L.trans (L.rename_congr e₁) (L.rename_back hσ hσ' c'))
    have e₃ := T.injective hap h₀ h₀' e₂
    exact L.trans (L.symm (L.rename_back hτ' hτ hh))
      (L.trans (L.rename_congr e₃) (L.rename_back hτ' hτ hh'))
  · intro v Λ k hap' hk
    obtain ⟨v₀, Λ₀, τ, τ', σ, σ', hap, hτ, hτ', hσ, hσ'⟩ := key hap'
    obtain ⟨h, hh, e⟩ := T.surjective hap (L.rename_over hσ' hk)
    exact ⟨D.rename τ h, L.rename_over hτ hh,
      L.trans (IsTensor.natural_rename L T hap hap' hh hρ hτ hσ)
        (L.trans (L.rename_congr e) (L.rename_back hσ' hσ hk))⟩

end Abstract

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

/-! ## The arrows up to the equality -/

section Quotients

namespace CyclicOperadLaws

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}
  (L : CyclicOperadLaws D)

/-- **The equality of the arrows over a list of entries.** -/
def setoid (Θ : List (Colour × Name)) : Setoid {f : Arr // D.Over Θ f} where
  r f g := D.Same f.1 g.1
  iseqv := ⟨fun f => L.refl f.1, fun h => L.symm h, fun h h' => L.trans h h'⟩

/-- **The arrows over a list of entries, up to the equality.** -/
def Arrows (Θ : List (Colour × Name)) : Type := Quotient (L.setoid Θ)

variable {A B : Colour} {w w' v v' u z x y x' y' : Name}
  {Γ Γ' Δ Δ' Λ Θ Θ' Θ₁ Ξ Ξ' : List (Colour × Name)} {f g : Arr} {ρ σ τ σ₁ σ₂ : Ren}

/-- **The class of an arrow.** -/
def cls (hf : D.Over Θ f) : L.Arrows Θ := Quotient.mk (L.setoid Θ) ⟨f, hf⟩

theorem cls_eq_iff (hf : D.Over Θ f) (hg : D.Over Θ g) : L.cls hf = L.cls hg ↔ D.Same f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem cls_eq (hf : D.Over Θ f) (hg : D.Over Θ g) (h : D.Same f g) : L.cls hf = L.cls hg :=
  (L.cls_eq_iff hf hg).mpr h

@[elab_as_elim]
theorem arrows_ind {P : L.Arrows Θ → Prop} (h : ∀ (f : Arr) (hf : D.Over Θ f), P (L.cls hf))
    (a : L.Arrows Θ) : P a := Quotient.ind (fun f => h f.1 f.2) a

/-! ### The operations -/

/-- **Renaming**, along a renaming that moves the entries. -/
def renameQ (h : D.Moves ρ Θ Θ') : L.Arrows Θ → L.Arrows Θ' :=
  Quotient.lift (fun f => L.cls (L.rename_over h f.2)) fun _ _ e =>
    L.cls_eq _ _ (L.rename_congr e)

/-- **Exchange**, along a permutation of the entries. It keeps the arrow. -/
def permQ (p : Θ.Perm Θ') : L.Arrows Θ → L.Arrows Θ' :=
  Quotient.lift (fun f => L.cls (L.exchange p f.2)) fun _ _ e => L.cls_eq _ _ e

/-- **Composition**, along an entry `(A, w)` of the first arrow and an entry `(dual A, v)` of the
second one, for names that are apart. -/
def compQ (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ))) :
    L.Arrows ((A, w) :: Γ) → L.Arrows ((D.dual A, v) :: Δ) → L.Arrows (Γ ++ Δ) :=
  Quotient.lift₂ (fun f g => L.cls (L.comp_over hap f.2 g.2)) fun _ _ _ _ e e' =>
    L.cls_eq _ _ (L.comp_congr e e')

/-! ### Renaming is functorial, and exchange -/

/-- **Identity.** -/
theorem renameQ_id (h : D.Moves ρ Θ Θ) (a : L.Arrows Θ) : L.renameQ h a = a :=
  L.arrows_ind (fun _ hf => L.cls_eq _ _ (L.rename_id h hf)) a

/-- **Composition.** -/
theorem renameQ_renameQ (h : D.Moves ρ Θ Θ₁) (h₁ : D.Moves σ Θ₁ Θ') (h' : D.Moves τ Θ Θ')
    (a : L.Arrows Θ) : L.renameQ h₁ (L.renameQ h a) = L.renameQ h' a :=
  L.arrows_ind (fun _ hf => L.cls_eq _ _ (L.rename_comp h h₁ h' hf)) a

/-- **Renaming depends on the two lists of entries only.** -/
theorem renameQ_eq (h : D.Moves ρ Θ Θ') (h' : D.Moves σ Θ Θ') : L.renameQ h = L.renameQ h' :=
  funext fun a => L.arrows_ind (fun _ hf => L.cls_eq _ _ (L.rename_independent h h' hf)) a

theorem permQ_refl (a : L.Arrows Θ) : L.permQ (List.Perm.refl Θ) a = a :=
  L.arrows_ind (fun _ _ => rfl) a

theorem permQ_permQ (p : Θ.Perm Θ₁) (q : Θ₁.Perm Θ') (a : L.Arrows Θ) :
    L.permQ q (L.permQ p a) = L.permQ (p.trans q) a := L.arrows_ind (fun _ _ => rfl) a

/-- **Exchange and renaming commute.** -/
theorem renameQ_permQ (p : Θ.Perm Ξ) (p' : Θ'.Perm Ξ') (h : D.Moves ρ Θ Θ')
    (h' : D.Moves ρ Ξ Ξ') (a : L.Arrows Θ) :
    L.renameQ h' (L.permQ p a) = L.permQ p' (L.renameQ h a) := L.arrows_ind (fun _ _ => rfl) a

/-- **Exchange and composition commute**: the composition does not see the order of the other
entries. -/
theorem compQ_permQ (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ' ++ Δ'))) (p : Γ.Perm Γ') (q : Δ.Perm Δ')
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.compQ hap' (L.permQ (p.cons _) a) (L.permQ (q.cons _) b) =
      L.permQ (p.append q) (L.compQ hap a b) :=
  L.arrows_ind (fun _ _ => L.arrows_ind (fun _ _ => rfl) b) a

/-! ### The laws of the composition -/

include L in
/-- The entries of the four compositions of (A1). -/
theorem assoc_disjoint
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ)))) :
    D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ ((B, u) :: Δ))) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: ((Γ ++ Δ) ++ Λ)) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: (((D.dual A, v) :: Δ) ++ Λ)) ∧
      D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ (Δ ++ Λ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (Γ ++ Δ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
        (List.sublist_append_left _ _)))))
    exact L.disjoint_perm (.cons _ (.cons _ List.perm_middle.symm)) h₁
  · rw [List.append_assoc]
    exact disjoint_of_snd_sublist (.cons _ (.cons _ (List.Sublist.refl _))) hap
  · have h₁ : D.Disjoint ((D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Δ ++ Λ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _))))
    exact L.disjoint_perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) h₁
  · refine disjoint_of_snd_sublist ?_ hap
    simp only [List.map_cons]
    exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))

/-- **(A1), sequential associativity**, an equality. The exchanges bring the cut entries first, and
rebracket the list of the entries. -/
theorem compQ_assoc
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))))
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((D.dual A, v) :: (B, u) :: Δ))
    (c : L.Arrows ((D.dual B, z) :: Λ)) :
    L.permQ (List.Perm.of_eq (List.append_assoc Γ Δ Λ))
        (L.compQ (L.assoc_disjoint hap).2.1
          (L.permQ List.perm_middle (L.compQ (L.assoc_disjoint hap).1 a b)) c) =
      L.compQ (L.assoc_disjoint hap).2.2.2 a
        (L.compQ (L.assoc_disjoint hap).2.2.1 (L.permQ (List.Perm.swap _ _ _) b) c) :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg => L.arrows_ind (fun _ hh =>
    L.cls_eq _ _ (L.assoc hap hf hg hh)) c) b) a

include L in
/-- The entries of the composition read on the other side. -/
theorem comm_disjoint (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ))) :
    D.Disjoint ((D.dual A, v) :: (D.dual (D.dual A), w) :: (Δ ++ Γ)) := by
  refine disjoint_of_snd_sublist ?_ (L.disjoint_perm
    ((List.Perm.swap _ _ _).trans ((List.perm_append_comm.cons _).cons _)) hap)
  simp only [List.map_cons, List.map_append]
  exact List.Sublist.refl _

include L in
/-- A list of entries, with the colour of the first read as a double dual. -/
theorem dual_dual_perm (A : Colour) (w : Name) (Γ : List (Colour × Name)) :
    ((A, w) :: Γ).Perm ((D.dual (D.dual A), w) :: Γ) := by rw [L.dual_dual]

/-- **(CO), commutativity**, an equality: the first arrow is read over the double dual, and the list
of the entries of the composite is exchanged. -/
theorem compQ_comm (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.permQ List.perm_append_comm (L.compQ hap a b) =
      L.compQ (L.comm_disjoint hap) b (L.permQ (L.dual_dual_perm A w Γ) a) :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg => L.cls_eq _ _ (L.comm hap hf hg)) b) a

/-- **(EQ), equivariance**, an equality. -/
theorem compQ_renameQ (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ' ++ Δ')))
    (h₁ : D.Moves σ₁ ((A, w) :: Γ) ((A, w') :: Γ'))
    (h₂ : D.Moves σ₂ ((D.dual A, v) :: Δ) ((D.dual A, v') :: Δ'))
    (h : D.Moves σ (Γ ++ Δ) (Γ' ++ Δ')) (a : L.Arrows ((A, w) :: Γ))
    (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.compQ hap' (L.renameQ h₁ a) (L.renameQ h₂ b) = L.renameQ h (L.compQ hap a b) :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg =>
    L.cls_eq _ _ (L.equivariance hap hap' hf hg h₁ h₂ h)) b) a

/-- **The composition does not depend on the names of the cut entries.** -/
theorem compQ_independent (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ ++ Δ)))
    (h₁ : D.Moves σ₁ ((A, w) :: Γ) ((A, w') :: Γ))
    (h₂ : D.Moves σ₂ ((D.dual A, v) :: Δ) ((D.dual A, v') :: Δ)) (a : L.Arrows ((A, w) :: Γ))
    (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.compQ hap' (L.renameQ h₁ a) (L.renameQ h₂ b) = L.compQ hap a b :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg =>
    L.cls_eq _ _ (L.comp_independent hap hap' hf hg h₁ h₂)) b) a

include L in
/-- The entries of the four compositions of (A2). -/
theorem parallel_disjoint
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ)))) :
    D.Disjoint ((A, w) :: (D.dual A, v) :: (((B, u) :: Γ) ++ Δ)) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: ((Γ ++ Δ) ++ Λ)) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: (((A, w) :: Γ) ++ Λ)) ∧
      D.Disjoint ((A, w) :: (D.dual A, v) :: ((Γ ++ Λ) ++ Δ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine disjoint_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append, List.cons_append]
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
      (List.sublist_append_left _ _)))))
  · rw [List.append_assoc]
    exact disjoint_of_snd_sublist (.cons _ (.cons _ (List.Sublist.refl _))) hap
  · have h₁ : D.Disjoint ((A, w) :: (B, u) :: (D.dual B, z) :: (Γ ++ Λ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ ((List.Sublist.refl _).append
        (List.sublist_append_right _ _)))))
    exact L.disjoint_perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) h₁
  · have h₁ : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ (Δ ++ Λ))) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
    refine L.disjoint_perm (.cons _ (.cons _ ?_)) h₁
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left Γ

/-- The entries of the two sides of (A2), in their orders. -/
theorem parallel_perm (Γ Δ Λ : List (Colour × Name)) :
    ((Γ ++ Δ) ++ Λ).Perm ((Γ ++ Λ) ++ Δ) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left Γ

/-- **(A2), parallel associativity**, an equality. -/
theorem compQ_parallel
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))))
    (a : L.Arrows ((A, w) :: (B, u) :: Γ)) (b : L.Arrows ((D.dual A, v) :: Δ))
    (c : L.Arrows ((D.dual B, z) :: Λ)) :
    L.permQ (parallel_perm Γ Δ Λ) (L.compQ (L.parallel_disjoint hap).2.1
        (L.compQ (L.parallel_disjoint hap).1 a b) c) =
      L.compQ (L.parallel_disjoint hap).2.2.2
        (L.compQ (L.parallel_disjoint hap).2.2.1 (L.permQ (List.Perm.swap _ _ _) a) c) b :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg => L.arrows_ind (fun _ hh =>
    L.cls_eq _ _ (L.parallel hap hf hg hh)) c) b) a

end CyclicOperadLaws

/-! ### The identities -/

namespace CyclicOperadUnitLaws

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}
  {ident : Colour → Name → Name → Arr} (U : CyclicOperadUnitLaws D ident) {A : Colour}
  {w x y x' y' : Name} {Γ : List (Colour × Name)} {ρ : Ren}

/-- **The identity**, at two names that are apart. -/
def identQ (hxy : D.apart x y) : U.Arrows [(D.dual A, x), (A, y)] := U.cls (U.ident_over hxy)

include U in
/-- The entries of the composition of an arrow with an identity. -/
theorem unit_disjoint (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ)) :
    D.Disjoint ((A, w) :: (D.dual A, x) :: (Γ ++ [(A, y)])) :=
  U.disjoint_perm (((List.perm_append_singleton (A, y) Γ).symm.cons _).cons _) hap

/-- The names of the identity are apart. -/
theorem unit_apart (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ)) : D.apart x y :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp hap).2).1 (A, y) List.mem_cons_self

/-- **(U1)**, an equality. -/
theorem compQ_identQ (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ))
    (hρ : D.Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) (a : U.Arrows ((A, w) :: Γ)) :
    U.permQ (List.perm_append_singleton (A, y) Γ)
        (U.compQ (U.unit_disjoint hap) a (U.identQ (unit_apart hap))) =
      U.renameQ hρ a :=
  U.arrows_ind (fun _ hf => U.cls_eq _ _ (U.unit hap hf hρ)) a

include U in
/-- The entries of the composition of an identity with an arrow. -/
theorem unit_left_disjoint (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ)) :
    D.Disjoint ((D.dual A, x) :: (D.dual (D.dual A), w) :: ([(A, y)] ++ Γ)) := by
  refine CyclicOperadLaws.disjoint_of_snd_sublist ?_ (U.disjoint_perm (List.Perm.swap _ _ _) hap)
  exact List.Sublist.refl _

/-- **(U2)**, an equality: the arrow is read over the double dual. -/
theorem identQ_compQ (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ))
    (hρ : D.Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) (a : U.Arrows ((A, w) :: Γ)) :
    U.compQ (U.unit_left_disjoint hap) (U.identQ (unit_apart hap))
        (U.permQ (U.dual_dual_perm A w Γ) a) =
      U.renameQ hρ a :=
  U.arrows_ind (fun _ hf => U.cls_eq _ _ (U.unit_left hap hf hρ)) a

/-- **(U3)**, an equality. -/
theorem renameQ_identQ (hxy : D.apart x y) (hxy' : D.apart x' y')
    (h : D.Moves ρ [(D.dual A, x), (A, y)] [(D.dual A, x'), (A, y')]) :
    U.renameQ h (U.identQ hxy) = U.identQ hxy' := U.cls_eq _ _ (U.rename_ident h)

include U in
theorem ident_perm (A : Colour) (x y : Name) :
    [(D.dual A, x), (A, y)].Perm [(D.dual (D.dual A), y), (D.dual A, x)] := by
  rw [U.dual_dual]
  exact List.Perm.swap _ _ _

/-- **The symmetry of the identities**, with the dual colour, an equality. -/
theorem permQ_identQ (hxy : D.apart x y) :
    U.permQ (U.ident_perm A x y) (U.identQ hxy) = U.identQ (A := D.dual A) (U.apart_symm hxy) :=
  U.cls_eq _ _ (U.ident_symm A x y)

end CyclicOperadUnitLaws

end Quotients

end TranscendentalSyntax.MLL.LocalisedStellar
