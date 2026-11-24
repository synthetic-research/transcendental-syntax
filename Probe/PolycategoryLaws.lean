import Probe.PolycategoryArrows

/-!
# Probe (research only, #58 C3): the laws of a coloured cyclic operad, with no quotient (P3)

Track P, stage P3. `CyclicOperadData` is the data of a coloured cyclic operad with an involution on
the colours, entries only: colours, names, arrows over a list of entries (each a colour at a name),
an equality of arrows, renamings, and the composition of two arrows along an entry of colour `A` of
the one and an entry of colour `dual A` of the other. `CyclicOperadLaws` are the laws without units,
`CyclicOperadUnitLaws` the laws with units. No quotient is taken: the laws hold up to the equality
`Same`.

**The sources.** The form (named entries, partial composition) is that of Curien and Obradović
(arXiv 1602.07502, Definition 1 and Lemma 1), "C–O" below, who have one colour. The colours and
their involution are those of Shulman's `X`-ary `∗`-polycategories (arXiv 1806.06082,
Definition 7.2). Our sequents are right-sided, so `X = {0} × N`: of the identities and compositions
of that definition only `1^r_A` and `∘^r_A` exist. He treats the entries-only case as
`X = N × {0}` (Example 7.7, where he says that others call it a coloured cyclic operad), and notes
after Corollary 7.10 that right-sided sequents correspond to `{0} × N`. By his Theorem 7.9 the
`{0} × N`-ary `∗`-polycategories are equivalent to the `N × N`-ary ones, which are Hyland's
(Example 7.5; Corollary 7.10 has the `N × {0}`-ary ones).

**The fields, and the axioms of the sources that they are.**
- `dual_dual`: the strict involution on the objects (Definition 7.2).
- `refl`, `symm`, `trans`, and `over_congr`, `rename_congr`, `comp_congr`: the equality of arrows,
  which is equality of elements of a set in the sources.
- `apart_symm`, `over_disjoint`: the entries of an arrow have names that may be used together. In
  C–O names may be used together when they are distinct. `exists_fresh`: there are fresh names; in
  C–O the entries are any finite sets.
- `exchange`: the entries are a set (C–O); with `rename`, the action of the permutations of the list
  (Definition 7.2).
- `rename_over`, `rename_id`, `rename_comp`, `exists_moves`: the functor `C : Bij^op → Set` of C–O,
  on the bijections of entries that keep the colours. `Moves ρ Θ Θ'` says that the renaming `ρ` is
  the bijection of `Θ` onto `Θ'` that keeps the order of the lists. Every such bijection is one of a
  renaming (`exists_moves`), and the renamed arrow depends on the bijection only
  (`rename_independent`). In C–O `f^σ`, for `σ : X' → X`, is contravariant: it is the renaming along
  the inverse of `σ`.
- `comp_over`: the composition `x ∘ y` of C–O; `∘^r_A` of Definition 7.2, up to the order.
- `assoc`: (A1) of C–O; the first associativity axiom of Definition 7.2. The other two are (A2),
  which follows (`parallel`).
- `comm`: (CO) of C–O; in Definition 7.2, that `g ∘^r_A f` is `(f ∘^r_{A•} g)^τ`.
- `equivariance`: (EQ) of C–O; the last axiom of Definition 7.2.
- `ident_over`: `id_{x,y} ∈ C({x, y})` of C–O; `1^r_A ∈ P(; A, A•)`.
- `ident_symm`: Notation 1 of C–O, `id_{x,y} = id_{y,x}`, with the dual colour.
- `rename_ident`: (U3) of C–O. `unit`: (U1) of C–O; the unit axioms of Definition 7.2, with (U2),
  which follows (`unit_left`).

**What follows from the laws**: that the renamed arrow depends on the new entries only
(`rename_independent`); (A2) (`parallel`) and (U2) (`unit_left`), as in Lemma 1 of C–O; that the
composition does not depend on the names of the cut entries (`comp_independent`).

**The instances.** In the model (`arrowData`) the colours are the formulas with the linear negation,
the names the addresses, apart when their subtrees are, the renamings the relocations, the equality
`PlainSiteEquivalent`, and the composition the wired cut. Any class of arrows that equality,
exchange, relocation and composition respect satisfies the laws (`ClosedClass.laws`):
- **all arrows**, without units (`arrow_laws`). With the canonical identities (U1) fails there: it
  holds for an arrow exactly when the arrow is admissible at the entry (`comp_identity_iff`);
- **the admissible arrows**, with the canonical identities as units (`admissible_arrow_laws`).

**Where this differs from the sources.**
- There is no quotient, and the placements are lists, up to permutation.
- The composition along `w` and `v` asks that the names `w` and `v` be apart from each other and
  from all other entries. C–O allow `x = y`, and `x` among the entries of the other arrow. Nothing
  is lost: by `exists_fresh` and `exists_moves` any two arrows can be renamed so that their names
  are apart, and by (EQ) it does not matter how (`Probe/PolycategoryLists.lean`).
- As in both sources there are arrows over the empty list: the `(0, 0)`-ary ones.
- **Definition 7.2 is not instantiated literally.** That would take the classes of arrows for
  `PlainSiteEquivalent`, lists of formulas instead of placements, and permutations of lists that act
  by relocating roots. `Probe/PolycategoryLists.lean` has what makes this passage possible, and says
  what is not done.

**Not claimed.** That an admissible arrow comes from a derivation: admissibility is a condition on
the signs of the rays. The tensor of the colours is in `Probe/PolycategoryTensor.lean`; it has no
unit here. `hMGU` appears where a composite does. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.BlockFacts (freshIndex lt_freshIndex)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_comm apart_of_index)
open ProbeFrozenCut (placedApart_of_snd_sublist wiredCut comp_congr exists_moves)

/-! ## The laws of a coloured cyclic operad, with no quotient -/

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

/-! ## What follows from the laws -/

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

/-! ## The arrows of the model -/

section Model

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The data of the model**, for a notion of arrow: the colours are the formulas, with the linear
negation; the names are the addresses, apart when their subtrees are; the renamings are the
relocations; the composition is the wired cut. -/
noncomputable def arrowData (Over : Placement → RawConstellation signature → Prop) :
    CyclicOperadData Formula SequentVertex (RawConstellation signature) SiteRelocation where
  dual := Formula.dual
  apart w v := MLL.Apart (Below w) (Below v)
  sends ρ w w' := ρ.MovesBelow w w'
  rename ρ Φ := ρ.relocate Φ
  Over := Over
  Same := PlainSiteEquivalent
  comp A w v f g := wiredCut hMGU A w v f g

variable {Over : Placement → RawConstellation signature → Prop} {Θ Θ' Γ Δ : Placement}
  {ρ : SiteRelocation}

/-- **Disjoint names are an apart placement.** -/
theorem arrowData_disjoint : (arrowData hMGU Over).Disjoint Θ ↔ PlacedApart Θ := Iff.rfl

/-- **The moves of the renamings are those of the relocations.** -/
theorem arrowData_moves : (arrowData hMGU Over).Moves ρ Θ Θ' ↔ Moves ρ Θ Θ' := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons A hw _ ih => exact .cons A hw ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons A hw _ ih => exact .cons A hw ih

/-- The colours of the cut entries do not matter for apartness. -/
theorem placedApart_cut {A A' : Formula} {w v : SequentVertex}
    (h : PlacedApart ((A, w) :: (A', v) :: Θ)) : PlacedApart ((A, w) :: (A, v) :: Θ) := by
  refine placedApart_of_snd_sublist ?_ h
  exact List.Sublist.refl _

/-- **A class of arrows of the model** that the equality, exchange, relocation and composition
respect. -/
structure ClosedClass (Over : Placement → RawConstellation signature → Prop) : Prop where
  arrow : ∀ {Θ Φ}, Over Θ Φ → IsArrow Θ Φ
  congr : ∀ {Θ Φ Φ'}, PlainSiteEquivalent Φ Φ' → Over Θ Φ → Over Θ Φ'
  perm : ∀ {Θ Θ' Φ}, Θ.Perm Θ' → Over Θ Φ → Over Θ' Φ
  relocate : ∀ {ρ Θ Θ' Φ}, Moves ρ Θ Θ' → Over Θ Φ → Over Θ' (SiteRelocation.relocate ρ Φ)
  comp : ∀ {A w v Γ Δ f g}, PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)) → Over ((A, w) :: Γ) f →
    Over ((A.dual, v) :: Δ) g → Over (Γ ++ Δ) (wiredCut hMGU A w v f g)

/-- **Such a class satisfies the laws**, without units. -/
theorem ClosedClass.laws (K : ClosedClass hMGU Over) :
    CyclicOperadLaws (arrowData hMGU Over) where
  dual_dual := Formula.dual_dual
  apart_symm h := apart_comm h
  refl := PlainSiteEquivalent.refl
  symm h := h.symm
  trans h h' := h.trans h'
  over_congr h := ⟨K.congr h, K.congr h.symm⟩
  over_disjoint h := (K.arrow h).apart
  exchange p h := K.perm p h
  exists_moves h hΘ hΘ' := by
    obtain ⟨ρ, hρ⟩ := exists_moves h hΘ hΘ'
    exact ⟨ρ, (arrowData_moves hMGU).mpr hρ⟩
  exists_fresh {Θ} l h := by
    refine ⟨rootPlacement l (freshIndex Θ), map_fst_rootPlacement _ _,
      List.pairwise_append.mpr ⟨h, rootPlacement_apart _ _, fun c hc d hd => ?_⟩⟩
    obtain ⟨j, hj, -⟩ := mem_rootPlacement _ _ hd
    refine apart_of_index ?_
    rw [hj]
    have := lt_freshIndex hc
    show c.2.1 ≠ freshIndex Θ + j
    omega
  rename_over h hf := K.relocate ((arrowData_moves hMGU).mp h) hf
  rename_congr h := h.relocate _
  rename_id h hf := by
    have e := (K.arrow hf).relocate_self ((arrowData_moves hMGU).mp h)
    show PlainSiteEquivalent (SiteRelocation.relocate _ _) _
    rw [e]
    exact PlainSiteEquivalent.refl _
  rename_comp h h₁ h' hf := by
    have e := (K.arrow hf).relocate_relocate ((arrowData_moves hMGU).mp h)
      ((arrowData_moves hMGU).mp h₁) ((arrowData_moves hMGU).mp h')
    show PlainSiteEquivalent (SiteRelocation.relocate _ (SiteRelocation.relocate _ _)) _
    rw [e]
    exact PlainSiteEquivalent.refl _
  comp_over hap hf hg := K.comp (placedApart_cut hap) hf hg
  comp_congr h h' := comp_congr hMGU h h'
  assoc hap hf hg hh := PlainSiteEquivalent.of_equivalent (comp_sequential hMGU (by
    refine placedApart_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _) (K.arrow hf) (K.arrow hg) (K.arrow hh))
  comm hap hf hg := PlainSiteEquivalent.of_equivalent
    (comp_comm hMGU (placedApart_cut hap) (K.arrow hf) (K.arrow hg))
  equivariance hap hap' hf hg h₁ h₂ hσ :=
    comp_equivariant hMGU (placedApart_cut hap) (placedApart_cut hap') (K.arrow hf) (K.arrow hg)
      ((arrowData_moves hMGU).mp h₁) ((arrowData_moves hMGU).mp h₂) ((arrowData_moves hMGU).mp hσ)

/-- **All arrows are such a class.** -/
theorem isArrow_closed : ClosedClass hMGU IsArrow where
  arrow h := h
  congr h hf := (IsArrow.congr h).mp hf
  perm p h := h.perm p
  relocate h hf := hf.relocate h
  comp hap hf hg := hf.comp hMGU hap hg

/-- **The admissible arrows are such a class.** -/
theorem isAdmissibleArrow_closed : ClosedClass hMGU IsAdmissibleArrow where
  arrow h := h.arrow
  congr h hf := (IsAdmissibleArrow.congr h).mp hf
  perm p h := h.perm p
  relocate h hf := hf.relocate h
  comp hap hf hg := hf.comp hMGU hap hg

/-- **All arrows satisfy the laws**, without units. -/
theorem arrow_laws : CyclicOperadLaws (arrowData hMGU IsArrow) := (isArrow_closed hMGU).laws

/-- **The admissible arrows satisfy the laws, with the canonical identities as units.** -/
theorem admissible_arrow_laws : CyclicOperadUnitLaws (arrowData hMGU IsAdmissibleArrow)
    (fun A x y => etaWires A.dual x y) where
  toCyclicOperadLaws := (isAdmissibleArrow_closed hMGU).laws
  ident_over h := etaWires_isAdmissibleArrow _ h
  ident_symm A x y := by
    show PlainSiteEquivalent (etaWires A.dual x y) (etaWires A.dual.dual y x)
    rw [etaWires_dual]
    exact PlainSiteEquivalent.refl _
  rename_ident h := by
    have e := relocate_identity ((arrowData_moves hMGU).mp h)
    show PlainSiteEquivalent (SiteRelocation.relocate _ _) _
    rw [e]
    exact PlainSiteEquivalent.refl _
  unit hap hf hρ := PlainSiteEquivalent.of_equivalent (comp_identity hMGU (placedApart_cut hap)
    hf.arrow (hf.admissible _ List.mem_cons_self) ((arrowData_moves hMGU).mp hρ))

end Model

end TranscendentalSyntax.MLL.ProbeMultiplicative
