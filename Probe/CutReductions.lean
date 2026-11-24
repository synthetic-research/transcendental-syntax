import Probe.CutDerivationVehicles
import Probe.ArrowNormalisationLaws

/-!
# Probe (research only, #58 C3): the cut reductions, on interpretations (E7)

Equations between the interpretations (`Probe/CutDerivations.lean`) of two derivations with cut: of
one, and of what the usual step of cut elimination makes of it. They are statements about the
interpretation. No reduction of derivations is defined, and nothing is said of strategies or of
termination. Each holds at every apart placement, **up to presentation**.

**How the exchanges are read.** The interpretation of an exchange is that of its premise at the
permuted placement. So when the two derivations end with sequents that differ by a permutation of
the blocks of the context, the equation is stated at the two placements, permuted alike. Above the
cut, the exchanges are rules of the derivation: those of two adjacent formulas, or `front`, which
brings a formula to the front of its sequent (`interp_front`). The sequents of the two sides may
also differ by the associativity of the append of lists, which a placement does not see
(`interp_cast`).

**The equations.**
- *Commutativity* (`interp_cut_comm`): the premises of a cut, exchanged, and `A` read as `A^⊥^⊥`
  (`dualDual`). From (CO).
- *The axiom step* (`interp_cut_ax_atom`, `interp_cut_ax_negAtom` with the axiom on the right,
  `interp_ax_cut_atom`, `interp_ax_cut_negAtom` on the left): the cut is the other premise; with the
  axiom on the right the cut formula goes to the end. From the unit law and the admissibility of the
  interpretation (E1); more generally for a derivation whose interpretation is the canonical
  identity (`interp_cut_identity`).
- *The principal step* (`interp_cut_par_tensor`): the cut of a par with a tensor is a cut on `A` and
  then one on `B`, with no exchange; with the tensor on the left, by commutativity
  (`interp_cut_tensor_par`). From `wiredCut_tensor`.
- *The commutations*, of a cut with the rule above its first premise: the par (`interp_cut_par`),
  the exchange of two formulas of the context (`interp_cut_exch`), the tensor, with the cut formula
  in its first premise (`interp_cut_tensor_left`) or in its second (`interp_cut_tensor_right`), and
  a cut, with the cut formula in its first premise (`interp_cut_cut_left`, from (A2)) or in its
  second (`interp_cut_cut_right`, from (A1)). For the tensor: the other premise is a bystander
  (`wiredCut_bystander`).
- *Under the rules* (`Same.par`, `Same.tensor`, `Same.exch`, `Same.cut`): having the same
  interpretation is respected by the rules, so the equations can be used inside a derivation.

By E4 (`same_iff`), two derivations of one sequent have the same interpretation exactly when the
linkings of their cut-free forms are the same up to order.

**Where the statements stop.** Above the first premise the cut formula is next to the principal
formula of the rule; elsewhere it must be brought there by exchanges first. Above the second premise
the commutations follow by commutativity, and are not stated. Stating them for every position of the
cut formula would be bookkeeping of exchanges longer than the proofs.

`hMGU` is an argument of the interpretation. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeDerivations

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves mapRays_equiv rename_ray
  apart_of_index)
open LocalisedStellar.BlockFacts (freshIndex)
open ProbeFrozenCut
open ProbeMultiplicative (IsArrow comp_comm comp_parallel comp_sequential comp_identity
  etaWires_isAdmissibleArrow etaWires_dual identity_placedApart wiredCut_tensor
  placedApart_children)
open ProbeNormalisation (wiredCut_bystander IndexLt indexLt_freshIndex placedApart_fresh_two)

/-- Permutations of explicit lists, by counting. -/
local macro "perm_count" : tactic =>
  `(tactic| (rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append,
    List.count_nil, List.cons_append, List.nil_append]; omega))

/-! ## The interpretation of a cut, at chosen addresses -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Γ Δ : List Formula} {Θ Θ₁ Θ₂ : Placement} {w w' : SequentVertex}

/-- **The interpretation of a derivation is an arrow.** -/
theorem CutDerivation.interp_isArrow (d : CutDerivation Γ) (hΘ : Θ.map Prod.fst = Γ)
    (hap : PlacedApart Θ) : IsArrow Θ (d.interp hMGU Θ) :=
  ⟨hap, (d.interp_sound hMGU Θ hΘ hap).1⟩

/-- **The interpretation of a cut**, at any two addresses apart from the placement, up to
presentation. -/
theorem CutDerivation.interp_cut_at (d : CutDerivation (A :: Γ)) (e : CutDerivation (A.dual :: Δ))
    (h₁ : Θ₁.map Prod.fst = Γ) (h₂ : Θ₂.map Prod.fst = Δ)
    (hap : PlacedApart ((A, w) :: (A.dual, w') :: (Θ₁ ++ Θ₂))) :
    ((CutDerivation.cut d e).interp hMGU (Θ₁ ++ Θ₂)).PresentationEquivalent
      (wiredCut hMGU A w w' (d.interp hMGU ((A, w) :: Θ₁))
        (e.interp hMGU ((A.dual, w') :: Θ₂))) := by
  have hl : Θ₁.length = Γ.length := by rw [← h₁, List.length_map]
  obtain ⟨a⟩ := d.interp_cut_equivalent hMGU e (Θ := Θ₁ ++ Θ₂)
    (by rw [List.map_append, h₁, h₂]) hap
  rw [List.take_left' hl, List.drop_left' hl] at a
  exact ⟨a.symm⟩

end Cut

/-! ## Equality of the formulas of a sequent -/

section Cast

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A derivation of an equal sequent.** -/
def CutDerivation.cast {Γ Γ' : List Formula} (h : Γ = Γ') (d : CutDerivation Γ) :
    CutDerivation Γ' := h ▸ d

theorem CutDerivation.interp_cast {Γ Γ' : List Formula} (h : Γ = Γ') (d : CutDerivation Γ)
    (Θ : Placement) : (d.cast h).interp hMGU Θ = d.interp hMGU Θ := by
  subst h
  rfl

/-- **`A` read as `A^⊥^⊥`**, on the first formula. -/
def CutDerivation.dualDual {A : Formula} {Γ : List Formula} (d : CutDerivation (A :: Γ)) :
    CutDerivation (A.dual.dual :: Γ) :=
  d.cast (by rw [Formula.dual_dual])

theorem CutDerivation.interp_dualDual {A : Formula} {Γ : List Formula}
    (d : CutDerivation (A :: Γ)) (Θ : Placement) :
    d.dualDual.interp hMGU Θ = d.interp hMGU Θ :=
  CutDerivation.interp_cast hMGU _ d Θ

end Cast

/-! ## Commutativity, and the axiom step -/

section Axiom

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Γ Δ : List Formula} {Θ Θ₁ Θ₂ : Placement} {u : SequentVertex}

/-- **The two premises of a cut, exchanged**: the cut on `A^⊥`, with the two blocks of the
conclusion exchanged. From (CO). -/
theorem CutDerivation.interp_cut_comm (d : CutDerivation (A :: Γ))
    (e : CutDerivation (A.dual :: Δ)) (h₁ : Θ₁.map Prod.fst = Γ) (h₂ : Θ₂.map Prod.fst = Δ)
    (hap : PlacedApart (Θ₁ ++ Θ₂)) :
    ((CutDerivation.cut d e).interp hMGU (Θ₁ ++ Θ₂)).PresentationEquivalent
      ((CutDerivation.cut e d.dualDual).interp hMGU (Θ₂ ++ Θ₁)) := by
  have hfr := placedApart_fresh A A.dual hap
  generalize freshIndex (Θ₁ ++ Θ₂) = n at hfr
  have hfr' : PlacedApart ((A.dual, (n + 1, [])) :: (A.dual.dual, (n, [])) :: (Θ₂ ++ Θ₁)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (placedApart_perm (by perm_count) hfr :
        PlacedApart ((A.dual, (n + 1, [])) :: (A, (n, [])) :: (Θ₂ ++ Θ₁)))
  obtain ⟨a⟩ := d.interp_cut_at hMGU e h₁ h₂ hfr
  obtain ⟨b⟩ := e.interp_cut_at hMGU d.dualDual h₂ h₁ hfr'
  have hd := d.interp_isArrow hMGU (Θ := (A, (n, [])) :: Θ₁) (by simp [h₁])
    (hfr.sublist (.cons_cons _ (.cons _ (List.sublist_append_left _ _))))
  have he := e.interp_isArrow hMGU (Θ := (A.dual, (n + 1, [])) :: Θ₂) (by simp [h₂])
    (hfr.sublist (.cons _ (.cons_cons _ (List.sublist_append_right _ _))))
  have hap' : PlacedApart ((A, (n, [])) :: (A, (n + 1, [])) :: (Θ₁ ++ Θ₂)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _) hfr
  obtain ⟨c⟩ := comp_comm hMGU hap' hd he
  rw [CutDerivation.interp_dualDual, Formula.dual_dual] at b
  exact ⟨(a.trans c).trans b.symm⟩

/-- **The cut with a derivation of the identity**, on the right: let the interpretation of `e`, of
`⊢ A^⊥, A`, be the canonical identity. The cut of `d`, of `⊢ A, Γ`, with it is `d`, with `A` moved
to the end. From the unit law. -/
theorem CutDerivation.interp_cut_identity (d : CutDerivation (A :: Γ))
    (e : CutDerivation [A.dual, A])
    (he : ∀ x y : SequentVertex, e.interp hMGU [(A.dual, x), (A, y)] = etaWires A.dual x y)
    (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart ((A, u) :: Θ)) :
    ((CutDerivation.cut d e).interp hMGU (Θ ++ [(A, u)])).PresentationEquivalent
      (d.interp hMGU ((A, u) :: Θ)) := by
  have hap' : PlacedApart (Θ ++ [(A, u)]) :=
    placedApart_perm (List.perm_append_singleton _ _).symm hap
  have hfr := placedApart_fresh A A.dual hap'
  generalize freshIndex (Θ ++ [(A, u)]) = n at hfr
  obtain ⟨a⟩ := d.interp_cut_at hMGU e hΘ (Θ₂ := [(A, u)]) rfl hfr
  rw [he] at a
  have hid : PlacedApart ((A, (n, [])) :: (A, (n + 1, [])) :: (A, u) :: Θ) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (placedApart_perm (by perm_count) hfr :
        PlacedApart ((A, (n, [])) :: (A.dual, (n + 1, [])) :: (A, u) :: Θ))
  have hd₀ : PlacedApart ((A, ((n, []) : SequentVertex)) :: Θ) :=
    hid.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  have hd := d.interp_isArrow hMGU (Θ := (A, (n, [])) :: Θ) (by simp [hΘ]) hd₀
  have hA := (d.interp_sound hMGU ((A, (n, [])) :: Θ) (by simp [hΘ]) hd₀).2 _ List.mem_cons_self
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := (A, ((n, []) : SequentVertex)) :: Θ)
    (Θ' := (A, u) :: Θ) rfl hd₀ hap
  obtain ⟨b⟩ := comp_identity hMGU hid hd hA hρ
  obtain ⟨c⟩ := d.interp_moves_equivalent hMGU (by simp [hΘ]) hd₀ hρ
  exact ⟨(a.trans b).trans c.symm⟩

/-- **The axiom, read both ways**, is the canonical identity of a literal. -/
theorem CutDerivation.interp_ax_exch (i : Nat) (x y : SequentVertex) :
    (CutDerivation.exch [] (.ax i)).interp hMGU [(.negAtom i, x), (.atom i, y)] =
      etaWires (.negAtom i) x y := rfl

theorem CutDerivation.interp_ax (i : Nat) (x y : SequentVertex) :
    (CutDerivation.ax i).interp hMGU [(.atom i, x), (.negAtom i, y)] =
      etaWires (.atom i) x y := rfl

/-- **E7, the axiom step**, for `Xᵢ`, the axiom on the right: the cut is the other premise, with
`Xᵢ` moved to the end. -/
theorem CutDerivation.interp_cut_ax_atom (i : Nat) (d : CutDerivation (.atom i :: Γ))
    (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart ((.atom i, u) :: Θ)) :
    ((CutDerivation.cut d (.exch [] (.ax i))).interp hMGU
      (Θ ++ [(.atom i, u)])).PresentationEquivalent (d.interp hMGU ((.atom i, u) :: Θ)) :=
  d.interp_cut_identity hMGU (.exch [] (.ax i)) (CutDerivation.interp_ax_exch hMGU i) hΘ hap

/-- **E7, the axiom step**, for `Xᵢ^⊥`, the axiom on the right. -/
theorem CutDerivation.interp_cut_ax_negAtom (i : Nat) (d : CutDerivation (.negAtom i :: Γ))
    (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart ((.negAtom i, u) :: Θ)) :
    ((CutDerivation.cut d (.ax i)).interp hMGU
      (Θ ++ [(.negAtom i, u)])).PresentationEquivalent (d.interp hMGU ((.negAtom i, u) :: Θ)) :=
  d.interp_cut_identity hMGU (.ax i) (CutDerivation.interp_ax hMGU i) hΘ hap

/-- **E7, the axiom step**, for `Xᵢ`, the axiom on the left: the cut is the other premise, with no
exchange. -/
theorem CutDerivation.interp_ax_cut_atom (i : Nat) (e : CutDerivation (.negAtom i :: Δ))
    (hΘ : Θ.map Prod.fst = Δ) (hap : PlacedApart ((.negAtom i, u) :: Θ)) :
    ((CutDerivation.cut (A := .atom i) (Γ := [.negAtom i]) (.ax i) e).interp hMGU
      ((.negAtom i, u) :: Θ)).PresentationEquivalent (e.interp hMGU ((.negAtom i, u) :: Θ)) := by
  obtain ⟨a⟩ := CutDerivation.interp_cut_comm hMGU (A := .atom i) (Γ := [.negAtom i]) (.ax i) e
    (Θ₁ := [(.negAtom i, u)]) rfl hΘ hap
  obtain ⟨b⟩ := e.interp_cut_ax_negAtom hMGU i hΘ hap
  exact ⟨a.trans b⟩

/-- **E7, the axiom step**, for `Xᵢ^⊥`, the axiom on the left. -/
theorem CutDerivation.interp_ax_cut_negAtom (i : Nat) (e : CutDerivation (.atom i :: Δ))
    (hΘ : Θ.map Prod.fst = Δ) (hap : PlacedApart ((.atom i, u) :: Θ)) :
    ((CutDerivation.cut (A := .negAtom i) (Γ := [.atom i]) (.exch [] (.ax i)) e).interp hMGU
      ((.atom i, u) :: Θ)).PresentationEquivalent (e.interp hMGU ((.atom i, u) :: Θ)) := by
  obtain ⟨a⟩ := CutDerivation.interp_cut_comm hMGU (A := .negAtom i) (Γ := [.atom i])
    (.exch [] (.ax i)) e (Θ₁ := [(.atom i, u)]) rfl hΘ hap
  obtain ⟨b⟩ := e.interp_cut_ax_atom hMGU i hΘ hap
  exact ⟨a.trans b⟩

end Axiom

/-! ## The principal step -/

section Principal

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ Λ : List Formula} {Θ₁ Θ₂ Θ₃ : Placement}

/-- **E7, the principal step**: a cut of a par with a tensor is a cut on `A` followed by a cut on
`B`, with no exchange. By the reduction of the cut of a tensor with a par (`wiredCut_tensor`). -/
theorem CutDerivation.interp_cut_par_tensor (e : CutDerivation (A :: B :: Λ))
    (d₁ : CutDerivation (A.dual :: Γ)) (d₂ : CutDerivation (B.dual :: Δ))
    (h₁ : Θ₁.map Prod.fst = Λ) (h₂ : Θ₂.map Prod.fst = Γ) (h₃ : Θ₃.map Prod.fst = Δ)
    (hap : PlacedApart (Θ₁ ++ (Θ₂ ++ Θ₃))) :
    ((CutDerivation.cut (A := .par A B) (.par e) (.tensor d₁ d₂)).interp hMGU
      (Θ₁ ++ (Θ₂ ++ Θ₃))).PresentationEquivalent
      ((CutDerivation.cut (A := B) (Γ := Λ ++ Γ) (CutDerivation.cut (Γ := B :: Λ) e d₁) d₂).interp
        hMGU ((Θ₁ ++ Θ₂) ++ Θ₃)) := by
  have hl : Θ₂.length = Γ.length := by rw [← h₂, List.length_map]
  have hfr := placedApart_fresh (.par A B) (Formula.par A B).dual hap
  generalize freshIndex (Θ₁ ++ (Θ₂ ++ Θ₃)) = n at hfr
  -- the children of the two addresses
  have k₁ : PlacedApart ((A, child (n, []) .left) :: (B, child (n, []) .right) ::
      ((Formula.par A B).dual, ((n + 1, []) : SequentVertex)) :: (Θ₁ ++ (Θ₂ ++ Θ₃))) :=
    placedApart_children hfr
  have k₂ : PlacedApart (((Formula.par A B).dual, ((n + 1, []) : SequentVertex)) ::
      (A, child (n, []) .left) :: (B, child (n, []) .right) :: (Θ₁ ++ (Θ₂ ++ Θ₃))) :=
    placedApart_perm (by perm_count) k₁
  have k₃ : PlacedApart ((A.dual, child (n + 1, []) .left) :: (B.dual, child (n + 1, []) .right) ::
      (A, child (n, []) .left) :: (B, child (n, []) .right) :: (Θ₁ ++ (Θ₂ ++ Θ₃))) :=
    placedApart_children k₂
  -- the first cut, as a cut of a tensor with a par
  obtain ⟨a⟩ := CutDerivation.interp_cut_at hMGU (A := .par A B) (.par e) (.tensor d₁ d₂) h₁
    (Θ₂ := Θ₂ ++ Θ₃) (by rw [List.map_append, h₂, h₃]) hfr
  have hT : CutDerivation.interp hMGU (Γ := (Formula.par A B).dual :: (Γ ++ Δ))
      (CutDerivation.tensor d₁ d₂)
      (((Formula.par A B).dual, ((n + 1, []) : SequentVertex)) :: (Θ₂ ++ Θ₃)) =
      (d₁.interp hMGU ((A.dual, child (n + 1, []) .left) :: Θ₂)).disjointUnion
        (d₂.interp hMGU ((B.dual, child (n + 1, []) .right) :: Θ₃)) := by
    show (d₁.interp hMGU (_ :: (Θ₂ ++ Θ₃).take Γ.length)).disjointUnion
      (d₂.interp hMGU (_ :: (Θ₂ ++ Θ₃).drop Γ.length)) = _
    rw [List.take_left' hl, List.drop_left' hl]
  have hE : IsArrow ((.par A B, ((n, []) : SequentVertex)) :: Θ₁)
      ((CutDerivation.par e).interp hMGU ((.par A B, (n, [])) :: Θ₁)) :=
    (CutDerivation.par e).interp_isArrow hMGU (by simp [h₁])
      (hfr.sublist (.cons_cons _ (.cons _ (List.sublist_append_left _ _))))
  have hTa : IsArrow (((Formula.par A B).dual, ((n + 1, []) : SequentVertex)) :: (Θ₂ ++ Θ₃))
      (CutDerivation.interp hMGU (Γ := (Formula.par A B).dual :: (Γ ++ Δ))
        (CutDerivation.tensor d₁ d₂)
        (((Formula.par A B).dual, ((n + 1, []) : SequentVertex)) :: (Θ₂ ++ Θ₃))) :=
    CutDerivation.interp_isArrow hMGU (Γ := (Formula.par A B).dual :: (Γ ++ Δ))
      (CutDerivation.tensor d₁ d₂) (by simp [h₂, h₃])
      (hfr.sublist (.cons _ (.cons_cons _ (List.sublist_append_right _ _))))
  have hap₁ : PlacedApart ((.par A B, ((n, []) : SequentVertex)) :: (.par A B, (n + 1, [])) ::
      (Θ₁ ++ (Θ₂ ++ Θ₃))) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact List.Sublist.refl _) hfr
  obtain ⟨b⟩ := comp_comm hMGU hap₁ hE hTa
  -- the premises
  have hA₁ : PlacedApart ((A, child (n, []) .left) :: (B, child (n, []) .right) :: Θ₁) :=
    k₁.sublist (.cons_cons _ (.cons_cons _ (.cons _ (List.sublist_append_left _ _))))
  have he : IsArrow ((A, child (n, []) .left) :: (B, child (n, []) .right) :: Θ₁)
      (e.interp hMGU ((A, child (n, []) .left) :: (B, child (n, []) .right) :: Θ₁)) :=
    e.interp_isArrow hMGU (by simp [h₁]) hA₁
  have hd₁ : IsArrow ((A.dual, child (n + 1, []) .left) :: Θ₂)
      (d₁.interp hMGU ((A.dual, child (n + 1, []) .left) :: Θ₂)) :=
    d₁.interp_isArrow hMGU (by simp [h₂]) (k₃.sublist (.cons_cons _ (.cons _ (.cons _ (.cons _
      ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)))))))
  have hd₂ : IsArrow ((B.dual, child (n + 1, []) .right) :: Θ₃)
      (d₂.interp hMGU ((B.dual, child (n + 1, []) .right) :: Θ₃)) :=
    d₂.interp_isArrow hMGU (by simp [h₃]) (k₃.sublist (.cons _ (.cons_cons _ (.cons _ (.cons _
      ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)))))))
  -- the reduction of the cut
  have hapT : PlacedApart ((.tensor A.dual B.dual, ((n + 1, []) : SequentVertex)) ::
      (.tensor A.dual B.dual, (n, [])) :: (Θ₂ ++ (Θ₁ ++ Θ₃))) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (placedApart_perm (by perm_count) hfr :
        PlacedApart (((Formula.par A B).dual, ((n + 1, []) : SequentVertex)) ::
          (.par A B, (n, [])) :: (Θ₂ ++ (Θ₁ ++ Θ₃))))
  have hh : placed (((Formula.tensor A.dual B.dual).dual, ((n, []) : SequentVertex)) :: Θ₁)
      (e.interp hMGU ((A, child (n, []) .left) :: (B, child (n, []) .right) :: Θ₁)) := by
    show placed ((.par A.dual.dual B.dual.dual, _) :: Θ₁) _
    rw [Formula.dual_dual, Formula.dual_dual]
    exact hE.mem
  obtain ⟨c⟩ := (wiredCut_tensor hMGU hapT hd₁.mem hd₂.mem hh).1
  -- the two cuts, with the premises in the other order
  have hap₂ : PlacedApart ((A, child (n, []) .left) :: (A, child (n + 1, []) .left) ::
      (((B, child (n, []) .right) :: Θ₁) ++ Θ₂)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      ((placedApart_perm (by perm_count) k₃ : PlacedApart ((A, child (n, []) .left) ::
        (A.dual, child (n + 1, []) .left) :: (((B, child (n, []) .right) :: Θ₁) ++ Θ₂) ++
          (Θ₃ ++ [(B.dual, child (n + 1, []) .right)]))).sublist (List.sublist_append_left _ _))
  have hap₃ : PlacedApart ((B, child (n, []) .right) :: (B, child (n + 1, []) .right) ::
      ((Θ₁ ++ Θ₂) ++ Θ₃)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      ((placedApart_perm (by perm_count) k₃ : PlacedApart ((B, child (n, []) .right) ::
        (B.dual, child (n + 1, []) .right) :: ((Θ₁ ++ Θ₂) ++ Θ₃) ++
          [(A, child (n, []) .left), (A.dual, child (n + 1, []) .left)])).sublist
        (List.sublist_append_left _ _))
  obtain ⟨c₁⟩ := comp_comm hMGU hap₂ he hd₁
  have hX : IsArrow ((B, child (n, []) .right) :: (Θ₁ ++ Θ₂))
      (wiredCut hMGU A (child (n, []) .left) (child (n + 1, []) .left)
        (e.interp hMGU ((A, child (n, []) .left) :: (B, child (n, []) .right) :: Θ₁))
        (d₁.interp hMGU ((A.dual, child (n + 1, []) .left) :: Θ₂))) := he.comp hMGU hap₂ hd₁
  obtain ⟨c₂⟩ := comp_comm hMGU hap₃ hX hd₂
  obtain ⟨c₃⟩ := wiredCut_congr_equivalent hMGU (B := B.dual) (b := child (n + 1, []) .right)
    (b' := child (n, []) .right)
    (f := d₂.interp hMGU ((B.dual, child (n + 1, []) .right) :: Θ₃))
    ⟨RawConstellation.PresentationEquiv.refl _⟩ ⟨c₁⟩
  -- the interpretation of the two cuts
  have hap₂' : PlacedApart ((A, child (n, []) .left) :: (A.dual, child (n + 1, []) .left) ::
      (((B, child (n, []) .right) :: Θ₁) ++ Θ₂)) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact List.Sublist.refl _) hap₂
  have hap₃' : PlacedApart ((B, child (n, []) .right) :: (B.dual, child (n + 1, []) .right) ::
      ((Θ₁ ++ Θ₂) ++ Θ₃)) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact List.Sublist.refl _) hap₃
  obtain ⟨r₁⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := B :: Λ) e d₁
    (Θ₁ := (B, child (n, []) .right) :: Θ₁) (by simp [h₁]) h₂ hap₂'
  obtain ⟨r₂⟩ := CutDerivation.interp_cut_at hMGU (A := B) (Γ := Λ ++ Γ)
    (CutDerivation.cut (Γ := B :: Λ) e d₁) d₂ (Θ₁ := Θ₁ ++ Θ₂)
    (by rw [List.map_append, h₁, h₂]) h₃ hap₃'
  obtain ⟨r₃⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := child (n, []) .right)
    (b' := child (n + 1, []) .right)
    (g := d₂.interp hMGU ((B.dual, child (n + 1, []) .right) :: Θ₃))
    ⟨r₁⟩ ⟨RawConstellation.PresentationEquiv.refl _⟩
  rw [hT] at a b
  exact ⟨(((a.trans b).trans c).trans c₃.symm).trans ((c₂.symm.trans r₃.symm).trans r₂.symm)⟩

/-- **E7, the principal step**, the tensor on the left: the blocks of the conclusion are exchanged.
From the other one, by commutativity. -/
theorem CutDerivation.interp_cut_tensor_par (d₁ : CutDerivation (A :: Γ))
    (d₂ : CutDerivation (B :: Δ)) (e : CutDerivation (A.dual :: B.dual :: Λ))
    (h₁ : Θ₁.map Prod.fst = Λ) (h₂ : Θ₂.map Prod.fst = Γ) (h₃ : Θ₃.map Prod.fst = Δ)
    (hap : PlacedApart (Θ₁ ++ (Θ₂ ++ Θ₃))) :
    ((CutDerivation.cut (A := .tensor A B) (.tensor d₁ d₂) (.par e)).interp hMGU
      ((Θ₂ ++ Θ₃) ++ Θ₁)).PresentationEquivalent
      ((CutDerivation.cut (A := B.dual) (Γ := Λ ++ Γ) (CutDerivation.cut (Γ := B.dual :: Λ) e
        d₁.dualDual) d₂.dualDual).interp hMGU ((Θ₁ ++ Θ₂) ++ Θ₃)) := by
  have hl : Θ₂.length = Γ.length := by rw [← h₂, List.length_map]
  have hap' : PlacedApart ((Θ₂ ++ Θ₃) ++ Θ₁) := placedApart_perm List.perm_append_comm hap
  obtain ⟨a⟩ := CutDerivation.interp_cut_comm hMGU (A := .tensor A B) (.tensor d₁ d₂) (.par e)
    (Θ₁ := Θ₂ ++ Θ₃) (by rw [List.map_append, h₂, h₃]) h₁ hap'
  obtain ⟨b⟩ := CutDerivation.interp_cut_par_tensor hMGU e d₁.dualDual d₂.dualDual h₁ h₂ h₃ hap
  -- the two derivations of the tensor, with `A` and `B` read as their double duals
  have key : ((CutDerivation.cut (A := .par A.dual B.dual) (.par e)
      (CutDerivation.dualDual (A := .tensor A B) (.tensor d₁ d₂))).interp hMGU
        (Θ₁ ++ (Θ₂ ++ Θ₃))) =
      ((CutDerivation.cut (A := .par A.dual B.dual) (.par e)
        (.tensor d₁.dualDual d₂.dualDual)).interp hMGU (Θ₁ ++ (Θ₂ ++ Θ₃))) := by
    show wiredCut hMGU _ _ _ _ (CutDerivation.interp hMGU
      (CutDerivation.dualDual (A := .tensor A B) (.tensor d₁ d₂)) _) =
        wiredCut hMGU _ _ _ _ (CutDerivation.interp hMGU _ _)
    rw [CutDerivation.interp_dualDual]
    show wiredCut hMGU _ _ _ _ ((d₁.interp hMGU _).disjointUnion (d₂.interp hMGU _)) =
      wiredCut hMGU _ _ _ _ ((d₁.dualDual.interp hMGU _).disjointUnion
        (d₂.dualDual.interp hMGU _))
    rw [CutDerivation.interp_dualDual, CutDerivation.interp_dualDual, Formula.dual_dual,
      Formula.dual_dual]
  have a' := a
  rw [show ((CutDerivation.cut (A := (Formula.tensor A B).dual) (.par e)
      (CutDerivation.dualDual (A := .tensor A B) (.tensor d₁ d₂))).interp hMGU
        (Θ₁ ++ (Θ₂ ++ Θ₃))) = _ from key] at a'
  exact ⟨a'.trans b⟩

end Principal

/-! ## A formula, brought to the front -/

section Front

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Γ₂ : List Formula}

/-- **A formula, brought to the front of a block**, after a prefix, by exchanges of adjacent
formulas. -/
def CutDerivation.front : (P Γ₁ : List Formula) → CutDerivation (P ++ (Γ₁ ++ A :: Γ₂)) →
    CutDerivation (P ++ (A :: (Γ₁ ++ Γ₂)))
  | _, [], d => d
  | P, B :: Γ₁, d =>
      .exch P ((front (P ++ [B]) Γ₁ (d.cast (by simp))).cast (by simp))

/-- **Its interpretation** is that of the derivation, with the entry where it was. -/
theorem CutDerivation.interp_front : ∀ (P Γ₁ : List Formula)
    (d : CutDerivation (P ++ (Γ₁ ++ A :: Γ₂))) (Θ₀ Θ₁ Θ₂ : Placement)
    (a : Formula × SequentVertex), Θ₀.length = P.length → Θ₁.length = Γ₁.length →
      (CutDerivation.front P Γ₁ d).interp hMGU (Θ₀ ++ a :: (Θ₁ ++ Θ₂)) =
        d.interp hMGU (Θ₀ ++ (Θ₁ ++ a :: Θ₂))
  | _, [], _, _, [], _, _, _, _ => rfl
  | P, B :: Γ₁, d, Θ₀, b :: Θ₁, Θ₂, a, h₀, h₁ => by
      show CutDerivation.interp hMGU (CutDerivation.cast _ _)
        (swapAt P.length (Θ₀ ++ a :: b :: (Θ₁ ++ Θ₂))) = _
      rw [← h₀, swapAt_append, CutDerivation.interp_cast]
      have ih := interp_front (P ++ [B]) Γ₁ (d.cast (by simp)) (Θ₀ ++ [b]) Θ₁ Θ₂ a
        (by simp [h₀]) (by simpa using h₁)
      rw [CutDerivation.interp_cast] at ih
      rw [show Θ₀ ++ b :: a :: (Θ₁ ++ Θ₂) = (Θ₀ ++ [b]) ++ a :: (Θ₁ ++ Θ₂) by simp, ih,
        show (Θ₀ ++ [b]) ++ (Θ₁ ++ a :: Θ₂) = Θ₀ ++ ((b :: Θ₁) ++ a :: Θ₂) by simp]

end Front

/-! ## The commutations -/

section Commutations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {Γ Δ Λ Γ₁ Γ₂ : List Formula} {Θ₁ Θ₂ Θ₃ : Placement} {u b c : SequentVertex}

/-- **E7, the commutation with the par rule**, above the first premise: the cut formula goes past
the two premises of the par by two exchanges. -/
theorem CutDerivation.interp_cut_par (d : CutDerivation (B :: C :: A :: Γ))
    (e : CutDerivation (A.dual :: Δ)) (h₁ : Θ₁.map Prod.fst = Γ) (h₂ : Θ₂.map Prod.fst = Δ)
    (hap : PlacedApart ((.par B C, u) :: (Θ₁ ++ Θ₂))) :
    ((CutDerivation.cut (A := A) (Γ := .par B C :: Γ) (.exch [] (.par d)) e).interp hMGU
      ((.par B C, u) :: (Θ₁ ++ Θ₂))).PresentationEquivalent
      ((CutDerivation.par (CutDerivation.cut (A := A) (Γ := B :: C :: Γ)
        (.exch [] (.exch [B] d)) e)).interp hMGU ((.par B C, u) :: (Θ₁ ++ Θ₂))) := by
  have hfr := placedApart_fresh A A.dual hap
  generalize freshIndex ((.par B C, u) :: (Θ₁ ++ Θ₂)) = n at hfr
  obtain ⟨a⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := .par B C :: Γ)
    (.exch [] (.par d)) e (Θ₁ := (.par B C, u) :: Θ₁) (by simp [h₁]) h₂ hfr
  have hch : PlacedApart ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      (((B, child u .left) :: (C, child u .right) :: Θ₁) ++ Θ₂)) := by
    have k₁ : PlacedApart ((.par B C, u) :: (A, ((n, []) : SequentVertex)) ::
        (A.dual, (n + 1, [])) :: (Θ₁ ++ Θ₂)) := placedApart_perm (by perm_count) hfr
    exact placedApart_perm (by perm_count) (placedApart_children (C := B) (D := C) k₁)
  obtain ⟨a'⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := B :: C :: Γ)
    (.exch [] (.exch [B] d)) e (Θ₁ := (B, child u .left) :: (C, child u .right) :: Θ₁)
    (by simp [h₁]) h₂ hch
  exact ⟨a.trans a'.symm⟩

/-- **E7, the commutation with the exchange rule**, above the first premise. -/
theorem CutDerivation.interp_cut_exch (d : CutDerivation (A :: (Γ₁ ++ B :: C :: Γ₂)))
    (e : CutDerivation (A.dual :: Δ)) (h₁ : Θ₁.map Prod.fst = Γ₁) (h₂ : Θ₂.map Prod.fst = Γ₂)
    (h₃ : Θ₃.map Prod.fst = Δ)
    (hap : PlacedApart ((Θ₁ ++ (C, c) :: (B, b) :: Θ₂) ++ Θ₃)) :
    ((CutDerivation.cut (A := A) (Γ := Γ₁ ++ C :: B :: Γ₂) (.exch (A :: Γ₁) d) e).interp hMGU
      ((Θ₁ ++ (C, c) :: (B, b) :: Θ₂) ++ Θ₃)).PresentationEquivalent
      ((CutDerivation.exch Γ₁ ((CutDerivation.cut d e).cast (by simp) :
        CutDerivation (Γ₁ ++ B :: C :: (Γ₂ ++ Δ)))).interp hMGU
        ((Θ₁ ++ (C, c) :: (B, b) :: Θ₂) ++ Θ₃)) := by
  have hl : Θ₁.length = Γ₁.length := by rw [← h₁, List.length_map]
  have hfr := placedApart_fresh A A.dual hap
  generalize freshIndex ((Θ₁ ++ (C, c) :: (B, b) :: Θ₂) ++ Θ₃) = n at hfr
  obtain ⟨a⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := Γ₁ ++ C :: B :: Γ₂)
    (.exch (A :: Γ₁) d) e (Θ₁ := Θ₁ ++ (C, c) :: (B, b) :: Θ₂) (by simp [h₁, h₂]) h₃ hfr
  have hswap : swapAt (A :: Γ₁).length ((A, ((n, []) : SequentVertex)) ::
      (Θ₁ ++ (C, c) :: (B, b) :: Θ₂)) = (A, (n, [])) :: (Θ₁ ++ (B, b) :: (C, c) :: Θ₂) := by
    show (A, ((n, []) : SequentVertex)) :: swapAt Γ₁.length (Θ₁ ++ (C, c) :: (B, b) :: Θ₂) = _
    rw [← hl, swapAt_append]
  have e₁ : CutDerivation.interp hMGU (Γ := A :: (Γ₁ ++ C :: B :: Γ₂)) (.exch (A :: Γ₁) d)
      ((A, ((n, []) : SequentVertex)) :: (Θ₁ ++ (C, c) :: (B, b) :: Θ₂)) =
      d.interp hMGU ((A, (n, [])) :: (Θ₁ ++ (B, b) :: (C, c) :: Θ₂)) := by
    show d.interp hMGU (swapAt (A :: Γ₁).length _) = _
    rw [hswap]
  rw [e₁] at a
  have hfr' : PlacedApart ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      ((Θ₁ ++ (B, b) :: (C, c) :: Θ₂) ++ Θ₃)) := placedApart_perm (by perm_count) hfr
  obtain ⟨a'⟩ := CutDerivation.interp_cut_at hMGU d e (Θ₁ := Θ₁ ++ (B, b) :: (C, c) :: Θ₂)
    (by simp [h₁, h₂]) h₃ hfr'
  have e₂ : (CutDerivation.exch Γ₁ ((CutDerivation.cut d e).cast (by simp) :
      CutDerivation (Γ₁ ++ B :: C :: (Γ₂ ++ Δ)))).interp hMGU
        ((Θ₁ ++ (C, c) :: (B, b) :: Θ₂) ++ Θ₃) =
      (CutDerivation.cut d e).interp hMGU ((Θ₁ ++ (B, b) :: (C, c) :: Θ₂) ++ Θ₃) := by
    show CutDerivation.interp hMGU (CutDerivation.cast _ _) (swapAt Γ₁.length _) = _
    rw [CutDerivation.interp_cast, ← hl,
      show (Θ₁ ++ (C, c) :: (B, b) :: Θ₂) ++ Θ₃ = Θ₁ ++ (C, c) :: (B, b) :: (Θ₂ ++ Θ₃) by simp,
      swapAt_append,
      show Θ₁ ++ (B, b) :: (C, c) :: (Θ₂ ++ Θ₃) = (Θ₁ ++ (B, b) :: (C, c) :: Θ₂) ++ Θ₃ by simp]
  rw [e₂]
  exact ⟨a.trans a'.symm⟩

/-- **E7, the commutation with the tensor rule**, above its first premise: the blocks of the
conclusion are exchanged. -/
theorem CutDerivation.interp_cut_tensor_left (d₁ : CutDerivation (B :: A :: Γ₁))
    (d₂ : CutDerivation (C :: Γ₂)) (e : CutDerivation (A.dual :: Δ))
    (h₁ : Θ₁.map Prod.fst = Γ₁) (h₂ : Θ₂.map Prod.fst = Γ₂) (h₃ : Θ₃.map Prod.fst = Δ)
    (hap : PlacedApart ((.tensor B C, u) :: ((Θ₁ ++ Θ₂) ++ Θ₃))) :
    ((CutDerivation.cut (A := A) (Γ := .tensor B C :: (Γ₁ ++ Γ₂))
      (.exch [] (.tensor (Γ := A :: Γ₁) d₁ d₂)) e).interp hMGU
        ((.tensor B C, u) :: ((Θ₁ ++ Θ₂) ++ Θ₃))).PresentationEquivalent
      ((CutDerivation.tensor (Γ := Γ₁ ++ Δ)
        (CutDerivation.cut (A := A) (Γ := B :: Γ₁) (.exch [] d₁) e) d₂).interp hMGU
          ((.tensor B C, u) :: ((Θ₁ ++ Θ₃) ++ Θ₂))) := by
  have hl₁ : Θ₁.length = Γ₁.length := by rw [← h₁, List.length_map]
  have hl₃ : Θ₃.length = Δ.length := by rw [← h₃, List.length_map]
  have hfr := placedApart_fresh A A.dual hap
  generalize freshIndex ((.tensor B C, u) :: ((Θ₁ ++ Θ₂) ++ Θ₃)) = n at hfr
  obtain ⟨a⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := .tensor B C :: (Γ₁ ++ Γ₂))
    (.exch [] (.tensor (Γ := A :: Γ₁) d₁ d₂)) e (Θ₁ := (.tensor B C, u) :: (Θ₁ ++ Θ₂))
    (by simp [h₁, h₂]) h₃ hfr
  -- the first premise is the union of the two
  have e₁ : CutDerivation.interp hMGU (Γ := A :: .tensor B C :: (Γ₁ ++ Γ₂))
      (.exch [] (.tensor (Γ := A :: Γ₁) d₁ d₂))
      ((A, ((n, []) : SequentVertex)) :: (.tensor B C, u) :: (Θ₁ ++ Θ₂)) =
      (d₁.interp hMGU ((B, child u .left) :: (A, (n, [])) :: Θ₁)).disjointUnion
        (d₂.interp hMGU ((C, child u .right) :: Θ₂)) := by
    show (d₁.interp hMGU ((B, child u .left) ::
        ((A, ((n, []) : SequentVertex)) :: (Θ₁ ++ Θ₂)).take (A :: Γ₁).length)).disjointUnion
      (d₂.interp hMGU ((C, child u .right) ::
        ((A, ((n, []) : SequentVertex)) :: (Θ₁ ++ Θ₂)).drop (A :: Γ₁).length)) = _
    have ht : ((A, ((n, []) : SequentVertex)) :: (Θ₁ ++ Θ₂)).take (A :: Γ₁).length =
        (A, (n, [])) :: Θ₁ := by
      show (A, ((n, []) : SequentVertex)) :: (Θ₁ ++ Θ₂).take Γ₁.length = _
      rw [List.take_left' hl₁]
    have hd : ((A, ((n, []) : SequentVertex)) :: (Θ₁ ++ Θ₂)).drop (A :: Γ₁).length = Θ₂ := by
      show (Θ₁ ++ Θ₂).drop Γ₁.length = _
      rw [List.drop_left' hl₁]
    rw [ht, hd]
  rw [e₁] at a
  -- the second premise of the tensor is a bystander
  have hch : PlacedApart ((B, child u .left) :: (C, child u .right) ::
      (A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) :: ((Θ₁ ++ Θ₂) ++ Θ₃)) :=
    placedApart_children (E := .tensor B C)
      (placedApart_perm (by perm_count) hfr : PlacedApart ((.tensor B C, u) ::
        (A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) :: ((Θ₁ ++ Θ₂) ++ Θ₃)))
  have hd₂ : PlacedApart ((C, child u .right) :: Θ₂) :=
    (placedApart_perm (by perm_count) hch : PlacedApart ((C, child u .right) :: Θ₂ ++
      ((B, child u .left) :: (A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
        (Θ₁ ++ Θ₃)))).sublist (List.sublist_append_left _ _)
  have m₂ := (d₂.interp_isArrow hMGU (Θ := (C, child u .right) :: Θ₂) (by simp [h₂]) hd₂).mem
  have hside : ∀ {v : SequentVertex}, v = (n, []) ∨ v = (n + 1, []) →
      MLL.Apart (formulaSites A v) (placedSites ((C, child u .right) :: Θ₂)) := by
    intro v hv ℓ h ⟨x, hx, h'⟩
    have hap' : PlacedApart ((A, v) :: (C, child u .right) :: Θ₂) := by
      rcases hv with rfl | rfl
      · exact (placedApart_perm (by perm_count) hch : PlacedApart
          ((A, ((n, []) : SequentVertex)) :: (C, child u .right) :: Θ₂ ++
            ((B, child u .left) :: (A.dual, (n + 1, [])) :: (Θ₁ ++ Θ₃)))).sublist
          (List.sublist_append_left _ _)
      · exact placedApart_of_snd_sublist (by
          simp only [List.map_cons]
          exact List.Sublist.refl _)
          ((placedApart_perm (by perm_count) hch : PlacedApart
            ((A.dual, ((n + 1, []) : SequentVertex)) :: (C, child u .right) :: Θ₂ ++
              ((B, child u .left) :: (A, (n, [])) :: (Θ₁ ++ Θ₃)))).sublist
            (List.sublist_append_left _ _))
    exact hap'.head x hx ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h')
  obtain ⟨b⟩ := wiredCut_bystander hMGU (C := A) (u := (n, [])) (x := (n + 1, []))
    (f := d₁.interp hMGU ((B, child u .left) :: (A, (n, [])) :: Θ₁))
    (h := e.interp hMGU ((A.dual, (n + 1, [])) :: Θ₃)) (hside (.inl rfl)) (hside (.inr rfl))
    m₂.1.2
  -- the other side
  have hfr₂ : PlacedApart ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      (((B, child u .left) :: Θ₁) ++ Θ₃)) :=
    (placedApart_perm (by perm_count) hch : PlacedApart ((A, ((n, []) : SequentVertex)) ::
      (A.dual, (n + 1, [])) :: (((B, child u .left) :: Θ₁) ++ Θ₃) ++
        ((C, child u .right) :: Θ₂))).sublist (List.sublist_append_left _ _)
  obtain ⟨a'⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := B :: Γ₁) (.exch [] d₁) e
    (Θ₁ := (B, child u .left) :: Θ₁) (by simp [h₁]) h₃ hfr₂
  have e₂ : (CutDerivation.tensor (Γ := Γ₁ ++ Δ)
      (CutDerivation.cut (A := A) (Γ := B :: Γ₁) (.exch [] d₁) e) d₂).interp hMGU
        ((.tensor B C, u) :: ((Θ₁ ++ Θ₃) ++ Θ₂)) =
      ((CutDerivation.cut (A := A) (Γ := B :: Γ₁) (.exch [] d₁) e).interp hMGU
        (((B, child u .left) :: Θ₁) ++ Θ₃)).disjointUnion
        (d₂.interp hMGU ((C, child u .right) :: Θ₂)) := by
    have hl : (Θ₁ ++ Θ₃).length = (Γ₁ ++ Δ).length := by simp [hl₁, hl₃]
    show (CutDerivation.interp hMGU _ ((B, child u .left) ::
      ((Θ₁ ++ Θ₃) ++ Θ₂).take (Γ₁ ++ Δ).length)).disjointUnion
      (d₂.interp hMGU ((C, child u .right) :: ((Θ₁ ++ Θ₃) ++ Θ₂).drop (Γ₁ ++ Δ).length)) = _
    rw [List.take_left' hl, List.drop_left' hl]
    rfl
  rw [e₂]
  exact ⟨(a.trans b).trans
    (a'.symm.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩

/-- **E7, the commutation with the tensor rule**, above its second premise: the cut formula is
brought to the front, and the conclusion is the same up to associativity of its blocks. -/
theorem CutDerivation.interp_cut_tensor_right (d₁ : CutDerivation (B :: Γ₁))
    (d₂ : CutDerivation (C :: A :: Γ₂)) (e : CutDerivation (A.dual :: Δ))
    (h₁ : Θ₁.map Prod.fst = Γ₁) (h₂ : Θ₂.map Prod.fst = Γ₂) (h₃ : Θ₃.map Prod.fst = Δ)
    (hap : PlacedApart ((.tensor B C, u) :: ((Θ₁ ++ Θ₂) ++ Θ₃))) :
    ((CutDerivation.cut (A := A) (Γ := .tensor B C :: (Γ₁ ++ Γ₂))
      (.front [] (.tensor B C :: Γ₁) (.tensor (Δ := A :: Γ₂) d₁ d₂)) e).interp hMGU
        ((.tensor B C, u) :: ((Θ₁ ++ Θ₂) ++ Θ₃))).PresentationEquivalent
      ((CutDerivation.tensor (Δ := Γ₂ ++ Δ) d₁
        (CutDerivation.cut (A := A) (Γ := C :: Γ₂) (.exch [] d₂) e)).interp hMGU
          ((.tensor B C, u) :: (Θ₁ ++ (Θ₂ ++ Θ₃)))) := by
  have hl₁ : Θ₁.length = Γ₁.length := by rw [← h₁, List.length_map]
  have hfr := placedApart_fresh A A.dual hap
  generalize freshIndex ((.tensor B C, u) :: ((Θ₁ ++ Θ₂) ++ Θ₃)) = n at hfr
  obtain ⟨a⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := .tensor B C :: (Γ₁ ++ Γ₂))
    (.front [] (.tensor B C :: Γ₁) (.tensor (Δ := A :: Γ₂) d₁ d₂)) e
    (Θ₁ := (.tensor B C, u) :: (Θ₁ ++ Θ₂)) (by simp [h₁, h₂]) h₃ hfr
  -- the first premise is the union of the two
  have e₁ : CutDerivation.interp hMGU (Γ := A :: .tensor B C :: (Γ₁ ++ Γ₂))
      (.front [] (.tensor B C :: Γ₁) (.tensor (Δ := A :: Γ₂) d₁ d₂))
      ((A, ((n, []) : SequentVertex)) :: (.tensor B C, u) :: (Θ₁ ++ Θ₂)) =
      (d₁.interp hMGU ((B, child u .left) :: Θ₁)).disjointUnion
        (d₂.interp hMGU ((C, child u .right) :: (A, (n, [])) :: Θ₂)) := by
    have h := CutDerivation.interp_front hMGU [] (.tensor B C :: Γ₁)
      (CutDerivation.tensor (Δ := A :: Γ₂) d₁ d₂) [] ((.tensor B C, u) :: Θ₁) Θ₂
      (A, ((n, []) : SequentVertex)) rfl (by simp [hl₁])
    refine h.trans ?_
    show (d₁.interp hMGU ((B, child u .left) ::
        (Θ₁ ++ (A, ((n, []) : SequentVertex)) :: Θ₂).take Γ₁.length)).disjointUnion
      (d₂.interp hMGU ((C, child u .right) ::
        (Θ₁ ++ (A, ((n, []) : SequentVertex)) :: Θ₂).drop Γ₁.length)) = _
    rw [List.take_left' hl₁, List.drop_left' hl₁]
  rw [e₁] at a
  -- the first premise of the tensor is a bystander
  have hch : PlacedApart ((B, child u .left) :: (C, child u .right) ::
      (A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) :: ((Θ₁ ++ Θ₂) ++ Θ₃)) :=
    placedApart_children (E := .tensor B C)
      (placedApart_perm (by perm_count) hfr : PlacedApart ((.tensor B C, u) ::
        (A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) :: ((Θ₁ ++ Θ₂) ++ Θ₃)))
  have hd₁ : PlacedApart ((B, child u .left) :: Θ₁) :=
    (placedApart_perm (by perm_count) hch : PlacedApart ((B, child u .left) :: Θ₁ ++
      ((C, child u .right) :: (A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
        (Θ₂ ++ Θ₃)))).sublist (List.sublist_append_left _ _)
  have m₁ := (d₁.interp_isArrow hMGU (Θ := (B, child u .left) :: Θ₁) (by simp [h₁]) hd₁).mem
  have hside : ∀ {v : SequentVertex}, v = (n, []) ∨ v = (n + 1, []) →
      MLL.Apart (formulaSites A v) (placedSites ((B, child u .left) :: Θ₁)) := by
    intro v hv ℓ h ⟨x, hx, h'⟩
    have hap' : PlacedApart ((A, v) :: (B, child u .left) :: Θ₁) := by
      rcases hv with rfl | rfl
      · exact (placedApart_perm (by perm_count) hch : PlacedApart
          ((A, ((n, []) : SequentVertex)) :: (B, child u .left) :: Θ₁ ++
            ((C, child u .right) :: (A.dual, (n + 1, [])) :: (Θ₂ ++ Θ₃)))).sublist
          (List.sublist_append_left _ _)
      · exact placedApart_of_snd_sublist (by
          simp only [List.map_cons]
          exact List.Sublist.refl _)
          ((placedApart_perm (by perm_count) hch : PlacedApart
            ((A.dual, ((n + 1, []) : SequentVertex)) :: (B, child u .left) :: Θ₁ ++
              ((C, child u .right) :: (A, (n, [])) :: (Θ₂ ++ Θ₃)))).sublist
            (List.sublist_append_left _ _))
    exact hap'.head x hx ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h')
  obtain ⟨b₀⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := ((n, []) : SequentVertex))
    (b' := (n + 1, [])) (g := e.interp hMGU ((A.dual, (n + 1, [])) :: Θ₃))
    ⟨RawConstellation.disjointUnion_comm (d₁.interp hMGU ((B, child u .left) :: Θ₁))
      (d₂.interp hMGU ((C, child u .right) :: (A, (n, [])) :: Θ₂))⟩
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨b₁⟩ := wiredCut_bystander hMGU (C := A) (u := (n, [])) (x := (n + 1, []))
    (f := d₂.interp hMGU ((C, child u .right) :: (A, (n, [])) :: Θ₂))
    (h := e.interp hMGU ((A.dual, (n + 1, [])) :: Θ₃)) (hside (.inl rfl)) (hside (.inr rfl))
    m₁.1.2
  -- the other side
  have hfr₂ : PlacedApart ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      (((C, child u .right) :: Θ₂) ++ Θ₃)) :=
    (placedApart_perm (by perm_count) hch : PlacedApart ((A, ((n, []) : SequentVertex)) ::
      (A.dual, (n + 1, [])) :: (((C, child u .right) :: Θ₂) ++ Θ₃) ++
        ((B, child u .left) :: Θ₁))).sublist (List.sublist_append_left _ _)
  obtain ⟨a'⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := C :: Γ₂) (.exch [] d₂) e
    (Θ₁ := (C, child u .right) :: Θ₂) (by simp [h₂]) h₃ hfr₂
  have e₂ : (CutDerivation.tensor (Δ := Γ₂ ++ Δ) d₁
      (CutDerivation.cut (A := A) (Γ := C :: Γ₂) (.exch [] d₂) e)).interp hMGU
        ((.tensor B C, u) :: (Θ₁ ++ (Θ₂ ++ Θ₃))) =
      (d₁.interp hMGU ((B, child u .left) :: Θ₁)).disjointUnion
        ((CutDerivation.cut (A := A) (Γ := C :: Γ₂) (.exch [] d₂) e).interp hMGU
          (((C, child u .right) :: Θ₂) ++ Θ₃)) := by
    show (d₁.interp hMGU ((B, child u .left) ::
        (Θ₁ ++ (Θ₂ ++ Θ₃)).take Γ₁.length)).disjointUnion
      (CutDerivation.interp hMGU _ ((C, child u .right) ::
        (Θ₁ ++ (Θ₂ ++ Θ₃)).drop Γ₁.length)) = _
    rw [List.take_left' hl₁, List.drop_left' hl₁]
    rfl
  rw [e₂]
  exact ⟨(((a.trans b₀).trans b₁).trans (RawConstellation.disjointUnion_comm _ _)).trans
    ((RawConstellation.PresentationEquiv.refl _).disjointUnion a'.symm)⟩

/-- **E7, the commutation with a cut**, above its first premise: two cuts on two formulas of one
premise, in either order; the blocks of the conclusion are exchanged. From (A2). -/
theorem CutDerivation.interp_cut_cut_left (d : CutDerivation (B :: A :: Γ))
    (e₁ : CutDerivation (B.dual :: Δ)) (e₂ : CutDerivation (A.dual :: Λ))
    (h₁ : Θ₁.map Prod.fst = Γ) (h₂ : Θ₂.map Prod.fst = Δ) (h₃ : Θ₃.map Prod.fst = Λ)
    (hap : PlacedApart ((Θ₁ ++ Θ₂) ++ Θ₃)) :
    ((CutDerivation.cut (A := A) (Γ := Γ ++ Δ) (CutDerivation.cut (A := B) (Γ := A :: Γ) d e₁)
      e₂).interp hMGU ((Θ₁ ++ Θ₂) ++ Θ₃)).PresentationEquivalent
      ((CutDerivation.cut (A := B) (Γ := Γ ++ Λ)
        (CutDerivation.cut (A := A) (Γ := B :: Γ) (.exch [] d) e₂) e₁).interp hMGU
          ((Θ₁ ++ Θ₃) ++ Θ₂)) := by
  -- four fresh addresses
  have hn := indexLt_freshIndex ((Θ₁ ++ Θ₂) ++ Θ₃)
  generalize freshIndex ((Θ₁ ++ Θ₂) ++ Θ₃) = n at hn
  have hfr₂ := placedApart_fresh_two A A.dual hn hap
  have hn₂ : IndexLt (n + 2) ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      ((Θ₁ ++ Θ₂) ++ Θ₃)) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · show n < n + 2
      omega
    · show n + 1 < n + 2
      omega
    · have := hn x hx
      omega
  have hfr := placedApart_fresh_two B B.dual hn₂ hfr₂
  -- the left side
  have k₁ : PlacedApart ((B, ((n + 2, []) : SequentVertex)) :: (B.dual, (n + 2 + 1, [])) ::
      (((A, (n, [])) :: Θ₁) ++ Θ₂)) :=
    (placedApart_perm (by perm_count) hfr : PlacedApart ((B, ((n + 2, []) : SequentVertex)) ::
      (B.dual, (n + 2 + 1, [])) :: (((A, (n, [])) :: Θ₁) ++ Θ₂) ++
        ((A.dual, (n + 1, [])) :: Θ₃))).sublist (List.sublist_append_left _ _)
  obtain ⟨a₁⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := Γ ++ Δ)
    (CutDerivation.cut (A := B) (Γ := A :: Γ) d e₁) e₂ (Θ₁ := Θ₁ ++ Θ₂)
    (by rw [List.map_append, h₁, h₂]) h₃ hfr₂
  obtain ⟨a₂⟩ := CutDerivation.interp_cut_at hMGU (A := B) (Γ := A :: Γ) d e₁
    (Θ₁ := (A, ((n, []) : SequentVertex)) :: Θ₁) (by simp [h₁]) h₂ k₁
  obtain ⟨a₃⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := ((n, []) : SequentVertex))
    (b' := (n + 1, [])) (g := e₂.interp hMGU ((A.dual, (n + 1, [])) :: Θ₃)) ⟨a₂⟩
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  -- the two cuts, in the other order
  have k₂ : PlacedApart ((B, ((n + 2, []) : SequentVertex)) :: (B, (n + 2 + 1, [])) ::
      (A, (n, [])) :: (A, (n + 1, [])) :: (Θ₁ ++ (Θ₂ ++ Θ₃))) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (placedApart_perm (by perm_count) hfr : PlacedApart ((B, ((n + 2, []) : SequentVertex)) ::
        (B.dual, (n + 2 + 1, [])) :: (A, (n, [])) :: (A.dual, (n + 1, [])) ::
          (Θ₁ ++ (Θ₂ ++ Θ₃))))
  have f₁ := d.interp_isArrow hMGU
    (Θ := (B, ((n + 2, []) : SequentVertex)) :: (A, (n, [])) :: Θ₁) (by simp [h₁])
    ((k₁.sublist (.cons_cons _ (.cons _ (List.sublist_append_left _ _)))))
  have g₁ := e₁.interp_isArrow hMGU (Θ := (B.dual, ((n + 2 + 1, []) : SequentVertex)) :: Θ₂)
    (by simp [h₂]) ((k₁.sublist (.cons _ (.cons_cons _ (List.sublist_append_right _ _)))))
  have g₂ := e₂.interp_isArrow hMGU (Θ := (A.dual, ((n + 1, []) : SequentVertex)) :: Θ₃)
    (by simp [h₃]) ((hfr₂.sublist (.cons _ (.cons_cons _ (List.sublist_append_right _ _)))))
  obtain ⟨b⟩ := comp_parallel hMGU k₂ f₁ g₁ g₂
  -- the right side
  have k₃ : PlacedApart ((B, ((n + 2, []) : SequentVertex)) :: (B.dual, (n + 2 + 1, [])) ::
      ((Θ₁ ++ Θ₃) ++ Θ₂)) :=
    (placedApart_perm (by perm_count) hfr : PlacedApart ((B, ((n + 2, []) : SequentVertex)) ::
      (B.dual, (n + 2 + 1, [])) :: ((Θ₁ ++ Θ₃) ++ Θ₂) ++
        [(A, (n, [])), (A.dual, (n + 1, []))])).sublist (List.sublist_append_left _ _)
  have k₄ : PlacedApart ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      (((B, (n + 2, [])) :: Θ₁) ++ Θ₃)) :=
    (placedApart_perm (by perm_count) hfr : PlacedApart ((A, ((n, []) : SequentVertex)) ::
      (A.dual, (n + 1, [])) :: (((B, (n + 2, [])) :: Θ₁) ++ Θ₃) ++
        ((B.dual, (n + 2 + 1, [])) :: Θ₂))).sublist (List.sublist_append_left _ _)
  obtain ⟨c₁⟩ := CutDerivation.interp_cut_at hMGU (A := B) (Γ := Γ ++ Λ)
    (CutDerivation.cut (A := A) (Γ := B :: Γ) (.exch [] d) e₂) e₁ (Θ₁ := Θ₁ ++ Θ₃)
    (by rw [List.map_append, h₁, h₃]) h₂ k₃
  obtain ⟨c₂⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := B :: Γ) (.exch [] d) e₂
    (Θ₁ := (B, ((n + 2, []) : SequentVertex)) :: Θ₁) (by simp [h₁]) h₃ k₄
  obtain ⟨c₃⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := ((n + 2, []) : SequentVertex))
    (b' := (n + 2 + 1, [])) (g := e₁.interp hMGU ((B.dual, (n + 2 + 1, [])) :: Θ₂)) ⟨c₂⟩
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  exact ⟨((a₁.trans a₃).trans b).trans (c₃.symm.trans c₁.symm)⟩

/-- **E7, the commutation with a cut**, above its second premise: the cut formula is brought to the
front, and the conclusion is the same up to associativity of its blocks. From (A1). -/
theorem CutDerivation.interp_cut_cut_right (d : CutDerivation (B :: Γ))
    (e₁ : CutDerivation (B.dual :: A :: Δ)) (e₂ : CutDerivation (A.dual :: Λ))
    (h₁ : Θ₁.map Prod.fst = Γ) (h₂ : Θ₂.map Prod.fst = Δ) (h₃ : Θ₃.map Prod.fst = Λ)
    (hap : PlacedApart ((Θ₁ ++ Θ₂) ++ Θ₃)) :
    ((CutDerivation.cut (A := A) (Γ := Γ ++ Δ)
      (.front [] Γ (CutDerivation.cut (A := B) (Δ := A :: Δ) d e₁)) e₂).interp hMGU
        ((Θ₁ ++ Θ₂) ++ Θ₃)).PresentationEquivalent
      ((CutDerivation.cut (A := B) (Δ := Δ ++ Λ) d
        (CutDerivation.cut (A := A) (Γ := B.dual :: Δ) (.exch [] e₁) e₂)).interp hMGU
          (Θ₁ ++ (Θ₂ ++ Θ₃))) := by
  have hl₁ : Θ₁.length = Γ.length := by rw [← h₁, List.length_map]
  -- four fresh addresses
  have hn := indexLt_freshIndex ((Θ₁ ++ Θ₂) ++ Θ₃)
  generalize freshIndex ((Θ₁ ++ Θ₂) ++ Θ₃) = n at hn
  have hfr₂ := placedApart_fresh_two A A.dual hn hap
  have hn₂ : IndexLt (n + 2) ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      ((Θ₁ ++ Θ₂) ++ Θ₃)) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · show n < n + 2
      omega
    · show n + 1 < n + 2
      omega
    · have := hn x hx
      omega
  have hfr := placedApart_fresh_two B B.dual hn₂ hfr₂
  -- the left side
  have k₁ : PlacedApart ((B, ((n + 2, []) : SequentVertex)) :: (B.dual, (n + 2 + 1, [])) ::
      (Θ₁ ++ ((A, (n, [])) :: Θ₂))) :=
    (placedApart_perm (by perm_count) hfr : PlacedApart ((B, ((n + 2, []) : SequentVertex)) ::
      (B.dual, (n + 2 + 1, [])) :: (Θ₁ ++ ((A, (n, [])) :: Θ₂)) ++
        ((A.dual, (n + 1, [])) :: Θ₃))).sublist (List.sublist_append_left _ _)
  obtain ⟨a₁⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := Γ ++ Δ)
    (.front [] Γ (CutDerivation.cut (A := B) (Δ := A :: Δ) d e₁)) e₂ (Θ₁ := Θ₁ ++ Θ₂)
    (by rw [List.map_append, h₁, h₂]) h₃ hfr₂
  have hfront : CutDerivation.interp hMGU (Γ := A :: (Γ ++ Δ))
      (.front [] Γ (CutDerivation.cut (A := B) (Δ := A :: Δ) d e₁))
      ((A, ((n, []) : SequentVertex)) :: (Θ₁ ++ Θ₂)) =
      (CutDerivation.cut (A := B) (Δ := A :: Δ) d e₁).interp hMGU
        (Θ₁ ++ ((A, (n, [])) :: Θ₂)) :=
    CutDerivation.interp_front hMGU [] Γ (CutDerivation.cut (A := B) (Δ := A :: Δ) d e₁) [] Θ₁ Θ₂
      (A, ((n, []) : SequentVertex)) rfl hl₁
  rw [hfront] at a₁
  obtain ⟨a₂⟩ := CutDerivation.interp_cut_at hMGU (A := B) (Δ := A :: Δ) d e₁
    (Θ₂ := (A, ((n, []) : SequentVertex)) :: Θ₂) h₁ (by simp [h₂]) k₁
  obtain ⟨a₃⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := ((n, []) : SequentVertex))
    (b' := (n + 1, [])) (g := e₂.interp hMGU ((A.dual, (n + 1, [])) :: Θ₃)) ⟨a₂⟩
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  -- associativity
  have k₂ : PlacedApart ((B, ((n + 2, []) : SequentVertex)) :: (B, (n + 2 + 1, [])) ::
      (A, (n, [])) :: (A, (n + 1, [])) :: (Θ₁ ++ (Θ₂ ++ Θ₃))) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (placedApart_perm (by perm_count) hfr : PlacedApart ((B, ((n + 2, []) : SequentVertex)) ::
        (B.dual, (n + 2 + 1, [])) :: (A, (n, [])) :: (A.dual, (n + 1, [])) ::
          (Θ₁ ++ (Θ₂ ++ Θ₃))))
  have f₁ := d.interp_isArrow hMGU (Θ := (B, ((n + 2, []) : SequentVertex)) :: Θ₁)
    (by simp [h₁]) ((k₁.sublist (.cons_cons _ (.cons _ (List.sublist_append_left _ _)))))
  have g₁ := e₁.interp_isArrow hMGU
    (Θ := (B.dual, ((n + 2 + 1, []) : SequentVertex)) :: (A, (n, [])) :: Θ₂)
    (by simp [h₂]) ((k₁.sublist (.cons _ (.cons_cons _ (List.sublist_append_right _ _)))))
  have g₂ := e₂.interp_isArrow hMGU (Θ := (A.dual, ((n + 1, []) : SequentVertex)) :: Θ₃)
    (by simp [h₃]) ((hfr₂.sublist (.cons _ (.cons_cons _ (List.sublist_append_right _ _)))))
  obtain ⟨b⟩ := comp_sequential hMGU k₂ f₁ g₁ g₂
  -- the right side
  have k₃ : PlacedApart ((B, ((n + 2, []) : SequentVertex)) :: (B.dual, (n + 2 + 1, [])) ::
      (Θ₁ ++ (Θ₂ ++ Θ₃))) :=
    (placedApart_perm (by perm_count) hfr : PlacedApart ((B, ((n + 2, []) : SequentVertex)) ::
      (B.dual, (n + 2 + 1, [])) :: (Θ₁ ++ (Θ₂ ++ Θ₃)) ++
        [(A, (n, [])), (A.dual, (n + 1, []))])).sublist (List.sublist_append_left _ _)
  have k₄ : PlacedApart ((A, ((n, []) : SequentVertex)) :: (A.dual, (n + 1, [])) ::
      (((B.dual, (n + 2 + 1, [])) :: Θ₂) ++ Θ₃)) :=
    (placedApart_perm (by perm_count) hfr : PlacedApart ((A, ((n, []) : SequentVertex)) ::
      (A.dual, (n + 1, [])) :: (((B.dual, (n + 2 + 1, [])) :: Θ₂) ++ Θ₃) ++
        ((B, (n + 2, [])) :: Θ₁))).sublist (List.sublist_append_left _ _)
  obtain ⟨c₁⟩ := CutDerivation.interp_cut_at hMGU (A := B) (Δ := Δ ++ Λ) d
    (CutDerivation.cut (A := A) (Γ := B.dual :: Δ) (.exch [] e₁) e₂) (Θ₂ := Θ₂ ++ Θ₃) h₁
    (by rw [List.map_append, h₂, h₃]) k₃
  obtain ⟨c₂⟩ := CutDerivation.interp_cut_at hMGU (A := A) (Γ := B.dual :: Δ) (.exch [] e₁) e₂
    (Θ₁ := (B.dual, ((n + 2 + 1, []) : SequentVertex)) :: Θ₂) (by simp [h₂]) h₃ k₄
  obtain ⟨c₃⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := ((n + 2, []) : SequentVertex))
    (b' := (n + 2 + 1, [])) (f := d.interp hMGU ((B, (n + 2, [])) :: Θ₁))
    ⟨RawConstellation.PresentationEquiv.refl _⟩ ⟨c₂⟩
  exact ⟨((a₁.trans a₃).trans b).trans (c₃.symm.trans c₁.symm)⟩

end Commutations

/-! ## Under the rules -/

section Congruence

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ : List Formula}

/-- **Two derivations of a sequent with the same interpretation**, up to presentation, at every
apart placement. -/
def CutDerivation.Same (d d' : CutDerivation Γ) : Prop :=
  ∀ Θ : Placement, Θ.map Prod.fst = Γ → PlacedApart Θ →
    (d.interp hMGU Θ).PresentationEquivalent (d'.interp hMGU Θ)

/-- **E4, again**: they have the same interpretation exactly when their cut-free forms have the same
linking. -/
theorem CutDerivation.same_iff {d d' : CutDerivation Γ} {d₀ d₀' : Derivation Γ}
    (h : d.CutFreeForm d₀) (h' : d'.CutFreeForm d₀') :
    d.Same hMGU d' ↔ SignedLinkEquiv d₀.linking d₀'.linking :=
  ⟨fun e => (d.interp_equivalent_iff hMGU d' h h' (map_fst_rootPlacement Γ 0)
      (rootPlacement_apart Γ 0)).mp (e _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)),
    fun e _ hΘ hap => (d.interp_equivalent_iff hMGU d' h h' hΘ hap).mpr e⟩

theorem CutDerivation.Same.par {d d' : CutDerivation (A :: B :: Γ)} (h : d.Same hMGU d') :
    (CutDerivation.par d).Same hMGU (.par d') := fun Θ hΘ hap => by
  match Θ, hΘ, hap with
  | (C, w) :: Θ, hΘ, hap =>
    simp only [List.map_cons, List.cons.injEq] at hΘ
    obtain ⟨rfl, hΘ⟩ := hΘ
    exact h _ (by simp [hΘ]) hap.children

theorem CutDerivation.Same.tensor {d d' : CutDerivation (A :: Γ)} {e e' : CutDerivation (B :: Δ)}
    (h : d.Same hMGU d') (h' : e.Same hMGU e') :
    (CutDerivation.tensor d e).Same hMGU (.tensor d' e') := fun Θ hΘ hap => by
  match Θ, hΘ, hap with
  | (C, w) :: Θ, hΘ, hap =>
    simp only [List.map_cons, List.cons.injEq] at hΘ
    obtain ⟨rfl, hΘ⟩ := hΘ
    obtain ⟨a⟩ := h ((A, child w .left) :: Θ.take Γ.length)
      (by simp only [List.map_cons, map_fst_take hΘ])
      (hap.child .left A (fun _ => List.mem_of_mem_take) (hap.tail.take _))
    obtain ⟨b⟩ := h' ((B, child w .right) :: Θ.drop Γ.length)
      (by simp only [List.map_cons, map_fst_drop hΘ])
      (hap.child .right B (fun _ => List.mem_of_mem_drop) (hap.tail.drop _))
    exact ⟨a.disjointUnion b⟩

theorem CutDerivation.Same.exch {d d' : CutDerivation (Γ ++ A :: B :: Δ)} (h : d.Same hMGU d') :
    (CutDerivation.exch Γ d).Same hMGU (.exch Γ d') := fun Θ hΘ hap =>
  h _ (by rw [map_swapAt, hΘ, swapAt_append]) (hap.perm (swapAt_perm _ _))

theorem CutDerivation.Same.cut {d d' : CutDerivation (A :: Γ)} {e e' : CutDerivation (A.dual :: Δ)}
    (h : d.Same hMGU d') (h' : e.Same hMGU e') :
    (CutDerivation.cut d e).Same hMGU (.cut d' e') := fun Θ hΘ hap => by
  have hf := placedApart_fresh A A.dual hap
  exact wiredCut_congr_equivalent hMGU
    (h _ (by simp only [List.map_cons, map_fst_take hΘ])
      (hf.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _)))))
    (h' _ (by simp only [List.map_cons, map_fst_drop hΘ])
      (hf.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _)))))

end Congruence

end TranscendentalSyntax.MLL.ProbeDerivations
