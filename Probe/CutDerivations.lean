import Probe.AdmissibleCuts
import Probe.MultiplicativeTensor

/-!
# Probe (research only, #58 C3): the interpretation of derivations with cut (E1)

**Derivations** (`CutDerivation`). The MLL derivations of `⊢ Γ` with cut and without MIX: the rules
of the library's `Derivation` (axiom, par and tensor on the first formulas, exchange of two adjacent
formulas), without MIX, and the cut rule on the first formula of each premise.

**The interpretation** (`CutDerivation.interp`), at any placement of the sequent, by recursion as
the library's `Derivation.links`. The axiom is the polarised vehicle of one link. The par reads its
premise at the two children of its address. The tensor is the union of its premises, at the two
children. Exchange permutes the placement. The cut is the wired cut of its premises at two fresh
root addresses, chosen past every index of the placement.

**Soundness, with admissibility** (`CutDerivation.interp_sound`). At every apart placement of its
sequent, the interpretation of a derivation is a member, and it is admissible at every entry of the
placement. The par rule is the equality of interpretations `placed_par_cons` (M0), the tensor rule
`placed_tensor` (M1), and the cut the closure of the wired cut (`wiredCut_mem`); admissibility goes
through a par and a tensor by the leaves (`admissibleAt_par_iff`, `admissibleAt_tensor_iff`), and
through a cut by the invariance of external coverage for both signs (X1).

**The choice of the addresses does not matter**, up to the sites of plain rays
(`PlainSiteEquivalent`).
- Naturality (`CutDerivation.interp_moves`): the interpretation at a moved placement is the
  relocated interpretation. In the cut, a relocation that moves the two cut addresses as well
  (`exists_moves`) commutes with the wired cut (`wiredCut_relocate_placed`).
- Independence (`CutDerivation.interp_cut_independent`): the wired cut of the premises at any two
  addresses, apart from the placement and from each other, is the interpretation of the cut.

`hMGU` is used in the interpretation itself, through the cut. **Not claimed.** This is an
interpretation in a class of members that has many more members than the interpretations of
derivations, and atoms are inhabited in the model: no fullness, no completeness is stated. Scope:
the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeDerivations

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires placed_etaWires relocate_etaWires)
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves frozenCut_relocate_sites
  relocate_cutWires located_frozenCut apart_of_index apart_comm relocate_congr_located)
open LocalisedStellar.BlockFacts (freshIndex lt_freshIndex)
open ProbeFrozenCut
open ProbeMultiplicative (placed_par_cons placed_tensor leafSign_left leafSign_right)

/-! ## Derivations with cut -/

/-- **An MLL derivation of `⊢ Γ`, with cut and without MIX.** The rules are those of the library's
`Derivation`, without MIX, and the cut rule. -/
inductive CutDerivation : List Formula → Type where
  /-- The axiom `⊢ Xᵢ, Xᵢ^⊥`. -/
  | ax (i : Nat) : CutDerivation [.atom i, .negAtom i]
  /-- The par rule, on the first two formulas. -/
  | par {A B : Formula} {Γ : List Formula} :
      CutDerivation (A :: B :: Γ) → CutDerivation (.par A B :: Γ)
  /-- The tensor rule, on the first formula of each premise. -/
  | tensor {A B : Formula} {Γ Δ : List Formula} :
      CutDerivation (A :: Γ) → CutDerivation (B :: Δ) → CutDerivation (.tensor A B :: (Γ ++ Δ))
  /-- Exchange of two adjacent formulas. -/
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} :
      CutDerivation (Γ ++ A :: B :: Δ) → CutDerivation (Γ ++ B :: A :: Δ)
  /-- The cut rule, on the first formula of each premise. -/
  | cut {A : Formula} {Γ Δ : List Formula} :
      CutDerivation (A :: Γ) → CutDerivation (A.dual :: Δ) → CutDerivation (Γ ++ Δ)

namespace CutDerivation

/-- **The interpretation of a derivation** at a placement of its sequent, by recursion as the
library's `Derivation.links`. The axiom is the polarised vehicle of one link. The par reads its
premise at the two children of its address. The tensor is the union of its premises, at the two
children. Exchange permutes the placement. The cut is the wired cut of its premises, at two fresh
root addresses: those of the first index above every index of the placement, and of the next one. -/
noncomputable def interp
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    {Γ : List Formula} → CutDerivation Γ → Placement → RawConstellation signature
  | _, .ax _, [(_, u), (_, v)] => oneLinkingVehicle [(u, v)]
  | _, .ax _, _ => emptyConstellation signature
  | _, .par (A := A) (B := B) d, (_, w) :: Θ =>
      interp hMGU d ((A, child w .left) :: (B, child w .right) :: Θ)
  | _, .par _, [] => emptyConstellation signature
  | _, .tensor (A := A) (B := B) (Γ := Γ) d e, (_, w) :: Θ =>
      (interp hMGU d ((A, child w .left) :: Θ.take Γ.length)).disjointUnion
        (interp hMGU e ((B, child w .right) :: Θ.drop Γ.length))
  | _, .tensor _ _, [] => emptyConstellation signature
  | _, .exch Γ d, Θ => interp hMGU d (swapAt Γ.length Θ)
  | _, .cut (A := A) (Γ := Γ) d e, Θ =>
      wiredCut hMGU A (freshIndex Θ, []) (freshIndex Θ + 1, [])
        (interp hMGU d ((A, (freshIndex Θ, [])) :: Θ.take Γ.length))
        (interp hMGU e ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length))

end CutDerivation

/-! ## Admissibility under the rules -/

section Rules

variable {C D : Formula} {w : SequentVertex} {Φ Ψ : RawConstellation signature}

/-- **A constellation is admissible at a par exactly when it is at its two children.** -/
theorem admissibleAt_par_iff : AdmissibleAt (.par C D) w Φ ↔
    AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Φ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  constructor
  · intro h
    refine ⟨fun ℓ hℓ s => ?_, fun ℓ hℓ s => ?_⟩
    · rw [← (leafSign_left (D := D) hℓ).2]
      exact h ℓ (.inl hℓ) s
    · rw [← (leafSign_right (C := C) hℓ).2]
      exact h ℓ (.inr hℓ) s
  · rintro ⟨hC, hD⟩ ℓ (hℓ | hℓ) s
    · rw [(leafSign_left (D := D) hℓ).2]
      exact hC ℓ hℓ s
    · rw [(leafSign_right (C := C) hℓ).2]
      exact hD ℓ hℓ s

/-- **And at a tensor.** -/
theorem admissibleAt_tensor_iff : AdmissibleAt (.tensor C D) w Φ ↔
    AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Φ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  constructor
  · intro h
    refine ⟨fun ℓ hℓ s => ?_, fun ℓ hℓ s => ?_⟩
    · rw [← (leafSign_left (D := D) hℓ).1]
      exact h ℓ (.inl hℓ) s
    · rw [← (leafSign_right (C := C) hℓ).1]
      exact h ℓ (.inr hℓ) s
  · rintro ⟨hC, hD⟩ ℓ (hℓ | hℓ) s
    · rw [(leafSign_left (D := D) hℓ).1]
      exact hC ℓ hℓ s
    · rw [(leafSign_right (C := C) hℓ).1]
      exact hD ℓ hℓ s

/-- **Two constellations with the same active rays at a formula** are admissible at it together. -/
theorem admissibleAt_congr (h : ∀ s ℓ, formulaSites C w ℓ → (HasSiteRay Φ s ℓ ↔ HasSiteRay Ψ s ℓ)) :
    AdmissibleAt C w Φ ↔ AdmissibleAt C w Ψ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact forall_congr' fun ℓ => forall_congr' fun hℓ => forall_congr' fun s => by rw [h s ℓ hℓ]

/-- **A member of a placement apart from an address has no active ray below it.** -/
theorem no_siteRay_of_apart {Θ : Placement} (hΦ : placed Θ Φ)
    (hap : ∀ c ∈ Θ, MLL.Apart (Below w) (Below c.2)) (s : Bool) (ℓ : StableSite)
    (hℓ : formulaSites C w ℓ) : ¬ HasSiteRay Φ s ℓ := fun h => by
  obtain ⟨c, hc, h'⟩ := h.mem hΦ.1.2
  exact hap c hc ℓ (formulaSites_below _ _ hℓ) (formulaSites_below _ _ h')

/-- **The union keeps the admissibility of its first part**, at an address apart from the second. -/
theorem admissibleAt_union_left {Θ : Placement} (hΨ : placed Θ Ψ)
    (hap : ∀ c ∈ Θ, MLL.Apart (Below w) (Below c.2)) (h : AdmissibleAt C w Φ) :
    AdmissibleAt C w (Φ.disjointUnion Ψ) :=
  (admissibleAt_congr fun s ℓ hℓ => by
    rw [hasSiteRay_disjointUnion]
    exact ⟨fun h => h.resolve_right (no_siteRay_of_apart hΨ hap s ℓ hℓ), .inl⟩).mpr h

/-- **And of its second part.** -/
theorem admissibleAt_union_right {Θ : Placement} (hΦ : placed Θ Φ)
    (hap : ∀ c ∈ Θ, MLL.Apart (Below w) (Below c.2)) (h : AdmissibleAt C w Ψ) :
    AdmissibleAt C w (Φ.disjointUnion Ψ) :=
  (admissibleAt_congr fun s ℓ hℓ => by
    rw [hasSiteRay_disjointUnion]
    exact ⟨fun h => h.resolve_left (no_siteRay_of_apart hΦ hap s ℓ hℓ), .inr⟩).mpr h

end Rules

/-! ## The addresses of a cut -/

section Addresses

variable {A : Formula} {Θ : Placement} {Γ Δ : List Formula}

/-- **The two fresh addresses of a cut** are apart from the placement and from each other. -/
theorem placedApart_fresh (C D : Formula) (h : PlacedApart Θ) :
    PlacedApart ((C, (freshIndex Θ, [])) :: (D, (freshIndex Θ + 1, [])) :: Θ) := by
  refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_, h⟩⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index (by show freshIndex Θ ≠ freshIndex Θ + 1; omega)
    · exact apart_of_index (by
        have := lt_freshIndex hd
        show freshIndex Θ ≠ d.2.1
        omega)
  · exact apart_of_index (by
      have := lt_freshIndex hd
      show freshIndex Θ + 1 ≠ d.2.1
      omega)

/-- **A placement, split.** -/
theorem placedApart_split {w w' : SequentVertex} {C D : Formula}
    (h : PlacedApart ((C, w) :: (D, w') :: Θ)) (n : Nat) :
    PlacedApart ((C, w) :: (D, w') :: (Θ.take n ++ Θ.drop n)) := by
  rw [List.take_append_drop]
  exact h

end Addresses

/-! ## Soundness, with admissibility -/

section Soundness

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Admissibility through a wired cut**, at an entry of the first context. -/
theorem admissibleAt_wiredCut_left {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ))) {X Y : RawConstellation signature}
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y)
    {c : Formula × SequentVertex} (hc : c ∈ Γ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU A w w' X Y) ↔ AdmissibleAt c.1 c.2 X :=
  admissibleAt_congr fun _ _ hℓ => hasSiteRay_wiredCut_left hMGU hap hX hY ⟨c, hc, hℓ⟩

/-- **And of the second.** -/
theorem admissibleAt_wiredCut_right {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ))) {X Y : RawConstellation signature}
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y)
    {c : Formula × SequentVertex} (hc : c ∈ Δ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU A w w' X Y) ↔ AdmissibleAt c.1 c.2 Y :=
  admissibleAt_congr fun _ _ hℓ => hasSiteRay_wiredCut_right hMGU hap hX hY ⟨c, hc, hℓ⟩

/-- **E1: the interpretation is sound, and admissible.** At every apart placement of its sequent,
the interpretation of a derivation with cut is a member, and it is admissible at every entry. By
induction on the derivation: the axiom is the canonical identity of an atom, the par rule is the
equality of interpretations `placed_par_cons`, the tensor rule is `placed_tensor`, exchange is a
permutation, and the cut is the closure of the wired cut (`wiredCut_mem`). -/
theorem CutDerivation.interp_sound : ∀ {Γ : List Formula} (d : CutDerivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → PlacedApart Θ →
      placed Θ (d.interp hMGU Θ) ∧ ∀ c ∈ Θ, AdmissibleAt c.1 c.2 (d.interp hMGU Θ)
  | _, .ax i, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | [(C, u), (D, v)], hΘ, h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have hap : MLL.Apart (Below u) (Below v) := h.head _ List.mem_cons_self
        refine ⟨placed_etaWires (.atom i) hap, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact admissibleAt_etaWires_left (C := .atom i) hap
        · rw [List.mem_singleton] at hc
          subst hc
          exact admissibleAt_etaWires_right (C := .atom i) hap
  | _, .par (A := A) (B := B) d, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        obtain ⟨hm, ha⟩ := interp_sound d ((A, child w .left) :: (B, child w .right) :: Θ)
          (by simp [hΘ]) h.children
        rw [placed_par_cons hMGU h] at hm
        refine ⟨hm, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact admissibleAt_par_iff.mpr ⟨ha (A, child w .left) List.mem_cons_self,
            ha (B, child w .right) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · exact ha c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _)
        obtain ⟨m₁, a₁⟩ := interp_sound d _ (by simp only [List.map_cons, map_fst_take hΘ]) h₁
        obtain ⟨m₂, a₂⟩ := interp_sound e _ (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
        have hsplit : PlacedApart ((.tensor A B, w) :: (Θ.take Γ.length ++ Θ.drop Γ.length)) := by
          rw [List.take_append_drop]
          exact h
        have hm := placed_tensor hMGU hsplit m₁ m₂
        rw [List.take_append_drop] at hm
        -- the addresses of the one premise are apart from those of the other
        have hdrop : ∀ c ∈ Θ.take Γ.length, ∀ d' ∈ Θ.drop Γ.length,
            MLL.Apart (Below c.2) (Below d'.2) := fun c hc d' hd' => by
          have h' : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
            rw [List.take_append_drop]
            exact h.tail
          exact (List.pairwise_append.mp h').2.2 c hc d' hd'
        have hl : ∀ (b : Branch) (c : Formula × SequentVertex), c ∈ Θ →
            MLL.Apart (Below (child w b)) (Below c.2) := fun b c hc ℓ h₁ h₂ =>
          h.head c hc ℓ (below_of_child h₁) h₂
        have ap₁ : ∀ c ∈ ((B, child w .right) :: Θ.drop Γ.length : Placement),
            MLL.Apart (Below (child w .left)) (Below c.2) := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact apart_children w
          · exact hl .left c (List.mem_of_mem_drop hc)
        have ap₂ : ∀ c ∈ ((A, child w .left) :: Θ.take Γ.length : Placement),
            MLL.Apart (Below (child w .right)) (Below c.2) := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact apart_comm (apart_children w)
          · exact hl .right c (List.mem_of_mem_take hc)
        refine ⟨hm, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact admissibleAt_tensor_iff.mpr
            ⟨admissibleAt_union_left m₂ ap₁ (a₁ (A, child w .left) List.mem_cons_self),
              admissibleAt_union_right m₁ ap₂ (a₂ (B, child w .right) List.mem_cons_self)⟩
        · have hc' : c ∈ Θ.take Γ.length ++ Θ.drop Γ.length := by
            rw [List.take_append_drop]
            exact hc
          rcases List.mem_append.mp hc' with hc | hc
          · refine admissibleAt_union_left m₂ (fun d' hd' => ?_)
              (a₁ c (List.mem_cons_of_mem _ hc))
            rcases List.mem_cons.mp hd' with rfl | hd'
            · exact apart_comm (hl .right c (List.mem_of_mem_take hc))
            · exact hdrop c hc d' hd'
          · refine admissibleAt_union_right m₁ (fun d' hd' => ?_)
              (a₂ c (List.mem_cons_of_mem _ hc))
            rcases List.mem_cons.mp hd' with rfl | hd'
            · exact apart_comm (hl .left c (List.mem_of_mem_drop hc))
            · exact apart_comm (hdrop d' hd' c hc)
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, Θ, hΘ, h => by
      have p : (swapAt Γ.length Θ).Perm Θ := swapAt_perm _ _
      have hfst : (swapAt Γ.length Θ).map Prod.fst = Γ ++ A :: B :: Δ := by
        rw [map_swapAt, hΘ, swapAt_append]
      obtain ⟨hm, ha⟩ := interp_sound d (swapAt Γ.length Θ) hfst (h.perm p)
      exact ⟨placed_perm p hm, fun c hc => ha c (p.mem_iff.mpr hc)⟩
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d e, Θ, hΘ, h => by
      have hf := placedApart_fresh A A.dual h
      have hf' := placedApart_fresh A A h
      have h₁ : PlacedApart ((A, (freshIndex Θ, [])) :: Θ.take Γ.length) :=
        (hf.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _))))
      have h₂ : PlacedApart ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length) :=
        (hf.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _))))
      obtain ⟨m₁, a₁⟩ := interp_sound d _ (by simp only [List.map_cons, map_fst_take hΘ]) h₁
      obtain ⟨m₂, a₂⟩ := interp_sound e _ (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
      have hs := placedApart_split hf' Γ.length
      have hm := wiredCut_mem hMGU hs m₁ m₂
      rw [List.take_append_drop] at hm
      refine ⟨hm, fun c hc => ?_⟩
      have hc' : c ∈ Θ.take Γ.length ++ Θ.drop Γ.length := by
        rw [List.take_append_drop]
        exact hc
      rcases List.mem_append.mp hc' with hc | hc
      · exact (admissibleAt_wiredCut_left hMGU hs m₁ m₂ hc).mpr
          (a₁ c (List.mem_cons_of_mem _ hc))
      · exact (admissibleAt_wiredCut_right hMGU hs m₁ m₂ hc).mpr
          (a₂ c (List.mem_cons_of_mem _ hc))

end Soundness

/-! ## Relocations, and the choice of the cut addresses -/

section Moves

variable {ρ : SiteRelocation} {Θ Θ' : Placement}

theorem moves_map_fst (h : Moves ρ Θ Θ') : Θ'.map Prod.fst = Θ.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons C _ _ ih => simp only [List.map_cons, ih]

theorem moves_take (h : Moves ρ Θ Θ') : ∀ n, Moves ρ (Θ.take n) (Θ'.take n) := by
  induction h with
  | nil => exact fun n => by simpa using Moves.nil
  | cons C hw _ ih =>
      intro n
      cases n with
      | zero => exact .nil
      | succ n => exact .cons C hw (ih n)

theorem moves_drop (h : Moves ρ Θ Θ') : ∀ n, Moves ρ (Θ.drop n) (Θ'.drop n) := by
  induction h with
  | nil => exact fun n => by simpa using Moves.nil
  | cons C hw t ih =>
      intro n
      cases n with
      | zero => exact .cons C hw t
      | succ n => exact ih n

theorem moves_swapAt (h : Moves ρ Θ Θ') : ∀ n, Moves ρ (swapAt n Θ) (swapAt n Θ') := by
  induction h with
  | nil => exact fun n => by cases n <;> exact .nil
  | cons C hw t ih =>
      intro n
      cases n with
      | zero =>
          cases t with
          | nil => exact .cons C hw .nil
          | cons D hw' t' => exact .cons D hw' (.cons C hw t')
      | succ n => exact .cons C hw (ih n)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The wired cut of two members commutes with relocation**, up to the sites of plain rays: for a
relocation that moves the two interface addresses. The form of `comp_relocate` with any contexts. -/
theorem wiredCut_relocate_placed {A : Formula} {w w' v v' : SequentVertex} {Γ Δ : Placement}
    {Φ Ψ : RawConstellation signature} (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w') :: Δ) Ψ) (hw : ρ.MovesBelow w v)
    (hw' : ρ.MovesBelow w' v') :
    PlainSiteEquivalent (wiredCut hMGU A v v' (ρ.relocate Φ) (ρ.relocate Ψ))
      (ρ.relocate (wiredCut hMGU A w w' Φ Ψ)) := by
  have hK : placed ((A.dual, w) :: [(A, w')]) (wiring A w w') := placed_wiring hap
  have h₁ : PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A v) (ρ.relocate Φ) (wiring A v v'))
      (ρ.relocate (frozenCut hMGU (formulaSites A w) Φ (wiring A w w'))) := by
    have h := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A w) hΦ.1.2 hK.1.2
    rwa [SiteRelocation.imageSites_formulaSites A hw, relocate_cutWires A hw hw'] at h
  have h₂ := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A w')
    (located_frozenCut hMGU hΦ hK) hΨ.1.2
  rw [SiteRelocation.imageSites_formulaSites A hw'] at h₂
  exact (PlainSiteEquivalent.frozenCut hMGU h₁ (PlainSiteEquivalent.refl _)).trans h₂

/-- **E1, naturality**: the interpretation at a moved placement is the relocated interpretation, up
to the sites of plain rays. -/
theorem CutDerivation.interp_moves : ∀ {Γ : List Formula} (d : CutDerivation Γ) {Θ Θ' : Placement}
    {ρ : SiteRelocation}, Θ.map Prod.fst = Γ → PlacedApart Θ → Moves ρ Θ Θ' →
      PlainSiteEquivalent (d.interp hMGU Θ') (ρ.relocate (d.interp hMGU Θ))
  | _, .ax i, Θ, Θ', ρ, hΘ, h, hρ => by
      match Θ, Θ', hΘ, hρ with
      | [(C, u), (D, v)], _, hΘ, .cons _ hu (.cons _ hv .nil) =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have e : ρ.relocate (etaWires (.atom i) u v) = etaWires (.atom i) _ _ :=
          relocate_etaWires (.atom i) hu hv
        show PlainSiteEquivalent (etaWires (.atom i) _ _) (ρ.relocate (etaWires (.atom i) u v))
        rw [e]
        exact PlainSiteEquivalent.refl _
  | _, .par (A := A) (B := B) d, Θ, Θ', ρ, hΘ, h, hρ => by
      match Θ, Θ', hΘ, h, hρ with
      | (C, w) :: Θ, (_, w') :: Θ', hΘ, h, .cons _ hw t =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        exact interp_moves d (by simp [hΘ]) h.children
          (.cons A (hw.child .left) (.cons B (hw.child .right) t))
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e, Θ, Θ', ρ, hΘ, h, hρ => by
      match Θ, Θ', hΘ, h, hρ with
      | (C, w) :: Θ, (_, w') :: Θ', hΘ, h, .cons _ hw t =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _)
        have e₁ := interp_moves d (by simp only [List.map_cons, map_fst_take hΘ]) h₁
          (.cons A (hw.child .left) (moves_take t Γ.length))
        have e₂ := interp_moves e (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
          (.cons B (hw.child .right) (moves_drop t Γ.length))
        have e₃ := e₁.disjointUnion e₂
        rw [← SiteRelocation.relocate_disjointUnion] at e₃
        exact e₃
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, Θ, Θ', ρ, hΘ, h, hρ => by
      have hfst : (swapAt Γ.length Θ).map Prod.fst = Γ ++ A :: B :: Δ := by
        rw [map_swapAt, hΘ, swapAt_append]
      exact interp_moves d hfst (h.perm (swapAt_perm _ _)) (moves_swapAt hρ Γ.length)
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d e, Θ, Θ', ρ, hΘ, h, hρ => by
      have hf := placedApart_fresh A A.dual h
      have hf' := placedApart_fresh A A.dual (hρ.placedApart h)
      -- a relocation that moves the two cut addresses and the placement
      obtain ⟨σ, hσ⟩ := exists_moves
        (Θ := (A, (freshIndex Θ, [])) :: (A.dual, (freshIndex Θ + 1, [])) :: Θ)
        (Θ' := (A, (freshIndex Θ', [])) :: (A.dual, (freshIndex Θ' + 1, [])) :: Θ')
        (by simp only [List.map_cons, moves_map_fst hρ]) hf hf'
      match hσ with
      | .cons _ hw (.cons _ hw' t) =>
        have h₁ : PlacedApart ((A, (freshIndex Θ, [])) :: Θ.take Γ.length) :=
          (hf.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _))))
        have h₂ : PlacedApart ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length) :=
          (hf.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _))))
        have g₁ : ((A, (freshIndex Θ, [])) :: Θ.take Γ.length : Placement).map Prod.fst = A :: Γ :=
          by simp only [List.map_cons, map_fst_take hΘ]
        have g₂ : ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length : Placement).map Prod.fst =
            A.dual :: Δ := by simp only [List.map_cons, map_fst_drop hΘ]
        have e₁ := interp_moves d g₁ h₁ (.cons A hw (moves_take t Γ.length))
        have e₂ := interp_moves e g₂ h₂ (.cons A.dual hw' (moves_drop t Γ.length))
        have m₁ := (d.interp_sound hMGU _ g₁ h₁).1
        have m₂ := (e.interp_sound hMGU _ g₂ h₂).1
        have hs := placedApart_split (placedApart_fresh A A h) Γ.length
        have e₃ := wiredCut_relocate_placed hMGU hs m₁ m₂ hw hw'
        have e₄ : PlainSiteEquivalent ((CutDerivation.cut d e).interp hMGU Θ')
            (σ.relocate ((CutDerivation.cut d e).interp hMGU Θ)) :=
          (PlainSiteEquivalent.frozenCut hMGU (PlainSiteEquivalent.frozenCut hMGU e₁
            (PlainSiteEquivalent.refl _)) e₂).trans e₃
        have hm := ((CutDerivation.cut d e).interp_sound hMGU Θ hΘ h).1
        rw [relocate_congr_of_moves t hρ hm.1.2] at e₄
        exact e₄

/-- **E1, independence**: the interpretation of a cut does not depend on the two fresh addresses,
up to the sites of plain rays: any two addresses apart from the placement and from each other give
the same. -/
theorem CutDerivation.interp_cut_independent {A : Formula} {Γ Δ : List Formula}
    (d : CutDerivation (A :: Γ)) (e : CutDerivation (A.dual :: Δ)) {Θ : Placement}
    {w w' : SequentVertex} (hΘ : Θ.map Prod.fst = Γ ++ Δ)
    (hap : PlacedApart ((A, w) :: (A.dual, w') :: Θ)) :
    PlainSiteEquivalent
      (wiredCut hMGU A w w' (d.interp hMGU ((A, w) :: Θ.take Γ.length))
        (e.interp hMGU ((A.dual, w') :: Θ.drop Γ.length)))
      ((CutDerivation.cut d e).interp hMGU Θ) := by
  have h : PlacedApart Θ := hap.tail.tail
  have hf := placedApart_fresh A A.dual h
  obtain ⟨σ, hσ⟩ := exists_moves
    (Θ := (A, (freshIndex Θ, [])) :: (A.dual, (freshIndex Θ + 1, [])) :: Θ)
    (Θ' := (A, w) :: (A.dual, w') :: Θ) rfl hf hap
  match hσ with
  | .cons _ hw (.cons _ hw' t) =>
    have h₁ : PlacedApart ((A, (freshIndex Θ, [])) :: Θ.take Γ.length) :=
      (hf.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _))))
    have h₂ : PlacedApart ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length) :=
      (hf.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _))))
    have g₁ : ((A, (freshIndex Θ, [])) :: Θ.take Γ.length : Placement).map Prod.fst = A :: Γ :=
      by simp only [List.map_cons, map_fst_take hΘ]
    have g₂ : ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length : Placement).map Prod.fst =
        A.dual :: Δ := by simp only [List.map_cons, map_fst_drop hΘ]
    have e₁ := d.interp_moves hMGU g₁ h₁ (.cons A hw (moves_take t Γ.length))
    have e₂ := e.interp_moves hMGU g₂ h₂ (.cons A.dual hw' (moves_drop t Γ.length))
    have m₁ := (d.interp_sound hMGU _ g₁ h₁).1
    have m₂ := (e.interp_sound hMGU _ g₂ h₂).1
    have hs := placedApart_split (placedApart_fresh A A h) Γ.length
    have e₃ := wiredCut_relocate_placed hMGU hs m₁ m₂ hw hw'
    have e₄ := (PlainSiteEquivalent.frozenCut hMGU (PlainSiteEquivalent.frozenCut hMGU e₁
      (PlainSiteEquivalent.refl _)) e₂).trans e₃
    have hm := ((CutDerivation.cut d e).interp_sound hMGU Θ hΘ h).1
    have hfix : σ.relocate ((CutDerivation.cut d e).interp hMGU Θ) =
        (CutDerivation.cut d e).interp hMGU Θ :=
      FrozenCutRelocation.relocate_fixed hm.1.2 t.map_fixed
    rw [← hfix]
    exact e₄

end Moves

end TranscendentalSyntax.MLL.ProbeDerivations
