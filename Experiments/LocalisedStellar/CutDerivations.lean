import Experiments.LocalisedStellar.ArrowNormalisation
import Experiments.LocalisedStellar.TensorRule

/-!
# The localised stellar model: derivations with cut, and their interpretation

The MLL derivations with cut and without MIX, and an interpretation of them as members in the
localised stellar model ((V0) in #58, C3): at every apart placement of its sequent it is sound, and
it is admissible at every entry, under the library's assumption on unification (`hMGU`). Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

**Derivations** (`CutDerivation`). The MLL derivations of `⊢ Γ` with cut and without MIX: the rules
of the library's `Derivation` (axiom, par and tensor on the first formulas, exchange of two adjacent
formulas), without MIX, and the cut rule on the first formula of each premise.

**The interpretation** (`CutDerivation.interp`), at any placement of the sequent, by recursion as
the library's `Derivation.links`. The axiom is the polarised vehicle of one link. The par reads its
premise at the two children of its address. The tensor is the union of its premises, at the two
children. Exchange permutes the placement. The cut is the wired cut of its premises at two fresh
root addresses, chosen past every index of the placement (`placedApart_fresh`). The model's `hMGU`
is an argument of the interpretation, through the cut.

**Soundness, with admissibility** (`CutDerivation.interp_sound`). At every apart placement of its
sequent, the interpretation of a derivation is a member, and it is admissible at every entry. The
par rule is the equality of interpretations `placed_par_cons`, the tensor rule `placed_tensor`, and
the cut the closure of the wired cut (`wiredCut_mem`). Admissibility goes through a par and a tensor
by the leaves (`admissibleAt_children_iff`, `admissibleAt_union_left`, `admissibleAt_union_right`),
and through a cut by the invariance of external coverage for both signs
(`admissibleAt_wiredCut_left`, `admissibleAt_wiredCut_right`, `LocalisedStellar.Admissibility`).

**What it does not say.** This is membership and admissibility of the interpretation only. No
completeness is stated: the class of admissible members is larger than the interpretations of
derivations (`oneRay_admissible_atom` and `no_cutDerivation_atom`,
`LocalisedStellar.CutDerivationExamples`). The cut is interpreted by the wired cut at fresh root
addresses; that they do not matter, up to presentation, is in
`LocalisedStellar.CutDerivationVehicles`. The cut is interpreted by the wired cut, whose cuts freeze
what the saturated classes leave; freezing is the model's operation, not ES2022's. The closest
precedent is Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace
residual colours by uncoloured duplicates: there for the residues of all correct diagrams, with one
duplicate for each colour, here only for what the saturated classes leave, with the site kept and
the sign dropped. With them Girard states the Church–Rosser property for several cuts and
anticipates the compositionality of cut (§4.2). The model realises that programme locally: it is
neither the explicit-form construction nor ES2022's semantics, and it is not a proof of the result
that Eng and Seiller state and omit (a ∗-autonomous category of conducts and vehicles, ES2020, p.
17).

**The proof.** By induction on the derivation. The axiom is the canonical identity of an atom. At a
tensor the addresses of each premise are apart from those of the other, so each keeps the
admissibility of its own entries (`admissibleAt_union_left`, `admissibleAt_union_right`). The cut is
`wiredCut_mem` and the admissibility at the entries that are not cut.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, in the cut rule, through the
  closure of the wired cut (`wiredCut_mem`, `LocalisedStellar.WiredCut`).
- Item 2 [H4]: the site rays at an entry, through admissibility (`LocalisedStellar.Admissibility`).
- Items 4–8 [H1–H4] and item 9: through the members of sequents and the rules for the par and the
  tensor (`placed_par_cons`, `placed_tensor`; `LocalisedStellar.ParRule`,
  `LocalisedStellar.TensorRule`).
- Item 10: the polarised vehicle of a linking, in the axiom, the canonical identity of an atom
  (`placed_etaWires`, `LocalisedStellar.CanonicalIdentity`).
Item 3 (the selection) enters only through these.

**Changes from the research proofs.** The statements of the probe `Probe/CutDerivations.lean`, of
branch `research/c3-v0-formula-associativity`, but for these.
- Library facts: `admissibleAt_congr`, `no_siteRay_of_apart`, `admissibleAt_wiredCut_left` and
  `admissibleAt_wiredCut_right` are those of `LocalisedStellar.Admissibility`;
  `admissibleAt_children_iff` stands for the probe's `admissibleAt_par_iff` and
  `admissibleAt_tensor_iff`.
- `placedApart_fresh` is the instance, at the first fresh index, of `placedApart_fresh_two`
  (`LocalisedStellar.ArrowNormalisation`).
- Not ported: the naturality of the interpretation and the independence of the cut addresses up to
  `PlainSiteEquivalent` (`interp_moves`, `interp_cut_independent`, `wiredCut_relocate_placed`); both
  hold up to presentation (`LocalisedStellar.CutDerivationVehicles`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The vehicles of the interpretations, and the cut-free forms
(`LocalisedStellar.CutDerivationVehicles`); the cut reductions (`LocalisedStellar.CutReductions`);
examples (`LocalisedStellar.CutDerivationExamples`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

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

/-- **The union keeps the admissibility of its first part**, at an address apart from the second. -/
theorem admissibleAt_union_left {Θ : Placement} (hΨ : placed Θ Ψ)
    (hap : ∀ c ∈ Θ, Apart (Below w) (Below c.2)) (h : AdmissibleAt C w Φ) :
    AdmissibleAt C w (Φ.disjointUnion Ψ) :=
  (admissibleAt_congr fun s ℓ hℓ => by
    rw [hasSiteRay_disjointUnion]
    exact ⟨fun h => h.resolve_right (no_siteRay_of_apart hΨ hap s ℓ hℓ), .inl⟩).mpr h

/-- **And of its second part.** -/
theorem admissibleAt_union_right {Θ : Placement} (hΦ : placed Θ Φ)
    (hap : ∀ c ∈ Θ, Apart (Below w) (Below c.2)) (h : AdmissibleAt C w Ψ) :
    AdmissibleAt C w (Φ.disjointUnion Ψ) :=
  (admissibleAt_congr fun s ℓ hℓ => by
    rw [hasSiteRay_disjointUnion]
    exact ⟨fun h => h.resolve_left (no_siteRay_of_apart hΦ hap s ℓ hℓ), .inr⟩).mpr h

end Rules

/-! ## The addresses of a cut -/

section Addresses

variable {Θ : Placement}

/-- **The two fresh addresses of a cut** are apart from the placement and from each other. -/
theorem placedApart_fresh (C D : Formula) (h : PlacedApart Θ) :
    PlacedApart ((C, (freshIndex Θ, [])) :: (D, (freshIndex Θ + 1, [])) :: Θ) :=
  placedApart_fresh_two C D (indexLt_freshIndex Θ) h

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

/-- **The interpretation is sound, and admissible.** At every apart placement of its sequent, the
interpretation of a derivation with cut is a member, and it is admissible at every entry. By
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
        have hap : Apart (Below u) (Below v) := h.head _ List.mem_cons_self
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
        · exact (admissibleAt_children_iff (.inl rfl)).mpr
            ⟨ha (A, child w .left) List.mem_cons_self,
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
            Apart (Below c.2) (Below d'.2) := fun c hc d' hd' => by
          have h' : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
            rw [List.take_append_drop]
            exact h.tail
          exact (List.pairwise_append.mp h').2.2 c hc d' hd'
        have hl : ∀ (b : Branch) (c : Formula × SequentVertex), c ∈ Θ →
            Apart (Below (child w b)) (Below c.2) := fun b c hc ℓ h₁ h₂ =>
          h.head c hc ℓ (below_of_child h₁) h₂
        have ap₁ : ∀ c ∈ ((B, child w .right) :: Θ.drop Γ.length : Placement),
            Apart (Below (child w .left)) (Below c.2) := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact apart_children w
          · exact hl .left c (List.mem_of_mem_drop hc)
        have ap₂ : ∀ c ∈ ((A, child w .left) :: Θ.take Γ.length : Placement),
            Apart (Below (child w .right)) (Below c.2) := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact apart_comm (apart_children w)
          · exact hl .right c (List.mem_of_mem_take hc)
        refine ⟨hm, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (admissibleAt_children_iff (.inr rfl)).mpr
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

end TranscendentalSyntax.MLL.LocalisedStellar
