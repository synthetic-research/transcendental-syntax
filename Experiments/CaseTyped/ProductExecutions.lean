import Experiments.CaseTyped.HubChains
import Experiments.CaseTyped.PointBiorthogonals

/-!
# R_c⁺: the executions of D-5's `×` form

(Module docstring: to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Two-site locations, and arrows from the joint shape -/

section Helpers

theorem union_single_sortAt_left {i o : StableSite} {τi τo : CaseSort S.Base} :
    ((Location.single i τi).union (Location.single o τo)).sortAt i = some τi := by
  simp [Location.union, Location.single]

theorem union_single_sortAt_right {i o : StableSite} {τi τo : CaseSort S.Base} (h : o ≠ i) :
    ((Location.single i τi).union (Location.single o τo)).sortAt o = some τo := by
  simp [Location.union, Location.single, h]

/-- **A constellation of the joint shape with one output has the shape of a single-leaf arrow**
(support; ledger S0.sequent): the converse of `ArrowShape.jointShape`. -/
theorem ArrowShape.of_jointShape {i o : StableSite} {Φ : RawConstellation signature}
    (h : JointShape i [o] Φ) : ArrowShape i o Φ where
  sign hr := (h.sign hr).imp id fun ⟨hc, hℓ⟩ => ⟨hc, List.mem_singleton.mp hℓ⟩
  input := h.input
  output k hk := h.output k hk o (List.mem_singleton.mpr rfl)
  uniq := h.uniq

/-- **A typed star of the shape with one output is an arrow star** (support; ledger S1.syntax; the
review of #493, §5: "prove the small bridge/equivalence at the actual consumer"): `IsArrowStar`'s
`+` ray at `i` and `−` ray at `o`, every other ray a pad, as `StarShape i [o]` and typing give
them. -/
theorem isArrowStar_of_starShape {L : Location S} {i o : StableSite} {s : RawStar signature}
    (h : StarShape i [o] s) (ht : StarTyped S L s) : ∃ π t, IsArrowStar i o s π t := by
  obtain ⟨Γ, hΓ⟩ := ht
  obtain ⟨p, π, hp⟩ := h.input
  obtain ⟨q, t, hq⟩ := h.output o (List.mem_singleton.mpr rfl)
  refine ⟨π, t, p, q, hp, hq, fun j hjp hjq => ?_⟩
  rcases hΓ j with ⟨b, ℓ, u, hj, -, -⟩ | hpad
  · rcases h.sign hj with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd (h.uniq hj hp) hjp
    · rw [List.mem_singleton.mp hℓ] at hj
      exact absurd (h.uniq hj hq) hjq
  · exact hpad.1

/-- **An arrow star's input and output are unique** (support; ledger S1.syntax). -/
theorem IsArrowStar.unique {i o : StableSite} {s : RawStar signature} {π t π' t' : Term signature}
    (h : IsArrowStar i o s π t) (h' : IsArrowStar i o s π' t') : π = π' ∧ t = t' := by
  obtain ⟨p, q, hp, hq, hpl⟩ := h
  obtain ⟨p', q', hp', hq', -⟩ := h'
  have e₁ : p' = p := by
    refine Decidable.byContradiction fun hne => ?_
    by_cases hq'q : p' = q
    · rw [hq'q, hq] at hp'
      exact absurd (LocalisedStellar.siteRay_inj hp').1 (by decide)
    · have := hpl p' hne hq'q
      rw [hp'] at this
      exact LocalisedStellar.siteRay_not_plain this
  have e₂ : q' = q := by
    refine Decidable.byContradiction fun hne => ?_
    by_cases hq'p : q' = p
    · rw [hq'p, hp] at hq'
      exact absurd (LocalisedStellar.siteRay_inj hq').1 (by decide)
    · have := hpl q' hq'p hne
      rw [hq'] at this
      exact LocalisedStellar.siteRay_not_plain this
  subst e₁ e₂
  exact ⟨(LocalisedStellar.siteRay_inj (hp.symm.trans hp')).2.2,
    (LocalisedStellar.siteRay_inj (hq.symm.trans hq')).2.2⟩

/-- **`pair(x, y)` is a plain payload** (support; ledger L.encoding). -/
theorem plainTerm_pairXY : PlainTerm (pairTerm X (.var 1) : Term signature) :=
  plainTerm_ctorTerm (plainTerm_dot (.var 0) (.var 1))

/-- **`pair(x, x)` is a plain payload** (support; ledger L.encoding). -/
theorem plainTerm_pairXX : PlainTerm (pairTerm X X : Term signature) :=
  plainTerm_ctorTerm (plainTerm_dot (.var 0) (.var 0))

end Helpers

/-! ## The projection composites `f ∘ π₁` and `f ∘ π₂` -/

/-- **The projection `π₁` or `π₂` from `(5, [])` to `(6, [])`, as a hub** (support; ledger
S1.syntax): `[+(5)(pair(x, y)), −(6)(x)]` for `j = false`, `[+(5)(pair(x, y)), −(6)(y)]` for
`j = true`, `x` the variable `0` and `y` the variable `1` (`projHub_false`, `projHub_true`). -/
def projHub (j : Bool) : RawConstellation signature :=
  twoRayStar (rootSite 5) (pairTerm X (.var 1)) (rootSite 6) (.var j.toNat)

theorem projHub_false : projFirstStar (rootSite 5) (.address (6, [])) = projHub false := rfl

theorem projHub_true : projSecondStar (rootSite 5) (.address (6, [])) = projHub true := rfl

/-- **The pair a projection reads its factor from** (support; ledger S1.syntax): `pair(c, d)` for
the first projection, `pair(d, c)` for the second, `c` being the factor that `f` consumes. -/
def projPair (j : Bool) (c d : Term signature) : Term signature :=
  if j then pairTerm d c else pairTerm c d

section Projections

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **An R_c-shaped arrow is the arrow side of the projections' cut** (support; ledger S0.exec):
its input at `(0, [])`, its output at `(1, [])`, apart from the cut `(6, [])`, `(0, [])` and from
the projections' input `(5, [])`. -/
theorem upArrow_of_rcShaped (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) :
    UpArrow (6, []) (0, []) (rootSite 5) f where
  rays j p x hx := by
    rcases arrow_rays hA hf hx with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
    · exact .inl ⟨π, rfl, hπ⟩
    · exact .inr (.inl ⟨rootSite 1, t, rfl, ht, by decide, by decide, by decide⟩)
    · exact .inr (.inr hp)
  input j hj := arrow_input_exists hA hf hj
  uniq j p p' π π' h h' := arrow_ray_unique hA hf h h'

/-- **The cut union of `f ∘ π_j`** (support; ledger S0.exec): the projection, the wire
`[+(6)(z), −(0)(z)]`, and `f`. -/
abbrev projCut (a : Nat) (j : Bool) (f : RawConstellation signature) :
    RawConstellation signature :=
  cutUnion (.negAtom a) (6, []) (0, []) (projHub j) f

/-- **`f ∘ π_j` is a hub chain** (support; ledger S0.exec). -/
def projChain (j : Bool) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) : HubChain (projCut a j f) :=
  upChain (upArrow_of_rcShaped hA hf) hne (by decide) (by decide) (by decide) plainTerm_pairXY
    (.var j.toNat)

/-- **The location of the projection composites** `{(5, []) : A × A, (1, []) : B}` (support;
ledger S0.interface). -/
abbrev projLoc (A B : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 5) (.prod A A)).union (Location.single (rootSite 1) B)

/-- **The context of the projection hub** (support; ledger S0.universe): `x` and `y` of sort `A`.
-/
def projHubCtx (A : CaseSort S.Base) : SortCtx S :=
  fun y => if y = 0 then some A else if y = 1 then some A else none

theorem projHubCtx_inT (hinh : ∀ τ, SortInhabited S τ) (A : CaseSort S.Base) (j : Bool) :
    InT S (projHubCtx A) A (.var j.toNat) :=
  .var ⟨by cases j <;> rfl, hinh A⟩

theorem projHubCtx_rayTyped (hinh : ∀ τ, SortInhabited S τ) (A B : CaseSort S.Base) :
    RayTyped S (projLoc A B) (projHubCtx A)
      (LocalisedStellar.siteRay true (rootSite 5) (pairTerm X (.var 1))) :=
  .inl ⟨true, rootSite 5, _, rfl, .inl rfl, .inl ⟨.prod A A, union_single_sortAt_left,
    .pair (.var ⟨rfl, hinh A⟩) (.var ⟨rfl, hinh A⟩)⟩⟩

/-- **A star of an arrow, typed for the projections' cut** (support; ledger S0.universe): under the
context that types it at the arrow's location, its input is in `T_A` and its other rays are typed
at `{(5, []) : A × A, (1, []) : B}`. -/
theorem arrow_typed_proj (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, f.rayRef k p = some x → RayTyped S (arrowLocation κ a b) Γ x) :
    (∀ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (.address (0, [])) π) →
      InT S Γ A π) ∧
    ∀ p x, f.rayRef k p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (0, [])) π) → RayTyped S (projLoc A B) Γ x := by
  refine ⟨fun p π hp => inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hΓ p _ hp),
    fun p x hx hnot => ?_⟩
  rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
  · exact absurd rfl (hnot π)
  · exact .inl ⟨false, rootSite 1, t, rfl, .inr rfl, .inl ⟨B, union_single_sortAt_right (by decide),
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓ p _ hx)⟩⟩
  · rcases hΓ p x hx with ⟨bb, ℓ, t, rfl, -⟩ | hpad
    · exact absurd hp LocalisedStellar.siteRay_not_plain
    · exact .inr hpad

/-- **`f ∘ π_j` is sorted** (support; ledger S0.universe): both boundaries of sort `A`. -/
def projSorted (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    (projChain j hA hf hne).C.Sorted (projLoc A B) (cutSites (.negAtom a) (6, []) (0, [])) :=
  upSorted (upArrow_of_rcShaped hA hf) hne (by decide) (by decide) (by decide) plainTerm_pairXY
    (.var j.toNat) A (hinh A)
    (fun k hk => by
      obtain ⟨Γ, hΓ⟩ := arrow_typed hf hk
      exact ⟨Γ, arrow_typed_proj hA hB hf hΓ⟩)
    ⟨projHubCtx A, projHubCtx_inT hinh A j, projHubCtx_rayTyped hinh A B⟩

end Projections

end TranscendentalSyntax.MLL.CaseTyped
