import Experiments.CaseTyped.CompositionCalibration

/-!
# R_c⁺: provenance in composites, a calibration (HD3d and HD3e of #58's H-track)

(Module docstring: drafted at the end.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Ground splits: their guards, their outputs and their determinacy -/

section GroundSplit

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {dom : List (Term signature)} {u : Term signature → Term signature}

/-- **The guard of a ground split's star is its element of the domain** (support; ledger
S0.sequent): the `+` ray of the star `k` at the input carries `dom[k]`. `calEtaTwo_input` is its
instance at `η_2`. -/
theorem eq_guard_of_rayRef_groundSplit {k p : Nat} {π : Term signature}
    (h : (groundSplit dom u).rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) :
    dom[k]? = some π := by
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hc
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The output of a ground split's star is the output of its guard** (support; ledger
S0.sequent): the `−` ray of the star `k` at the output carries `u (dom[k])`. -/
theorem eq_output_of_rayRef_groundSplit {k q : Nat} {t : Term signature}
    (h : (groundSplit dom u).rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) :
    ∃ c, dom[k]? = some c ∧ t = u c := by
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · exact ⟨c, hc, (LocalisedStellar.siteRay_inj he).2.2⟩

/-- **A ground split is determinate when each output's variables occur in its guard** (support;
ledger S0.sequent; B19's determinacy): the star of `c` holds `c` at the input and `u c` at the
output, so every variable of the star occurs in its input payload `c`. With closed outputs the
condition is empty. -/
theorem determinate_groundSplit (h : ∀ c ∈ dom, ∀ x, (u c).HasVar x → c.HasVar x) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) (groundSplit dom u) := by
  intro k s hs Γ _ x τ i _ hxi
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  refine ⟨⟨0, Nat.zero_lt_two⟩, rootSite 0, c, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
  revert hxi
  show (if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) c
    else LocalisedStellar.siteRay false (rootSite 1) (u c)).HasVar x → c.HasVar x
  split
  · exact fun ⟨_, hx⟩ => hx
  · exact fun ⟨_, hx⟩ => h c (List.mem_of_getElem? hc) x hx

end GroundSplit

/-- **The values of `2`, as a membership** (support; ledger S0.pres): `inl ⋆` and `inr ⋆`
(`genValues_two`). -/
theorem mem_genValues_two {c : Term signature} :
    c ∈ genValues Fixtures.two ↔ c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  rw [genValues_two]
  simp

/-- **`inl ⋆ ≠ inr ⋆`** (support; ledger L.encoding): the two values of `2` have distinct
constructors. -/
theorem inlTerm_unit_ne_inrTerm_unit : inlTerm unitTerm ≠ inrTerm unitTerm :=
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)

/-! ## The constellations -/

/-- **`f = [+i(⋆), −o(a)]`, the constant `a = inl ⋆` at `1 → 2`** (calibration; ledger G1.comp;
HD3d, #58 comment 7327598315: "f:1→2 is the constant a"): the ground split of the one value of `1`,
with the output `a`. -/
def calConstInl : RawConstellation signature := groundSplit [unitTerm] fun _ => inlTerm unitTerm

/-- **The outputs of `g`** (calibration; ledger G1.comp): `a = inl ⋆` at a guard whose head is
`inl`'s symbol, the variable `v` (`Fixtures.varY`) at any other guard. Written by the guard's head
symbol, which is decidable, so that no choice decides an equality of terms. -/
def calSplitFreshOutput : Term signature → Term signature
  | .app (.plain f) _ => if f = GenCtor.inl.symbol then inlTerm unitTerm else Fixtures.varY
  | _ => Fixtures.varY

/-- **`g = [+i(a), −o(a)] ⊎ [+i(b), −o(v)]` at `2 → 2`, `v : 2` fresh** (calibration; ledger
G1.comp; HD3d: "g:2→2 has stars [ +i(a), −o(a) ] and [ +i(b), −o(v) ] for fresh v:2"): the ground
split of the values of `2`, in `genValues`' order, with the outputs `calSplitFreshOutput`. -/
def calSplitFresh : RawConstellation signature :=
  groundSplit (genValues Fixtures.two) calSplitFreshOutput

/-- **`h = [+i(a), −o(⋆)] ⊎ [+i(b), −o(⋆)]` at `2 → 1`, its guards closed** (calibration; ledger
G1.comp; HD3d: "h:2→1 has two CLOSED guard stars [ +i(a), −o(⋆) ], [ +i(b), −o(⋆) ]"; HD3e's
`g_split`, "g_split with distinct closed guards a,b"): the ground split of the values of `2`, each
sent to `⋆`. -/
def calCollapseSplit : RawConstellation signature :=
  groundSplit (genValues Fixtures.two) fun _ => unitTerm

/-- **`g_gen = [+i(w), −o(⋆)]` at `2 → 1`, its guard a variable** (calibration; ledger G1.comp;
HD3e, #58 comment 7327598315: "g_gen=[+i(w),−o(⋆)] with generic w:2"): one star, written as the
split of the one guard `w`, the variable `0` (`X`), with output `⋆`. -/
def calCollapseGeneric : RawConstellation signature := groundSplit [X] fun _ => unitTerm

/-! ## The factors -/

section Factors

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **`f`'s guard and output** (support; ledger S0.sequent): its one star has the guard `⋆` and the
output `a`, both closed. -/
theorem calConstInl_dom : ∀ d ∈ [unitTerm], IsValue genSignature .one d ∧
    InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) d) Fixtures.two
      (inlTerm unitTerm) := fun _ hd => by
  obtain rfl := List.mem_singleton.mp hd
  exact ⟨.unit, isValue_iff_inT_none.mp (.inl .unit)⟩

/-- **`f` is R_c-shaped** at `1 → 2` (calibration; ledger G1.comp): a ground split of `1`'s one
value (`rcShaped_groundSplit`). -/
theorem calConstInl_rcShaped (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    RcShaped κ (arrowPlacement a b) calConstInl :=
  rcShaped_groundSplit ha hb (List.cons_ne_nil _ _)
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) calConstInl_dom

/-- **The relation of `f` is `{(⋆, a)}`** (calibration; ledger G1.comp; `arrowRel_groundSplit_iff`).
-/
theorem calConstInl_arrowRel (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calConstInl x y ↔
      x = unitTerm ∧ y = inlTerm unitTerm := by
  have hv : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  refine (arrowRel_groundSplit_iff ha hb calConstInl_dom).trans ⟨fun ⟨hx, hy⟩ => ?_, ?_⟩
  · exact ⟨List.mem_singleton.mp hx, (instanceSet_value_iff hv).mp hy⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨List.mem_singleton.mpr rfl, (instanceSet_value_iff hv).mpr rfl⟩

/-- **`f` is a member of `⊢ 1^⊥, 2`** (calibration; ledger G1.comp): `⋆` is related, so `f` is
exhaustive, and IC6 on R_c-shaped arrows applies. -/
theorem calConstInl_arrowSequent (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    arrowSequent κ a b calConstInl := by
  have hrc := calConstInl_rcShaped ha hb
  exact (arrowSequent_iff_exhaustiveAt ha hb hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hrc)).mpr fun _ hx =>
      ⟨_, (calConstInl_arrowRel ha hb).mpr ⟨eq_unitTerm_of_isValue_one hx, rfl⟩⟩)

/-- **`f` is a case-defined arrow `1 → 2`** (calibration; ledger G1.comp): R_c-shaped, determinate,
its output being closed (`determinate_groundSplit`), and a member. -/
theorem calConstInl_caseArrow (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    CaseArrow κ a b calConstInl :=
  ⟨⟨calConstInl_rcShaped ha hb, determinate_groundSplit fun _ _ x hx =>
    absurd hx (Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)) x)⟩,
    calConstInl_arrowSequent ha hb⟩

/-- **`g`'s outputs at the values of `2`** (support; ledger S0.sequent): `a` at `a`. -/
theorem calSplitFreshOutput_inl : calSplitFreshOutput (inlTerm unitTerm) = inlTerm unitTerm := rfl

/-- **`g`'s outputs at the values of `2`** (support; ledger S0.sequent): `v` at `b`. -/
theorem calSplitFreshOutput_inr : calSplitFreshOutput (inrTerm unitTerm) = Fixtures.varY := rfl

/-- **The sort context of `g`'s stars** (support; ledger S0.universe): `v : 2`, the variable `1`,
under `calFreshCtx 2 2`, which also sorts the variable `0`, unused. -/
theorem calSplitFresh_dom : ∀ d ∈ genValues Fixtures.two, IsValue genSignature Fixtures.two d ∧
    InT genSignature ((fun _ => calFreshCtx Fixtures.two Fixtures.two :
      Term signature → SortCtx genSignature) d) Fixtures.two (calSplitFreshOutput d) := by
  intro d hd
  have hv : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  rcases mem_genValues_two.mp hd with rfl | rfl
  · refine ⟨hv, ?_⟩
    rw [calSplitFreshOutput_inl]
    exact InTWith.mono (fun _ _ h => h.elim) hv
  · refine ⟨.inr .unit, ?_⟩
    rw [calSplitFreshOutput_inr]
    exact .var ⟨rfl, sortInhabited_gen _⟩

/-- **`g` is R_c-shaped** at `2 → 2` (calibration; ledger G1.comp): a ground split of the two
distinct closed values of `2` (`rcShaped_groundSplit`), its guards apart although its second output
is a variable. -/
theorem calSplitFresh_rcShaped (hb : κ b = some Fixtures.two) :
    RcShaped κ (arrowPlacement b b) calSplitFresh :=
  rcShaped_groundSplit hb hb (by rw [genValues_two]; exact List.cons_ne_nil _ _)
    (genValues_nodup _) calSplitFresh_dom

/-- **The sorts that `calFreshCtx 2 2` gives** (support; ledger S0.universe): `2`. -/
theorem eq_two_of_calFreshCtx_two {x : Nat} {s : CaseSort genSignature.Base}
    (h : calFreshCtx Fixtures.two Fixtures.two x = some s) : s = Fixtures.two := by
  unfold calFreshCtx at h
  by_cases h0 : x = 0
  · rw [ite_eq_left h0] at h
    exact (Option.some.inj h).symm
  · rw [ite_eq_right h0] at h
    by_cases h1 : x = 1
    · rw [ite_eq_left h1] at h
      exact (Option.some.inj h).symm
    · rw [ite_eq_right h1] at h
      cases h

/-- **The relation of `g` is `{(a, a)} ∪ {b} × V_2`** (calibration; ledger G1.comp;
`arrowRel_groundSplit_iff`): `a` goes to `a`, and `b` to every value of `2`, through `v`. -/
theorem calSplitFresh_arrowRel (hb : κ b = some Fixtures.two) {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1) calSplitFresh x y ↔
      (x = inlTerm unitTerm ∧ y = inlTerm unitTerm) ∨
        (x = inrTerm unitTerm ∧ IsValue genSignature Fixtures.two y) := by
  refine (arrowRel_groundSplit_iff hb hb calSplitFresh_dom).trans ⟨?_, ?_⟩
  · rintro ⟨hx, θ, hθ, rfl⟩
    rcases mem_genValues_two.mp hx with rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      rw [calSplitFreshOutput_inl]
      exact LocalisedStellar.subst_eq_self_of_ground
        (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)) θ
    · refine .inr ⟨rfl, ?_⟩
      rw [calSplitFreshOutput_inr]
      exact hθ 1 _ rfl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hy⟩)
    · refine ⟨mem_genValues_two.mpr (.inl rfl), ?_⟩
      rw [calSplitFreshOutput_inl]
      exact instanceSet_self_of_value
        (show IsValue genSignature Fixtures.two (inlTerm unitTerm) from .inl .unit)
    · refine ⟨mem_genValues_two.mpr (.inr rfl), fun _ => y, fun _ s hs => ?_, ?_⟩
      · rw [eq_two_of_calFreshCtx_two hs]
        exact hy
      · rw [calSplitFreshOutput_inr]
        rfl

/-- **`g` is a member of `⊢ 2^⊥, 2`** (calibration; ledger G1.comp): both values of `2` are
related, so `g` is exhaustive, and IC6 on R_c-shaped arrows applies. -/
theorem calSplitFresh_arrowSequent (hb : κ b = some Fixtures.two) :
    arrowSequent κ b b calSplitFresh := by
  have hrc := calSplitFresh_rcShaped hb
  refine (arrowSequent_iff_exhaustiveAt hb hb hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hb hrc)).mpr fun x hx => ?_)
  rcases mem_genValues_two.mp (mem_genValues_iff.mpr hx) with rfl | rfl
  · exact ⟨_, (calSplitFresh_arrowRel hb).mpr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, (calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, .inr .unit⟩)⟩

/-- **The relation of `g` is not functional** (calibration; ledger G1.comp): `b` goes to `a` and to
`b`. -/
theorem not_functional_calSplitFresh (hb : κ b = some Fixtures.two) :
    ¬ ∀ x y y', ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1)
        calSplitFresh x y →
      ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1) calSplitFresh x y' →
        y = y' := fun h =>
  inlTerm_unit_ne_inrTerm_unit (h (inrTerm unitTerm) _ _
    ((calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, .inl .unit⟩))
    ((calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, .inr .unit⟩)))

/-- **`g` is not determinate** (calibration; ledger G1.comp; HD3d: "f,h functional, g not"): its
second star's output variable `v`, sorted `2`, does not occur in its closed guard `b`. -/
theorem not_determinate_calSplitFresh (hb : κ b = some Fixtures.two) :
    ¬ Determinate (arrowLocation κ b b) (arrowPlacement b b) calSplitFresh := by
  intro hdet
  obtain ⟨p, ℓ, t, hℓ, hp, ht⟩ := hdet 1 (groundStar (inrTerm unitTerm) Fixtures.varY) rfl
    (calFreshCtx Fixtures.two Fixtures.two)
    (rayTyped_groundStar hb hb (.inr .unit) (.var ⟨rfl, sortInhabited_gen _⟩)) 1 Fixtures.two
    ⟨1, Nat.one_lt_two⟩ rfl
    (hasVar_siteRay (show (Term.var 1 : Term signature).HasVar 1 from rfl))
  obtain rfl := inputSite_arrow_iff.mp hℓ
  match p, hp with
  | ⟨0, _⟩, hp =>
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hp
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inr .unit)) 1 ht
  | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)

/-- **`g` is no case-defined arrow** (calibration; ledger G1.comp): it is not determinate. -/
theorem not_caseArrow_calSplitFresh (hb : κ b = some Fixtures.two) :
    ¬ CaseArrow κ b b calSplitFresh :=
  fun h => not_determinate_calSplitFresh hb h.1.determinate

/-- **`h`'s guards and outputs** (support; ledger S0.sequent): the values of `2`, each sent to
`⋆`. -/
theorem calCollapseSplit_dom : ∀ d ∈ genValues Fixtures.two,
    IsValue genSignature Fixtures.two d ∧
      InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) d) .one
        unitTerm :=
  fun _ hd => ⟨mem_genValues_iff.mp hd, isValue_iff_inT_none.mp .unit⟩

/-- **`h` is R_c-shaped** at `2 → 1` (calibration; ledger G1.comp; `rcShaped_groundSplit`). -/
theorem calCollapseSplit_rcShaped (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    RcShaped κ (arrowPlacement b c) calCollapseSplit :=
  rcShaped_groundSplit hb hc (by rw [genValues_two]; exact List.cons_ne_nil _ _)
    (genValues_nodup _) calCollapseSplit_dom

/-- **The relation of `h` is `V_2 × {⋆}`** (calibration; ledger G1.comp;
`arrowRel_groundSplit_iff`). -/
theorem calCollapseSplit_arrowRel (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) calCollapseSplit x y ↔
      IsValue genSignature Fixtures.two x ∧ y = unitTerm :=
  (arrowRel_groundSplit_iff hb hc calCollapseSplit_dom).trans
    (and_congr mem_genValues_iff (instanceSet_value_iff .unit))

/-- **`h` is a member of `⊢ 2^⊥, 1`** (calibration; ledger G1.comp): exhaustive, so IC6 on
R_c-shaped arrows applies. -/
theorem calCollapseSplit_arrowSequent (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    arrowSequent κ b c calCollapseSplit := by
  have hrc := calCollapseSplit_rcShaped hb hc
  exact (arrowSequent_iff_exhaustiveAt hb hc hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hc hrc)).mpr fun _ hx =>
      ⟨_, (calCollapseSplit_arrowRel hb hc).mpr ⟨hx, rfl⟩⟩)

/-- **`h` is a case-defined arrow `2 → 1`** (calibration; ledger G1.comp): R_c-shaped, determinate,
its outputs being closed (`determinate_groundSplit`), and a member. -/
theorem calCollapseSplit_caseArrow (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    CaseArrow κ b c calCollapseSplit :=
  ⟨⟨calCollapseSplit_rcShaped hb hc, determinate_groundSplit fun _ _ x hx =>
    absurd hx (Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := .one) .unit) x)⟩,
    calCollapseSplit_arrowSequent hb hc⟩

/-- **The rays of `g_gen = [+i(w), −o(⋆)]`** (support; ledger S0.sequent): its one star, at `0`,
has `+i(w)` at `0` and `−o(⋆)` at `1`. -/
theorem calCollapseGeneric_rayRef {k p : Nat} {r : Term signature}
    (h : calCollapseGeneric.rayRef k p = some r) :
    k = 0 ∧ ((p = 0 ∧ r = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ r = LocalisedStellar.siteRay false (rootSite 1) unitTerm)) := by
  obtain ⟨d, hd, hr⟩ := (rayRef_groundSplit (dom := [X]) (u := fun _ => unitTerm)).mp h
  match k, hd with
  | 0, hd =>
      obtain rfl : X = d := Option.some.inj hd
      exact ⟨rfl, hr⟩
  | k + 1, hd => simp at hd

/-- **The star of `g_gen` is typed** at `2 → 1` under `w : 2` (support; ledger S0.universe), the
context `calFreshCtx 2 1`, which also sorts the variable `1`, unused. -/
theorem calCollapseGenericStar_rayTyped (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    (j : Fin (groundStar X unitTerm).1) :
    RayTyped genSignature (arrowLocation κ b c) (calFreshCtx Fixtures.two .one)
      ((groundStar X unitTerm).2 j) := by
  show RayTyped genSignature _ _ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨Fixtures.two, arrowLocation_sortAt_input.trans hb, .var ⟨rfl, sortInhabited_gen _⟩⟩⟩
  · exact .inl ⟨false, rootSite 1, unitTerm, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨.one, arrowLocation_sortAt_output.trans hc, .unit⟩⟩

/-- **`g_gen` is R_c-shaped** at `2 → 1` (calibration; ledger G1.comp), by the shape converse
`rcShaped_of_arrowShape`: one star of the arrow shape, typed; its guard, a variable, is no closed
value, so `rcShaped_groundSplit` does not apply. -/
theorem calCollapseGeneric_rcShaped (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    RcShaped κ (arrowPlacement b c) calCollapseGeneric := by
  refine rcShaped_of_arrowShape hb hc arrowShape_groundSplit (fun k s hs => ?_)
    ⟨_, supportBelow_groundSplit⟩ ⟨0, rfl⟩ fun hne h h' =>
      absurd ((calCollapseGeneric_rayRef h).1.trans (calCollapseGeneric_rayRef h').1.symm) hne
  obtain ⟨d, hd, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => unitTerm)).mp hs
  match k, hd with
  | 0, hd =>
      obtain rfl : X = d := Option.some.inj hd
      exact ⟨calFreshCtx Fixtures.two .one, calCollapseGenericStar_rayTyped hb hc⟩
  | k + 1, hd => simp at hd

/-- **The relation of `g_gen` is `V_2 × {⋆}`** (calibration; ledger G1.comp): `w` takes every value
of `2`, and the output is `⋆`. -/
theorem calCollapseGeneric_arrowRel (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) calCollapseGeneric x y ↔
      IsValue genSignature Fixtures.two x ∧ y = unitTerm := by
  refine ⟨fun h => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · obtain ⟨hx, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans hb)
      (arrowLocation_sortAt_output.trans hc) h
    exact ⟨hx, eq_unitTerm_of_isValue_one hy⟩
  · subst hy
    refine ⟨0, groundStar X unitTerm, calFreshCtx Fixtures.two .one, rfl,
      calCollapseGenericStar_rayTyped hb hc, ⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, X, unitTerm,
      rfl, rfl, fun z => if z = 0 then x else unitTerm, fun z s hz => ?_, rfl,
      LocalisedStellar.subst_eq_self_of_ground
        (ground_of_isValue (S := genSignature) (τ := .one) .unit) _⟩
    unfold calFreshCtx at hz
    by_cases h0 : z = 0
    · rw [ite_eq_left h0] at hz
      cases hz
      show IsValue genSignature _ (if z = 0 then x else unitTerm)
      rw [ite_eq_left h0]
      exact hx
    · rw [ite_eq_right h0] at hz
      by_cases h1 : z = 1
      · rw [ite_eq_left h1] at hz
        cases hz
        show IsValue genSignature _ (if z = 0 then x else unitTerm)
        rw [ite_eq_right h0]
        exact .unit
      · rw [ite_eq_right h1] at hz
        cases hz

/-- **`g_gen` is a member of `⊢ 2^⊥, 1`** (calibration; ledger G1.comp): exhaustive, so IC6 on
R_c-shaped arrows applies. -/
theorem calCollapseGeneric_arrowSequent (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    arrowSequent κ b c calCollapseGeneric := by
  have hrc := calCollapseGeneric_rcShaped hb hc
  exact (arrowSequent_iff_exhaustiveAt hb hc hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hc hrc)).mpr fun _ hx =>
      ⟨_, (calCollapseGeneric_arrowRel hb hc).mpr ⟨hx, rfl⟩⟩)

/-- **`g_gen` is a case-defined arrow `2 → 1`** (calibration; ledger G1.comp): R_c-shaped,
determinate, its output being closed (`determinate_groundSplit`), and a member. -/
theorem calCollapseGeneric_caseArrow (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    CaseArrow κ b c calCollapseGeneric :=
  ⟨⟨calCollapseGeneric_rcShaped hb hc, determinate_groundSplit fun _ _ x hx =>
    absurd hx (Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := .one) .unit) x)⟩,
    calCollapseGeneric_arrowSequent hb hc⟩

/-- **`g_gen ≃_c g_split`** (calibration; ledger G1.comp; HD3e: "D1-b proves g_gen ≃c g_split"):
both relations are `V_2 × {⋆}`, and D1-b (`equivC_iff_arrowRel`) applies. -/
theorem calCollapse_equivC (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    EquivC (arrowLocation κ b c) calCollapseGeneric calCollapseSplit :=
  (equivC_iff_arrowRel SortOracle.gen hb hc (calCollapseGeneric_rcShaped hb hc)
    (calCollapseSplit_rcShaped hb hc) ⟨0, rfl⟩ ⟨0, rfl⟩).mpr fun _ _ => by
    rw [calCollapseGeneric_arrowRel hb hc, calCollapseSplit_arrowRel hb hc]

end Factors

end TranscendentalSyntax.MLL.CaseTyped
