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

/-! ## Composites: the class of each occurrence, what its star keeps, and the relation -/

/-- **A ray of a constellation is a ray of its occurrence's star** (support; ledger S0.exec). -/
theorem exists_starAt_ray_of_rayRef {E : RawConstellation signature} {k p : Nat}
    {r : Term signature} (h : E.rayRef k p = some r) :
    ∃ (hk : (E k).isSome = true) (i : Fin (E.starAt ⟨k, hk⟩).1), (E.starAt ⟨k, hk⟩).2 i = r := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hs : E k = some (E.starAt ⟨k, hk⟩) := (Option.some_get hk).symm
  rw [rayRef_eq_rayAt hs] at h
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt h
  exact ⟨hk, i, hi⟩

/-- **An arrow-shaped constellation whose outputs are closed is determinate** (support; ledger
S0.sequent; B19's determinacy): a variable of a star sits in its input payload, in a closed output
payload it cannot, and a pad holds no sorted variable (B3). -/
theorem determinate_of_ground_outputs {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a c : Nat} {E : RawConstellation signature} (hE : ArrowShape (rootSite 0) (rootSite 1) E)
    (hout : ∀ k p t, E.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.Ground t) :
    Determinate (arrowLocation κ a c) (arrowPlacement a c) E := by
  intro k s hk Γ hΓ x τ i hx hxi
  rcases hΓ i with ⟨cc, ℓ, t, hti, -, -⟩ | hpad
  · rw [hti] at hxi
    obtain ⟨_, hxt⟩ := hxi
    have hr : E.rayRef k i.val = some (LocalisedStellar.siteRay cc ℓ t) := by
      rw [rayRef_eq_rayAt hk, starRayAt_val, hti]
    rcases hE.sign hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, rootSite 0, t, inputSite_arrow_iff.mpr rfl, hti, hxt⟩
    · exact absurd hxt (Term.ground_iff_forall_not_hasVar.mp (hout k i.val t hr) x)
  · rw [hpad.2.1 x hxi] at hx
    cases hx

section Composites

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **A class of a composite passes through one star of each factor** (support; ledger S0.exec): in
a saturated diagram of a composite, one vertex is in each slot (`SiteChain.vertex_eq_of_slot`), so
the star of `f` and the star of `g` that it passes through are fixed. -/
theorem composite_class_eq (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated)
    {v₀ v₂ w₀ w₂ : Fin δ.graph.vertexCount} {k j k' j' : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hw₀ : δ.map.vertex w₀ = 4 * k')
    (hw₂ : δ.map.vertex w₂ = 2 * j' + 1) : k = k' ∧ j = j' := by
  have e₀ : v₀ = w₀ := (compositeChain hρ hA hf hfne hB hg hgne).vertex_eq_of_slot hsat
    (show oneCutSlot _ = oneCutSlot _ by rw [hv₀, hw₀, oneCutSlot_arrow, oneCutSlot_arrow])
  have e₂ : v₂ = w₂ := (compositeChain hρ hA hf hfne hB hg hgne).vertex_eq_of_slot hsat
    (show oneCutSlot _ = oneCutSlot _ by rw [hv₂, hw₂, oneCutSlot_second, oneCutSlot_second])
  subst e₀ e₂
  exact ⟨by omega, by omega⟩

/-- **The class of an occurrence of a composite, and what its star keeps** (support; ledger
S0.exec; H's T3 (a) and (b)): for every representative and principal solution that `IsExecution`
admits, the class of an occurrence passes through a star `k` of `f` and a star `j` of `g`
(`composite_line`); `f`'s output there and `g`'s input unify, the class being correct
(`composite_solves_iff`); and the occurrence's star, a variant of the class's output star
(`composite_outputStar_payloads`), carries `f`'s input payload and `g`'s output payload unchanged
when they are closed. Neither factor need be functional or determinate. -/
theorem composite_occurrence_class (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))))
    (o : E.Occurrence) :
    ∃ (v₀ v₂ : Fin (rep o).graph.vertexCount) (k j : Nat),
      (rep o).map.vertex v₀ = 4 * k ∧ (f k).isSome = true ∧
      (rep o).map.vertex v₂ = 2 * j + 1 ∧ (g j).isSome = true ∧
      (∀ q p t u, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        g.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) u) →
        LocalisedStellar.Unifiable t u) ∧
      (∀ p π₀ i π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π₀) →
        Term.Ground π₀ → (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
          π = π₀) ∧
      ∀ q s₀ i s, g.rayRef j q = some (LocalisedStellar.siteRay false (rootSite 1) s₀) →
        Term.Ground s₀ → (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) s →
          s = s₀ := by
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line hρ hA hf hfne hB hg hgne (hcs o).2
  obtain ⟨ξ, hξ⟩ := (rep o).solves_of_correct (hcs o).1
  obtain ⟨hξ₁, hξ₂⟩ :=
    (composite_solves_iff hρ hA hf hfne hB hg hgne (hcs o).2 hv₀ hv₁ hv₂ hcases).mp hξ
  obtain ⟨u, π, ρ, hρ'⟩ := hvar o
  -- a ray of the occurrence's star, renamed, is the output star's ray at the matching position
  have hO : ∀ i bb ℓ t, (E.starAt o).2 i = LocalisedStellar.siteRay bb ℓ t →
      ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 (π.forward i) =
        LocalisedStellar.siteRay bb ℓ (Term.rename ρ.forward t) := fun i bb ℓ t hi => by
    rw [← hρ' i, hi]
    rfl
  -- a closed payload, renamed back, is itself
  have hback : ∀ {t t₀ : Term signature}, Term.Ground t₀ → Term.rename ρ.forward t = t₀ →
      t = t₀ := fun {t t₀} hg₀ h => by
    rw [← Term.rename_backward_forward ρ t, h, LocalisedStellar.rename_eq_self_of_ground hg₀]
  refine ⟨v₀, v₂, k, j, hv₀, hk, hv₂, hj, fun q p t u' hq hp =>
      ⟨ξ v₀, ξ v₂, (hξ₁ q t hq).trans (hξ₂ p u' hp)⟩, fun p π₀ i π' hp hg₀ hi => ?_,
    fun q s₀ i s hq hg₀ hi => ?_⟩
  · obtain ⟨q₁, s₁, hq₁⟩ := arrow_output_exists hB hg hj
    obtain ⟨hOin, -⟩ := composite_outputStar_payloads hρ hA hf hfne hB hg hgne (hcs o) u hcut₀
      hcut₁ hv₀ hv₁ hv₂ hcases hp hq₁
    refine hback hg₀ ?_
    rw [hOin _ _ (hO i true _ π' hi), LocalisedStellar.subst_eq_self_of_ground hg₀]
  · obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
    obtain ⟨-, hOout⟩ := composite_outputStar_payloads hρ hA hf hfne hB hg hgne (hcs o) u hcut₀
      hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq
    refine hback hg₀ ?_
    rw [hOout _ _ (hO i false _ s hi), LocalisedStellar.subst_eq_self_of_ground hg₀]

/-- **The shape, typing, support and relation of every execution of a composite** (support; ledger
S0.exec; the part of `composite_execution_shaped` that needs neither membership nor a functional
`R_f`): for R_c-shaped `f : A → B` and `g : B → C`, every execution of the wired cut, for every
representative and principal solution that `IsExecution` admits, has the arrow shape
(`composite_execution_stars`), is typed at `⊢ A^⊥, C` (`SiteChain.typed_of_execution`), has finite
support (`SiteChain.supportBelow_of_choices`), and has the relation `R_g ∘ R_f`
(`composite_starJointRel_iff`, `composite_exists_occurrence`). Its guards need not be apart: that is
the step of `composite_execution_shaped` that uses a functional `R_f`. -/
theorem composite_execution_arrowRel (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hfs : RcShaped κ (arrowPlacement a b) f)
    (hgs : RcShaped κ (arrowPlacement b c) g) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    ArrowShape (rootSite 0) (rootSite 1) E ∧ Typed genSignature (arrowLocation κ a c) E ∧
      (∃ n, E.SupportBelow n) ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z := by
  have hfne : ∃ k, (f k).isSome = true := exists_occurs_of_rcShaped hfs
  have hgne : ∃ j, (g j).isSome = true := exists_occurs_of_rcShaped hgs
  have hfsh := arrowShape_of_rcShaped ha hb hfs
  have hgsh := arrowShape_of_rcShaped hb hc hgs
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  let Ch := compositeChain hρ ha hfs hfne hb hgs hgne
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨per, -⟩ := composite_execution_stars hρ ha hfs hfne hb hgs hgne hc hcs hiso hvar
  -- the shape
  have hJS : JointShape (rootSite 0) [rootSite 1] E := JointShape.of_starShape fun k s hk => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsh, -⟩ := per ⟨k, by rw [hk]; rfl⟩
    rwa [starAt_eq_of_eq_some hk] at hsh
  have hAS : ArrowShape (rootSite 0) (rootSite 1) E :=
    ⟨fun h => (hJS.sign h).imp id fun ⟨hc', hℓ⟩ => ⟨hc', List.mem_singleton.mp hℓ⟩, hJS.input,
      fun k hk => hJS.output k hk _ (List.mem_singleton.mpr rfl), hJS.uniq⟩
  -- typing and support
  have hET : Typed genSignature (arrowLocation κ a c) E :=
    Ch.typed_of_execution (compositeSorted hρ ha hfs hfne hb hgs hgne hc hcut₀ hcut₁)
      SortOracle.gen SortCode.gen sortInhabited_gen hE
  obtain ⟨M, hM⟩ := hfs.support
  obtain ⟨N, hN⟩ := hgs.support
  have hsupp : ∃ n, E.SupportBelow n :=
    Ch.supportBelow_of_choices (M := M * N) (compositeChoice N)
      (fun m => m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
        ∃ θ, Ch.ChainSolves θ (compositeChoice N m))
      (fun m h => h.1) (fun δ hδ => composite_cover hρ ha hfs hfne hb hgs hgne hM hN hδ) hE
  -- the relation
  refine ⟨hAS, hET, hsupp, fun x z => (jointRel_singleton_iff hAS (pairValues x z)).symm.trans ?_⟩
  constructor
  · rintro ⟨k, s, hk, hs⟩
    obtain ⟨k', j', sf, sg, -, -, hsf, hsg, -, -, -, hrel'⟩ := per ⟨k, by rw [hk]; rfl⟩
    rw [starAt_eq_of_eq_some hk] at hrel'
    obtain ⟨y, hxy, hyz⟩ := (hrel' _).mp hs
    exact ⟨y, (jointRel_singleton_iff hfsh (pairValues x y)).mp ⟨k', sf, hsf, hxy⟩,
      (jointRel_singleton_iff hgsh (pairValues y z)).mp ⟨j', sg, hsg, hyz⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨k, sf, hsf, hxy'⟩ := (jointRel_singleton_iff hfsh (pairValues x y)).mpr hxy
    obtain ⟨j, sg, hsg, hyz'⟩ := (jointRel_singleton_iff hgsh (pairValues y z)).mpr hyz
    obtain ⟨-, -, θf, -, -, houtf⟩ := id hxy'
    obtain ⟨-, -, θg, -, hing, -⟩ := id hyz'
    have hk : (f k).isSome = true := by rw [hsf]; rfl
    have hj : (g j).isSome = true := by rw [hsg]; rfl
    obtain ⟨o, v₀, v₂, hv₀, hv₂⟩ := composite_exists_occurrence hρ ha hfs hfne hb hgs hgne
      hcs hcov hk hj (y := y) (θf := θf) (θg := θg)
      (fun q t hq => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf q).symm.trans hq)
        exact houtf 0 (by decide) i t hi)
      (fun q u hq => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg q).symm.trans hq)
        exact hing i u hi)
    obtain ⟨k', j', sf', sg', v₀', v₂', hsf', hsg', hv₀', hv₂', -, hrel'⟩ := per o
    obtain ⟨hkk, hjj⟩ := composite_class_eq hρ ha hfs hfne hb hgs hgne (hcs o).2 hv₀' hv₂' hv₀ hv₂
    rw [hkk, hsf] at hsf'
    rw [hjj, hsg] at hsg'
    cases hsf'
    cases hsg'
    exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel' _).mpr ⟨y, hxy', hyz'⟩⟩

/-- **Against a split over the values of `2`, a variable output meets both guards** (support; ledger
S0.exec; `calEtaTwo_two_occurrences`, generalised from `η_2` to every ground split over `genValues 2`
and from the star `0` to any star `k` of the first factor): for an R_c-shaped first factor whose
star `k` has a variable as its output payload, every execution of its composite with such a split
has two distinct occurrences, both through the star `k`, one through each star of the split
(`composite_exists_occurrence`): their classes pass through different stars of the split, so they
are not one (`composite_class_eq`). -/
theorem groundSplitTwo_two_occurrences {u : Term signature → Term signature}
    (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A) (hb : κ b = some Fixtures.two)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} (hk : (f k).isSome = true)
    (hout : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∃ n, t = .var n)
    (hgs : RcShaped κ (arrowPlacement b c) (groundSplit (genValues Fixtures.two) u))
    {E : RawConstellation signature}
    {rep : E.Occurrence →
      LinkDiagram (compositeUnion b ρ₀ ρ₁ f (groundSplit (genValues Fixtures.two) u)) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f (groundSplit (genValues Fixtures.two) u))
      DualD, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o)) :
    ∃ (o₀ o₁ : E.Occurrence) (v₀ w₀ : Fin (rep o₀).graph.vertexCount)
      (v₁ w₁ : Fin (rep o₁).graph.vertexCount),
      (rep o₀).map.vertex v₀ = 4 * k ∧ (rep o₀).map.vertex w₀ = 2 * 0 + 1 ∧
      (rep o₁).map.vertex v₁ = 4 * k ∧ (rep o₁).map.vertex w₁ = 2 * 1 + 1 ∧ o₀ ≠ o₁ := by
  have hfne : ∃ k, (f k).isSome = true := ⟨k, hk⟩
  have hgne : ∃ j, (groundSplit (genValues Fixtures.two) u j).isSome = true := ⟨0, rfl⟩
  have hθf : ∀ y q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst (fun _ => y) t = y := fun y q t h => by
    obtain ⟨n, rfl⟩ := hout q t h
    rfl
  have hθg : ∀ j d, (genValues Fixtures.two)[j]? = some d → ∀ q u',
      (groundSplit (genValues Fixtures.two) u).rayRef j q =
        some (LocalisedStellar.siteRay true (rootSite 0) u') →
      Term.subst (fun z => .var z) u' = d := fun j d hd q u' h => by
    rw [Term.subst_var]
    have h' := eq_guard_of_rayRef_groundSplit h
    rw [hd] at h'
    exact (Option.some.inj h').symm
  obtain ⟨o₀, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hρ ha hf hfne hb hgs hgne hcs hcov
    (k := k) (j := 0) hk rfl (hθf (inlTerm unitTerm)) (hθg 0 _ rfl)
  obtain ⟨o₁, v₁, w₁, hv₁, hw₁⟩ := composite_exists_occurrence hρ ha hf hfne hb hgs hgne hcs hcov
    (k := k) (j := 1) hk rfl (hθf (inrTerm unitTerm)) (hθg 1 _ rfl)
  refine ⟨o₀, o₁, v₀, w₀, v₁, w₁, hv₀, hw₀, hv₁, hw₁, fun h => ?_⟩
  subst h
  exact absurd (composite_class_eq hρ ha hf hfne hb hgs hgne (hcs o₀).2 hv₀ hw₀ hv₁ hw₁).2
    (by decide)

end Composites

end TranscendentalSyntax.MLL.CaseTyped
