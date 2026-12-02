import Experiments.CaseTyped.AnchoredProbes
import Experiments.CaseTyped.CompositionCalibration

/-!
# R_c⁺: a calibration of context-relative admissibility (HD4a, HD4b, HD4d)

(Docstring to come.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Ground splits: the stars that admit an input, and splits that break -/

section GroundSplits

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {dom : List (Term signature)}
  {u : Term signature → Term signature}

/-- **`inl ⋆` and `inr ⋆` are distinct** (calibration). -/
theorem inl_unit_ne_inr_unit : inlTerm unitTerm ≠ inrTerm unitTerm :=
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)

/-- **A star of a ground split admits only instances of its guard** (calibration). -/
theorem exists_subst_of_admitsInput_groundSplit {S : SortSignature} {L : Location S}
    {z : Term signature} {k : Nat} (h : AdmitsInput S L (rootSite 0) (groundSplit dom u) z k) :
    ∃ c θ, dom[k]? = some c ∧ Term.subst θ c = z := by
  obtain ⟨s, Γ, p, π, hs, -, hp, θ, -, hθ⟩ := h
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  have hπ : π = c := by
    revert hp
    show (if p.val = 0 then _ else _) = _ → _
    split
    · intro e
      exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
  subst hπ
  exact ⟨π, θ, hc, hθ⟩

/-- **The stars of a ground split of closed guards that admit a value are its positions in the
list** (calibration). -/
theorem admitsInput_groundSplit_iff (ha : κ a = some A) (hb : κ b = some B)
    {Γ : Term signature → SortCtx genSignature}
    (hdom : ∀ c ∈ dom, IsValue genSignature A c ∧ InT genSignature (Γ c) B (u c))
    {z : Term signature} {k : Nat} :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) (groundSplit dom u) z k ↔
      dom[k]? = some z := by
  constructor
  · intro h
    obtain ⟨c, θ, hc, hθ⟩ := exists_subst_of_admitsInput_groundSplit h
    rw [← hθ, LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (hdom c (List.mem_of_getElem? hc)).1)]
    exact hc
  · intro hk
    have hz := hdom z (List.mem_of_getElem? hk)
    exact ⟨groundStar z (u z), Γ z, ⟨0, Nat.zero_lt_two⟩, z, groundSplit_eq_some.mpr ⟨z, hk, rfl⟩,
      rayTyped_groundStar ha hb hz.1 hz.2, rfl, instanceSet_self_of_value hz.1⟩

/-- **Two stars of a ground split whose guards unify break its splits** (calibration): both are
alternatives at the case-typed input. -/
theorem not_splitsWellShaped_groundSplit {S : SortSignature}
    {κ : Nat → Option (CaseSort S.Base)} {A : CaseSort S.Base} (ha : κ a = some A) {j j' : Nat}
    (hne : j ≠ j') {c c' : Term signature} (hj : dom[j]? = some c) (hj' : dom[j']? = some c')
    (hu : LocalisedStellar.Unifiable c c') :
    ¬ SplitsWellShaped (arrowLocation κ a b) (groundSplit dom u) := by
  intro h
  have hct : (arrowLocation κ a b).IsCaseTyped (rootSite 0) :=
    ⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hg : (groundSplit dom u).rayRef j 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) c) :=
    rayRef_groundSplit.mpr ⟨c, hj, .inl ⟨rfl, rfl⟩⟩
  have hg' : (groundSplit dom u).rayRef j' 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) c') :=
    rayRef_groundSplit.mpr ⟨c', hj', .inl ⟨rfl, rfl⟩⟩
  exact h.disjoint j j' (rootSite 0) ⟨hct, ⟨0, c, hg⟩, j', Ne.symm hne, ⟨0, c', hg'⟩⟩
    ⟨hct, ⟨0, c', hg'⟩, j, hne, ⟨0, c, hg⟩⟩ hne 0 0 c c' hg hg' hu

/-- **A ground split of values of `2` with the output `⋆` is typed and arrow-shaped at `2 → 1`**
(calibration): its guards are values, its outputs `⋆`. -/
theorem typed_groundSplit_two_one (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    {l : List (Term signature)}
    (hl : ∀ c ∈ l, c = inlTerm unitTerm ∨ c = inrTerm unitTerm) :
    Typed genSignature (arrowLocation κ a b) (groundSplit l fun _ => unitTerm) :=
  typed_groundSplit (Γ := fun _ _ => none) ha hb fun c hc =>
    ⟨by rcases hl c hc with rfl | rfl
        · exact .inl .unit
        · exact .inr .unit, .unit⟩

end GroundSplits

/-! ## HD4a: two ill-split members, `≃_c`, that differ in multiplicity -/

/-- **`M_b = {a → ⋆, b → ⋆, b → ⋆}` at `2 → 1`** (calibration; HD4a, 7327782545; HD3d's
intermediate, 7327598315): the ground split of `[inl ⋆, inr ⋆, inr ⋆]` with the output `⋆`, the
guard `b = inr ⋆` repeated. -/
def ctxRepeatB : RawConstellation signature :=
  groundSplit [inlTerm unitTerm, inrTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

/-- **`M_a = {a → ⋆, a → ⋆, b → ⋆}` at `2 → 1`** (calibration; HD4a): the guard `a = inl ⋆`
repeated. -/
def ctxRepeatA : RawConstellation signature :=
  groundSplit [inlTerm unitTerm, inlTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

section Repeat

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **Neither `M_b` nor `M_a` has well-shaped splits** (calibration; HD4a): two of its stars are
alternatives at the input with one guard. -/
theorem ctxRepeat_not_splitsWellShaped (ha : κ a = some Fixtures.two) :
    ¬ SplitsWellShaped (arrowLocation κ a b) ctxRepeatB ∧
      ¬ SplitsWellShaped (arrowLocation κ a b) ctxRepeatA :=
  ⟨not_splitsWellShaped_groundSplit ha (j := 1) (j' := 2) (c := inrTerm unitTerm)
      (c' := inrTerm unitTerm) (by decide) rfl rfl ⟨fun z => .var z, fun z => .var z, rfl⟩,
    not_splitsWellShaped_groundSplit ha (j := 0) (j' := 1) (c := inlTerm unitTerm)
      (c' := inlTerm unitTerm) (by decide) rfl rfl ⟨fun z => .var z, fun z => .var z, rfl⟩⟩

/-- **`M_b` and `M_a` fail every test, so they are `≃_c`** (calibration; HD4a: "Both are EquivC at
the original location (both fail every test)"), by the no-go (`not_psh_of_not_splitsWellShaped`,
`equivC_of_not_splitsWellShaped`). -/
theorem ctxRepeat_equivC (ha : κ a = some Fixtures.two) :
    (∀ T, ¬ PSh (arrowLocation κ a b) ctxRepeatB T) ∧
      (∀ T, ¬ PSh (arrowLocation κ a b) ctxRepeatA T) ∧
      EquivC (arrowLocation κ a b) ctxRepeatB ctxRepeatA :=
  let ⟨hB, hA⟩ := ctxRepeat_not_splitsWellShaped (b := b) ha
  ⟨fun _ => not_psh_of_not_splitsWellShaped hB, fun _ => not_psh_of_not_splitsWellShaped hA,
    equivC_of_not_splitsWellShaped hB hA⟩

/-- **The stars of `M_b` and `M_a` that admit each value of `2`** (calibration; HD4a: "their
behavior at a differs in multiplicity"): at `a = inl ⋆`, star `0` of `M_b` and no other, and the
two stars `0` and `1` of `M_a` and no other; at `b = inr ⋆`, the two stars `1` and `2` of `M_b`,
and star `2` of `M_a` alone. -/
theorem ctxRepeat_admits (ha : κ a = some Fixtures.two) (hb : κ b = some .one) (k : Nat) :
    (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxRepeatB (inlTerm unitTerm) k ↔
        k = 0) ∧
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxRepeatA (inlTerm unitTerm) k ↔
        k = 0 ∨ k = 1) ∧
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxRepeatB (inrTerm unitTerm) k ↔
        k = 1 ∨ k = 2) ∧
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxRepeatA (inrTerm unitTerm) k ↔
        k = 2) := by
  have hdom : ∀ {l : List (Term signature)},
      (∀ c ∈ l, c = inlTerm unitTerm ∨ c = inrTerm unitTerm) → ∀ c ∈ l,
        IsValue genSignature Fixtures.two c ∧
          InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) c) .one
            unitTerm := fun hl c hc =>
    ⟨by rcases hl c hc with rfl | rfl
        · exact .inl .unit
        · exact .inr .unit, .unit⟩
  have hB := hdom (l := [inlTerm unitTerm, inrTerm unitTerm, inrTerm unitTerm]) (by simp)
  have hA := hdom (l := [inlTerm unitTerm, inlTerm unitTerm, inrTerm unitTerm]) (by simp)
  have hne := inl_unit_ne_inr_unit
  unfold ctxRepeatB ctxRepeatA
  rw [admitsInput_groundSplit_iff ha hb hB, admitsInput_groundSplit_iff ha hb hA,
    admitsInput_groundSplit_iff ha hb hB, admitsInput_groundSplit_iff ha hb hA]
  match k with
  | 0 => simp [hne]
  | 1 => simp [hne, Ne.symm hne]
  | 2 => simp [Ne.symm hne]
  | k + 3 => simp

/-- **The anchored classes of `M_b` and `M_a` at each value of `2`** (calibration; HD4a with HD4b's
count, `anchoredInputProbe_count`): one and two at `a`, two and one at `b`. So the number of
anchored classes at `a`, an interaction count, separates `M_b` from `M_a`, which are `≃_c`
(`ctxRepeat_equivC`): it does not descend to the raw `≃_c` quotient. -/
theorem ctxRepeat_anchoredCounts (ha : κ a = some Fixtures.two) (hb : κ b = some .one) (n : Nat) :
    (AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxRepeatB (inlTerm unitTerm) n ↔
        n = 1) ∧
      (AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxRepeatA (inlTerm unitTerm) n ↔
        n = 2) ∧
      (AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxRepeatB (inrTerm unitTerm) n ↔
        n = 2) ∧
      (AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxRepeatA (inrTerm unitTerm) n ↔
        n = 1) := by
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) Fixtures.two :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hTB : Typed genSignature (arrowLocation κ a b) ctxRepeatB :=
    typed_groundSplit_two_one ha hb (by simp)
  have hTA : Typed genSignature (arrowLocation κ a b) ctxRepeatA :=
    typed_groundSplit_two_one ha hb (by simp)
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hvb : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hMB : ArrowShape (rootSite 0) (rootSite 1) ctxRepeatB := arrowShape_groundSplit
  have hMA : ArrowShape (rootSite 0) (rootSite 1) ctxRepeatA := arrowShape_groundSplit
  refine ⟨anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one hi hMB hTB hva (ks := [0])
      (by decide) (fun k => ?_) n,
    anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one hi hMA hTA hva (ks := [0, 1])
      (by decide) (fun k => ?_) n,
    anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one hi hMB hTB hvb (ks := [1, 2])
      (by decide) (fun k => ?_) n,
    anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one hi hMA hTA hvb (ks := [2])
      (by decide) (fun k => ?_) n⟩
  · rw [(ctxRepeat_admits ha hb k).1]
    simp
  · rw [(ctxRepeat_admits ha hb k).2.1]
    simp
  · rw [(ctxRepeat_admits ha hb k).2.2.1]
    simp
  · rw [(ctxRepeat_admits ha hb k).2.2.2]
    simp

/-- **HD4a's remark on `M_b` and `M_a`: one trace shadow at each value** (calibration; HD4a:
"duplicate matches can collapse into one shadow class"; `shadowClassCount_probe_one`): against the
point at `a` and at `b`, the correct saturated diagrams of each form one shadow class, though their
diagram classes number one or two (`ctxRepeat_anchoredCounts`). So keeping shadow labels and
dropping `H3c` would not tell `M_b` from `M_a` at a point. -/
theorem ctxRepeat_oneShadow (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    ShadowClassCount (arrowLocation κ a b) ctxRepeatB (point (rootSite 0) (inlTerm unitTerm)) 1 ∧
      ShadowClassCount (arrowLocation κ a b) ctxRepeatA (point (rootSite 0) (inlTerm unitTerm)) 1 ∧
      ShadowClassCount (arrowLocation κ a b) ctxRepeatB (point (rootSite 0) (inrTerm unitTerm)) 1 ∧
      ShadowClassCount (arrowLocation κ a b) ctxRepeatA (point (rootSite 0) (inrTerm unitTerm)) 1 := by
  have hcti : (arrowLocation κ a b).IsCaseTyped (rootSite 0) :=
    ⟨Fixtures.two, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hTB : Typed genSignature (arrowLocation κ a b) ctxRepeatB :=
    typed_groundSplit_two_one ha hb (by simp)
  have hTA : Typed genSignature (arrowLocation κ a b) ctxRepeatA :=
    typed_groundSplit_two_one ha hb (by simp)
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hvb : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hMB : ArrowShape (rootSite 0) (rootSite 1) ctxRepeatB := arrowShape_groundSplit
  have hMA : ArrowShape (rootSite 0) (rootSite 1) ctxRepeatA := arrowShape_groundSplit
  exact ⟨shadowClassCount_probe_one rootSite_zero_ne_one hcti hMB hTB (InTWith.plainTerm hva)
      (ground_of_isValue hva) ((ctxRepeat_admits ha hb 0).1.mpr rfl),
    shadowClassCount_probe_one rootSite_zero_ne_one hcti hMA hTA (InTWith.plainTerm hva)
      (ground_of_isValue hva) ((ctxRepeat_admits ha hb 0).2.1.mpr (.inl rfl)),
    shadowClassCount_probe_one rootSite_zero_ne_one hcti hMB hTB (InTWith.plainTerm hvb)
      (ground_of_isValue hvb) ((ctxRepeat_admits ha hb 1).2.2.1.mpr (.inl rfl)),
    shadowClassCount_probe_one rootSite_zero_ne_one hcti hMA hTA (InTWith.plainTerm hvb)
      (ground_of_isValue hvb) ((ctxRepeat_admits ha hb 2).2.2.2.mpr rfl)⟩

end Repeat

/-! ## HD4b: branch existence, branch uniqueness and output functionality are different -/

/-- **`[+i(b), −o(⋆)]` twice, at `2 → 1`** (calibration; HD4b, 7327782545: "two duplicate closed
stars give two input matches but one output value"): the ground split of `[inr ⋆, inr ⋆]` with the
output `⋆`. -/
def ctxTwiceB : RawConstellation signature :=
  groundSplit [inrTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

section Branches

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **The fresh output of sort `2`: one star admits `⋆`, and it has two output values**
(calibration; HD4b: "a single fresh output variable of sort 2 gives one input-matching branch but
two output values"): `[+i(x), −o(y)]` at `1 → 2` (`calFreshOutput`). Its one star admits `⋆` and
no other does, so it has exactly one anchored class there (`anchoredInputProbe_count`); its
relation sends `⋆` to `inl ⋆` and to `inr ⋆`. So a branch exists and is unique, and the output is
not functional. -/
theorem calFreshOutput_branches (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    (∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput unitTerm k ↔
        k = 0) ∧
      (∀ n, AnchoredClassCount (arrowLocation κ a b) (rootSite 0) calFreshOutput unitTerm n ↔
        n = 1) ∧
      ∀ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput
        unitTerm y ↔ y = inlTerm unitTerm ∨ y = inrTerm unitTerm := by
  have hzero : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
      unitTerm k → k = 0 := fun k h => by
    obtain ⟨c, -, hc, -⟩ := exists_subst_of_admitsInput_groundSplit (dom := [X])
      (u := fun _ => Fixtures.varY) h
    match k, hc with
    | 0, _ => rfl
    | k + 1, hc => simp at hc
  have hadm : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
      unitTerm k ↔ k = 0 := fun k => by
    refine ⟨hzero k, ?_⟩
    rintro rfl
    obtain ⟨k', hk'⟩ := exists_admitsInput_of_arrowRel
      ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, .inl .unit⟩)
    obtain rfl := hzero k' hk'
    exact hk'
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) .one :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hM : ArrowShape (rootSite 0) (rootSite 1) calFreshOutput := arrowShape_groundSplit
  refine ⟨hadm, fun n => anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one hi hM
    (calFreshOutput_rcShaped ha hb).typed .unit (ks := [0]) (by decide)
    (fun k => by rw [hadm k, List.mem_singleton]) n, fun y => ?_⟩
  have hy : IsValue genSignature Fixtures.two y ↔ y = inlTerm unitTerm ∨ y = inrTerm unitTerm := by
    rw [← mem_genValues_iff, genValues_two]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [calFreshOutput_arrowRel ha hb]
  exact ⟨fun h => hy.mp h.2, fun h => ⟨.unit, hy.mpr h⟩⟩

/-- **Two duplicate closed stars: two stars admit `b`, and they have one output value**
(calibration; HD4b): `[+i(b), −o(⋆)]` twice at `2 → 1` (`ctxTwiceB`). Its two stars admit
`inr ⋆` and no other does, so it has exactly two anchored classes there
(`anchoredInputProbe_count`); its relation sends `inr ⋆` to `⋆` alone. So a branch exists and is
not unique, and the output is functional. -/
theorem ctxTwiceB_branches (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    (∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxTwiceB (inrTerm unitTerm)
        k ↔ k = 0 ∨ k = 1) ∧
      (∀ n, AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxTwiceB (inrTerm unitTerm) n ↔
        n = 2) ∧
      ∀ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxTwiceB
        (inrTerm unitTerm) y ↔ y = unitTerm := by
  have hdom : ∀ c ∈ [inrTerm unitTerm, inrTerm unitTerm], IsValue genSignature Fixtures.two c ∧
      InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) c) .one
        unitTerm := fun c hc => by
    have hc' : c = inrTerm unitTerm := by simpa using hc
    subst hc'
    exact ⟨.inr .unit, .unit⟩
  have hadm : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxTwiceB
      (inrTerm unitTerm) k ↔ k = 0 ∨ k = 1 := fun k => by
    unfold ctxTwiceB
    rw [admitsInput_groundSplit_iff ha hb hdom]
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) Fixtures.two :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hM : ArrowShape (rootSite 0) (rootSite 1) ctxTwiceB := arrowShape_groundSplit
  have hMT : Typed genSignature (arrowLocation κ a b) ctxTwiceB :=
    typed_groundSplit_two_one ha hb (by simp)
  refine ⟨hadm, fun n => anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one hi hM hMT
    (.inr .unit) (ks := [0, 1]) (by decide) (fun k => by rw [hadm k]; simp) n, fun y => ?_⟩
  unfold ctxTwiceB
  rw [arrowRel_groundSplit_iff ha hb hdom, instanceSet_value_iff (τ := .one) .unit]
  simp

end Branches

end TranscendentalSyntax.MLL.CaseTyped
