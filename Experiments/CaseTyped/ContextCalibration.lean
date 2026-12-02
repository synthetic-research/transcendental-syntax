import Experiments.CaseTyped.AnchoredProbes
import Experiments.CaseTyped.CompositionCalibration

/-!
# R_c⁺: a calibration of context-relative admissibility (HD4a, HD4b, HD4d)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of `CaseTyped.AnchoredProbes`:
the fixtures of the H-track's HD4 record (issuecomment-7327782545) for HD4a, HD4b and HD4d, each
checked against the actual definitions, every claim quantified over every diagram, and each
existence claim stated apart, so that nothing holds by vacuity.

**What it proves.**
- *HD4a: restricting the existing tests cannot express context-relative admissibility*
  (`ctxRepeat_not_splitsWellShaped`, `ctxRepeat_equivC`, `ctxRepeat_admits`,
  `ctxRepeat_anchoredCounts`, `ctxRepeat_oneShadow`). `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`,
  HD3d's intermediate, issuecomment-7327598315) and `M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`), at
  `2 → 1`, ground splits with a repeated guard: neither has well-shaped splits, so each fails every
  test and they are `≃_c`. Yet at `a = inl ⋆` star `0` of `M_b` alone admits the input, and stars
  `0` and `1` of `M_a`; at `b = inr ⋆`, stars `1` and `2` of `M_b`, and star `2` of `M_a` alone. So
  their anchored classes number one and two at `a`, two and one at `b`, while against each point
  each has one trace shadow class.
- *HD4b: branch existence, branch uniqueness and output functionality come apart*
  (`calFreshOutput_branches`, `ctxTwiceB_branches`, `ctxBranches_graphCounts`). The fresh output
  `[+i(x), −o(y)]` at `1 → 2` (`calFreshOutput`) has one star that admits `⋆`, one anchored class,
  and two output values; `[+i(b), −o(⋆)]` twice at `2 → 1` (`ctxTwiceB`) has two stars that admit
  `b`, two anchored classes, and one output value. Through graph probes (`ctxBranches_graphCounts`):
  the fresh output has one anchored path at each of its two output values, the duplicates two at
  their one.
- *HD4d: two live stars whose guards overlap where the context never reaches* (`ctxOverlap_typed`,
  `ctxOverlap_guards_unify`, `not_rcShaped_ctxOverlap`, `ctxOverlap_common_iff`,
  `ctxAntiDiag_arrowRel`, `ctxAntiDiag_caseArrow`, `ctxAntiDiag_values_not_instanceSet`,
  `ctxOverlap_live`). `M = {[+i(pair(a, v)), −o(⋆)], [+i(pair(u, a)), −o(⋆)]}` at `2 × 2 → 1`
  (`ctxOverlap`) is typed, with the arrow shape star by star, but its guards unify, their common
  instances being exactly `(a, a)`; so it is neither R_c-shaped nor a member. The anti-diagonal
  `p : 2 → 2 × 2` (`ctxAntiDiag`), `a ↦ (a, b)` and `b ↦ (b, a)`, is a case-defined arrow, and its
  values are the instance set of no term. At each value of `p` exactly one star of `M` admits the
  input, each star of `M` admits a value of `p`, and `(a, a)` is none. A sub-constellation of `M`
  that still meets every value of `p` keeps both stars, so its splits are not well-shaped, and each
  one-star sub-constellation misses a value of `p`: deleting stars cannot repair `M`.

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4a, l. 7: "In HD3's
  intermediate M={a→*, b→*, b→*}, even T=[−i(a)] fails … Furthermore M'={a→*, a→*, b→*} is also
  globally ill-split. Both are EquivC at the original location (both fail every test), but their
  behavior at a differs in multiplicity. Thus a context-relative validity notion distinguishing
  them cannot descend to the unrestricted raw EquivC quotient". HD4b, l. 15: "a single fresh output
  variable of sort 2 gives one input-matching branch but two output values; two duplicate closed
  stars give two input matches but one output value". HD4d, l. 27: "A=2×2, M with guards (a,v) and
  (u,a), each with unit output. Let p:2→A send a↦(a,b), b↦(b,a) (the existing anti-diagonal
  function). Both branches are live; each reachable point matches exactly one, yet the guards
  overlap at (a,a), which is unreachable. Deleting unreachable stars leaves M ill-shaped … This
  example also shows reachability need not be a single generated term pattern, by #495's
  anti-diagonal theorem".
- The HD3 record, issuecomment-7327598315, HD3d (`h`'s right-associated intermediate, the shape of
  `M_b`).

**What is not claimed.** Anything about the composites of `p` then `M`, which need the per-star
generalisation of `CaseTyped.Composition`, a later step; HD4c's `ContextOK`, HD4e's specialization
and HD4f's comparison with labelled bundles; that the anchored counts are verdicts of tests. No
Gate 0 definition is changed.

**Choices made here.**
- *The constellations* are written with `CaseTyped.Realisation`'s `groundSplit`; `u` and `v` in
  HD4d are each the variable `0` of its star, of sort `2` (`ctxOverlapCtx`). The fresh output is
  `CaseTyped.CompositionCalibration`'s `calFreshOutput`, which this module imports, as its brief
  allows.
- *The anti-diagonal's outputs* are `pair(c, ctxOtherTwo c)`, with `ctxOtherTwo` the other value of
  `2`, read off the encoded head (`ctxOtherTwo_inl`, `ctxOtherTwo_inr`): terms have no decidable
  equality to define the output by cases on the guard. It is not #495's
  `Fixtures.fixtureAntiDiagonal`, the set of its values, which is cited only for the instance set.
- *Stars are counted* as `calIdEtaTwo_two_pairs` counts occurrences, by their distinct indices and
  no other, and diagram classes by `AnchoredClassCount`, never by shadows.
- *A sub-constellation* of `M` is a constellation `N` with `N k = M k` or `N k = none` at each
  `k`, as a branch keeps its stars (`IsBranch`).

**Choice.** One theorem uses `Classical.choice`: `ctxAntiDiag_caseArrow`, through IC6's membership
(`arrowSequent_iff_exhaustiveAt`). The relation of `p` (`ctxAntiDiag_arrowRel`), and every other
declaration here, `ctxOverlap_live` and `ctxAntiDiag_values_not_instanceSet` included, use none.

**Ledger** (plan §4). Scope: base. Calibration: the constellations and the theorems, under G1.eqc
for HD4a and G1.rel for HD4b and HD4d, with the HD4 record. Support: the lemmas on ground splits and
on the stars of `M`. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.AnchoredProbes`, for the anchored probes (`AdmitsInput`,
`AnchoredClassCount`, `anchoredInputProbe_count`, `shadowClassCount_probe_one`,
`exists_admitsInput_of_arrowRel`, `exhaustiveAt_iff_admitsInput`, the no-go);
`CaseTyped.CompositionCalibration`, for `calFreshOutput` with its typing and relation, and
`genValues_two`. Through them `CaseTyped.Members` (D1-a, `rcShaped_of_arrowSequent`),
`CaseTyped.DeterminacyCriterion` (`arrowSequent_iff_exhaustiveAt`), `CaseTyped.Realisation`
(`groundSplit` and its lemmas, `Fixtures.fixtureAntiDiagonal_holds`) and
`CaseTyped.PointBiorthogonals` (`genValues`, `instanceSet_value_iff`, `pairTerm_inj`). It is a
calibration module: the brief of this step allows it to import `CaseTyped.CompositionCalibration`,
as `CaseTyped.ErasureCalibration` imports `CaseTyped.TreeCalibration`; it imports no other
calibration module, and no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Ground splits: the stars that admit an input, and splits that break -/

section GroundSplits

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {dom : List (Term signature)}
  {u : Term signature → Term signature}

/-- **`inl ⋆` and `inr ⋆` are distinct** (support; ledger L.encoding). -/
theorem inl_unit_ne_inr_unit : inlTerm unitTerm ≠ inrTerm unitTerm :=
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)

/-- **A star of a ground split admits only instances of its guard** (support; ledger S0.sequent).
-/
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
list** (support; ledger S0.sequent). -/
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

/-- **Two stars of a ground split whose guards unify break its splits** (support; ledger S0.H3c):
both are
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

/-- **A ground split of values of `2` with the output `⋆` is typed at `2 → 1`** (support; ledger
S0.universe): its guards are values, its outputs `⋆`. -/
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

/-- **`M_b = {a → ⋆, b → ⋆, b → ⋆}` at `2 → 1`** (calibration; ledger G1.eqc; HD4a, 7327782545;
HD3d's intermediate, 7327598315): the ground split of `[inl ⋆, inr ⋆, inr ⋆]` with the output `⋆`,
the guard `b = inr ⋆` repeated. -/
def ctxRepeatB : RawConstellation signature :=
  groundSplit [inlTerm unitTerm, inrTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

/-- **`M_a = {a → ⋆, a → ⋆, b → ⋆}` at `2 → 1`** (calibration; ledger G1.eqc; HD4a): the guard
`a = inl ⋆` repeated. -/
def ctxRepeatA : RawConstellation signature :=
  groundSplit [inlTerm unitTerm, inlTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

section Repeat

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **Neither `M_b` nor `M_a` has well-shaped splits** (calibration; ledger G1.eqc; HD4a): two of
its stars are
alternatives at the input with one guard. -/
theorem ctxRepeat_not_splitsWellShaped (ha : κ a = some Fixtures.two) :
    ¬ SplitsWellShaped (arrowLocation κ a b) ctxRepeatB ∧
      ¬ SplitsWellShaped (arrowLocation κ a b) ctxRepeatA :=
  ⟨not_splitsWellShaped_groundSplit ha (j := 1) (j' := 2) (c := inrTerm unitTerm)
      (c' := inrTerm unitTerm) (by decide) rfl rfl ⟨fun z => .var z, fun z => .var z, rfl⟩,
    not_splitsWellShaped_groundSplit ha (j := 0) (j' := 1) (c := inlTerm unitTerm)
      (c' := inlTerm unitTerm) (by decide) rfl rfl ⟨fun z => .var z, fun z => .var z, rfl⟩⟩

/-- **`M_b` and `M_a` fail every test, so they are `≃_c`** (calibration; ledger G1.eqc; HD4a: "Both
are EquivC at
the original location (both fail every test)"), by the no-go (`not_psh_of_not_splitsWellShaped`,
`equivC_of_not_splitsWellShaped`). -/
theorem ctxRepeat_equivC (ha : κ a = some Fixtures.two) :
    (∀ T, ¬ PSh (arrowLocation κ a b) ctxRepeatB T) ∧
      (∀ T, ¬ PSh (arrowLocation κ a b) ctxRepeatA T) ∧
      EquivC (arrowLocation κ a b) ctxRepeatB ctxRepeatA :=
  let ⟨hB, hA⟩ := ctxRepeat_not_splitsWellShaped (b := b) ha
  ⟨fun _ => not_psh_of_not_splitsWellShaped hB, fun _ => not_psh_of_not_splitsWellShaped hA,
    equivC_of_not_splitsWellShaped hB hA⟩

/-- **The stars of `M_b` and `M_a` that admit each value of `2`** (calibration; ledger G1.eqc;
HD4a: "their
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

/-- **The anchored classes of `M_b` and `M_a` at each value of `2`** (calibration; ledger G1.eqc;
HD4a with HD4b's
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

/-- **HD4a's remark on `M_b` and `M_a`: one trace shadow at each value** (calibration; ledger
G1.eqc; HD4a:
"duplicate matches can collapse into one shadow class"; `shadowClassCount_probe_one`): against the
point at `a` and at `b`, the correct saturated diagrams of each form one shadow class, though their
diagram classes number one or two (`ctxRepeat_anchoredCounts`). So keeping shadow labels and
dropping `H3c` would not tell `M_b` from `M_a` at a point. -/
theorem ctxRepeat_oneShadow (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    ShadowClassCount (arrowLocation κ a b) ctxRepeatB (point (rootSite 0) (inlTerm unitTerm)) 1 ∧
      ShadowClassCount (arrowLocation κ a b) ctxRepeatA (point (rootSite 0) (inlTerm unitTerm)) 1 ∧
      ShadowClassCount (arrowLocation κ a b) ctxRepeatB (point (rootSite 0) (inrTerm unitTerm)) 1 ∧
      ShadowClassCount (arrowLocation κ a b) ctxRepeatA (point (rootSite 0) (inrTerm unitTerm))
        1 := by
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

/-- **`[+i(b), −o(⋆)]` twice, at `2 → 1`** (calibration; ledger G1.rel; HD4b, 7327782545: "two
duplicate closed
stars give two input matches but one output value"): the ground split of `[inr ⋆, inr ⋆]` with the
output `⋆`. -/
def ctxTwiceB : RawConstellation signature :=
  groundSplit [inrTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

section Branches

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **The fresh output of sort `2`: one star admits `⋆`, and it has two output values**
(calibration; ledger G1.rel; HD4b: "a single fresh output variable of sort 2 gives one
input-matching branch but two output values"): `[+i(x), −o(y)]` at `1 → 2` (`calFreshOutput`). Its
one star admits `⋆` and no other does, so it has exactly one anchored class there
(`anchoredInputProbe_count`); its relation sends `⋆` to `inl ⋆` and to `inr ⋆`. So a branch exists
and is unique, and the output is not functional. -/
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
(calibration; ledger G1.rel; HD4b): `[+i(b), −o(⋆)]` twice at `2 → 1` (`ctxTwiceB`). Its two
stars admit `inr ⋆` and no other does, so it has exactly two anchored classes there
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

/-- **A closed ground star realises its guard and its output** (support; ledger S0.sequent): with
the empty sort context, under any substitution. -/
theorem starJointRel_groundStar_closed {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (hb : κ b = some B) {c v : Term signature} (hc : IsValue genSignature A c)
    (hv : IsValue genSignature B v) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar c v)
      (pairValues c v) := by
  refine ⟨fun _ => none, rayTyped_groundStar ha hb hc (isValue_iff_inT_none.mp hv),
    fun z => .var z, ?_, fun j π hj => ?_, fun n hn j t hj => ?_⟩
  · intro z s' hz
    cases hz
  · revert hj
    show (if j.val = 0 then _ else _) = _ → _
    split
    · intro e
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
      exact Term.subst_var _
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
  · obtain rfl : n = 0 := by simp only [List.length_singleton] at hn; omega
    revert hj
    show (if j.val = 0 then _ else _) = _ → _
    split
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · intro e
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
      exact Term.subst_var _

/-- **The two fixtures through graph probes** (calibration; ledger G1.rel; HD4b, l. 13, `G_M(x, y)`,
with `anchoredGraphProbe_count`): the fresh output `[+i(x), −o(y)]` at `1 → 2` has one anchored
path at `(⋆, inl ⋆)` and one at `(⋆, inr ⋆)`, its one star realising both pairs; the duplicates
`[+i(b), −o(⋆)]` twice at `2 → 1` have two at `(inr ⋆, ⋆)`, one through each star. So the graph
probes count the stars that realise a pair: one at each of two output values, and two at one. -/
theorem ctxBranches_graphCounts {c d : Nat} (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some Fixtures.two) (hd : κ d = some .one) (n : Nat) :
    (GraphAnchoredClassCount (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput
        unitTerm (inlTerm unitTerm) n ↔ n = 1) ∧
      (GraphAnchoredClassCount (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput
        unitTerm (inrTerm unitTerm) n ↔ n = 1) ∧
      (GraphAnchoredClassCount (arrowLocation κ c d) (rootSite 0) (rootSite 1) ctxTwiceB
        (inrTerm unitTerm) unitTerm n ↔ n = 2) := by
  have hiF : (arrowLocation κ a b).CaseTypedAt (rootSite 0) .one :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hoF : (arrowLocation κ a b).CaseTypedAt (rootSite 1) Fixtures.two :=
    ⟨arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hb⟩
  have hiT : (arrowLocation κ c d).CaseTypedAt (rootSite 0) Fixtures.two :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans hc⟩
  have hoT : (arrowLocation κ c d).CaseTypedAt (rootSite 1) .one :=
    ⟨arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hd⟩
  have hMF : ArrowShape (rootSite 0) (rootSite 1) calFreshOutput := arrowShape_groundSplit
  have hMT : ArrowShape (rootSite 0) (rootSite 1) ctxTwiceB := arrowShape_groundSplit
  have hTT : Typed genSignature (arrowLocation κ c d) ctxTwiceB :=
    typed_groundSplit_two_one hc hd (by simp)
  -- the fresh output: its one star realises `(⋆, y)` at every value `y` of `2`
  have hfresh : ∀ {y : Term signature}, IsValue genSignature Fixtures.two y → ∀ k,
      k ∈ [0] ↔ ∃ s, calFreshOutput k = some s ∧ StarJointRel genSignature
        (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues unitTerm y) := by
    intro y hy k
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      obtain ⟨k', s, hs, hsj⟩ := (jointRel_singleton_iff hMF (pairValues unitTerm y)).mpr
        ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, hy⟩)
      have hk' : k' < 1 := (occurs_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mp
        (by
          unfold Occurs
          rw [show groundSplit [X] (fun _ => Fixtures.varY) k' = some s from hs]
          rfl)
      obtain rfl : k' = 0 := by omega
      exact ⟨s, hs, hsj⟩
    · rintro ⟨s, hs, -⟩
      have hk : k < 1 := (occurs_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mp
        (by
          unfold Occurs
          rw [show groundSplit [X] (fun _ => Fixtures.varY) k = some s from hs]
          rfl)
      omega
  -- the duplicates: each star realises `(inr ⋆, ⋆)`
  have htwice : ∀ k, k ∈ [0, 1] ↔ ∃ s, ctxTwiceB k = some s ∧ StarJointRel genSignature
      (arrowLocation κ c d) (rootSite 0) [rootSite 1] s
        (pairValues (inrTerm unitTerm) unitTerm) := by
    intro k
    constructor
    · intro hk
      have hk' : k = 0 ∨ k = 1 := by simpa using hk
      have hsj := starJointRel_groundStar_closed hc hd (c := inrTerm unitTerm) (v := unitTerm)
        (.inr .unit) .unit
      rcases hk' with rfl | rfl
      · exact ⟨_, rfl, hsj⟩
      · exact ⟨_, rfl, hsj⟩
    · rintro ⟨s, hs, -⟩
      have hk : k < 2 := (occurs_groundSplit
        (dom := [inrTerm unitTerm, inrTerm unitTerm]) (u := fun _ => unitTerm)).mp
          (by unfold Occurs; rw [show groundSplit _ _ k = some s from hs]; rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  exact ⟨anchoredGraphProbe_count SortOracle.gen rootSite_zero_ne_one hiF hoF hMF
      (calFreshOutput_rcShaped ha hb).typed .unit (.inl .unit) (ks := [0]) (by decide)
      (hfresh (.inl .unit)) n,
    anchoredGraphProbe_count SortOracle.gen rootSite_zero_ne_one hiF hoF hMF
      (calFreshOutput_rcShaped ha hb).typed .unit (.inr .unit) (ks := [0]) (by decide)
      (hfresh (.inr .unit)) n,
    anchoredGraphProbe_count SortOracle.gen rootSite_zero_ne_one hiT hoT hMT hTT (.inr .unit) .unit
      (ks := [0, 1]) (by decide) htwice n⟩

end Branches

/-! ## HD4d: two live stars whose guards overlap where the context never reaches -/

/-- **`M = {[+i(pair(a, v)), −o(⋆)], [+i(pair(u, a)), −o(⋆)]}` at `2 × 2 → 1`** (calibration; ledger
G1.rel; HD4d, 7327782545: "A=2×2, M with guards (a,v) and (u,a), each with unit output"): the ground
split of the two guards, `u` and `v` the variable `0` of their star, of sort `2`. -/
def ctxOverlap : RawConstellation signature :=
  groundSplit [pairTerm (inlTerm unitTerm) (.var 0), pairTerm (.var 0) (inlTerm unitTerm)]
    fun _ => unitTerm

/-- **The sort context of either star of `ctxOverlap`** (calibration; ledger G1.rel): its variable
`0` of sort
`2`. -/
def ctxOverlapCtx : SortCtx genSignature := fun y => if y = 0 then some Fixtures.two else none

/-- **The other value of `2`** (calibration; ledger G1.rel): `inr ⋆` for `inl ⋆` and `inl ⋆`
otherwise, read off
the encoded head symbol; only its values at `inl ⋆` and `inr ⋆` are used
(`ctxOtherTwo_inl`, `ctxOtherTwo_inr`). -/
def ctxOtherTwo : Term signature → Term signature
  | .app (.plain f) _ => if f = GenCtor.inl.symbol then inrTerm unitTerm else inlTerm unitTerm
  | _ => inlTerm unitTerm

/-- **The other value of `inl ⋆` is `inr ⋆`** (support; ledger L.encoding). -/
theorem ctxOtherTwo_inl : ctxOtherTwo (inlTerm unitTerm) = inrTerm unitTerm := rfl

/-- **The other value of `inr ⋆` is `inl ⋆`** (support; ledger L.encoding). -/
theorem ctxOtherTwo_inr : ctxOtherTwo (inrTerm unitTerm) = inlTerm unitTerm := rfl

/-- **`p : 2 → 2 × 2`, the anti-diagonal function** (calibration; ledger G1.rel; HD4d: "p:2→A send
a↦(a,b), b↦(b,a)"): the ground split `[+i(a), −o(pair(a, b))] ⊎ [+i(b), −o(pair(b, a))]` over
`genValues 2`. Not #495's anti-diagonal fixture (`Fixtures.fixtureAntiDiagonal`), the set of its
values, which no term has as its instance set (`ctxAntiDiag_values_not_instanceSet`). -/
def ctxAntiDiag : RawConstellation signature :=
  groundSplit (genValues Fixtures.two) fun c => pairTerm c (ctxOtherTwo c)

section Overlap

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **A guard of `M`, instantiated** (support; ledger S0.pres): `pair(a, v)` goes to `pair(a, θ 0)`
and `pair(u, a)` to `pair(θ 0, a)`. -/
theorem subst_pairTerm_inl_var (θ : Nat → Term signature) :
    Term.subst θ (pairTerm (inlTerm unitTerm) (.var 0)) = pairTerm (inlTerm unitTerm) (θ 0) ∧
      Term.subst θ (pairTerm (.var 0) (inlTerm unitTerm)) = pairTerm (θ 0) (inlTerm unitTerm) := by
  have hg := LocalisedStellar.subst_eq_self_of_ground
    (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)) θ
  rw [subst_pairTerm, subst_pairTerm, hg]
  exact ⟨rfl, rfl⟩

/-- **The stars of `M` are typed** at `2 × 2 → 1`, under `ctxOverlapCtx` (support; ledger
S0.universe; HD4d: "M is
typed"). -/
theorem ctxOverlap_rayTyped (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one)
    {c : Term signature} (hc : c ∈ [pairTerm (inlTerm unitTerm) (.var 0),
      pairTerm (.var 0) (inlTerm unitTerm)]) (j : Fin (groundStar c unitTerm).1) :
    RayTyped genSignature (arrowLocation κ a b) ctxOverlapCtx ((groundStar c unitTerm).2 j) := by
  have hv : InTWith genSignature (Z2Var genSignature ctxOverlapCtx) Fixtures.two (.var 0) :=
    .var ⟨rfl, sortInhabited_gen _⟩
  have hct : InT genSignature ctxOverlapCtx Fixtures.twoTwo c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .pair (.inl .unit) hv
    · exact .pair hv (.inl .unit)
  show RayTyped genSignature _ ctxOverlapCtx (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, c, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨Fixtures.twoTwo, arrowLocation_sortAt_input.trans ha, hct⟩⟩
  · exact .inl ⟨false, rootSite 1, unitTerm, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨.one, arrowLocation_sortAt_output.trans hb, .unit⟩⟩

/-- **`M` is typed, with the per-star arrow shape** (calibration; ledger G1.rel; HD4d). -/
theorem ctxOverlap_typed (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one) :
    Typed genSignature (arrowLocation κ a b) ctxOverlap ∧
      ArrowShape (rootSite 0) (rootSite 1) ctxOverlap :=
  ⟨fun _ _ hs =>
    let ⟨_, hc, he⟩ := groundSplit_eq_some.mp hs
    he ▸ ⟨ctxOverlapCtx, ctxOverlap_rayTyped ha hb (List.mem_of_getElem? hc)⟩,
    arrowShape_groundSplit⟩

/-- **The two guards of `M` unify, at `(a, a)`** (calibration; ledger G1.rel; HD4d: "its two guards
unify, at
(a, a)"). -/
theorem ctxOverlap_guards_unify :
    LocalisedStellar.Unifiable (pairTerm (inlTerm unitTerm) (.var 0))
      (pairTerm (.var 0) (inlTerm unitTerm)) :=
  ⟨fun _ => inlTerm unitTerm, fun _ => inlTerm unitTerm, by
    rw [(subst_pairTerm_inl_var _).1, (subst_pairTerm_inl_var _).2]⟩

/-- **So `M` is neither R_c-shaped nor a member** (calibration; ledger G1.rel; HD4d): its two stars
are
alternatives at the input with unifiable guards, so its splits are not well-shaped; R_c-shapedness
asks them to be, and so does membership, through D1-a (`rcShaped_of_arrowSequent`). -/
theorem not_rcShaped_ctxOverlap (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one) :
    ¬ SplitsWellShaped (arrowLocation κ a b) ctxOverlap ∧
      ¬ RcShaped κ (arrowPlacement a b) ctxOverlap ∧ ¬ arrowSequent κ a b ctxOverlap := by
  have hns : ¬ SplitsWellShaped (arrowLocation κ a b) ctxOverlap :=
    not_splitsWellShaped_groundSplit ha (j := 0) (j' := 1)
      (c := pairTerm (inlTerm unitTerm) (.var 0)) (c' := pairTerm (.var 0) (inlTerm unitTerm))
      (by decide) rfl rfl ctxOverlap_guards_unify
  exact ⟨hns, fun h => hns h.splits, fun h => hns (rcShaped_of_arrowSequent ha hb h).splits⟩

/-- **What a star of `M` admits** (support; ledger S0.sequent): an instance of its guard,
`pair(a, t)` for star
`0` and `pair(t, a)` for star `1`; no other star. -/
theorem ctxOverlap_admits_cases {z : Term signature} {k : Nat}
    (h : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap z k) :
    (k = 0 ∧ ∃ t, z = pairTerm (inlTerm unitTerm) t) ∨
      (k = 1 ∧ ∃ t, z = pairTerm t (inlTerm unitTerm)) := by
  obtain ⟨c, θ, hc, rfl⟩ := exists_subst_of_admitsInput_groundSplit h
  match k, hc with
  | 0, hc =>
      obtain rfl : pairTerm (inlTerm unitTerm) (.var 0) = c := Option.some.inj hc
      exact .inl ⟨rfl, θ 0, (subst_pairTerm_inl_var θ).1⟩
  | 1, hc =>
      obtain rfl : pairTerm (.var 0) (inlTerm unitTerm) = c := Option.some.inj hc
      exact .inr ⟨rfl, θ 0, (subst_pairTerm_inl_var θ).2⟩
  | k + 2, hc => simp at hc

/-- **Each star of `M` admits the instances of its guard at values of `2`** (support; ledger
S0.sequent). -/
theorem ctxOverlap_admits_of (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one)
    {t : Term signature} (ht : IsValue genSignature Fixtures.two t) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap
        (pairTerm (inlTerm unitTerm) t) 0 ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap
        (pairTerm t (inlTerm unitTerm)) 1 := by
  have hθ : ClosedSorted genSignature ctxOverlapCtx fun _ => t := fun y s hy => by
    unfold ctxOverlapCtx at hy
    split at hy
    · cases hy
      exact ht
    · cases hy
  exact ⟨⟨_, ctxOverlapCtx, ⟨0, Nat.zero_lt_two⟩, _, rfl,
      ctxOverlap_rayTyped ha hb (.head _), rfl, _, hθ, (subst_pairTerm_inl_var _).1⟩,
    ⟨_, ctxOverlapCtx, ⟨0, Nat.zero_lt_two⟩, _, rfl,
      ctxOverlap_rayTyped ha hb (.tail _ (.head _)), rfl, _, hθ, (subst_pairTerm_inl_var _).2⟩⟩

/-- **The guards' common instances are exactly `(a, a)`** (calibration; ledger G1.rel; HD4d: "the
guards overlap at
(a,a)"): a closed input that both stars admit is `pair(a, a)`, which both admit. -/
theorem ctxOverlap_common_iff (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one)
    (z : Term signature) :
    (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap z 0 ∧
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap z 1) ↔
      z = pairTerm (inlTerm unitTerm) (inlTerm unitTerm) := by
  constructor
  · rintro ⟨h₀, h₁⟩
    rcases ctxOverlap_admits_cases h₀ with ⟨-, t, rfl⟩ | ⟨h, -⟩
    · rcases ctxOverlap_admits_cases h₁ with ⟨h, -⟩ | ⟨-, t', ht'⟩
      · cases h
      · rw [(pairTerm_inj ht').2]
    · cases h
  · rintro rfl
    exact ⟨(ctxOverlap_admits_of ha hb (.inl .unit)).1, (ctxOverlap_admits_of ha hb (.inl .unit)).2⟩

/-- **The guards and outputs of `p` are values** (support; ledger S0.pres): `a` and `b`, with
`pair(a, b)` and
`pair(b, a)`. -/
theorem ctxAntiDiag_dom :
    ∀ c ∈ genValues Fixtures.two, IsValue genSignature Fixtures.two c ∧
      InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) c)
        Fixtures.twoTwo (pairTerm c (ctxOtherTwo c)) := fun c hc => by
  rw [genValues_two] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨.inl .unit, isValue_iff_inT_none.mp (.pair (.inl .unit) (.inr .unit))⟩
  · exact ⟨.inr .unit, isValue_iff_inT_none.mp (.pair (.inr .unit) (.inl .unit))⟩

/-- **The values of `p` are `(a, b)` and `(b, a)`** (calibration; ledger G1.rel; HD4d): its relation
sends `a` to
`pair(a, b)` and `b` to `pair(b, a)`, and nothing else (`arrowRel_groundSplit_iff`). -/
theorem ctxAntiDiag_arrowRel (hg : κ g = some Fixtures.two) (ha : κ a = some Fixtures.twoTwo)
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxAntiDiag x y ↔
      (x = inlTerm unitTerm ∧ y = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inrTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) := by
  have hab : IsValue genSignature Fixtures.twoTwo
      (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) := .pair (.inl .unit) (.inr .unit)
  have hba : IsValue genSignature Fixtures.twoTwo
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) := .pair (.inr .unit) (.inl .unit)
  unfold ctxAntiDiag
  rw [arrowRel_groundSplit_iff hg ha ctxAntiDiag_dom, genValues_two]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨rfl | rfl, hI⟩
    · rw [ctxOtherTwo_inl, instanceSet_value_iff hab] at hI
      exact .inl ⟨rfl, hI⟩
    · rw [ctxOtherTwo_inr, instanceSet_value_iff hba] at hI
      exact .inr ⟨rfl, hI⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.inl rfl, (instanceSet_value_iff hab).mpr rfl⟩
    · exact ⟨.inr rfl, (instanceSet_value_iff hba).mpr rfl⟩

/-- **`p` is a case-defined arrow** (calibration; ledger G1.rel; HD4d): its stars are closed, with
the two values
of `2` as guards, so it is R_c-shaped (`rcShaped_groundSplit`), determinate, having no variable,
and exhaustive, so a member (IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`). -/
theorem ctxAntiDiag_caseArrow (hg : κ g = some Fixtures.two) (ha : κ a = some Fixtures.twoTwo) :
    CaseArrow κ g a ctxAntiDiag := by
  have hrc : RcShaped κ (arrowPlacement g a) ctxAntiDiag :=
    rcShaped_groundSplit hg ha (by rw [genValues_two]; exact List.cons_ne_nil _ _)
      (genValues_nodup _) ctxAntiDiag_dom
  have hdet : Determinate (arrowLocation κ g a) (arrowPlacement g a) ctxAntiDiag := by
    intro k s hs Γ _ y τ j _ hy
    exfalso
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcd := ctxAntiDiag_dom c (List.mem_of_getElem? hc)
    revert hy
    show (if j.val = 0 then _ else _ : Term signature).HasVar y → False
    split
    · rintro ⟨_, h⟩
      exact Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hcd.1) y h
    · rintro ⟨_, h⟩
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (isValue_iff_inT_none.mpr hcd.2)) y h
  refine ⟨⟨hrc, hdet⟩, (arrowSequent_iff_exhaustiveAt hg ha hrc).mpr
    (exhaustiveAt_iff_admitsInput.mpr fun c hc => ?_)⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_genValues_iff.mpr hc)
  exact ⟨k, (admitsInput_groundSplit_iff hg ha ctxAntiDiag_dom).mpr hk⟩

/-- **The values of `p` are the instance set of no term** (calibration; ledger G1.rel; HD4d:
"reachability need not
be a single generated term pattern, by #495's anti-diagonal theorem"): they are `(a, b)` and
`(b, a)` (`ctxAntiDiag_arrowRel`), and `Fixtures.fixtureAntiDiagonal_holds` says that no term of
`T_{2×2}` has them as its instances. -/
theorem ctxAntiDiag_values_not_instanceSet (hg : κ g = some Fixtures.two)
    (ha : κ a = some Fixtures.twoTwo) :
    ¬ ∃ (Γ : SortCtx genSignature) (t : Term signature), InT genSignature Γ Fixtures.twoTwo t ∧
      ∀ v, InstanceSet genSignature Γ t v ↔
        ∃ γ, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxAntiDiag γ
          v := by
  rintro ⟨Γ, t, ht, h⟩
  refine Fixtures.fixtureAntiDiagonal_holds ⟨Γ, t, ht, fun v => (h v).trans ?_⟩
  simp only [ctxAntiDiag_arrowRel hg ha]
  constructor
  · rintro ⟨γ, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩⟩

/-- **A sub-constellation's admissions are the member's** (support; ledger S0.sequent): a star kept
is the member's
star. -/
theorem admitsInput_of_sub {S : SortSignature} {L : Location S} {i : StableSite}
    {M N : RawConstellation signature} (hsub : ∀ k, N k = M k ∨ N k = none) {y : Term signature}
    {k : Nat} (h : AdmitsInput S L i N y k) : AdmitsInput S L i M y k ∧ N k = M k := by
  obtain ⟨s, Γ, p, π, hs, hΓ, hp, hI⟩ := h
  have hk : N k = M k := (hsub k).resolve_right fun h => by rw [h] at hs; cases hs
  exact ⟨⟨s, Γ, p, π, hk ▸ hs, hΓ, hp, hI⟩, hk⟩

/-- **HD4d: both stars of `M` are live, each value of `p` meets exactly one, and deleting stars
cannot repair `M`** (calibration; ledger G1.rel; HD4d, l. 27: "Both branches are live; each
reachable point matches exactly one, yet the guards overlap at (a,a), which is unreachable. Deleting
unreachable stars leaves M ill-shaped"). At `p`'s value `pair(a, b)` exactly star `0` of `M` admits
the input, and at `pair(b, a)` exactly star `1`; each star of `M` admits a value of `p`; `pair(a,
a)`, where the guards overlap (`ctxOverlap_common_iff`), is no value of `p`. A sub-constellation of
`M` that still meets every value of `p` keeps both stars, so its splits are not well-shaped; each
one-star sub-constellation misses a value of `p`. No claim about composites of `p` then `M`. -/
theorem ctxOverlap_live (hg : κ g = some Fixtures.two) (ha : κ a = some Fixtures.twoTwo)
    (hb : κ b = some .one) :
    (∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap
        (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) k ↔ k = 0) ∧
      (∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap
        (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) k ↔ k = 1) ∧
      (∀ k, Occurs ctxOverlap k → ∃ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0)
        (rootSite 1) ctxAntiDiag γ y ∧
          AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap y k) ∧
      (∀ γ, ¬ ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxAntiDiag γ
        (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))) ∧
      (∀ N : RawConstellation signature, (∀ k, N k = ctxOverlap k ∨ N k = none) →
        (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxAntiDiag
          γ y → ∃ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) N y k) →
        ¬ SplitsWellShaped (arrowLocation κ a b) N) ∧
      (∀ k, ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) (soloBranch ctxOverlap 0)
        (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) k) ∧
      ∀ k, ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) (soloBranch ctxOverlap 1)
        (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) k := by
  have hne := inl_unit_ne_inr_unit
  have hrel := ctxAntiDiag_arrowRel hg ha
  have hab : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap
      (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) k ↔ k = 0 := fun k => by
    refine ⟨fun h => ?_, fun h => h ▸ (ctxOverlap_admits_of ha hb (.inr .unit)).1⟩
    rcases ctxOverlap_admits_cases h with ⟨rfl, -⟩ | ⟨-, t, ht⟩
    · rfl
    · exact absurd (pairTerm_inj ht).2 (Ne.symm hne)
  have hba : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) k ↔ k = 1 := fun k => by
    refine ⟨fun h => ?_, fun h => h ▸ (ctxOverlap_admits_of ha hb (.inr .unit)).2⟩
    rcases ctxOverlap_admits_cases h with ⟨-, t, ht⟩ | ⟨rfl, -⟩
    · exact absurd (pairTerm_inj ht).1 (Ne.symm hne)
    · rfl
  have hsolo : ∀ j, ∀ k, soloBranch ctxOverlap j k = ctxOverlap k ∨
      soloBranch ctxOverlap j k = none := fun j k => by
    unfold soloBranch
    split
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨hab, hba, fun k hk => ?_, fun γ h => ?_, fun N hsub hcov hN => ?_, fun k h => ?_,
    fun k h => ?_⟩
  · have hk2 : k < 2 := occurs_groundSplit.mp hk
    match k, hk2 with
    | 0, _ => exact ⟨_, _, (hrel _ _).mpr (.inl ⟨rfl, rfl⟩), (hab 0).mpr rfl⟩
    | 1, _ => exact ⟨_, _, (hrel _ _).mpr (.inr ⟨rfl, rfl⟩), (hba 1).mpr rfl⟩
  · rcases (hrel _ _).mp h with ⟨-, he⟩ | ⟨-, he⟩
    · exact hne (pairTerm_inj he).2
    · exact hne (pairTerm_inj he).1
  · obtain ⟨k₀, h₀⟩ := hcov _ _ ((hrel _ _).mpr (.inl ⟨rfl, rfl⟩))
    obtain ⟨k₁, h₁⟩ := hcov _ _ ((hrel _ _).mpr (.inr ⟨rfl, rfl⟩))
    obtain ⟨h₀', hN₀⟩ := admitsInput_of_sub hsub h₀
    obtain ⟨h₁', hN₁⟩ := admitsInput_of_sub hsub h₁
    obtain rfl := (hab k₀).mp h₀'
    obtain rfl := (hba k₁).mp h₁'
    have hct : (arrowLocation κ a b).IsCaseTyped (rootSite 0) :=
      ⟨Fixtures.twoTwo, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
    have hg₀ : N.rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 0)
        (pairTerm (inlTerm unitTerm) (.var 0))) :=
      (rayRef_congr hN₀ 0).trans (rayRef_groundSplit.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩)
    have hg₁ : N.rayRef 1 0 = some (LocalisedStellar.siteRay true (rootSite 0)
        (pairTerm (.var 0) (inlTerm unitTerm))) :=
      (rayRef_congr hN₁ 0).trans (rayRef_groundSplit.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩)
    exact hN.disjoint 0 1 (rootSite 0) ⟨hct, ⟨0, _, hg₀⟩, 1, by decide, ⟨0, _, hg₁⟩⟩
      ⟨hct, ⟨0, _, hg₁⟩, 0, by decide, ⟨0, _, hg₀⟩⟩ (by decide) 0 0 _ _ hg₀ hg₁
      ctxOverlap_guards_unify
  · obtain ⟨h', hk⟩ := admitsInput_of_sub (hsolo 0) h
    obtain rfl := (hba k).mp h'
    exact absurd hk (by simp [soloBranch, ctxOverlap, groundSplit_apply])
  · obtain ⟨h', hk⟩ := admitsInput_of_sub (hsolo 1) h
    obtain rfl := (hab k).mp h'
    exact absurd hk (by simp [soloBranch, ctxOverlap, groundSplit_apply])

end Overlap

end TranscendentalSyntax.MLL.CaseTyped
