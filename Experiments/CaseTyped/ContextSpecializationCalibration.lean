import Experiments.CaseTyped.ContextSpecialization
import Experiments.CaseTyped.ContextCalibration

/-!
# R_c⁺: a calibration of `ContextOK` and of the specialization (HD4c, HD4d, HD4e)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of
`CaseTyped.ContextSpecialization`: the fixtures of the H-track's HD4 record
(issuecomment-7327782545) for HD4c's `ContextOK` and HD4e's specialization, on #502's fixtures of
HD4a and HD4d, each checked against the actual definitions. Each claim is quantified over every
pair of the context's relation, every star index and, where an output is computed, every choice of
HD4e's outputs; each existence claim is stated apart, so that nothing holds by vacuity.

**What it proves.**
- *HD3d's `f`, the constant `a` at `1 → 2`* (`ctxConstInl`), is a case-defined arrow that reaches
  `a = inl ⋆` alone (`ctxConstInl_arrowRel`, `ctxConstInl_caseArrow`).
- *HD4c: `ContextOK` separates what raw `≃_c` identifies* (`contextOK_ctxRepeat`): `ContextOK f M_b`
  holds and `ContextOK f M_a` fails, for #502's `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`) and
  `M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`) at `2 → 1`, which have malformed splits, fail every
  test, and are `≃_c`. Read by anchored classes (`contextOK_ctxRepeat_anchoredClassCount`): at `a`,
  one class for `M_b` and two for `M_a`.
- *HD4c on HD4d's member: `ContextOK p M`, though `M` is ill-split* (`contextOK_ctxOverlap`): the
  anti-diagonal `p : 2 → 2 × 2` (`ctxAntiDiag`) is a case-defined arrow, and at each of its values
  exactly one star of `M = {[+i(pair(a, v)), −o(⋆)], [+i(pair(u, a)), −o(⋆)]}` (`ctxOverlap`) at
  `2 × 2 → 1` admits the input, while `M`'s splits are not well-shaped.
- *HD4e on HD4d's member* (`contextSpecialization_ctxOverlap`): specialized along the
  anti-diagonal, `M` gives an R_c-shaped member of `⊢ 2^⊥, 1` with relation `{(a, ⋆), (b, ⋆)}`,
  whose normal form is a case-defined arrow; `M` itself is not R_c-shaped, and deleting its stars
  cannot repair it (#502's `ctxOverlap_live`).
- *HD4e's normalisation is needed* (`contextSpecialization_ctxFreshUnit`): along `f`,
  `M = [+i(inl ⋆), −o(v)]` at `2 → 1`, `v` a fresh variable of sort `1` (`ctxFreshUnit`), is
  `ContextOK` and functional at `inl ⋆`; for every choice of HD4e's outputs the specialization has
  the output `v`, so it is not determinate and not a case-defined arrow; it is an R_c-shaped member
  with relation `{(⋆, ⋆)}`, and its normal form is a case-defined arrow.

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4c, l. 19: "Use f constant a
  from HD3: ContextOK(f,M), not ContextOK(f,M'); neither globally valid. This is a meaningful
  distinction invisible to raw EquivC". HD4a, l. 7: "In HD3's intermediate M={a→*, b→*, b→*} …
  M'={a→*, a→*, b→*} is also globally ill-split. Both are EquivC at the original location". HD4d,
  l. 27: "A=2×2, M with guards (a,v) and (u,a), each with unit output. Let p:2→A send a↦(a,b),
  b↦(b,a) … each reachable point matches exactly one, yet the guards overlap at (a,a) … The overlap
  must be restricted in its instance semantics, or guards specialized, not merely prune the list of
  stars". HD4e, l. 31: "This is a new shaped representative relative to p; it does not assert raw M
  is valid … If M is functional at reachable points, specialized fibres singleton, so normalize
  using #492 to CaseArrow".
- The HD3 record, issuecomment-7327598315, HD3d, l. 29: "f:1→2 is the constant a".

**What is not claimed.** Composites of `p` then `M`, which need the per-star generalisation of
`CaseTyped.Composition`, a later step; HD4e's cut target and its extensional repair; HD4f; that
`ContextOK` is a test, a pole or a typing judgement. No Gate 0 definition is changed.

**Choices made here.**
- *`f`* is written with `CaseTyped.Realisation`'s `groundSplit`, as #502's fixtures are. #501
  defines the same constellation as `calConstInl`; #501 is not on this branch, so `ctxConstInl` is
  a duplicate under another name, to be made one at integration.
- *`ctxFreshUnit`'s fresh variable* is the variable `0`, of sort `1` (`ctxFreshUnitCtx`).
- *The relation of a ground split with one closed output* is read by
  `arrowRel_groundSplit_closedOutput_iff`, since `ctxOverlap`'s guards are not closed values, as
  `arrowRel_groundSplit_iff` asks.
- *HD4e's outputs*: `contextSpecialization_ctxFreshUnit` quantifies over every choice of them, which
  it computes; `contextSpecialization_ctxOverlap` takes those of `contextSpecialization`.

**Choice.** `Classical.choice` is used by the theorems that read a case-defined arrow (IC6) or a
specialization's membership: `ctxConstInl_caseArrow`, `contextOK_ctxRepeat`,
`contextOK_ctxRepeat_anchoredClassCount`, `contextOK_ctxOverlap`,
`contextSpecialization_ctxOverlap` and `contextSpecialization_ctxFreshUnit`. The data,
`arrowRel_groundSplit_closedOutput_iff`, `ctxConstInl_dom`, `ctxConstInl_arrowRel`,
`ctxOverlap_arrowRel_iff`, `ctxFreshUnit_dom`, `ctxFreshUnit_arrowRel` and `ctxFreshUnit_admits`
use none.

**Ledger** (plan §4). Scope: base. Calibration: the constellations and the theorems, under G1.eqc
for HD4c's separation of `≃_c`-equivalent members, G1.D4 for the normalisation's boundary, and
G1.rel otherwise, with the HD4 record (and HD3's for `f`). Support: the lemmas on ground splits.
Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextSpecialization`, for `ContextOK`, its readings and HD4e;
`CaseTyped.ContextCalibration`, for #502's fixtures (`ctxRepeatB`, `ctxRepeatA`, `ctxRepeat_admits`,
`ctxRepeat_equivC`, `ctxAntiDiag`, `ctxAntiDiag_arrowRel`, `ctxAntiDiag_caseArrow`, `ctxOverlap`,
`ctxOverlap_typed`, `ctxOverlap_live`, `not_rcShaped_ctxOverlap`, `admitsInput_groundSplit_iff`,
`typed_groundSplit_two_one`). It is a calibration module: this step's brief allows it to import
`CaseTyped.ContextCalibration`; through it `CaseTyped.CompositionCalibration` is in its closure. It
imports no other calibration module, and no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Ground splits with one closed output -/

section ClosedOutput

/-- **The relation of a ground split whose outputs are one closed term** (support; ledger
S0.sequent): an input that a star admits, with that term. -/
theorem arrowRel_groundSplit_closedOutput_iff {S : SortSignature} {L : Location S}
    {dom : List (Term signature)} {w : Term signature} (hw : Term.Ground w) {y z : Term signature} :
    ArrowRel S L (rootSite 0) (rootSite 1) (groundSplit dom fun _ => w) y z ↔
      (∃ k, AdmitsInput S L (rootSite 0) (groundSplit dom fun _ => w) y k) ∧ z = w := by
  constructor
  · intro h
    refine ⟨exists_admitsInput_of_arrowRel h, ?_⟩
    obtain ⟨k, s, Γ, hs, -, p, q, π, t, -, hq, σ, -, -, rfl⟩ := h
    obtain ⟨c, -, rfl⟩ := groundSplit_eq_some.mp hs
    have ht : t = w := by
      revert hq
      show (if q.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    rw [ht, LocalisedStellar.subst_eq_self_of_ground hw]
  · rintro ⟨⟨k, s, Γ, p, π, hs, hΓ, hp, σ, hσ, hπ⟩, rfl⟩
    obtain ⟨c, -, rfl⟩ := groundSplit_eq_some.mp hs
    exact ⟨k, _, Γ, hs, hΓ, p, ⟨1, Nat.one_lt_two⟩, π, z, hp, rfl, σ, hσ, hπ,
      LocalisedStellar.subst_eq_self_of_ground hw σ⟩

end ClosedOutput

/-! ## HD3d's constant `f = a` at `1 → 2` -/

/-- **HD3d's `f`, the constant `a` at `1 → 2`** (calibration; ledger G1.rel; HD3d,
issuecomment-7327598315: "f:1→2 is the constant a"; HD4c, issuecomment-7327782545, l. 19: "Use f
constant a from HD3"): the ground split `[+i(⋆), −o(inl ⋆)]`. #501 defines the same constellation,
as `calConstInl`; #501 is not on this branch, so this is a duplicate under another name, to be
merged into one at integration. -/
def ctxConstInl : RawConstellation signature :=
  groundSplit [unitTerm] fun _ => inlTerm unitTerm

section ConstInl

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **The guard and output of `f` are values** (support; ledger S0.pres): `⋆` and `inl ⋆`. -/
theorem ctxConstInl_dom :
    ∀ c ∈ [unitTerm], IsValue genSignature .one c ∧
      InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) c) Fixtures.two
        (inlTerm unitTerm) := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨.unit, isValue_iff_inT_none.mp (.inl .unit)⟩

/-- **The relation of `f` sends `⋆` to `inl ⋆`, and nothing else** (calibration; ledger G1.rel;
HD3d) (`arrowRel_groundSplit_iff`). -/
theorem ctxConstInl_arrowRel (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl x y ↔
      x = unitTerm ∧ y = inlTerm unitTerm := by
  unfold ctxConstInl
  rw [arrowRel_groundSplit_iff hg ha ctxConstInl_dom, List.mem_singleton,
    instanceSet_value_iff (τ := Fixtures.two) (.inl .unit)]

/-- **`f` is a case-defined arrow** (calibration; ledger G1.rel; HD3d: "All three are nonempty
RcShaped exhaustive members"): a ground split of closed stars, so R_c-shaped
(`rcShaped_groundSplit`), determinate, having no variable, and exhaustive, so a member (IC6 on
R_c-shaped arrows). -/
theorem ctxConstInl_caseArrow (hg : κ g = some .one) (ha : κ a = some Fixtures.two) :
    CaseArrow κ g a ctxConstInl := by
  have hrc : RcShaped κ (arrowPlacement g a) ctxConstInl :=
    rcShaped_groundSplit hg ha (List.cons_ne_nil _ _)
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ctxConstInl_dom
  have hdet : Determinate (arrowLocation κ g a) (arrowPlacement g a) ctxConstInl := by
    intro k s hs Γ _ y τ j _ hy
    exfalso
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcd := ctxConstInl_dom c (List.mem_of_getElem? hc)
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
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_genValues_iff.mpr hc : c ∈ genValues .one)
  exact ⟨k, (admitsInput_groundSplit_iff hg ha ctxConstInl_dom).mpr hk⟩

end ConstInl

/-! ## HD4c: `ContextOK` separates what raw `≃_c` identifies -/

section Separation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **HD4c's fixture: `ContextOK f M_b` but not `ContextOK f M_a`, though `M_b ≃_c M_a`**
(calibration; ledger G1.eqc; HD4c, issuecomment-7327782545, l. 19: "Use f constant a from HD3:
ContextOK(f,M), not ContextOK(f,M'); neither globally valid. This is a meaningful distinction
invisible to raw EquivC"). `f`, the constant `a` at `1 → 2`, is a case-defined arrow, and it reaches
`a = inl ⋆` alone. At `a`, star `0` of `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`) alone admits
the input, and stars `0` and `1` of `M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`)
(`ctxRepeat_admits`). Neither has well-shaped splits, so each fails every test, and they are `≃_c`
(`ctxRepeat_equivC`, #502). So `ContextOK f` does not descend to the raw `≃_c` quotient. -/
theorem contextOK_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    CaseArrow κ g a ctxConstInl ∧ ContextOK κ g a b ctxConstInl ctxRepeatB ∧
      ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧
      (∀ T, ¬ PSh (arrowLocation κ a b) ctxRepeatB T) ∧
      (∀ T, ¬ PSh (arrowLocation κ a b) ctxRepeatA T) ∧
      EquivC (arrowLocation κ a b) ctxRepeatB ctxRepeatA := by
  have hrel := ctxConstInl_arrowRel hg ha
  obtain ⟨hB, hA, heq⟩ := ctxRepeat_equivC (b := b) ha
  refine ⟨ctxConstInl_caseArrow hg ha, fun γ y h => ?_, fun h => ?_, hB, hA, heq⟩
  · obtain ⟨-, rfl⟩ := (hrel γ y).mp h
    exact ⟨0, (ctxRepeat_admits ha hb 0).1.mpr rfl,
      fun k' hk' => (ctxRepeat_admits ha hb k').1.mp hk'⟩
  · obtain ⟨k, -, huniq⟩ := h unitTerm (inlTerm unitTerm) ((hrel _ _).mpr ⟨rfl, rfl⟩)
    have h0 := huniq 0 ((ctxRepeat_admits ha hb 0).2.1.mpr (.inl rfl))
    have h1 := huniq 1 ((ctxRepeat_admits ha hb 1).2.1.mpr (.inr rfl))
    exact absurd (h0.trans h1.symm) (by decide)

/-- **The same, read by anchored classes** (calibration; ledger G1.eqc; HD4c: "A_M(p(γ)) is a
singleton"; `contextOK_iff_anchoredClassCount`): at the one input that `f` reaches, `M_b` has one
anchored diagram class and `M_a` two (`ctxRepeat_anchoredCounts`). -/
theorem contextOK_ctxRepeat_anchoredClassCount (hg : κ g = some .one)
    (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl γ y →
        AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxRepeatB y 1) ∧
      ¬ ∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl γ
        y → AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxRepeatA y 1 := by
  obtain ⟨-, hB, hA, -⟩ := contextOK_ctxRepeat hg ha hb
  have hTB : Typed genSignature (arrowLocation κ a b) ctxRepeatB :=
    typed_groundSplit_two_one ha hb (by simp)
  have hTA : Typed genSignature (arrowLocation κ a b) ctxRepeatA :=
    typed_groundSplit_two_one ha hb (by simp)
  exact ⟨(contextOK_iff_anchoredClassCount SortOracle.gen hg ha arrowShape_groundSplit hTB).mp hB,
    fun h => hA ((contextOK_iff_anchoredClassCount SortOracle.gen hg ha arrowShape_groundSplit
      hTA).mpr h)⟩

/-- **HD4d's overlapping member is `ContextOK` along the anti-diagonal, though ill-split**
(calibration; ledger G1.rel; HD4d, issuecomment-7327782545, l. 27: "Both branches are live; each
reachable point matches exactly one, yet the guards overlap at (a,a), which is unreachable"): the
anti-diagonal `p : 2 → 2 × 2` (`ctxAntiDiag`) is a case-defined arrow; at its value `pair(a, b)`
exactly star `0` of `M` (`ctxOverlap`) admits the input, and at `pair(b, a)` exactly star `1`
(`ctxOverlap_live`); and `M`'s splits are not well-shaped, so it is not R_c-shaped
(`not_rcShaped_ctxOverlap`). -/
theorem contextOK_ctxOverlap (hg : κ g = some Fixtures.two) (ha : κ a = some Fixtures.twoTwo)
    (hb : κ b = some .one) :
    CaseArrow κ g a ctxAntiDiag ∧ ContextOK κ g a b ctxAntiDiag ctxOverlap ∧
      ¬ SplitsWellShaped (arrowLocation κ a b) ctxOverlap ∧
      ¬ RcShaped κ (arrowPlacement a b) ctxOverlap := by
  obtain ⟨hab, hba, -⟩ := ctxOverlap_live hg ha hb
  obtain ⟨hns, hnrc, -⟩ := not_rcShaped_ctxOverlap ha hb
  refine ⟨ctxAntiDiag_caseArrow hg ha, fun γ y h => ?_, hns, hnrc⟩
  rcases (ctxAntiDiag_arrowRel hg ha γ y).mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨0, (hab 0).mpr rfl, fun k' hk' => (hab k').mp hk'⟩
  · exact ⟨1, (hba 1).mpr rfl, fun k' hk' => (hba k').mp hk'⟩

end Separation

/-! ## HD4e: specializations of the fixtures -/

section Specialization

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **The relation of HD4d's overlapping member** (support; ledger S0.sequent): an input that a star
admits, with the output `⋆` (`arrowRel_groundSplit_closedOutput_iff`). -/
theorem ctxOverlap_arrowRel_iff {y z : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxOverlap y z ↔
      (∃ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxOverlap y k) ∧
        z = unitTerm :=
  arrowRel_groundSplit_closedOutput_iff (ground_of_isValue (S := genSignature) (τ := .one) .unit)

/-- **HD4e on HD4d's overlapping member: specialized along the anti-diagonal, it becomes a
case-defined arrow** (calibration; ledger G1.rel; HD4e, issuecomment-7327782545, l. 31: "This is a
new shaped representative relative to p; it does not assert raw M is valid"; HD4d, l. 27: "The
overlap must be restricted in its instance semantics, or guards specialized, not merely prune the
list of stars"). `M` (`ctxOverlap`) is not R_c-shaped (`contextOK_ctxOverlap`), and deleting its
stars cannot repair it (`ctxOverlap_live`); yet along `p` (`ctxAntiDiag`), with `ContextOK p M`,
HD4e's ground split over `V_2` is an R_c-shaped member with relation `{(a, ⋆), (b, ⋆)}`, `R_M ∘ R_p`
(`contextSpecialization`), and, `M`'s outputs being `⋆`, its normal form is a case-defined arrow.
-/
theorem contextSpecialization_ctxOverlap (hg : κ g = some Fixtures.two)
    (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one) :
    ∃ Δ u, IsContextSpecialization κ g a b Fixtures.two ctxAntiDiag ctxOverlap Δ u ∧
      RcShaped κ (arrowPlacement g b) (groundSplit (genValues Fixtures.two) u) ∧
      arrowSequent κ g b (groundSplit (genValues Fixtures.two) u) ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues Fixtures.two) u) γ z ↔
        (γ = inlTerm unitTerm ∨ γ = inrTerm unitTerm) ∧ z = unitTerm) ∧
      CaseArrow κ g b (freshNormal (rootSite 1) .one (groundSplit (genValues Fixtures.two) u)) := by
  obtain ⟨hcase, hok, -, -⟩ := contextOK_ctxOverlap hg ha hb
  obtain ⟨hab, hba, -⟩ := ctxOverlap_live hg ha hb
  have hrelp := ctxAntiDiag_arrowRel hg ha
  obtain ⟨Δ, u, hu, -, hrc, -, hmem, hrel, hnorm⟩ :=
    contextSpecialization hg ha hb hcase (ctxOverlap_typed ha hb).2 hok
  refine ⟨Δ, u, hu, hrc, hmem, fun γ z => (hrel γ z).trans ⟨?_, ?_⟩,
    (hnorm fun _ y z z' _ hz hz' =>
      (ctxOverlap_arrowRel_iff.mp hz).2.trans (ctxOverlap_arrowRel_iff.mp hz').2.symm).1⟩
  · rintro ⟨y, hpy, hMyz⟩
    rcases (hrelp γ y).mp hpy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨.inl rfl, (ctxOverlap_arrowRel_iff.mp hMyz).2⟩
    · exact ⟨.inr rfl, (ctxOverlap_arrowRel_iff.mp hMyz).2⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · exact ⟨_, (hrelp _ _).mpr (.inl ⟨rfl, rfl⟩),
        ctxOverlap_arrowRel_iff.mpr ⟨⟨0, (hab 0).mpr rfl⟩, rfl⟩⟩
    · exact ⟨_, (hrelp _ _).mpr (.inr ⟨rfl, rfl⟩),
        ctxOverlap_arrowRel_iff.mpr ⟨⟨1, (hba 1).mpr rfl⟩, rfl⟩⟩

/-- **`[+i(inl ⋆), −o(v)]` at `2 → 1`, its output `v` a fresh variable of sort `1`** (calibration;
ledger G1.rel; HD4e: "If M is functional at reachable points, specialized fibres singleton, so
normalize using #492 to CaseArrow"): the ground split of `[inl ⋆]` with the output the variable
`0`, sorted by `ctxFreshUnitCtx`. Its one fresh output variable has a one-value sort, so it is
functional, and not determinate. -/
def ctxFreshUnit : RawConstellation signature :=
  groundSplit [inlTerm unitTerm] fun _ => .var 0

/-- **The sort context of `ctxFreshUnit`** (calibration; ledger G1.rel): its variable `0` of sort
`1`. -/
def ctxFreshUnitCtx : SortCtx genSignature := fun y => if y = 0 then some .one else none

/-- **The guard of `ctxFreshUnit` is a value, its output a term of `T_1`** (support; ledger
S0.universe). -/
theorem ctxFreshUnit_dom :
    ∀ c ∈ [inlTerm unitTerm], IsValue genSignature Fixtures.two c ∧
      InT genSignature ((fun _ => ctxFreshUnitCtx : Term signature → SortCtx genSignature) c) .one
        (.var 0) := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨.inl .unit, .var ⟨rfl, sortInhabited_gen _⟩⟩

/-- **`ctxFreshUnit` sends `inl ⋆` to `⋆`, and nothing else** (calibration; ledger G1.rel):
`arrowRel_groundSplit_iff`, `⋆` being the one value of `1`. -/
theorem ctxFreshUnit_arrowRel (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    (y z : Term signature) :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFreshUnit y z ↔
      y = inlTerm unitTerm ∧ z = unitTerm := by
  unfold ctxFreshUnit
  rw [arrowRel_groundSplit_iff ha hb ctxFreshUnit_dom, List.mem_singleton]
  refine and_congr_right fun _ => ⟨fun ⟨θ, hθ, he⟩ => ?_, fun hz => ⟨fun _ => unitTerm,
    fun x s hx => ?_, hz.symm⟩⟩
  · have hv : IsValue genSignature .one (θ 0) := hθ 0 .one rfl
    rw [← he]
    exact List.mem_singleton.mp (mem_genValues_iff.mpr hv : θ 0 ∈ genValues .one)
  · have hs : s = .one := by
      unfold ctxFreshUnitCtx at hx
      split at hx
      · exact (Option.some.inj hx).symm
      · cases hx
    rw [hs]
    exact .unit

/-- **Star `0` of `ctxFreshUnit` alone admits `inl ⋆`** (calibration; ledger G1.rel):
`admitsInput_groundSplit_iff`. -/
theorem ctxFreshUnit_admits (ha : κ a = some Fixtures.two) (hb : κ b = some .one) (k : Nat) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxFreshUnit (inlTerm unitTerm) k ↔
      k = 0 := by
  unfold ctxFreshUnit
  rw [admitsInput_groundSplit_iff ha hb ctxFreshUnit_dom]
  match k with
  | 0 => simp
  | k + 1 => simp

/-- **HD4e's normalisation is needed: along `f`, the specialization of `ctxFreshUnit` is not a
case-defined arrow, and its normal form is** (calibration; ledger G1.D4; HD4e, l. 31: "If M is
functional at reachable points, specialized fibres singleton, so normalize using #492 to
CaseArrow"). `f`, the constant `a` at `1 → 2` (`ctxConstInl`), reaches `inl ⋆` alone, where star
`0` of `M = [+i(inl ⋆), −o(v)]` alone admits it, so `ContextOK f M`; and `M` is functional there,
`v` having the one value `⋆`. For every choice of HD4e's outputs, the ground split `E` over `V_1`
has the output `t_{0,inl ⋆} = v`, a fresh variable that its input `⋆` does not hold, so `E` is not
determinate, and not a case-defined arrow; it is an R_c-shaped member with relation `{(⋆, ⋆)}`, and
its normal form `E°` is a case-defined arrow (`contextSpecialization`). So "it is a case-defined
arrow" holds of the normal form, not of the ground split itself. -/
theorem contextSpecialization_ctxFreshUnit (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    ContextOK κ g a b ctxConstInl ctxFreshUnit ∧
      (∃ Δ u, IsContextSpecialization κ g a b .one ctxConstInl ctxFreshUnit Δ u) ∧
      ∀ Δ u, IsContextSpecialization κ g a b .one ctxConstInl ctxFreshUnit Δ u →
        u unitTerm = .var 0 ∧
          ¬ CaseArrow κ g b (groundSplit (genValues .one) u) ∧
          RcShaped κ (arrowPlacement g b) (groundSplit (genValues .one) u) ∧
          arrowSequent κ g b (groundSplit (genValues .one) u) ∧
          (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
              (groundSplit (genValues .one) u) γ z ↔ γ = unitTerm ∧ z = unitTerm) ∧
          CaseArrow κ g b (freshNormal (rootSite 1) .one (groundSplit (genValues .one) u)) := by
  have hrelf := ctxConstInl_arrowRel hg ha
  have hM : ArrowShape (rootSite 0) (rootSite 1) ctxFreshUnit := arrowShape_groundSplit
  have hcase := ctxConstInl_caseArrow (a := a) hg ha
  have hok : ContextOK κ g a b ctxConstInl ctxFreshUnit := fun γ y h => by
    obtain ⟨-, rfl⟩ := (hrelf γ y).mp h
    exact ⟨0, (ctxFreshUnit_admits ha hb 0).mpr rfl,
      fun k' hk' => (ctxFreshUnit_admits ha hb k').mp hk'⟩
  refine ⟨hok, exists_isContextSpecialization hg ha hcase hM hok, fun Δ u hu => ?_⟩
  have hfun : ∀ γ y z z', ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1)
        ctxConstInl γ y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFreshUnit y z →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFreshUnit y z' →
      z = z' := fun _ y z z' _ hz hz' =>
    ((ctxFreshUnit_arrowRel ha hb y z).mp hz).2.trans
      ((ctxFreshUnit_arrowRel ha hb y z').mp hz').2.symm
  -- the output at `⋆` is the fresh variable `v`
  have hu₀ : u unitTerm = .var 0 := by
    obtain ⟨y, k, -, s, Γ, p, q, π, t, σ, hs, -, hp, hq, -, -, -, hv⟩ :=
      hu unitTerm (List.mem_singleton.mpr rfl)
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hc' : c = inlTerm unitTerm := List.mem_singleton.mp (List.mem_of_getElem? hc)
    have hπ : π = c := by
      revert hp
      show (if p.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    have ht : t = .var 0 := by
      revert hq
      show (if q.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    have hnot : 0 ∉ π.varList := fun hm => by
      rw [hπ, hc'] at hm
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)) 0
        (Term.hasVar_of_mem_varList hm)
    rw [hv, ht]
    exact ite_eq_right hnot
  have hrel := arrowRel_contextSpecialization_iff hg ha hb hcase hM hok hu
  refine ⟨hu₀, fun hE => ?_, rcShaped_contextSpecialization hg ha hb hM hu,
    arrowSequent_contextSpecialization hg ha hb hM hu, fun γ z => (hrel γ z).trans ⟨?_, ?_⟩,
    (caseArrow_freshNormal_contextSpecialization hg ha hb hcase hM hok hu hfun).1⟩
  · -- star `0` of `E` is `[+i(⋆), −o(v)]`, and `v` is not in its input
    have hs₀ : groundSplit (genValues .one) u 0 = some (groundStar unitTerm (.var 0)) :=
      groundSplit_eq_some.mpr ⟨unitTerm, rfl, by rw [hu₀]⟩
    obtain ⟨p, ℓ, t, -, hp, ht⟩ := hE.1.determinate 0 _ hs₀ ctxFreshUnitCtx
      (rayTyped_groundStar hg hb .unit (.var ⟨rfl, sortInhabited_gen _⟩)) 0 .one
      ⟨1, Nat.one_lt_two⟩ rfl (hasVar_siteRay (rfl : (Term.var 0 : Term signature).HasVar 0))
    revert hp
    show (if p.val = 0 then _ else _) = _ → False
    split
    · intro e
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (S := genSignature) (τ := .one) .unit) 0 ht
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
  · rintro ⟨y, hpy, hMyz⟩
    obtain ⟨rfl, rfl⟩ := (hrelf γ y).mp hpy
    exact ⟨rfl, ((ctxFreshUnit_arrowRel ha hb _ _).mp hMyz).2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hrelf _ _).mpr ⟨rfl, rfl⟩, (ctxFreshUnit_arrowRel ha hb _ _).mpr ⟨rfl, rfl⟩⟩

end Specialization

end TranscendentalSyntax.MLL.CaseTyped
