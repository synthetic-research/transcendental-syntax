import Experiments.CaseTyped.Naturals.ClassCategoryProofs

/-!
# R_c⁺ with N: fixtures of the category on the classes, with no `HMGU`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is a calibration: nothing imports it. It checks
`CaseTyped.Naturals.ClassCategoryProofs` on two fixtures, as the brief of this step asks (its
item 4), after the review of #555 (6176968952, item 5: "Add a nontrivial product fixture at N …
with the actual execution relation, both projections and independence under alternative
representatives").

**What it checks.**
- *A pairing at N with no `HMGU`* (`ClassCategory.fixtureDiagonalPairing`): the diagonal
  `N → N × N`, `n ↦ (n, n)`, as the pairing `⟨1, 1⟩` of the identity with itself. The identity star
  has linear guards (`ClassCategory.linearGuards_idArrow`), so an actual pairing execution `P` of it
  with itself exists with no `HMGU` (`ClassCategory.linearPairings_holds`); its relation is
  `n ↦ pair(n, n)` on the closed values; its class is #555's pairing of the identity's class with
  itself; and both projections, composed after it in the bundle through actual cuts, give the
  identity's class. Porter P3W's fixture is `n ↦ (n, s n)`; this one is another.
- *A cut computed through a linear representative* (`ClassCategory.fixtureLinearRepresentativeCut`):
  the diagonal `1 → 1 × 1` (`ClassCategory.calDiagOne`, output `pair(x, x)`) and the arrow
  `1 × 1 → 1` with the guard `pair(x, x)` (`ClassCategory.calCodiagOne`): neither side of their
  facing pair is linear, so #558's route gives no cut of these two representatives. The second's
  class has the representative `pair(⋆, ⋆) ↦ ⋆` with a linear guard
  (`ClassCategory.calCodiagOneLin`); the diagonal cuts it, with no `HMGU`, and the class-level
  composite of the two given classes is that actual cut's class, the identity's.

**Source contract.** The brief of this step, its item 4; the review of #555 (6176968952), item 5;
`CaseTyped.Naturals.ClassCategory`'s statements and their proofs; #558's
`PMCuts.fixtureOutsideRoute` (`CaseTyped.Naturals.PMCutsCalibration`), whose pair of
representatives at `2` is outside the route, as the pair at `1` here is.

**What is not claimed.** That the cut of the given pair at `1` has an execution with no `HMGU`, or
has none: only that the class-level composite is computed through another representative. Nothing
about every two representatives, a natural-number object, recursion, an internal empty type,
dependent or higher types, identity types or univalence, or the closure of C3 or B1.5.

**Choices made here.**
- *The pairing is `⟨1, 1⟩` at N*: the identity star is the simplest representative with linear
  guards, and its pairing with itself is the diagonal, which P3W's fixture is not.
- *The second fixture is at `1`*: at N a guard repeats only variables of finite sorts (IK's Lemma
  L), and `1` is the smallest; its representatives are splits of one cell each (`cellSplit`), as
  #558's calibration's are.

**Choice.** Every declaration here uses `Classical.choice`, through IC6 (`caseArrow_cellSplit`),
Result S, the executions or the class-level composite, but `ClassCategory.linearGuards_idArrow`,
`ClassCategory.not_linearTerm_pairTerm_X` and `ClassCategory.isValue_prod_one`.

**Ledger** (plan §4). Scope: naturals. Calibration: the representatives
(`ClassCategory.calDiagOne`, `ClassCategory.calCodiagOne`, `ClassCategory.calCodiagOneLin`; G3.PM,
given S0.* and S3.N), the lemmas (`ClassCategory.linearGuards_idArrow`,
`ClassCategory.not_linearTerm_pairTerm_X`, G3.PM; `ClassCategory.isValue_prod_one`, G3.PM, given
S0.* and S3.N), and the fixtures
(`ClassCategory.fixtureDiagonalPairing`, G3.PM, given S0.*, S1.syntax, S1.wire and S3.N;
`ClassCategory.fixtureLinearRepresentativeCut`, G3.PM, given S0.*, S1.wire and S3.N), with no
L.hMGU.

**Imports.** `CaseTyped.Naturals.ClassCategoryProofs`, for the theorems checked, and through it
N's signature, `cellSplit`, `caseArrow_cellSplit`, `arrowRel_cellSplit_iff`, #555's pairing and
#558's cuts. No other calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace ClassCategory

/-! ## A pairing at N: the diagonal `N → N × N` as `⟨1, 1⟩` -/

/-- **The identity star has linear guards** (calibration; ledger G3.PM): its one guard is `x`. No
choice. -/
theorem linearGuards_idArrow : PMCuts.LinearGuards Fixtures.idArrow := by
  intro k q u hu
  obtain ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ :=
    twoRayStar_rayRef (a := rootSite 0) (s := X) (b := rootSite 1) (t := X) hu
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    show (varOccurrences (Term.var 0 : Term signature)).Nodup
    exact List.nodup_cons.mpr ⟨(fun h => nomatch h), .nil⟩
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The fixture: the diagonal `N → N × N` is the pairing `⟨1, 1⟩` on the classes, through an
actual pairing execution, with no `HMGU`** (calibration; ledger G3.PM, given S0.*, S1.syntax,
S1.wire and S3.N; the review of #555, 6176968952, item 5):
1. *an actual pairing execution*: `P`, a pairing execution of the identity star with itself, with
   no `HMGU` (`ClassCategory.linearPairings_holds`, the identity's guard being linear);
2. *its relation*: `n ↦ pair(n, n)`, on the closed values of N;
3. *its class is the pairing*: #555's pairing of the identity's class with itself, at every proof
   of what it reads (`ArrowQuotientUniversal.pair_ofRep`);
4. *both projections*: composed after it in the bundle, through actual cuts, each gives the
   identity's class (`ClassCategory.pairLaws_holds`, β, at `ClassCategory.pairingClasses_holds`).
Equalities of relations and of `≃_c`-classes. -/
theorem fixtureDiagonalPairing :
    ∃ P : ArrowQuotientRep sortNat (.prod sortNat sortNat),
      PairingExecution 0 Fixtures.idArrow Fixtures.idArrow P.1 ∧
      (∀ x y, arrowQuotientRel sortNat (.prod sortNat sortNat) P.1 x y ↔
        IsValue natSignature sortNat x ∧ y = pairTerm x x) ∧
      (∀ (hpc : ArrowQuotientUniversal.PairingClassesAt natSignature)
          (hpk : ArrowQuotientUniversal.PairingClosureAt natSignature),
        ArrowQuotientUniversal.pair hpc hpk (NatHom.id sortNat) (NatHom.id sortNat) =
          ArrowQuotientHom.ofRep P) ∧
      ∀ (hcl : PMCuts.ClassExecutionsAt natSignature)
        (hπ : ArrowQuotientUniversal.ProjectionsAt natSignature),
        ClassCategory.comp hcl (ArrowQuotientHom.ofRep P)
            (ArrowQuotientUniversal.fst hπ sortNat sortNat) = NatHom.id sortNat ∧
          ClassCategory.comp hcl (ArrowQuotientHom.ofRep P)
            (ArrowQuotientUniversal.snd hπ sortNat sortNat) = NatHom.id sortNat := by
  let ι : ArrowQuotientRep sortNat sortNat :=
    ArrowQuotientRep.id (arrowQuotientIdentity_at isValue_natValue) sortNat
  obtain ⟨P, hP⟩ := linearPairings_holds natSignature natOracle SortCode.nat natValue
    isValue_natValue sortNat sortNat sortNat ι ι linearGuards_idArrow linearGuards_idArrow
  obtain ⟨hPc, hPrel⟩ := ArrowQuotientUniversal.pairing_caseArrow natOracle SortCode.nat
    isValue_natValue ι.2 ι.2 hP
  have hpair : ∀ (hpc : ArrowQuotientUniversal.PairingClassesAt natSignature)
      (hpk : ArrowQuotientUniversal.PairingClosureAt natSignature),
      ArrowQuotientUniversal.pair hpc hpk (NatHom.id sortNat) (NatHom.id sortNat) =
        ArrowQuotientHom.ofRep ⟨P, hPc⟩ := fun hpc hpk =>
    ArrowQuotientUniversal.pair_ofRep hpc hpk natOracle SortCode.nat isValue_natValue ι ι hP
  refine ⟨⟨P, hPc⟩, hP, fun x y => ?_, hpair, fun hcl hπ => ?_⟩
  · refine (hPrel x y).trans ⟨fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ?_, fun ⟨hx, hy⟩ => ?_⟩
    · obtain ⟨rfl, hx⟩ := (arrowQuotientRel_idArrow sortNat x e₁).mp h₁
      obtain ⟨rfl, -⟩ := (arrowQuotientRel_idArrow sortNat x e₂).mp h₂
      exact ⟨hx, hy⟩
    · exact ⟨x, x, hy, (arrowQuotientRel_idArrow sortNat x x).mpr ⟨rfl, hx⟩,
        (arrowQuotientRel_idArrow sortNat x x).mpr ⟨rfl, hx⟩⟩
  · have hpk := ArrowQuotientUniversal.pairingClosure_at natOracle SortCode.nat isValue_natValue
    obtain ⟨-, -, hβ, -⟩ := pairLaws_holds hcl hπ pairingClasses_holds.2 hpk
    rw [← hpair pairingClasses_holds.2 hpk]
    exact hβ sortNat sortNat sortNat (NatHom.id sortNat) (NatHom.id sortNat)

/-! ## A cut through a linear representative: the diagonal of `1`, then `pair(x, x) ↦ x` -/

/-- **`pair(x, x)` is not linear** (calibration; ledger G3.PM): its variable occurrences are
`[0, 0]`. No choice. -/
theorem not_linearTerm_pairTerm_X : ¬ LinearTerm (pairTerm X X) := fun h => by
  have h' : [0, 0].Nodup := by
    rw [show [0, 0] = varOccurrences (pairTerm X X) from rfl]
    exact h
  exact (List.nodup_cons.mp h').1 (List.mem_singleton_self 0)

/-- **The diagonal `1 → 1 × 1`, as a representative** (calibration; ledger G3.PM, given S0.* and
S3.N): one cell, `x ↦ pair(x, x)`, `x` of sort `1`; its output is not linear. Case-defined: its
guard is a variable, so exhaustive (`caseArrow_cellSplit`). -/
noncomputable def calDiagOne : ArrowQuotientRep (S := natSignature) .one (.prod .one .one) :=
  ⟨cellSplit [(fun _ => some .one, X, pairTerm X X)], by
    have hv : InT natSignature (fun _ => some .one) .one X :=
      .var ⟨rfl, ⟨_, isValue_natValue .one⟩⟩
    refine caseArrow_cellSplit isValue_natValue rfl rfl (fun c hc => ?_)
      (List.pairwise_singleton _ _)
      fun v hv' => ⟨_, List.mem_singleton_self _, fun _ => v, fun _ s' h => ?_, rfl⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨hv, .pair hv hv, fun x hx => (hasVar_pairTerm.mp hx).elim id id⟩
    · cases Option.some.inj h
      exact hv'⟩

/-- **Every closed value of `1 × 1` is `pair(⋆, ⋆)`** (calibration; ledger G3.PM, given S0.* and
S3.N). -/
theorem isValue_prod_one {v : Term signature}
    (hv : IsValue natSignature (.prod .one .one) v) : v = pairTerm unitTerm unitTerm := by
  rcases InTWith.prod_cases hv with ⟨_, -, h⟩ | ⟨u, w, rfl, hu, hw⟩
  · exact h.elim
  · rw [eq_unitTerm_of_isValue_one hu, eq_unitTerm_of_isValue_one hw]

/-- **The arrow `1 × 1 → 1` with the guard `pair(x, x)`, as a representative** (calibration; ledger
G3.PM, given S0.* and S3.N): one cell, `pair(x, x) ↦ x`; its guard repeats `x`, of the finite sort
`1`, as IK's Lemma L allows. Case-defined: every closed value `pair(⋆, ⋆)` is an instance of its
guard (`ClassCategory.isValue_prod_one`). -/
noncomputable def calCodiagOne : ArrowQuotientRep (S := natSignature) (.prod .one .one) .one :=
  ⟨cellSplit [(fun _ => some .one, pairTerm X X, X)], by
    have hv : InT natSignature (fun _ => some .one) .one X :=
      .var ⟨rfl, ⟨_, isValue_natValue .one⟩⟩
    refine caseArrow_cellSplit isValue_natValue rfl rfl (fun c hc => ?_)
      (List.pairwise_singleton _ _) fun v hv' => ?_
    · rw [List.mem_singleton.mp hc]
      exact ⟨.pair hv hv, hv, fun x hx => hasVar_pairTerm.mpr (.inl hx)⟩
    · refine ⟨_, List.mem_singleton_self _, fun _ => unitTerm, fun _ s' h => ?_, ?_⟩
      · cases Option.some.inj h
        exact .unit
      · rw [isValue_prod_one hv', subst_pairTerm]
        rfl⟩

/-- **The arrow `pair(⋆, ⋆) ↦ ⋆`, as a representative** (calibration; ledger G3.PM, given S0.* and
S3.N): one ground cell, whose guard is linear. Case-defined: every closed value of `1 × 1` is its
guard (`ClassCategory.isValue_prod_one`). -/
noncomputable def calCodiagOneLin :
    ArrowQuotientRep (S := natSignature) (.prod .one .one) .one :=
  ⟨cellSplit [(fun _ => none, pairTerm unitTerm unitTerm, unitTerm)], by
    have hu : IsValue natSignature .one unitTerm := .unit
    have hnv : ∀ x, ¬ (unitTerm : Term signature).HasVar x := fun x hx => by
      have hm := mem_varOccurrences_iff.mpr hx
      rw [varOccurrences_eq_nil_of_isValue hu] at hm
      exact nomatch hm
    refine caseArrow_cellSplit isValue_natValue rfl rfl (fun c hc => ?_)
      (List.pairwise_singleton _ _) fun v hv' => ?_
    · rw [List.mem_singleton.mp hc]
      exact ⟨.pair .unit .unit, .unit, fun x hx => (hnv x hx).elim⟩
    · refine ⟨_, List.mem_singleton_self _, fun _ => unitTerm, fun _ _ h => ?_, ?_⟩
      · cases h
      · rw [isValue_prod_one hv', subst_pairTerm, Term.subst_of_ground (ground_of_isValue hu)]⟩

/-- **The fixture: a cut whose second factor has a guard that is not linear, computed through a
representative of its class that has linear guards, with no `HMGU`** (calibration; ledger G3.PM,
given S0.*, S1.wire and S3.N; the brief of this step, its item 4):
1. `calCodiagOne`'s guard `pair(x, x)` is not linear, and neither side of the facing pair of
   `calDiagOne` and `calCodiagOne` is linear: #558's route gives no cut of these two
   representatives (`PMCuts.FacingLinear` fails);
2. `calCodiagOneLin` has linear guards and the same class as `calCodiagOne` (Result S at N: both
   relate `pair(⋆, ⋆)` to `⋆`, and nothing else);
3. the diagonal cuts `calCodiagOneLin`, an actual execution `E`, with no `HMGU`
   (`PMCuts.linearCutExecutions_holds`);
4. for every proof of the class-level interface, the class-level composite of the two given classes
   is `E`'s class (`ClassCategory.congruence_holds`), the identity's class on `1`.
Equalities of `≃_c`-classes. -/
theorem fixtureLinearRepresentativeCut :
    ¬ PMCuts.LinearGuards calCodiagOne.1 ∧ ¬ PMCuts.FacingLinear calDiagOne.1 calCodiagOne.1 ∧
      PMCuts.LinearGuards calCodiagOneLin.1 ∧
      ArrowQuotientHom.ofRep calCodiagOneLin = ArrowQuotientHom.ofRep calCodiagOne ∧
      ∃ E, CompositeExecution 1 calDiagOne.1 calCodiagOneLin.1 E ∧
        ∀ hcl : PMCuts.ClassExecutionsAt natSignature,
          ∃ hE : CaseArrow (arrowQuotientTyping (S := natSignature) .one .one) 0 1 E,
            ClassCategory.comp hcl (ArrowQuotientHom.ofRep calDiagOne)
                (ArrowQuotientHom.ofRep calCodiagOne) = ArrowQuotientHom.ofRep ⟨E, hE⟩ ∧
              ArrowQuotientHom.ofRep ⟨E, hE⟩ = NatHom.id .one := by
  have hu : IsValue natSignature .one unitTerm := .unit
  have hout : calDiagOne.1.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (pairTerm X X)) :=
    rayRef_cellSplit.mpr ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  have hin : calCodiagOne.1.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) (pairTerm X X)) :=
    rayRef_cellSplit.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  have hlin : PMCuts.LinearGuards calCodiagOneLin.1 :=
    PMCuts.linearGuards_cellSplit fun c hc => by
      rw [List.mem_singleton.mp hc]
      show (varOccurrences (pairTerm unitTerm unitTerm)).Nodup
      rw [varOccurrences_eq_nil_of_isValue
        (show IsValue natSignature (.prod .one .one) (pairTerm unitTerm unitTerm) from .pair hu hu)]
      exact .nil
  -- the relations of the three representatives
  have hcellD : ∀ c ∈ [((fun _ => some .one : SortCtx natSignature), (X : Term signature),
      pairTerm X X)], InT natSignature c.1 .one c.2.1 ∧
        InT natSignature c.1 (.prod .one .one) c.2.2 ∧
        ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := fun c hc => by
    have hv : InT natSignature (fun _ => some .one) .one X := .var ⟨rfl, ⟨_, hu⟩⟩
    rw [List.mem_singleton.mp hc]
    exact ⟨hv, .pair hv hv, fun x hx => (hasVar_pairTerm.mp hx).elim id id⟩
  have hcellC : ∀ c ∈ [((fun _ => some .one : SortCtx natSignature), pairTerm X X,
      (X : Term signature))], InT natSignature c.1 (.prod .one .one) c.2.1 ∧
        InT natSignature c.1 .one c.2.2 ∧ ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := fun c hc => by
    have hv : InT natSignature (fun _ => some .one) .one X := .var ⟨rfl, ⟨_, hu⟩⟩
    rw [List.mem_singleton.mp hc]
    exact ⟨.pair hv hv, hv, fun x hx => hasVar_pairTerm.mpr (.inl hx)⟩
  have hcellL : ∀ c ∈ [((fun _ => none : SortCtx natSignature), pairTerm unitTerm unitTerm,
      (unitTerm : Term signature))], InT natSignature c.1 (.prod .one .one) c.2.1 ∧
        InT natSignature c.1 .one c.2.2 ∧ ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := fun c hc => by
    rw [List.mem_singleton.mp hc]
    refine ⟨.pair .unit .unit, .unit, fun x hx => ?_⟩
    have hm := mem_varOccurrences_iff.mpr hx
    rw [varOccurrences_eq_nil_of_isValue hu] at hm
    exact nomatch hm
  have hrelD : ∀ x y, arrowQuotientRel .one (.prod .one .one) calDiagOne.1 x y ↔
      x = unitTerm ∧ y = pairTerm unitTerm unitTerm := fun x y => by
    refine (arrowRel_cellSplit_iff isValue_natValue rfl rfl hcellD).trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
      obtain rfl := List.mem_singleton.mp hc
      have h0 : σ 0 = unitTerm := eq_unitTerm_of_isValue_one (hσ 0 .one rfl)
      refine ⟨h0, ?_⟩
      rw [subst_pairTerm]
      show pairTerm (σ 0) (σ 0) = _
      rw [h0]
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, List.mem_singleton_self _, fun _ => unitTerm, fun _ s h => ?_, rfl, ?_⟩
      · cases Option.some.inj h
        exact hu
      · rw [subst_pairTerm]
        rfl
  have hrelC : ∀ x y, arrowQuotientRel (.prod .one .one) .one calCodiagOne.1 x y ↔
      x = pairTerm unitTerm unitTerm ∧ y = unitTerm := fun x y => by
    refine (arrowRel_cellSplit_iff isValue_natValue rfl rfl hcellC).trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
      obtain rfl := List.mem_singleton.mp hc
      have h0 : σ 0 = unitTerm := eq_unitTerm_of_isValue_one (hσ 0 .one rfl)
      refine ⟨?_, h0⟩
      rw [subst_pairTerm]
      show pairTerm (σ 0) (σ 0) = _
      rw [h0]
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, List.mem_singleton_self _, fun _ => unitTerm, fun _ s h => ?_, ?_, rfl⟩
      · cases Option.some.inj h
        exact hu
      · rw [subst_pairTerm]
        rfl
  have hrelL : ∀ x y, arrowQuotientRel (.prod .one .one) .one calCodiagOneLin.1 x y ↔
      x = pairTerm unitTerm unitTerm ∧ y = unitTerm := fun x y => by
    have hg : ∀ σ : Nat → Term signature, Term.subst σ unitTerm = unitTerm :=
      Term.subst_of_ground (ground_of_isValue hu)
    refine (arrowRel_cellSplit_iff isValue_natValue rfl rfl hcellL).trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, σ, -, rfl, rfl⟩
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨?_, hg σ⟩
      rw [subst_pairTerm, hg]
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, List.mem_singleton_self _, fun _ => unitTerm, fun _ _ h => ?_, ?_, hg _⟩
      · cases h
      · rw [subst_pairTerm, hg]
  have hclass : ArrowQuotientHom.ofRep calCodiagOneLin = ArrowQuotientHom.ofRep calCodiagOne :=
    ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr ((arrowQuotientSeparation_at natOracle _ _
      calCodiagOneLin calCodiagOne).mpr fun x y => (hrelL x y).trans (hrelC x y).symm)
  obtain ⟨E, hE⟩ := PMCuts.linearCutExecutions_holds.2.2 natSignature _ _ _ calDiagOne
    calCodiagOneLin hlin
  obtain ⟨hEc, hErel⟩ := arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue _ _ _
    calDiagOne calCodiagOneLin E hE
  refine ⟨fun h => not_linearTerm_pairTerm_X (h 0 0 _ hin),
    fun h => (h 0 1 _ 0 0 _ hout hin).elim not_linearTerm_pairTerm_X not_linearTerm_pairTerm_X,
    hlin, hclass, E, hE, fun hcl => ⟨hEc, ?_, ?_⟩⟩
  · rw [← hclass]
    exact congruence_holds hcl _ _ _ calDiagOne calCodiagOneLin E hE
  · refine ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr ((arrowQuotientSeparation_at natOracle _ _
      ⟨E, hEc⟩ (ArrowQuotientRep.id (arrowQuotientIdentity_at isValue_natValue) .one)).mpr
      fun x z => ?_)
    refine (hErel x z).trans ((arrowQuotientRel_idArrow .one x z).trans ?_).symm
    constructor
    · rintro ⟨rfl, hx⟩
      obtain rfl := eq_unitTerm_of_isValue_one hx
      exact ⟨pairTerm unitTerm unitTerm, (hrelD _ _).mpr ⟨rfl, rfl⟩, (hrelL _ _).mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨rfl, rfl⟩ := (hrelD x y).mp hxy
      obtain ⟨-, rfl⟩ := (hrelL _ z).mp hyz
      exact ⟨rfl, hu⟩

end ClassCategory

end TranscendentalSyntax.MLL.CaseTyped.Naturals
