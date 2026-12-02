import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺ with N: IF's IC5 in Terui's form, the closed points of a biorthogonal

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `teruiClosedPoints`, IF's IC5 in
Terui's form at every type of `M_c^N`, one of P3's "base at N, by instance" targets (the review of
#506, issuecomment-7339544419: "generalized grounding/IC").

**What it proves.**
- *Theorem 2's formula at one term* (`theorem2Formula_at_of_complement`): over any signature with
  inhabited bases, a point `[−o(t)]` is a member of `X^⊥⊥` iff `⟦t⟧` contains some `⟦x⟧` and lies in
  their union, as soon as the complement of `⟦t⟧` alone is empty or realisable. The base's
  `theorem2Formula_of_complements` asks it of every term of the sort, though its proof reads it at
  the tested term only; this is that proof, with the hypothesis at the one term.
- *The complement of a closed value is empty or realisable* (`complement_of_isValue`), over a finite
  signature with inhabited bases, at every sort, `N × N` included: a closed term repeats no
  variable. The base's `complements_of_not_repeatsInfiniteVar` asks for no repeated variable of an
  infinite sort in every term of the sort, which fails at `N × N`; its proof reads it at one sort
  context, the empty one here, where it is vacuous.
- *IF's IC5, Terui's form, at N* (`teruiClosedPoints_holds`): a closed value is in `X^⊥⊥` iff some
  point of `X` has it as its only instance, at every type of `M_c^N` and for every set of points.

**Source contract.** IF report ll. 97–98 and §1.9, ll. 402–403: "For every set X of numerals,
finite or infinite, ClosedPts(X^⊥⊥) = X … More generally, ClosedPts(X^⊥⊥) = ClosedPts(X), up to
≃_c, for every set of points of every sort, N × N included. Closed terms are linear, so the
complement of {c} is realisable"; VIF report l. 37 and l. 214; IF report §1.3, ll. 168–181 (IC7's
two directions, whose proofs these restate pointwise). Read-only in the Gate 0 notes
(reports/IF-final-report.md, reports/VIF-final-report.md).

**What is not claimed.** Theorem 2's formula for every term at `N × N`, which fails
(`notExactNatPair`, stated). The base's statements, which are unchanged.

**Choices made here.** None beyond the target's: "up to `≃_c`" is read by instance sets.

**Choice.** `theorem2Formula_at_of_complement`, `complement_of_isValue` and
`teruiClosedPoints_holds` use `Classical.choice`, as the base's exactness proofs do (a chosen value
of each sort, `Classical.byContradiction`, the classical sort oracle through
`unifiable_iff_exists_instanceSet_of_bases`).

**Ledger** (plan §4). Scope: naturals. Generated here: `teruiClosedPoints_holds` (G3.IC, given
S0.* and S3.N). Support, proved: `theorem2Formula_at_of_complement` and `complement_of_isValue`
(G3.exact, given S0.*), the pointwise forms of the base's IC7 lemmas.

**Imports.** `CaseTyped.Naturals.InternalCompletenessAt`, and through it N's values
(`natValueSubst`, `instanceSet_numeral_iff`'s module `CaseTyped.Naturals.Constructors`);
`CaseTyped.Exactness`, for the linear patterns (`exists_lpats`, `LPat.compList`, `LPat.toGuard`)
and the lemmas of Theorem 2's proof (`exists_instanceSet`, `isValue_valueOf`,
`unifiable_iff_exists_instanceSet_of_bases`, `exists_nodup_mem`), and through it
`CaseTyped.PointBiorthogonals` (`lists_of_testsOf_points`, `pSh_point_iff_of_testLists`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

section Pointwise

variable {S : SortSignature} {τ : CaseSort S.Base}

open Classical in
/-- **Theorem 2's formula at one term, from its complement** (support; ledger G3.exact, given S0.*;
IF report §1.3, l. 176): the base's `theorem2Formula_of_complements`, with (ii) at the tested term
only, which is all its proof reads. -/
theorem theorem2Formula_at_of_complement (hB : BasesInhabited S) (o : StableSite)
    (X : SortCtx S → Term signature → Prop) (hX : ∀ Γ x, X Γ x → InT S Γ τ x)
    {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t)
    (hc : ComplementEmptyOrRealisable S Γ τ t) :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o t) ↔
      (∃ Γ' x, X Γ' x ∧ ∀ v, InstanceSet S Γ' x v → InstanceSet S Γ t v) ∧
        ∀ v, InstanceSet S Γ t v → ∃ Γ' x, X Γ' x ∧ InstanceSet S Γ' x v := by
  have hd := isValue_valueOf hB
  have hinT : ∀ {Γ' x}, X Γ' x → InT S Γ' τ x := fun h => hX _ _ h
  constructor
  · intro hmem
    have hcov : ∀ v, InstanceSet S Γ t v → ∃ Γ' x, X Γ' x ∧ InstanceSet S Γ' x v := by
      intro v hv
      apply Classical.byContradiction
      intro hno
      have hval := isValue_of_instanceSet ht hv
      have hg : InT S (fun _ => none) τ v := isValue_iff_inT_none.mp hval
      let g : SortCtx S × Term signature := (fun _ => none, v)
      have hT₁ : testsOf (Location.single o τ) (pointsOf o X)
          ((familyConsumers o [g]).disjointUnion (blanks 1)) := by
        refine ⟨⟨(Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) hg hg).test,
          noInternalLinks_consumerBlank⟩, ?_⟩
        rintro _ ⟨Γ', x, hx, rfl⟩
        have hU := Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) (hinT hx) hg
        refine (pSh_iff_of_count hU ((shadowClassCount_of_testLists hU ?_
          Fixtures.testLists_consumerBlank).2 ⟨List.cons_ne_nil _ _, fun j q g' hg' hu => ?_⟩)).mpr
          rfl
        · rintro ⟨j, p, u, h⟩
          exact Bool.noConfusion (LocalisedStellar.siteRay_inj
            (Fixtures.rayRef_consumerBlank h).2.2).1
        · have hg'v : g' = v := (LocalisedStellar.siteRay_inj
            (Fixtures.rayRef_consumerBlank hg').2.2).2.2
          subst hg'v
          exact hno ⟨Γ', x, hx, instanceSet_of_unifiable hd (hinT hx) hval hu.symm⟩
      have hU := Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) ht hg
      have hc := (shadowClassCount_of_testLists hU (fun ⟨j, p, u, h⟩ => Bool.noConfusion
        (LocalisedStellar.siteRay_inj (Fixtures.rayRef_consumerBlank h).2.2).1)
        Fixtures.testLists_consumerBlank).1
        (.inr ⟨0, 0, v, guardAt_consumerBlank, (unifiable_of_instanceSet hv).symm⟩)
      exact absurd ((pSh_iff_of_count hU hc).mp (hmem.2 _ hT₁)) (by decide)
    refine ⟨?_, hcov⟩
    apply Classical.byContradiction
    intro hno
    have hout : ∀ Γ' x, X Γ' x → ∃ u, InstanceSet S Γ' x u ∧ ¬ InstanceSet S Γ t u :=
      fun Γ' x hx => Classical.byContradiction fun h => hno ⟨Γ', x, hx, fun u hu =>
        Classical.byContradiction fun hu' => h ⟨u, hu, hu'⟩⟩
    obtain ⟨v₀, hv₀t⟩ := exists_instanceSet hB Γ t
    obtain ⟨Γ₀, x₀, hx₀, -⟩ := hcov v₀ hv₀t
    obtain ⟨u₀, hu₀x, hu₀t⟩ := hout Γ₀ x₀ hx₀
    rcases hc with hall | ⟨G, hG, hws, hdisj, hGiff⟩
    · exact hu₀t (hall u₀ (isValue_of_instanceSet (hinT hx₀) hu₀x))
    · have hT₂ : testsOf (Location.single o τ) (pointsOf o X) (familyConsumers o G) := by
        refine ⟨⟨universeOne_familyConsumers hws, noInternalLinks_familyConsumers⟩, ?_⟩
        rintro _ ⟨Γ', x, hx, rfl⟩
        obtain ⟨u, hu, hut⟩ := hout Γ' x hx
        obtain ⟨-, g, hgG, hug⟩ := (hGiff u).mp ⟨isValue_of_instanceSet (hinT hx) hu, hut⟩
        exact psh_point_familyConsumers (hinT hx) hws hdisj hgG
          (unifiable_of_instanceSet_instanceSet hu hug)
      have hU := pairUniverseCore_familyConsumers (o := o) ht hws hdisj
      have hc' := (shadowClassCount_of_testLists hU noMinusRayAt_familyConsumers
        testLists_familyConsumers).2 ⟨fun h => hG (List.eq_nil_of_length_eq_zero
          (by have := congrArg List.length h; simpa using this)), fun j q g hg hu => ?_⟩
      · exact absurd ((pSh_iff_of_count hU hc').mp (hmem.2 _ hT₂)) (by decide)
      · obtain ⟨-, hj, he⟩ := rayRef_familyConsumers hg
        have hge : g = (G[j]'hj).2 := (LocalisedStellar.siteRay_inj he).2.2
        subst hge
        obtain ⟨w, hwt, hwg⟩ := (unifiable_iff_exists_instanceSet_of_bases hB ht
          (hws _ (List.getElem_mem hj))).mp hu
        exact ((hGiff w).mpr ⟨isValue_of_instanceSet ht hwt, _, List.getElem_mem hj, hwg⟩).2 hwt
  · rintro ⟨⟨Γ₁, x₁, hx₁, hsub⟩, hcov⟩
    refine ⟨universeOne_point ht, fun T hT => ?_⟩
    obtain ⟨hm, hU₁, cs, bl, hl⟩ := lists_of_testsOf_points hX hT hx₁
    have hver := fun {Δ : SortCtx S} {y : Term signature} (hy : InT S Δ τ y) =>
      pSh_point_iff_of_testLists hT.1 hm hU₁ hl hy
    have h₁ := (hver (hinT hx₁)).mp (hT.2 _ ⟨Γ₁, x₁, hx₁, rfl⟩)
    refine (hver ht).mpr ?_
    rcases h₁ with ⟨hc | ⟨j, q, g, hg, hu⟩, hbl⟩ | ⟨⟨hne, -⟩, hbl⟩
    · exact .inl ⟨.inl hc, hbl⟩
    · obtain ⟨-, Γg, hgT⟩ := siteRay_of_typed_single hT.1.1.1 hg
      obtain ⟨v, hv₁, hvg⟩ := (unifiable_iff_exists_instanceSet_of_bases hB (hinT hx₁) hgT).mp hu
      exact .inl ⟨.inr ⟨j, q, g, hg, unifiable_of_instanceSet_instanceSet (hsub v hv₁) hvg⟩, hbl⟩
    · refine .inr ⟨⟨hne, fun j q g hg hu => ?_⟩, hbl⟩
      obtain ⟨-, Γg, hgT⟩ := siteRay_of_typed_single hT.1.1.1 hg
      obtain ⟨v, hvt, hvg⟩ := (unifiable_iff_exists_instanceSet_of_bases hB ht hgT).mp hu
      obtain ⟨Γ', x, hx, hvx⟩ := hcov v hvt
      rcases (hver (hinT hx)).mp (hT.2 _ ⟨Γ', x, hx, rfl⟩) with ⟨-, h0⟩ | ⟨⟨-, hno'⟩, -⟩
      · omega
      · exact hno' j q g hg (unifiable_of_instanceSet_instanceSet hvx hvg)

/-- **The complement of a closed value is empty or realisable** (support; ledger G3.exact, given
S0.*; IF report l. 403, "Closed terms are linear, so the complement of {c} is realisable"): over a
finite signature with inhabited bases, at every sort. The base's
`complements_of_not_repeatsInfiniteVar`, at the empty sort context, where no term repeats a sorted
variable. -/
theorem complement_of_isValue (hB : BasesInhabited S) (hfc : FiniteCtors S) {v : Term signature}
    (hv : IsValue S τ v) : ComplementEmptyOrRealisable S (fun _ => none) τ v := by
  have ht : InT S (fun _ => none) τ v := isValue_iff_inT_none.mp hv
  obtain ⟨cs₀, hcs₀⟩ := hfc
  obtain ⟨cs, hnd, hmem⟩ := exists_nodup_mem cs₀
  have hcs : ∀ c, c ∈ cs := fun c => (hmem c).mpr (hcs₀ c)
  have hfin : ∀ t', InT S (fun _ => none) τ t' → ∀ y s, (fun _ => none : SortCtx S) y = some s →
      2 ≤ (varOccurrences t').count y → FiniteSort S s := fun _ _ _ _ hy => nomatch hy
  obtain ⟨A, hA, hAs⟩ := exists_lpats hB hfin _ v (Nat.le_refl _) ht
  have hD := LPat.hasSort_compList (cs := cs) hA
  have hDsem : ∀ w, IsValue S τ w →
      ((∃ P ∈ LPat.compList cs τ A, P.Sem w) ↔ ¬ InstanceSet S (fun _ => none) v w) :=
    fun w hw => (LPat.sem_compList hcs hA hw).trans ⟨fun h hi => let ⟨P, hP, hs⟩ := (hAs w).mp hi;
      h P hP hs, fun h P hP hs => h ((hAs w).mpr ⟨P, hP, hs⟩)⟩
  let L := (LPat.compList cs τ A).filter LPat.voidFreeB
  have hL : ∀ P ∈ L, P ∈ LPat.compList cs τ A ∧ P.VoidFree := fun P hP =>
    ⟨(List.mem_filter.mp hP).1, LPat.voidFreeB_iff.mp (List.mem_filter.mp hP).2⟩
  have hLsem : ∀ w, (∃ P ∈ L, P.Sem w) ↔ ∃ P ∈ LPat.compList cs τ A, P.Sem w := fun w =>
    ⟨fun ⟨P, hP, hs⟩ => ⟨P, (hL P hP).1, hs⟩, fun ⟨P, hP, hs⟩ => ⟨P, List.mem_filter.mpr
      ⟨hP, LPat.voidFreeB_iff.mpr (Classical.byContradiction fun hvf =>
        LPat.not_sem_of_not_voidFree hvf w hs)⟩, hs⟩⟩
  have hguard : ∀ P ∈ L, InT S P.toGuard.1 τ P.toGuard.2 := fun P hP =>
    LPat.inT_toGuard hB (hD P (hL P hP).1) (hL P hP).2
  have hguardSem : ∀ P ∈ L, ∀ w, InstanceSet S P.toGuard.1 P.toGuard.2 w ↔ P.Sem w :=
    fun P hP => LPat.instanceSet_toGuard_iff hB (hD P (hL P hP).1) (hL P hP).2
  by_cases hLe : L = []
  · left
    intro w hw
    apply Classical.byContradiction
    intro hwt
    obtain ⟨P, hP, _⟩ := (hLsem w).mpr ((hDsem w hw).mpr hwt)
    rw [hLe] at hP
    exact absurd hP List.not_mem_nil
  · right
    refine ⟨L.map LPat.toGuard, fun h => hLe (List.map_eq_nil_iff.mp h), fun g hg => ?_, ?_,
      fun w => ⟨fun ⟨hw, hwt⟩ => ?_, fun ⟨hw, g, hg, hgw⟩ => ?_⟩⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hg
      exact hguard P hP
    · refine List.pairwise_map.mpr (((LPat.disj_compList hcs hnd hA).filter _).imp_of_mem
        fun hP hQ hPQ hu => ?_)
      obtain ⟨w, hwP, hwQ⟩ := (unifiable_iff_exists_instanceSet_of_bases hB (hguard _ hP)
        (hguard _ hQ)).mp hu
      exact hPQ w ⟨(hguardSem _ hP w).mp hwP, (hguardSem _ hQ w).mp hwQ⟩
    · obtain ⟨P, hP, hs⟩ := (hLsem w).mpr ((hDsem w hw).mpr hwt)
      exact ⟨hw, P.toGuard, List.mem_map.mpr ⟨P, hP, rfl⟩, (hguardSem P hP w).mpr hs⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hg
      exact ⟨hw, (hDsem w hw).mp ((hLsem w).mp ⟨P, hP, (hguardSem P hP w).mp hgw⟩)⟩

end Pointwise

/-! ## At N -/

/-- **A closed value's instance set is itself, under any sort context of N's signature** (support;
ledger S0.pres): a closed sorted substitution exists (`natValueSubst`) and fixes it. -/
theorem instanceSet_isValue_iff {Γ : SortCtx natSignature} {τ : CaseSort natSignature.Base}
    {v w : Term signature} (hv : IsValue natSignature τ v) :
    InstanceSet natSignature Γ v w ↔ w = v := by
  have hg : Term.Ground v := ground_of_isValue hv
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Term.subst_of_ground hg θ
  · rintro rfl
    exact ⟨natValueSubst Γ, closedSorted_natValueSubst Γ, Term.subst_of_ground hg _⟩

/-- **`teruiClosedPoints`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IF report ll.
97–98, ll. 402–403; VIF report l. 37): at every type of `M_c^N`, Theorem 2's formula at the closed
point, whose complement is realisable (`complement_of_isValue`), says that `⟦v⟧ = {v}` contains some
`⟦x⟧`, nonempty, and lies in their union: some point of `X` has `v` as its only instance. -/
theorem teruiClosedPoints_holds : teruiClosedPoints := by
  intro τ o X hX Γ v hv
  have hvΓ : InT natSignature Γ τ v := InTWith.mono (fun _ _ h => h.elim) hv
  have hc₀ := complement_of_isValue basesInhabited_nat finiteCtors_nat hv
  have hsame : ∀ w, InstanceSet natSignature Γ v w ↔
      InstanceSet natSignature (fun _ => none) v w := fun w =>
    (instanceSet_isValue_iff hv).trans (instanceSet_isValue_iff hv).symm
  have hc : ComplementEmptyOrRealisable natSignature Γ τ v := by
    rcases hc₀ with hall | ⟨G, hG, hws, hdisj, hGiff⟩
    · exact .inl fun w hw => (hsame w).mpr (hall w hw)
    · exact .inr ⟨G, hG, hws, hdisj, fun w =>
        (and_congr Iff.rfl (not_congr (hsame w))).trans (hGiff w)⟩
  have hformula := theorem2Formula_at_of_complement basesInhabited_nat o X hX hvΓ hc
  constructor
  · rintro ⟨-, hmem⟩
    obtain ⟨⟨Γ', x, hx, hsub⟩, -⟩ := hformula.mp hmem
    refine ⟨Γ', x, hx, fun w => ⟨fun hw => (instanceSet_isValue_iff hv).mp (hsub w hw), ?_⟩⟩
    rintro rfl
    obtain ⟨u, hu⟩ := exists_instanceSet basesInhabited_nat Γ' x
    have hu' := (instanceSet_isValue_iff hv).mp (hsub u hu)
    exact hu' ▸ hu
  · rintro ⟨Γ', x, hx, hxv⟩
    refine ⟨hvΓ, hformula.mpr ⟨⟨Γ', x, hx, fun w hw => (instanceSet_isValue_iff hv).mpr
      ((hxv w).mp hw)⟩, fun w hw => ⟨Γ', x, hx, (hxv w).mpr ((instanceSet_isValue_iff hv).mp hw)⟩⟩⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
