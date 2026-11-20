import TranscendentalSyntax.LinearFreezing
import TranscendentalSyntax.LocatedDenotationalCut

/-!
# Freezing observed: an internal link executes away, a test meets a surviving free ray

A calibration of `LinearFreezing` (#320) for #58's C3 programme, asked for by #320's review
(section 3). A reconstruction (#58's evidence label 6), on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base
(finite support, at most one partner for each ray, finitely many correct saturated classes, the
counting-classes reading).

**The instance** (`freezing_instance`). For four sites `a, b, c, d` as in #312's
`StableTripleSites`:
- `R = [+a(X), +b(X)] + [−b(X), −c(X)]` (`R`, #317's `stablePair` with these polarities) has one
  internal link, at `b`, and two free rays, `+a` and `−c`;
- `T = [+c(X), +d(X)]` (`T`) meets the surviving free ray `−c`;
- `O_L R T` (`orthogonal_R_T`): `R ⊎ T` is a presentation of #312's axiom–cut–axiom composite,
  which lies in `𝒰_L` at `L = {a, d} ∪ {b, c}` (`stableTriple_linearAt`);
- `Ex(R)` is `[+a(X), −c(X)]` up to equivalence of presentations (`execution_R`, by #317's
  `stablePair_execution`): the link at `b` has executed away and has no successor in `Ex(R)`
  (`rayInjectiveExecutionRaw_no_dependencyEdge`);
- `O_L (Ex R) T` follows from `Locations.OrthogonalLinearAt.executionRaw`, applied with its
  hypotheses discharged here: the selection `selectStable` closed under `op`, the stable
  locations colour-separated, `R` and `T` objective, `R` with one variable in every ray. So
  `[+a(X), −c(X)] ⊎ T` lies in `𝒰_L` (`orthogonal_normalForm_T`), and `−c` and `+c` are linked
  there (`surviving_link`).

**The converse fails** (`converse_fails`). With `T′ = [+b(X)]`, a test meeting the internal ray
`−b`: `R ⊎ T′` gives `−b` two partners, so `O_L R T′` fails, while `[+a(X), −c(X)] ⊎ T′` has no
link and lies in `𝒰_L`, and so does `Ex(R) ⊎ T′`. This is the one-way direction of #320's
statement, in Lean on one instance.

**What is not claimed.** No denotational cut and no membership of an interpretation: `T` and `T′`
are constellations, not tests of a named behaviour. Nothing about the flip.
-/

namespace TranscendentalSyntax.MLL.LinearFreezingExamples

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
variable {a b c d : StableSite}

/-- **`R = [+a(X), +b(X)] + [−b(X), −c(X)]`**: one internal link at `b`. -/
abbrev R (a b c : StableSite) : RawConstellation signature := stablePair true true false a b c

/-- **The test `T = [+c(X), +d(X)]`**, at the free ray `−c` of `R`. -/
def T (c d : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (stableRay true c) (stableRay true d)]

/-- **The executed `R`**: `[+a(X), −c(X)]`. -/
def normalForm (a c : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (stableRay true a) (stableRay false c)]

/-- The sites of the instance. -/
abbrev L (a b c d : StableSite) : StableSite → Prop :=
  sitesUnion (fun ℓ => ℓ = a ∨ ℓ = d) (fun ℓ => ℓ = b ∨ ℓ = c)

/-- **`R ⊎ T` presents #312's axiom–cut–axiom composite.** -/
noncomputable def union_equiv (a b c d : StableSite) :
    ((R a b c).disjointUnion (T c d)).PresentationEquiv (stableTriple a b c d) :=
  (RawConstellation.ofListAppend
    [stableTripleStar a b c d 0, stableTripleStar a b c d 1] [stableTripleStar a b c d 2]).symm

/-- **`O_L R T`.** -/
theorem orthogonal_R_T (h : StableTripleSites a b c d) :
    stableLocations.OrthogonalLinearAt selectStable (L a b c d) (R a b c) (T c d) := by
  have ht := stableTriple_linearAt h
  exact ⟨((baseUniverse_linearConstellations selectStable).congr (union_equiv a b c d).symm).mp
    ht.1, Locations.LocatedAt.of_presentationEquiv (union_equiv a b c d).symm ht.2⟩

private theorem objective_left {X Y : RawConstellation signature}
    (h : (X.disjointUnion Y).Objective) : X.Objective :=
  fun r => h (r.relabel (RawConstellation.disjointUnion_even X Y _))

private theorem objective_right {X Y : RawConstellation signature}
    (h : (X.disjointUnion Y).Objective) : Y.Objective :=
  fun r => h (r.relabel (RawConstellation.disjointUnion_odd X Y _))

theorem objective_R_T : ((R a b c).disjointUnion (T c d)).Objective :=
  RawConstellation.Objective.of_presentationEquiv (union_equiv a b c d).symm stableTriple_objective

/-- **`Ex(R)` is `[+a(X), −c(X)]`**, up to equivalence of presentations (`stablePair_execution`). -/
theorem execution_R (h : StableTripleSites a b c d) :
    (rayInjectiveExecutionRaw hMGU (R a b c) selectStable).PresentationEquivalent
      (normalForm a c) :=
  stablePair_execution ⟨h.ab, h.bc.symm, h.ac⟩ hMGU

/-- **Freezing on the instance: `O_L (Ex R) T`**, by `Locations.OrthogonalLinearAt.executionRaw`,
with its hypotheses: `selectStable` closed under `op`, colour-separated stable locations, `R` and
`T` objective, `R` with one variable in every ray, and `O_L R T`. -/
theorem freezing_instance (h : StableTripleSites a b c d) :
    stableLocations.OrthogonalLinearAt selectStable (L a b c d)
      (rayInjectiveExecutionRaw hMGU (R a b c) selectStable) (T c d) :=
  Locations.OrthogonalLinearAt.executionRaw hMGU selectStable_opClosed
    stableLocations_colourSeparated (objective_left (X := R a b c) (Y := T c d) objective_R_T)
    (objective_right (X := R a b c) (Y := T c d) objective_R_T) stablePair_oneVariable (orthogonal_R_T h)

include hMGU in
/-- **So the normal form `[+a(X), −c(X)]` and `T` are orthogonal for `O_L`.** -/
theorem orthogonal_normalForm_T (h : StableTripleSites a b c d) :
    stableLocations.OrthogonalLinearAt selectStable (L a b c d) (normalForm a c) (T c d) := by
  obtain ⟨e⟩ := execution_R hMGU h
  exact ((Locations.isPole_universeAt (baseUniverse_linearConstellations selectStable) _).congr
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))).mp (freezing_instance hMGU h)

/-- **The internal link has executed away**: `Ex(R)` has no link. -/
theorem execution_unlinked :
    DependencyEdge (rayInjectiveExecutionRaw hMGU (R a b c) selectStable) selectStable → False :=
  rayInjectiveExecutionRaw_no_dependencyEdge hMGU _ _

/-- **And the test meets the surviving free ray**: `−c(X)` and `+c(X)` are linked. -/
theorem surviving_link : Dual selectStable (stableRay false c) (stableRay true c) :=
  dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩

/-! ## The converse fails -/

/-- **`T′ = [+b(X)]`**, a test meeting the internal ray `−b` of `R`. -/
def T' (b : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [⟨1, fun _ => stableRay true b⟩]

/-- **`R ⊎ T′` gives `−b` two partners**, so `O_L R T′` fails. -/
theorem not_orthogonal_R_T' {L' : StableSite → Prop} :
    ¬ stableLocations.OrthogonalLinearAt selectStable L' (R a b c) (T' b) := by
  intro h
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp h.1.2.1
  have e := hone (2, 0) (0, 1) (1, 0) (stableRay false b) (stableRay true b) (stableRay true b)
    rfl rfl rfl (dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩)
    (dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩)
  simp at e

/-- The rays of `[+a(X), −c(X)] ⊎ [+b(X)]`. -/
private theorem rays_normalForm_T' {k : Nat} (r : IndexedRay ((normalForm a c).disjointUnion (T' b)) k) :
    r.value = stableRay true a ∨ r.value = stableRay false c ∨ r.value = stableRay true b := by
  have hr := r.rayRef_eq
  rw [RawConstellation.rayRef_disjointUnion] at hr
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at hr
    unfold normalForm RawConstellation.rayRef at hr
    have hk' : k / 2 = 0 ∨ 0 < k / 2 := by omega
    rcases hk' with hk' | hk'
    · rw [hk'] at hr
      have hm : r.index.val = 0 ∨ r.index.val = 1 ∨ 1 < r.index.val := by omega
      rcases hm with hm | hm | hm <;>
        simp [hm, RawConstellation.ofList, binaryStar] at hr
      · exact .inl hr.symm
      · exact .inr (.inl hr.symm)
      · exact absurd hr.1 (by omega)
    · simp [RawConstellation.ofList, show k / 2 ≠ 0 by omega] at hr
  · simp only [hk, ↓reduceIte] at hr
    unfold T' RawConstellation.rayRef at hr
    have hk' : k / 2 = 0 ∨ 0 < k / 2 := by omega
    rcases hk' with hk' | hk'
    · rw [hk'] at hr
      have hm : r.index.val = 0 ∨ 0 < r.index.val := by omega
      rcases hm with hm | hm <;> simp [hm, RawConstellation.ofList] at hr
      · exact .inr (.inr hr.symm)
      · exact absurd hr.1 (by omega)
    · simp [RawConstellation.ofList, show k / 2 ≠ 0 by omega] at hr

/-- **`[+a(X), −c(X)] ⊎ [+b(X)]` has no link.** -/
theorem normalForm_T'_unlinked (h : StableTripleSites a b c d) :
    DependencyEdge ((normalForm a c).disjointUnion (T' b)) selectStable → False := by
  intro e
  have hd := e.dual
  rcases rays_normalForm_T' e.left with h₁ | h₁ | h₁ <;>
    rcases rays_normalForm_T' e.right with h₂ | h₂ | h₂ <;>
    rw [h₁, h₂, dual_stableRay_iff] at hd <;> simp at hd
  all_goals
    have := h.ac
    have := h.bc
    simp_all

/-- **But `[+a(X), −c(X)] ⊎ [+b(X)]` lies in `𝒰_L`**: it has no link. -/
theorem orthogonal_normalForm_T' (h : StableTripleSites a b c d) :
    stableLocations.OrthogonalLinearAt selectStable (L a b c d) (normalForm a c) (T' b) := by
  have hno := normalForm_T'_unlinked h
  have hone : ((normalForm a c).disjointUnion (T' b)).AtMostOnePartner selectStable :=
    fun r s _ hs _ => (hno ⟨_, _, r, s, hs⟩).elim
  have hloc : stableLocations.LocatedAt (L a b c d) selectStable
      ((normalForm a c).disjointUnion (T' b)) := by
    intro k r _
    rcases rays_normalForm_T' r with hv | hv | hv <;> rw [hv]
    · exact ⟨a, Or.inl (Or.inl rfl), stableRay_at _ _⟩
    · exact ⟨c, Or.inr (Or.inr rfl), stableRay_at _ _⟩
    · exact ⟨b, Or.inr (Or.inl rfl), stableRay_at _ _⟩
  have hN : ((normalForm a c).disjointUnion (T' b)).SupportBelow 2 := by
    intro k hk
    rcases Nat.mod_two_eq_zero_or_one k with h₂ | h₂
    · rw [RawConstellation.disjointUnion_of_even _ _ h₂] at hk
      have := RawConstellation.ofList_isSome_iff.mp hk
      simp at this
      omega
    · rw [RawConstellation.disjointUnion_of_odd _ _ h₂] at hk
      have := RawConstellation.ofList_isSome_iff.mp hk
      simp at this
      omega
  exact ⟨⟨⟨2, hN⟩, hone, (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    hN hone hloc.renamingLinked).mpr fun t _ _ => (hno t.link).elim⟩, hloc⟩

/-- **The converse of freezing fails on the instance**: `O_L R T′` fails, while
`O_L [+a(X), −c(X)] T′` and `O_L (Ex R) T′` hold. -/
theorem converse_fails (h : StableTripleSites a b c d) :
    ¬ stableLocations.OrthogonalLinearAt selectStable (L a b c d) (R a b c) (T' b) ∧
      stableLocations.OrthogonalLinearAt selectStable (L a b c d) (normalForm a c) (T' b) ∧
      stableLocations.OrthogonalLinearAt selectStable (L a b c d)
        (rayInjectiveExecutionRaw hMGU (R a b c) selectStable) (T' b) := by
  refine ⟨not_orthogonal_R_T', orthogonal_normalForm_T' h, ?_⟩
  obtain ⟨e⟩ := execution_R hMGU h
  exact ((Locations.isPole_universeAt (baseUniverse_linearConstellations selectStable) _).congr
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))).mpr (orthogonal_normalForm_T' h)

end TranscendentalSyntax.MLL.LinearFreezingExamples
