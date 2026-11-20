import Calibration.AdjunctionCounterexample
import Calibration.LinearLocatedExamples
import Calibration.StuckStarCounterexample
import TranscendentalSyntax.LinearTrefoil

/-!
# Colour-separated linear triples: a non-vacuous instance, and sharpness

Calibrations of `LinearTrefoil` (#58, C3). There, a triple `(Φf, Φa, Φb)` whose union is a
colour-separated linear pair (`Locations.LinearPair S L (Φf ⊎ Φa) Φb`) satisfies ES2022 Thm 5.20
(thesis §69.43), Thm 5.21 and Cor 5.22 (thesis §69.46): on sets of entries for `⊥^fin` and
`⊥^1`, and counting classes for `⊥^fin`. That condition is a further restriction (#58's evidence
label 6), not the printed premises (ES2022 Def 3.15, thesis §64.7); it is sufficient, and not shown
necessary.

**Non-vacuity** (`NonVacuous`). `Φf = [−c(X), +e(X)]`, `Φa = [+c(X)]` and `Φb = [−e(X)]`, #292's
pair `LinearLocatedExamples.P`, `LinearLocatedExamples.R` split as a triple. Its union is a
colour-separated linear pair (`NonVacuous.triple`). The variable `X` of `Φf` crosses the split: its
ray `−c(X)` is linked to `Φa` and its ray `+e(X)` to `Φb`. So the triple violates Def 3.15's and
§64.7's premises as read (`LinearLocatedExamples.shared_variable`, a reading, since neither is
formalised), and yet it satisfies the hypothesis, and the three displayed `⊥^fin` predicates are true: `Φf ⊥^fin Φa ⊎ Φb`,
`Φf ⊥^fin Ex(Φa ⊎ Φb)` and `Ex(Φf ⊎ Φa) ⊥^fin Φb`, on sets of entries and counting classes
(`NonVacuous.orthogonalFin`, `NonVacuous.orthogonalFinClasses`). No separate positive `⊥^1`
witness, and no explicit comparison of entries for associativity, is computed here; the general
theorems cover them.

**Sharpness**, on the known counterexamples, each of which breaks one part of the condition:
- **#290's triple is linear but not located** (`Renaming`). `Φf = [−c(X), +e(X)]`, `Φa = [+c(a)]`
  and `Φb = [−e(b)] + [d]` (`LocatedBehavioursExamples`): every ray of the union has at most one
  partner (`Renaming.union_atMostOnePartner`), but the inner link is not a renaming, so
  `Φf ⊎ Φa` is located for no system of locations and the triple is not a colour-separated linear
  pair (`Renaming.not_linearPair`). ES2022 Cor 5.22 fails for it, for `⊥^1` on sets of entries
  (`LocatedBehavioursExamples.adjunction_fails`).
- **The stuck star is located but not linear** (`Stuck`). With `Φf = [+b, +b′]`,
  `Φa = [−c, +c, +c, +e]` and `Φb = [−b, −b′, −e]` (`StuckStarCounterexample`), the `−c` of `Φa`
  has two partners (`Stuck.not_atMostOnePartner`), so the triple is not a colour-separated linear
  pair (`Stuck.not_linearPair`). ES2022 Cor 5.22 fails for it, for `⊥^fin` on sets of entries and
  counting classes (`Stuck.adjunction_fails`, `Stuck.adjunction_fails_classes`), from #291's
  failure of execution invariance.
- **#283's triples have two partners** (`Competing`). In both of `AdjunctionCounterexample`'s
  triples, which meet the printed premises as read and fail the adjunction, `Φf`'s `+c` is dual to
  a ray of `Φa` and to one of `Φb` (`Competing.sets_not_atMostOnePartner`,
  `Competing.classes_not_atMostOnePartner`), so neither is a colour-separated linear pair, for any
  system of locations (`Competing.sets_not_linearPair`, `Competing.classes_not_linearPair`).

What this does not show: that `Locations.LinearPair` is necessary; anything for `O_L` or `O¹_L`;
ES2022 Prop 5.23 for behaviours relative to `𝒰_SN`.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), under `hMGU`, on sets of
entries and counting classes, every colour selected. A calibration for #58 (C3).
-/

namespace TranscendentalSyntax.SourceStellar.LinearTrefoilExamples

/-! ## Non-vacuity: a triple whose variable crosses the split -/

namespace NonVacuous

open LocatedBehavioursExamples (σ S starCE starPC Λ)

/-- `Φf = [−c(X), +e(X)]`. -/
def Φf : RawConstellation σ := RawConstellation.ofList [starCE]

/-- `Φa = [+c(X)]`. -/
def Φa : RawConstellation σ := RawConstellation.ofList [starPC]

/-- `Φb = [−e(X)]`, #292's `R`. -/
abbrev Φb : RawConstellation σ := LinearLocatedExamples.R

/-- **#292's `P` is `Φf ⊎ Φa`**, up to presentation. -/
noncomputable def splitP : LinearLocatedExamples.P.PresentationEquiv (Φf.disjointUnion Φa) :=
  RawConstellation.ofListAppend [starCE] [starPC]

/-- **The union of the triple is a colour-separated linear pair**, at both locations. -/
theorem triple : Λ.LinearPair S (fun _ => True) (Φf.disjointUnion Φa) Φb :=
  LinearLocatedExamples.pair.of_presentationEquiv
    (splitP.disjointUnion (RawConstellation.PresentationEquiv.refl _))
    (RawConstellation.Objective.of_presentationEquiv splitP LinearLocatedExamples.P_objective)
    LinearLocatedExamples.R_objective

variable (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The three displayed `⊥^fin` predicates are true, on sets of entries**: `Φf ⊥ Φa ⊎ Φb`,
`Φf ⊥ Ex(Φa ⊎ Φb)` and `Ex(Φf ⊎ Φa) ⊥ Φb`. The last is #292's `executed_orthogonal`, as
`Ex(Φf ⊎ Φa)` presents `Ex(P)`; the adjunction and the trefoil give the other two. -/
theorem orthogonalFin :
    OrthogonalFin hMGU S Φf (Φa.disjointUnion Φb) ∧
      OrthogonalFin hMGU S Φf (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) ∧
      OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv (A := S) hMGU splitP
  have h : OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
    ((isPole_normalisingEntries hMGU).rel_congr
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))).mp
      (LinearLocatedExamples.executed_orthogonal hMGU).2
  exact ⟨(triple.adjunction_orthogonalFin hMGU).mpr h, (triple.trefoil_orthogonalFin hMGU).mpr h, h⟩

/-- **And counting classes.** -/
theorem orthogonalFinClasses :
    OrthogonalFinClasses S Φf (Φa.disjointUnion Φb) ∧
      OrthogonalFinClasses S Φf (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) ∧
      OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv (A := S) hMGU splitP
  have h : OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
    (isPole_normalisingClasses.rel_congr
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))).mp
      (LinearLocatedExamples.executed_orthogonal hMGU).1
  exact ⟨(triple.adjunction_orthogonalFinClasses hMGU).mpr h,
    (triple.trefoil_orthogonalFinClasses hMGU).mpr h, h⟩

end NonVacuous

/-! ## Sharpness: #290's triple is linear but not located -/

namespace Renaming

open LocatedBehavioursExamples

/-- `Q = [−c(X), +e(X)] + [+c(a)] + [−e(b)]` has at most one partner for each ray. -/
theorem Q_atMostOnePartner : Q.AtMostOnePartner S := by
  intro i j j' r s s' hs hs'
  obtain ⟨kr, vr⟩ := Q_ray_cases r
  obtain ⟨ks, vs⟩ := Q_ray_cases s
  obtain ⟨ks', vs'⟩ := Q_ray_cases s'
  have h1 := partner_of_dual kr ks (.inl (vr ▸ vs ▸ hs))
  have h2 := partner_of_dual kr ks' (.inl (vr ▸ vs' ▸ hs'))
  have := h1.trans h2.symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The union of #290's triple has at most one partner for each ray**: it presents `Q ⊎ [d]`, and
`d` is uncoloured. -/
theorem union_atMostOnePartner : ((Φf.disjointUnion Φa).disjointUnion R).AtMostOnePartner S :=
  RawConstellation.AtMostOnePartner.of_presentationEquiv
    (((RawConstellation.ofListAppend [starCE, starCA, starEB] [starD]).symm.trans
      (RawConstellation.ofListAppend [starCE, starCA] [starEB, starD])).trans
      (fa_equiv.disjointUnion (RawConstellation.PresentationEquiv.refl R)))
    (RawConstellation.AtMostOnePartner.disjointUnion Dc_noSelectedRay.noLinkAcross
      Q_atMostOnePartner fun r _ _ hs _ => (Dc_noSelectedRay r hs.1).elim)

/-- **But it is not a colour-separated linear pair, for any system of locations**: `Φf ⊎ Φa`
presents `P`, which is located for none (`not_locatedAt`). -/
theorem not_linearPair {Loc : Type} (Λ' : Locations σ Loc) (L : Loc → Prop) :
    ¬ Λ'.LinearPair S L (Φf.disjointUnion Φa) R := fun h =>
  not_locatedAt Λ' L (Locations.LocatedAt.of_presentationEquiv fa_equiv.symm h.located_left)

end Renaming

/-! ## Sharpness: the stuck star is located but not linear -/

namespace Stuck

open StuckStarCounterexample

/-- **The union of the stuck star's triple `(G, K, R)` has a ray with two partners**: `K`'s `−c`, at
position `0`, is dual to its `+c` at positions `1` and `2`. -/
theorem not_atMostOnePartner : ¬ ((Gc.disjointUnion Kc).disjointUnion R).AtMostOnePartner S :=
  fun h => by
    have hK : ((Gc.disjointUnion Kc).disjointUnion R) 2 = some starK := rfl
    have hp : (1 : Nat) = 2 := (h (⟨4, starK.2, hK, 0⟩ : IndexedRay _ 2)
      (⟨4, starK.2, hK, 1⟩ : IndexedRay _ 2) (⟨4, starK.2, hK, 2⟩ : IndexedRay _ 2)
      (dual_ray_iff.mpr ⟨rfl, rfl⟩) (dual_ray_iff.mpr ⟨rfl, rfl⟩)).2
    omega

/-- **So it is not a colour-separated linear pair, for any system of locations.** -/
theorem not_linearPair {Loc : Type} (Λ' : Locations σ Loc) (L : Loc → Prop) :
    ¬ Λ'.LinearPair S L (Gc.disjointUnion Kc) R :=
  fun h => not_atMostOnePartner h.linear

variable (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **ES2022 Cor 5.22 fails for it, for `⊥^fin` on sets of entries**: by union invariance, the
adjunction for `(G, K, R)` would be #291's execution invariance for `(G ⊎ K, R)`, which fails
(`not_seesExecution`). -/
theorem adjunction_fails :
    ¬ (OrthogonalFin hMGU S Gc (Kc.disjointUnion R) ↔
      OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Gc.disjointUnion Kc) S) R) :=
  fun h => not_seesExecution hMGU
    (((isPole_normalisingEntries hMGU).rel_congr
      (RawConstellation.disjointUnion_assoc Gc Kc R)).trans h)

/-- **And counting classes** (`not_seesExecution_classes`). -/
theorem adjunction_fails_classes :
    ¬ (OrthogonalFinClasses S Gc (Kc.disjointUnion R) ↔
      OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Gc.disjointUnion Kc) S) R) :=
  fun h => not_seesExecution_classes hMGU
    ((isPole_normalisingClasses.rel_congr (RawConstellation.disjointUnion_assoc Gc Kc R)).trans h)

end Stuck

/-! ## Sharpness: #283's triples have two partners -/

namespace Competing

/-- **The union of #283's triple on sets of entries, `[+c]`, `[−c]`, `[−c]`, has a ray with two
partners**: `Φf`'s `+c` is dual to the `−c` of `Φa` and of `Φb`. -/
theorem sets_not_atMostOnePartner :
    ¬ ((AssociativityCounterexample.Φ1.disjointUnion AssociativityCounterexample.Φ2).disjointUnion
      AssociativityCounterexample.Φ3).AtMostOnePartner SharedRayCounterexample.S := by
  rw [AssociativityCounterexample.union12_eq, SharedRayCounterexample.union_eq]
  intro h
  have hp := (h (SharedRayCounterexample.link _ 0 2 rfl rfl).left
    (SharedRayCounterexample.link _ 0 2 rfl rfl).right
    (SharedRayCounterexample.link _ 0 1 rfl rfl).right SharedRayCounterexample.dual_ray
    SharedRayCounterexample.dual_ray).1
  exact absurd hp (by decide)

/-- **So it is not a colour-separated linear pair, for any system of locations.** -/
theorem sets_not_linearPair {Loc : Type} (Λ : Locations SharedRayCounterexample.σ Loc)
    (L : Loc → Prop) :
    ¬ Λ.LinearPair SharedRayCounterexample.S L
      (AssociativityCounterexample.Φ1.disjointUnion AssociativityCounterexample.Φ2)
      AssociativityCounterexample.Φ3 :=
  fun h => sets_not_atMostOnePartner h.linear

open BehavioursClassesExamples in
/-- **The union of #283's triple counting classes, `[+c, +d]`, `[−c]`, `[−c, −d]`, has a ray with
two partners**: `Φf`'s `+c` is dual to the `−c` of `Φa` and to that of `Φb`. -/
theorem classes_not_atMostOnePartner :
    ¬ ((AdjunctionCounterexample.Classes.Φf.disjointUnion
      AdjunctionCounterexample.Classes.Φa).disjointUnion
        AdjunctionCounterexample.Classes.Φb).AtMostOnePartner S := by
  rw [AdjunctionCounterexample.Classes.union_fa]
  intro h
  have h0 : (Φ.disjointUnion Φ') 0 = some (pair true) := rfl
  have h1 : (Φ.disjointUnion Φ') 1 = some (pair false) := rfl
  have h2 : (Φ.disjointUnion Φ') 2 = some (single 0 false) := rfl
  have hp := (h (rayAt h0 0 (by decide)) (rayAt h2 0 (by decide)) (rayAt h1 0 (by decide))
    (dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩)
    (dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩)).1
  exact absurd hp (by decide)

/-- **So it is not a colour-separated linear pair, for any system of locations.** -/
theorem classes_not_linearPair {Loc : Type} (Λ : Locations BehavioursClassesExamples.σ Loc)
    (L : Loc → Prop) :
    ¬ Λ.LinearPair BehavioursClassesExamples.S L
      (AdjunctionCounterexample.Classes.Φf.disjointUnion AdjunctionCounterexample.Classes.Φa)
      AdjunctionCounterexample.Classes.Φb :=
  fun h => classes_not_atMostOnePartner h.linear

end Competing

end TranscendentalSyntax.SourceStellar.LinearTrefoilExamples
