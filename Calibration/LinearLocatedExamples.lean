import Calibration.LocatedBehavioursExamples
import TranscendentalSyntax.LinearLocated

/-!
# Linear located universes: a pair with a link inside and a link across

Calibrations of `LinearLocated` (#58, C3, step 3b-ii). The signature, the selection (every colour)
and the locations `c` and `e`, with the patterns `c(X)` and `e(X)`, are those of
`LocatedBehavioursExamples`.

- **The pair**: `P = [−c(X), +e(X)] + [+c(X)]` and `R = [−e(X)]`, where each star has its own
  variables. It has a link inside `P`, `−c(X)` with `+c(X)`, and a link across, `+e(X)` with
  `−e(X)`, through the axiom-shaped star.
- **It lies in the universe** (`union_linearAt`): `P ⊎ R` presents `Q`, which has finite support,
  one partner for each ray (`Q_uniquePartners`), an acyclic dependency graph, so finitely many
  classes (`Q_finiteClasses`), and is located (`Q_locatedAt`). `Λ` is colour-separated
  (`Λ_colourSeparated`), so `(P, R)` is a colour-separated linear pair (`pair`). The only colour of
  a link inside `P` is `c` (`linksColour_iff`), so `B` is `{±c}` and `A` is `{±e}`.
- **The conclusion of execution invariance holds for it.** `Ex(Ex(P) ⊎ R)` and `Ex(P ⊎ R)` are
  equivalent presentations (`execution_presentationEquivalent`). Every ray of `Q` can be linked, so
  every class is closed, and both executions have the one entry `[]` (`union_entries`,
  `executed_entries`). `Ex(P) ⊥^fin R` holds in both readings (`executed_orthogonal`). By hand,
  `Ex(P)` is `[+e(X)]`, so the first execution contracts the link inside `P` and the second the link
  across.
- **The pair does not meet ES2022 Lemma 5.2's premise as Def 3.15 prints it** (`shared_variable`).
  The premise is `P ⋒ R = ∅`. Both rays of `[−c(X), +e(X)]` have `X`, and `−c(X)` is linked to `P`'s
  `+c(X)` and `+e(X)` to `R`'s `−e(X)`. Def 3.15's `acc` asks for an edge path that ends on any ray
  of the star with `X` among its variables, so `X` is accessible from `P` and from `R`: it is
  shared. Def 3.15 writes `X^i_j`, with `j` a ray, and its condition does not use `j`. If it did,
  asking for the ray `j`, the premise would hold here only if edge paths also could not go back
  along an edge: from `R`, the path through `+e(X)`, to `+c(X)` and back ends on `−c(X)`. Thesis
  Lemma 69.8's premise fails too, on §64.7's set of shared rays: its interaction map (§64.4) joins
  the four rays, so each is reachable from both constellations. Neither definition is formalised, so
  all this is a reading, not a theorem. So, as read here, the pair is outside the reach of the
  printed lemmas and inside `Locations.LinearPair`. This is the pattern of
  `LocatedBehavioursExamples.shared_variable`, whose pair has no renaming links and fails execution
  invariance.
- **The stuck star is not linear** (`not_atMostOnePartner_of_starK`). `K = [−c, +c, +c, +e]`, of
  #58's design for step 3b and #291, is restated here, with nullary colours. Its `−c` is dual to
  both of its `+c`, so no constellation with that star is linear, and the stuck star's pair is
  outside `Locations.LinearPair`.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), under `hMGU`, on sets of
entries and counting classes. Linear located universes are a further restriction (#58's evidence
label 6), not printed in the sources. A calibration for #58 (C3).
-/

namespace TranscendentalSyntax.SourceStellar.LinearLocatedExamples

open LocatedBehavioursExamples (σ S col dual_col_iff rayCE starCE starPC starME Λ locatedAt_of_cols)

/-! ## The constellations -/

/-- `P = [−c(X), +e(X)] + [+c(X)]`. -/
def P : RawConstellation σ := RawConstellation.ofList [starCE, starPC]

/-- `R = [−e(X)]`. -/
def R : RawConstellation σ := RawConstellation.ofList [starME]

/-- `Q = [−c(X), +e(X)] + [+c(X)] + [−e(X)]`, which is `P ⊎ R` up to presentation. -/
def Q : RawConstellation σ := RawConstellation.ofList [starCE, starPC, starME]

/-- **`Q` presents `P ⊎ R`.** -/
noncomputable def union_equiv : Q.PresentationEquiv (P.disjointUnion R) :=
  RawConstellation.ofListAppend [starCE, starPC] [starME]

/-- A ray at a known star is one of its rays, at its position. -/
private theorem value_of_found {Ψ : RawConstellation σ} {i : Nat} {s : RawStar σ}
    (hs : Ψ i = some s) (r : IndexedRay Ψ i) :
    ∃ h : r.index.val < s.1, r.value = s.2 ⟨r.index.val, h⟩ := by
  have hc : r.count = s.1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have h : r.index.val < s.1 := hc ▸ r.index.isLt
  exact ⟨h, IndexedRay.value_eq_of_position r ⟨s.1, s.2, hs, ⟨r.index.val, h⟩⟩ rfl⟩

/-- The rays of `Q`, by star and position. -/
def rayQ : Nat → Nat → Term σ
  | 0, n => rayCE n
  | 1, _ => col true 0 .var
  | _, _ => col false 1 .var

/-- The four rays of `Q`: `−c(X)` and `+e(X)` at `0`, `+c(X)` at `1` and `−e(X)` at `2`. -/
def KindQ (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0) ∨ (i = 2 ∧ n = 0)

/-- Every ray of `Q` is one of its four. -/
theorem Q_ray_cases {i : Nat} (r : IndexedRay Q i) :
    KindQ i r.index.val ∧ r.value = rayQ i r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Q 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    exact ⟨by unfold KindQ; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Q 1 = some starPC) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindQ; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Q 2 = some starME) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindQ; omega, hv⟩
  · have hf := r.found
    rw [show Q i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- Every ray of `P` is one of `Q`'s first three: `P`'s stars are `Q`'s first two. -/
theorem P_ray_cases {i : Nat} (r : IndexedRay P i) :
    KindQ i r.index.val ∧ i < 2 ∧ r.value = rayQ i r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : P 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    exact ⟨by unfold KindQ; omega, by omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : P 1 = some starPC) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindQ; omega, by omega, hv⟩
  · have hf := r.found
    rw [show P i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- The ray of `R` is `−e(X)`. -/
theorem R_ray_cases {i : Nat} (r : IndexedRay R i) : i = 0 ∧ r.value = col false 1 .var := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨rfl, (value_of_found (rfl : R 0 = some starME) r).2⟩
  · have hf := r.found
    rw [show R i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-! ## The links -/

/-- The partner of each ray of `Q`, as a star and a position. -/
def partnerQ : Nat → Nat → Nat × Nat
  | 0, 0 => (1, 0)
  | 0, _ => (2, 0)
  | 1, _ => (0, 0)
  | _, _ => (0, 1)

/-- **Two dual rays of `Q` are partners**: `−c(X)` and `+c(X)`, and `+e(X)` and `−e(X)`. -/
theorem partner_of_dual {i n j m : Nat} (hl : KindQ i n) (hr : KindQ j m)
    (hd : Dual S (rayQ i n) (rayQ j m)) : (j, m) = partnerQ i n := by
  unfold KindQ at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | rfl
      | exact absurd (dual_col_iff.mp hd) (by decide)

/-- **Each ray of `Q` has its partner.** -/
theorem exists_partner {i n : Nat} (h : KindQ i n) :
    ∃ (j : Nat) (s : IndexedRay Q j), (j, s.index.val) = partnerQ i n ∧
      Dual S (rayQ i n) s.value := by
  unfold KindQ at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, ⟨1, starPC.2, rfl, 0⟩, rfl, dual_col_iff.mpr (by decide)⟩
  · exact ⟨2, ⟨1, starME.2, rfl, 0⟩, rfl, dual_col_iff.mpr (by decide)⟩
  · exact ⟨0, ⟨2, starCE.2, rfl, ⟨0, Nat.zero_lt_two⟩⟩, rfl, dual_col_iff.mpr (by decide)⟩
  · exact ⟨0, ⟨2, starCE.2, rfl, ⟨1, Nat.one_lt_two⟩⟩, rfl, dual_col_iff.mpr (by decide)⟩

/-- **Each ray of `Q` has one partner.** -/
theorem Q_uniquePartners : Q.UniquePartners S := by
  intro i r _
  obtain ⟨hk, hv⟩ := Q_ray_cases r
  obtain ⟨j, s, hs, hd⟩ := exists_partner hk
  rw [hv]
  refine ⟨j, s, hd, fun j' s' hd' => ?_⟩
  obtain ⟨hk', hv'⟩ := Q_ray_cases s'
  rw [hv'] at hd'
  have h := (partner_of_dual hk hk' hd').trans hs.symm
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **The stars of `Q` other than the first have one ray.** -/
theorem Q_atMostOneSelected {i : Nat} (hi : i ≠ 0) : Q.AtMostOneSelected S i := fun r s _ _ => by
  have hr := (Q_ray_cases r).1
  have hs := (Q_ray_cases s).1
  unfold KindQ at hr hs
  omega

/-- The partner of a ray of the first star is at another star. -/
private theorem partnerQ_ne_zero {i n j m : Nat} (hk : KindQ i n) (hp : (j, m) = partnerQ i n)
    (hi : i = 0) (hj : j = 0) : False := by
  subst hi hj
  unfold KindQ at hk
  rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · cases hp
  · cases hp
  · cases h
  · cases h

/-- **Every link of `Q` has an end at a star of one ray**: no ray of the first star is dual to
another ray of that star. -/
theorem Q_leaf (d : DependencyEdge Q S) :
    Q.AtMostOneSelected S d.source ∨ Q.AtMostOneSelected S d.target := by
  obtain ⟨hl, vl⟩ := Q_ray_cases d.left
  obtain ⟨hr, vr⟩ := Q_ray_cases d.right
  have hd := d.dual
  rw [vl, vr] at hd
  have hp := partner_of_dual hl hr hd
  by_cases h0 : d.source = 0
  · exact .inr (Q_atMostOneSelected fun ht => partnerQ_ne_zero hl hp h0 ht)
  · exact .inl (Q_atMostOneSelected h0)

/-- **`Q`'s support is below `3`.** -/
theorem Q_supportBelow : Q.SupportBelow 3 :=
  fun _ hi => RawConstellation.ofList_isSome_iff.mp hi

/-- The rays of `Q` are all `±k(X)`. -/
theorem rayQ_col {i n : Nat} (hk : KindQ i n) : ∃ p k, rayQ i n = col p k .var := by
  unfold KindQ at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- **`Q` is located at both locations.** -/
theorem Q_locatedAt : Λ.LocatedAt (fun _ => True) S Q :=
  locatedAt_of_cols fun r => by
    obtain ⟨hk, hv⟩ := Q_ray_cases r
    rw [hv]
    exact rayQ_col hk

/-- **`Q` has finitely many classes**: it has unique partners and renaming links, and its
dependency graph is acyclic. -/
theorem Q_finiteClasses : Q.FiniteClasses S :=
  RawConstellation.finiteClasses_of_dependencyAcyclic Q_supportBelow Q_uniquePartners
    (Locations.LocatedAt.renamingLinked Q_locatedAt)
    (Q_uniquePartners.dependencyAcyclic Q_leaf)

/-! ## The pair lies in the universe -/

/-- **`Q` lies in the linear located universe at both locations.** -/
theorem Q_linearAt : Λ.LinearAt S (fun _ => True) Q :=
  ⟨⟨⟨3, Q_supportBelow⟩, Q_uniquePartners.atMostOnePartner, Q_finiteClasses⟩, Q_locatedAt⟩

/-- **So `P ⊎ R` does: `O_L` relates `P` and `R`.** -/
theorem union_linearAt : Λ.OrthogonalLinearAt S (fun _ => True) P R :=
  ((Locations.isPole_linearAt Λ S fun _ => True).congr union_equiv).mp Q_linearAt

/-- **`±k(X)` is objective.** -/
private theorem objective_col (p : Bool) (k : Fin 2) : ObjectiveRay (col p k .var : Term σ) :=
  .inr ⟨p, k.val, k.isLt, fun _ => .var 0, rfl, fun _ => .var 0⟩

/-- **`P` is objective.** -/
theorem P_objective : P.Objective := fun r => by
  obtain ⟨hk, -, hv⟩ := P_ray_cases r
  obtain ⟨p, k, hc⟩ := rayQ_col hk
  rw [hv, hc]
  exact objective_col p k

/-- **`R` is objective.** -/
theorem R_objective : R.Objective := fun r => by
  rw [(R_ray_cases r).2]
  exact objective_col _ _

/-- A ray at a location of `Λ` with a colour name has the name of the location. -/
private theorem location_val {k : Fin 2} {t : Term σ} {f : Nat} (h : Λ.At k t)
    (hf : t.colourName = some f) : k.val = f := by
  obtain ⟨π, hπ⟩ := h
  match t, hf, hπ with
  | .app (.colour _ g _) _, hf, hπ =>
      obtain rfl : g = f := Option.some.inj hf
      injection hπ with hπ
      injection hπ with hπ
      exact hπ.symm

/-- **`Λ` is colour-separated**: its patterns are `c(X)` and `e(X)`, and each location is named by
the colour at its head. -/
theorem Λ_colourSeparated : Λ.ColourSeparated := fun h h' hf hf' =>
  Fin.ext ((location_val h hf).trans (location_val h' hf').symm)

/-- **`(P, R)` is a colour-separated linear pair.** -/
theorem pair : Λ.LinearPair S (fun _ => True) P R :=
  Locations.LinearPair.of_linearAt (fun _ _ _ => trivial) Λ_colourSeparated P_objective R_objective
    union_linearAt

/-! ## The link inside and the link to `R` -/

/-- **A link inside `P` and a link to `R`, through one star**: both rays of `[−c(X), +e(X)]`, `P`'s
star at `0`, have the variable `X`; `−c(X)` is linked to `+c(X)`, `P`'s star at `1`, and `+e(X)` to
`−e(X)`, `R`'s star at `0`. So, read as ES2022 Def 3.15 prints it, `X` is accessible from `P` and
from `R`, and `P ⋒ R` is not empty: the pair does not meet the premise of ES2022 Lemma 5.2. Def 3.15
is not formalised: that step is a reading of it, not a theorem. -/
theorem shared_variable :
    ∃ (r r' : IndexedRay P 0) (s : IndexedRay P 1) (s' : IndexedRay R 0),
      r.index.val ≠ r'.index.val ∧ r.value.HasVar 0 ∧ r'.value.HasVar 0 ∧
        Dual S r.value s.value ∧ Dual S r'.value s'.value := by
  refine ⟨⟨2, fun j => rayCE j.val, rfl, ⟨0, Nat.zero_lt_two⟩⟩,
    ⟨2, fun j => rayCE j.val, rfl, ⟨1, Nat.one_lt_two⟩⟩, ⟨1, fun _ => col true 0 .var, rfl, 0⟩,
    ⟨1, fun _ => col false 1 .var, rfl, 0⟩, Nat.zero_ne_one, ?_, ?_, ?_, ?_⟩
  · show (col false 0 .var : Term σ).HasVar 0
    exact ⟨⟨0, by decide⟩, rfl⟩
  · show (col true 1 .var : Term σ).HasVar 0
    exact ⟨⟨0, by decide⟩, rfl⟩
  · exact dual_col_iff.mpr (by decide)
  · exact dual_col_iff.mpr (by decide)

/-- **The only colour of a link inside `P` is `c`**: `P`'s `c`-rays are dual to each other, and its
`e`-ray has its partner in `R`. So `B` of `Locations.LinearPair` is `{±c}`. -/
theorem linksColour_iff (f : Nat) : P.LinksColour S f ↔ f = 0 := by
  constructor
  · rintro ⟨i, j, u, v, huv, hu⟩
    obtain ⟨hk, hi, hv⟩ := P_ray_cases u
    obtain ⟨hk', hj, hv'⟩ := P_ray_cases v
    rw [hv, hv'] at huv
    have hp := partner_of_dual hk hk' huv
    rw [hv] at hu
    generalize u.index.val = n at hk hp hu
    unfold KindQ at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Option.some.inj hu).symm
    · have := congrArg Prod.fst hp
      change j = 2 at this
      omega
    · exact (Option.some.inj hu).symm
    · omega
  · rintro rfl
    exact ⟨0, 1, ⟨2, fun j => rayCE j.val, rfl, ⟨0, Nat.zero_lt_two⟩⟩,
      ⟨1, fun _ => col true 0 .var, rfl, 0⟩, dual_col_iff.mpr (by decide), rfl⟩

/-! ## Execution invariance for the pair -/

section Invariance

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **`Ex(Ex(P) ⊎ R)` and `Ex(P ⊎ R)` are equivalent presentations**, multiplicities included. The
pair does not meet Lemma 5.2's printed premise (`shared_variable`). -/
theorem execution_presentationEquivalent :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU P S).disjointUnion R)
        S).PresentationEquivalent (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) S) :=
  pair.execution_presentationEquivalent hMGU union_linearAt.1.2.2

/-- **Every ray of `Q` can be linked.** -/
theorem Q_linkable {i : Nat} (r : IndexedRay Q i) :
    ∃ d : DependencyEdge Q S, d.source = i ∧ d.left.index.val = r.index.val := by
  obtain ⟨hk, hv⟩ := Q_ray_cases r
  obtain ⟨j, s, -, hd⟩ := exists_partner hk
  rw [← hv] at hd
  exact ⟨⟨i, j, r, s, hd⟩, rfl, rfl⟩

/-- **Every class of `Q` is closed, with the entry `[]`**: every ray of `Q` can be linked. -/
theorem Q_entry (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Q) S) :
    rayInjectiveExecution hMGU D = UnorderedAlphaStar.empty := by
  have hclosed : DiagramClosed (presentedDiagramOver D.onRaw) := by
    rintro ⟨p, havail, hfree⟩
    apply (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp D.onRaw_saturated
      p hfree
    obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p havail
    obtain ⟨d, hd, hk⟩ := Q_linkable r
    exact ⟨true, d, hd, hk.trans hr⟩
  have hD' : D = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver D.onRaw)
      D.onRaw_rayInjective hclosed D.onRaw_correct :=
    Subtype.ext (Subtype.ext D.onRaw_class.symm)
  rw [hD', rayInjectiveExecution_ofClosed]

/-- **`Ex(P ⊎ R)` has the one entry `[]`**: `Q` has a class, as it normalises, and each of its
classes has that entry. -/
theorem union_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (P.disjointUnion R) S s ↔ s = UnorderedAlphaStar.empty := by
  rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU union_equiv]
  constructor
  · rintro ⟨D, rfl⟩
    exact Q_entry hMGU D
  · rintro rfl
    obtain ⟨D, -⟩ := Q_uniquePartners.normalising Q_supportBelow
      (Locations.LocatedAt.renamingLinked Q_locatedAt) ⟨0, rfl⟩
    exact ⟨D, Q_entry hMGU D⟩

/-- **So `Ex(Ex(P) ⊎ R)` has the one entry `[]` too** (`Locations.LinearPair.entries_eq`). -/
theorem executed_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU P S).disjointUnion R) S s ↔
      s = UnorderedAlphaStar.empty := by
  rw [pair.entries_eq hMGU]
  exact union_entries hMGU s

/-- **`Ex(P) ⊥^fin R`, in both readings**: `R` sees `P` and `Ex(P)` alike (`SeesExecution`), and
`P ⊥^fin R`. -/
theorem executed_orthogonal :
    OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU P S) R ∧
      OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU P S) R :=
  ⟨(pair.seesExecution_orthogonalFinClasses hMGU).mp union_linearAt.1.2.2,
    (pair.seesExecution_orthogonalFin hMGU).mp
      (finiteEntries_of_finiteClasses hMGU union_linearAt.1.2.2)⟩

end Invariance

/-! ## The stuck star is not linear -/

/-- Nullary symbols, each of them a colour, for #58's stuck star. -/
def σK : Signature where
  arity _ := 0
  colourable _ := True

/-- Every colour, with either polarity. -/
def SK : Bool → Nat → Prop := fun _ _ => True

/-- `±k`, for a colour `k`: `c` (`0`) or `e` (`1`). -/
def nullary (p : Bool) (k : Nat) : Term σK := .app (.colour p k trivial) Fin.elim0

/-- **`−k` and `+k` are dual.** -/
theorem nullary_dual (k : Nat) : Dual SK (nullary false k) (nullary true k) :=
  ⟨Or.inl trivial, Or.inl trivial, fun x => .var x,
    congrArg (Term.app (.colour false k trivial)) (funext fun i => Fin.elim0 i)⟩

/-- The rays of the stuck star `K = [−c, +c, +c, +e]`, by position. -/
def rayK : Nat → Term σK
  | 0 => nullary false 0
  | 1 => nullary true 0
  | 2 => nullary true 0
  | _ => nullary true 1

/-- **The stuck star `K = [−c, +c, +c, +e]`**, of #58's design for step 3b. -/
def starK : RawStar σK := ⟨4, fun j => rayK j.val⟩

/-- **A constellation with the star `K` is not linear**: `K`'s `−c` is dual to both of its `+c`, at
two positions. So the stuck star's pair is outside the linear universes, though located and with
its links split. -/
theorem not_atMostOnePartner_of_starK {Ψ : RawConstellation σK} {i : Nat} (h : Ψ i = some starK) :
    ¬ Ψ.AtMostOnePartner SK := fun hone => by
  have hp : (1 : Nat) = 2 := (hone (⟨4, starK.2, h, (0 : Fin 4)⟩ : IndexedRay Ψ i)
    (⟨4, starK.2, h, (1 : Fin 4)⟩ : IndexedRay Ψ i)
    (⟨4, starK.2, h, (2 : Fin 4)⟩ : IndexedRay Ψ i) (nullary_dual 0) (nullary_dual 0)).2
  omega

end TranscendentalSyntax.SourceStellar.LinearLocatedExamples
