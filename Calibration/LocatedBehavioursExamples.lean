import TranscendentalSyntax.ConstellationLists
import TranscendentalSyntax.LocatedBehaviours

/-!
# Located behaviours: a behaviour at two locations, and execution invariance without renaming links

Calibrations of `LocatedBehaviours` (#58, C3, step 3a). The signature has two unary colours, `c`
and `e`, and the plain constants `a`, `b` and `d`; every colour is selected, for the execution
and for the orthogonality.

- **Why renaming links matter: execution invariance, Lemma 5.2's conclusion, fails for a pair
  whose links split.** This is the example of #58's design for step 3, with its `f` dropped,
  which leaves the mechanism as it is, checked in Lean: `P = [−c(X), +e(X)] + [+c(a)]` and
  `R = [−e(b)] + [d]`, with `d` uncoloured.
  - **The links split** (`links_split`): `P`'s `c`-rays are dual to each other and to no ray of
    `R`, and `P`'s `e`-ray is dual to `R`'s `−e(b)` and to no ray of `P`. So no ray of `P` can
    be linked both inside `P` and to `R`.
  - **`P`'s link inside is not a renaming** (`not_renamingLinked`): it puts `a` for `X`. So `P`
    is located for no system of locations (`not_locatedAt`, by
    `Locations.LocatedAt.renamingLinked`).
  - **`Ex(P ⊎ R)` has the one entry `[d]`** (`union_entries`). Let `Q` be `P ⊎ R` without
    `[d]`. Every ray of `Q` can be linked, so a saturated diagram of `Q` uses each ray of each of
    its stars, and it has a star `[−c(X), +e(X)]`, as `[+c(a)]` and `[−e(b)]` can only be linked
    to that one. There `−c(X)` is linked to `+c(a)` and `+e(X)` to `−e(b)` (`c_value`,
    `e_value`), and no solution puts both `a` and `b` for `X`: `Q` has no correct saturated
    class (`Q_no_class`). The diagram of `P`'s two stars is correct, but its extension by
    `[−e(b)]` is not, and saturation is structural. Up to presentation, `P ⊎ R` is `Q ⊎ [d]`,
    with no link across, and `[d]` alone has the one entry `[d]` (`Dc_entries`). So `P ⊥^1 R`
    (`orthogonalOne_P_R`).
  - **`Ex(Ex(P) ⊎ R)` has the entries `[−e(b)]` and `[d]`** (`executedUnion_entries`). A free
    ray of a saturated diagram of `P` is `+e(X)`, at a star whose `−c(X)` is linked to `+c(a)`
    (`P_free_value`), so every ray of `Ex(P)` is `+e(a)` (`executionP_ray`). That ray is linked
    to neither `−e(b)` nor `d` (`executionP_noLinkAcross`), and `R` has no link (`R_unlinked`),
    so `R`'s two stars are classes of `Ex(P) ⊎ R`. By hand, `Ex(P)` is `[+e(a)]`, which gives
    the third entry.
  - **So execution invariance fails for `⊥^1`, on sets of entries**
    (`execution_invariance_fails`): `P ⊥^1 R` holds and `Ex(P) ⊥^1 R` does not, so `R` does not
    see `P` and `Ex(P)` alike (`not_seesExecution`, #288's `SeesExecution`). By hand, for `⊥^fin`
    both sides have finitely many entries, and nothing is refuted for it.
  - **This does not refute ES2022 Lemma 5.2 as printed.** Its premise is `P ⋒ R = ∅` (Def 3.15),
    and the pair does not meet it. Both rays of `[−c(X), +e(X)]` have `X`, and `−c(X)` is linked
    to `P`'s `+c(a)` and `+e(X)` to `R`'s `−e(b)` (`shared_variable`). Def 3.15's `acc` asks for
    an edge path that ends on any ray of the star with `X` among its variables, so `X` is
    accessible from `P` and from `R`: it is shared. This is what Lemma 3.17's proof excludes,
    stars of the two constellations "acting on a same variable in a same star". Def 3.15 writes
    `X^i_j`, with `j` a ray, and its condition does not use `j`. If it did, asking for the ray
    `j`, the premise would hold here only if edge paths also could not go back along an edge:
    from `R`, the path through `+e(X)`, to `+c(a)` and back ends on `−c(X)`. Def 3.15 is not
    formalised, so all this is a reading, not a theorem. The pair shows what the premise guards
    against, with no competition for a ray (`partner_of_dual`), unlike Figure 20.
  - **It does refute ES2022 Cor 5.22 as printed, for `⊥^1`, on sets of entries**
    (`adjunction_fails`). With `Φf = [−c(X), +e(X)]`, `Φa = [+c(a)]` and `Φb = R`, the premise is
    `Φa ⋒ Φb = ∅`, and neither has a variable (`no_variable`), so it holds on any reading of
    Def 3.15's `X ∈ vars(r′)`. Yet `Φf ⊥^1 Φa ⊎ Φb` holds and `Ex(Φf ⊎ Φa) ⊥^1 Φb` does not.
    #283's triples fail the corollary through competition for a ray of `Φf`. Here each ray has
    one partner, so forbidding competition does not rescue it. By hand, the triple fails
    Thms 5.20–5.21 too: their premise `Φf ⋒ Φa ⋒ Φb = ∅` is an intersection with `Φa ⋒ Φb`.
  - **What fails is H1′.** By hand, not formalised: recolouring `c` into a fresh colour `c′`
    splits the links in the sense of #284 (`RawConstellation.SplitsLinks`; `σ` has no colour to
    spare, so the split is not built here). The fragment's conditions hold, `R` has no ray
    coloured `c′`, and H2 holds for the recoloured `P`, whose two stars form a class for
    `{±c′}`. H1′ fails, as executing for `{±c′}` turns `+e(X)` into `+e(a)`. So #284's split
    alone does not give execution invariance; for located constellations, (b) of
    `LocatedBehaviours` gives H1′ (`Locations.LocatedAt.renamesSelected`). That is not the
    printed premise: `Ax` below shares its variable in the same way, and it is located.
- **A behaviour at two locations with a member other than `∅`** (`behaviourAt_nonVacuous`). The
  locations `c` and `e` have the patterns `c(X)` and `e(X)` (`Λ`). `P`'s first star
  `[−c(X), +e(X)]`, axiom-shaped, is located at the two (`Ax_locatedAt`), and so is the test
  `T = [+c(X)] + [−e(X)]` (`T_locatedAt`). Neither has a link (`Ax_unlinked`, `T_unlinked`), and
  every ray of their union can be linked, so its classes are closed and its only entry is `[]`
  (`TA_normalisingEntries`). So, on sets of entries, `{T}^⊥` relative to the universe of
  normalising constellations located at the two locations is a behaviour relative to it, and
  it contains `[−c(X), +e(X)]`.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), under `hMGU`, on sets
of entries, which are α-classes of stars up to reindexing (`rayInjectiveExecutionEntries`);
`⊥^1` is `OrthogonalOne`, ES2022 Def 5.1. The located universes are a further restriction
(#58's evidence label 6), a reading of ES2022 §6's localised formulas that the sources do not
print. Not treated: execution invariance for located pairs (step 3b), where H2 is open; counting
classes, where ES2022 Lemma 3.17 fails even under H1′ and H2 (`MultiplicityCounterexample`). A
calibration for #58 (C3).
-/

namespace TranscendentalSyntax.SourceStellar.LocatedBehavioursExamples

/-! ## The signature, the rays and their links -/

/-- Two unary colours, `c` (`0`) and `e` (`1`); every other symbol is a plain constant, among
them `a` (`2`), `b` (`3`) and `d` (`4`). -/
def σ : Signature where
  arity := fun f => if f < 2 then 1 else 0
  colourable := fun f => f < 2

/-- Every colour, with either polarity: `c` and `e`. -/
def S : Bool → Nat → Prop := fun _ _ => True

/-- The argument of a coloured ray: the variable `X` (`0`), or the constant `a` or `b`. -/
inductive Arg where
  | var
  | a
  | b

/-- The term of an argument. -/
def Arg.term : Arg → Term σ
  | .var => .var 0
  | .a => .app (.plain 2) Fin.elim0
  | .b => .app (.plain 3) Fin.elim0

/-- `±k(t)`, for a colour `k`, `c` (`0`) or `e` (`1`), and an argument `t`. -/
def col (p : Bool) (k : Fin 2) (t : Arg) : Term σ :=
  .app (.colour p k.val k.isLt) (fun _ => t.term)

/-- The uncoloured constant `d`. -/
def dRay : Term σ := .app (.plain 4) Fin.elim0

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- The argument of a coloured ray. -/
private def argOf : Term σ → Term σ
  | .app (.colour _ f hf) args =>
      args ⟨0, by
        have hf' : f < 2 := hf
        show 0 < (if f < 2 then 1 else 0)
        split <;> omega⟩
  | t => t

/-- The first argument of a term whose head has one. -/
private def headArg : Term σ → Term σ
  | .app h args => if hh : 0 < h.arity then args ⟨0, hh⟩ else .app h args
  | t => t

/-- Two arguments unify unless they are the two constants. -/
def Arg.unifiable : Arg → Arg → Bool
  | .a, .b => false
  | .b, .a => false
  | _, _ => true

/-- The common instance of two unifiable arguments: the constant, if either is one. -/
def Arg.meet : Arg → Arg → Arg
  | .var, u => u
  | t, _ => t

/-- An argument with `w` put for its variable. -/
def Arg.fill : Arg → Term σ → Term σ
  | .var, w => w
  | t, _ => t.term

private theorem Arg.subst_rename (t : Arg) (w : Term σ) (ρ : Nat → Nat) :
    Term.subst (fun _ => w) (Term.rename ρ t.term) = t.fill w := by
  cases t
  · rfl
  · exact congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i)
  · exact congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

private theorem Arg.subst_opposite_rename (t : Arg) (w : Term σ) (ρ : Nat → Nat) :
    Term.subst (fun _ => w) (Term.opposite (Term.rename ρ t.term)) = t.fill w := by
  cases t
  · rfl
  · exact congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i)
  · exact congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

private theorem Arg.fill_meet {t u : Arg} (h : t.unifiable u = true) :
    t.fill (t.meet u).term = u.fill (t.meet u).term := by
  cases t <;> cases u <;> first | rfl | exact absurd h (by decide)

/-- **Two rays `±k(t)` are dual exactly when they have one colour, opposite polarities and
arguments that unify**, every colour being selected. -/
theorem dual_col_iff {p q : Bool} {f g : Fin 2} {t u : Arg} :
    Dual S (col p f t) (col q g u) ↔ f = g ∧ p = !q ∧ t.unifiable u = true := by
  constructor
  · rintro ⟨-, -, θ, hθ⟩
    have hh := congrArg headOf hθ
    change some (Head.colour p f.val f.isLt) = some (Head.colour (!q) g.val g.isLt) at hh
    injection hh with hh
    injection hh with hp hfg
    refine ⟨Fin.ext hfg, hp, ?_⟩
    have ha := congrArg headOf (congrArg argOf hθ)
    cases t <;> cases u <;> first
      | rfl
      | (exfalso
         change some (Head.plain _) = some (Head.plain _) at ha
         injection ha with ha
         injection ha with ha
         omega)
  · rintro ⟨rfl, rfl, h⟩
    refine ⟨Or.inl trivial, Or.inl trivial, fun _ => (t.meet u).term, ?_⟩
    exact congrArg (Term.app (.colour (!q) f.val f.isLt)) (funext fun _ =>
      (Arg.subst_rename t _ _).trans ((Arg.fill_meet h).trans
        (Arg.subst_opposite_rename u _ _).symm))

/-- **`d` has no colour**, so it is dual to no ray, either way. -/
theorem not_dual_dRay (r : Term σ) : ¬ Dual S dRay r ∧ ¬ Dual S r dRay :=
  ⟨fun h => by obtain ⟨i, -⟩ := h.1; exact Fin.elim0 i,
    fun h => by obtain ⟨i, -⟩ := h.2.1; exact Fin.elim0 i⟩

/-! ## The constellations -/

/-- The rays of `[−c(X), +e(X)]`, by position. -/
def rayCE : Nat → Term σ
  | 0 => col false 0 .var
  | _ => col true 1 .var

/-- `[−c(X), +e(X)]`, an axiom-shaped star: two rays sharing their variable. -/
def starCE : RawStar σ := ⟨2, fun j => rayCE j.val⟩

/-- `[+c(a)]`. -/
def starCA : RawStar σ := ⟨1, fun _ => col true 0 .a⟩

/-- `[−e(b)]`. -/
def starEB : RawStar σ := ⟨1, fun _ => col false 1 .b⟩

/-- `[d]`. -/
def starD : RawStar σ := ⟨1, fun _ => dRay⟩

/-- `P = [−c(X), +e(X)] + [+c(a)]`. -/
def P : RawConstellation σ := RawConstellation.ofList [starCE, starCA]

/-- `R = [−e(b)] + [d]`. -/
def R : RawConstellation σ := RawConstellation.ofList [starEB, starD]

/-- `Q = [−c(X), +e(X)] + [+c(a)] + [−e(b)]`, which is `P ⊎ R` without `[d]`, up to
presentation. -/
def Q : RawConstellation σ := RawConstellation.ofList [starCE, starCA, starEB]

/-- `[d]` alone. -/
def Dc : RawConstellation σ := RawConstellation.ofList [starD]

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
  | 1, _ => col true 0 .a
  | _, _ => col false 1 .b

/-- The four rays of `Q`: `−c(X)` and `+e(X)` at `0`, `+c(a)` at `1` and `−e(b)` at `2`. -/
def KindQ (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0) ∨ (i = 2 ∧ n = 0)

/-- Every ray of `Q` is one of its four. -/
theorem Q_ray_cases {i : Nat} (r : IndexedRay Q i) :
    KindQ i r.index.val ∧ r.value = rayQ i r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Q 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    exact ⟨by unfold KindQ; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Q 1 = some starCA) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindQ; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Q 2 = some starEB) r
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
  · obtain ⟨h, hv⟩ := value_of_found (rfl : P 1 = some starCA) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindQ; omega, by omega, hv⟩
  · have hf := r.found
    rw [show P i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- The rays of `R`: `−e(b)` at `0` and `d` at `1`. -/
theorem R_ray_cases {i : Nat} (r : IndexedRay R i) :
    (i = 0 ∧ r.value = col false 1 .b) ∨ (i = 1 ∧ r.value = dRay) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · exact .inl ⟨rfl, (value_of_found (rfl : R 0 = some starEB) r).2⟩
  · exact .inr ⟨rfl, (value_of_found (rfl : R 1 = some starD) r).2⟩
  · have hf := r.found
    rw [show R i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- The partner of each ray of `Q`, as a star and a position. -/
def partnerQ : Nat → Nat → Nat × Nat
  | 0, 0 => (1, 0)
  | 0, _ => (2, 0)
  | 1, _ => (0, 0)
  | _, _ => (0, 1)

/-- **Two rays of `Q` dual in either order are partners**: `−c(X)` and `+c(a)`, and `+e(X)` and
`−e(b)`. -/
theorem partner_of_dual {i n j m : Nat} (hl : KindQ i n) (hr : KindQ j m)
    (hd : Dual S (rayQ i n) (rayQ j m) ∨ Dual S (rayQ j m) (rayQ i n)) :
    (j, m) = partnerQ i n := by
  unfold KindQ at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | rfl
      | (exfalso
         rcases hd with hd | hd <;> exact absurd (dual_col_iff.mp hd) (by decide))

/-! ## The links split, and `P`'s link inside is not a renaming -/

/-- **The links split**: `P`'s `c`-rays are dual to each other and to no ray of `R`, which has no
`c`; `P`'s `e`-ray is dual to `R`'s `−e(b)` and to no ray of `P`. So `c` links only inside `P`,
and `e` only from `P` to `R`. -/
theorem links_split :
    Dual S (col false 0 .var) (col true 0 .a) ∧ Dual S (col true 1 .var) (col false 1 .b) ∧
      (∀ {j : Nat} (s : IndexedRay R j),
        ¬ Dual S (col false 0 .var) s.value ∧ ¬ Dual S (col true 0 .a) s.value) ∧
      ∀ {i : Nat} (r : IndexedRay P i), ¬ Dual S (col true 1 .var) r.value := by
  refine ⟨dual_col_iff.mpr ⟨rfl, rfl, rfl⟩, dual_col_iff.mpr ⟨rfl, rfl, rfl⟩,
    fun s => ?_, fun r => ?_⟩
  · rcases R_ray_cases s with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
        fun h => absurd (dual_col_iff.mp h) (by decide)⟩
    · exact ⟨(not_dual_dRay _).2, (not_dual_dRay _).2⟩
  · obtain ⟨hk, hi, hv⟩ := P_ray_cases r
    rw [hv]
    generalize r.index.val = n at hk ⊢
    unfold KindQ at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | exact absurd hi (by decide)
        | exact fun hd => absurd (dual_col_iff.mp hd) (by decide)

/-- **`P` and `R` act on one variable of one star**: both rays of `[−c(X), +e(X)]`, `P`'s star at
`0`, have the variable `X`; `−c(X)` is linked to `+c(a)`, `P`'s star at `1`, and `+e(X)` to
`−e(b)`, `R`'s star at `0`. So, read as ES2022 Def 3.15 prints it, `X` is accessible from `P` and
from `R`, and `P ⋒ R` is not empty. Def 3.15 is not formalised: that step is a reading of it, not
a theorem. -/
theorem shared_variable :
    ∃ (r r' : IndexedRay P 0) (s : IndexedRay P 1) (s' : IndexedRay R 0),
      r.index.val ≠ r'.index.val ∧ r.value.HasVar 0 ∧ r'.value.HasVar 0 ∧
        Dual S r.value s.value ∧ Dual S r'.value s'.value := by
  refine ⟨⟨2, fun j => rayCE j.val, rfl, ⟨0, Nat.zero_lt_two⟩⟩,
    ⟨2, fun j => rayCE j.val, rfl, ⟨1, Nat.one_lt_two⟩⟩, ⟨1, fun _ => col true 0 .a, rfl, 0⟩,
    ⟨1, fun _ => col false 1 .b, rfl, 0⟩, Nat.zero_ne_one, ?_, ?_, ?_, ?_⟩
  · show (col false 0 .var : Term σ).HasVar 0
    exact ⟨⟨0, by decide⟩, rfl⟩
  · show (col true 1 .var : Term σ).HasVar 0
    exact ⟨⟨0, by decide⟩, rfl⟩
  · exact dual_col_iff.mpr (by decide)
  · exact dual_col_iff.mpr (by decide)

/-- **`P`'s link inside is not a renaming**: its rays `−c(X)` and `+c(a)` are dual, and their
colour-erased terms `c(X)` and `c(a)` are not variants, as the link puts `a` for `X`. So `P`
does not have renaming links. -/
theorem not_renamingLinked : ¬ P.RenamingLinked S := by
  intro h
  obtain ⟨π, hπ⟩ := h (⟨2, starCE.2, rfl, 0⟩ : IndexedRay P 0)
    (⟨1, starCA.2, rfl, 0⟩ : IndexedRay P 1) (dual_col_iff.mpr ⟨rfl, rfl, rfl⟩)
  have ha := congrArg headOf (congrArg headArg hπ)
  change some (Head.plain 2) = none at ha
  cases ha

/-- **So `P` is located for no system of locations**: located constellations have renaming
links (`Locations.LocatedAt.renamingLinked`). -/
theorem not_locatedAt {Loc : Type} (Λ : Locations σ Loc) (L : Loc → Prop) :
    ¬ Λ.LocatedAt L S P :=
  fun h => not_renamingLinked (Locations.LocatedAt.renamingLinked h)

/-! ## Saturated diagrams of `P` and `Q` -/

section Diagrams

variable {Ψ : RawConstellation σ} (δ : PresentedDiagram Ψ S)

/-- **At a port that an edge uses, the edge's other ray is dual to the port's**, in either
order, **and a solution of the edge's equation identifies their colour-erased terms**, each in
its vertex's scope. -/
theorem edge_at_port
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    (hinc : PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩) :
    ∃ (w : Fin δ.presentation.graph.vertexCount) (s : IndexedRay Ψ (δ.presentation.map.vertex w)),
      (Dual S r.value s.value ∨ Dual S s.value r.value) ∧
      ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying r.value)) =
        ScopedTerm.subst θ (ScopedTerm.fromTerm w (Term.underlying s.value)) := by
  obtain ⟨e, he | he⟩ := hinc
  · have hv : δ.presentation.graph.source e = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge e).left.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge e).left.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge e).left.castOcc (δ.presentation.map.preservesSource e)) hk.symm
    refine ⟨δ.presentation.graph.target e,
      (δ.presentation.map.edge e).right.castOcc (δ.presentation.map.preservesTarget e), ?_, ?_⟩
    · rw [hval]
      exact .inl (δ.presentation.map.edge e).dual
    · rw [hval]
      exact hθ e
  · have hv : δ.presentation.graph.target e = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge e).right.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge e).right.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge e).right.castOcc (δ.presentation.map.preservesTarget e)) hk.symm
    refine ⟨δ.presentation.graph.source e,
      (δ.presentation.map.edge e).left.castOcc (δ.presentation.map.preservesSource e), ?_, ?_⟩
    · rw [hval]
      exact .inr (δ.presentation.map.edge e).dual
    · rw [hval]
      exact (hθ e).symm

/-- **In a saturated diagram, a ray that a link of `Ψ` can use is used**: otherwise a new star
could be linked there (`rayInjectiveSaturated_iff_not_linkable`). -/
theorem incident_of_dual
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    {j : Nat} (s : IndexedRay Ψ j) (hd : Dual S r.value s.value) :
    PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩ :=
  Classical.byContradiction fun h => hsat _ h ⟨true, ⟨_, j, r, s, hd⟩, rfl, rfl⟩

/-- `a`, in any scope. -/
def scopedA {V : Type} : ScopedTerm σ V := .app (.plain 2) Fin.elim0

/-- `b`, in any scope. -/
def scopedB {V : Type} : ScopedTerm σ V := .app (.plain 3) Fin.elim0

/-- The argument of a unary term, in any scope. -/
private def scopedArg {V : Type} : ScopedTerm σ V → ScopedTerm σ V
  | .app h args => if hh : 0 < h.arity then args ⟨0, hh⟩ else .app h args
  | t => t

/-- **At a vertex labelled `[−c(X), +e(X)]`, in a saturated diagram, a solution puts `a` for
`X`**, for a constellation whose rays are among `Q`'s, with `[−c(X), +e(X)]` at `0` and `[+c(a)]`
at `1`, as `P` and `Q` are: the ray `−c(X)` can be linked to `[+c(a)]`, so it is linked, to
`+c(a)`, its only partner. -/
theorem c_value (hΨ : ∀ {i : Nat} (r : IndexedRay Ψ i),
      KindQ i r.index.val ∧ r.value = rayQ i r.index.val)
    (h0 : Ψ 0 = some starCE) (h1 : Ψ 1 = some starCA)
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {v : Fin δ.presentation.graph.vertexCount} (hv : δ.presentation.map.vertex v = 0) :
    θ v 0 = scopedA := by
  let r : IndexedRay Ψ (δ.presentation.map.vertex v) := ⟨2, starCE.2, by rw [hv]; exact h0, 0⟩
  obtain ⟨w, s, hd, heq⟩ := edge_at_port δ hθ r (incident_of_dual δ hsat r
    (⟨1, starCA.2, h1, 0⟩ : IndexedRay Ψ 1) (dual_col_iff.mpr ⟨rfl, rfl, rfl⟩))
  obtain ⟨hk, hs⟩ := hΨ s
  rw [hs] at hd
  have hp := partner_of_dual (i := 0) (n := 0) (.inl ⟨rfl, rfl⟩) hk hd
  have hsv : s.value = col true 0 .a := by
    rw [hs, show s.index.val = 0 from congrArg Prod.snd hp,
      show δ.presentation.map.vertex w = 1 from congrArg Prod.fst hp]
    rfl
  rw [hsv] at heq
  have h := congrArg scopedArg heq
  exact h.trans (congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i))

/-- **And at such a vertex of a saturated diagram of `Q`, a solution puts `b` for `X`**: the ray
`+e(X)` is linked to `−e(b)`, its only partner. -/
theorem e_value (δ : PresentedDiagram Q S)
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {v : Fin δ.presentation.graph.vertexCount} (hv : δ.presentation.map.vertex v = 0) :
    θ v 0 = scopedB := by
  let r : IndexedRay Q (δ.presentation.map.vertex v) := ⟨2, starCE.2, by rw [hv]; rfl, 1⟩
  obtain ⟨w, s, hd, heq⟩ := edge_at_port δ hθ r (incident_of_dual δ hsat r
    (⟨1, starEB.2, rfl, 0⟩ : IndexedRay Q 2) (dual_col_iff.mpr ⟨rfl, rfl, rfl⟩))
  obtain ⟨hk, hs⟩ := Q_ray_cases s
  rw [hs] at hd
  have hp := partner_of_dual (i := 0) (n := 1) (.inr (.inl ⟨rfl, rfl⟩)) hk hd
  have hsv : s.value = col false 1 .b := by
    rw [hs, show s.index.val = 0 from congrArg Prod.snd hp,
      show δ.presentation.map.vertex w = 2 from congrArg Prod.fst hp]
    rfl
  rw [hsv] at heq
  have h := congrArg scopedArg heq
  exact h.trans (congrArg (ScopedTerm.app (.plain 3)) (funext fun i => Fin.elim0 i))

end Diagrams

/-! ## `Ex(P ⊎ R)`: only `[d]` -/

/-- **`Q` has no correct saturated class.** Every ray of `Q` can be linked, so a saturated
diagram uses each ray of each of its stars. It has a star `[−c(X), +e(X)]`: `[+c(a)]` and
`[−e(b)]` can only be linked to it. There `−c(X)` is linked to `+c(a)` and `+e(X)` to `−e(b)`,
so a solution would put both `a` and `b` for `X`: the diagram is not correct. -/
theorem Q_no_class (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Q) S) : False := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  obtain ⟨v, hv⟩ : ∃ v, D.onRaw.presentation.map.vertex v = 0 := by
    let v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
    have hocc := D.onRaw.presentation.map.vertexDefined v₀
    have hlt : D.onRaw.presentation.map.vertex v₀ < 3 := by
      unfold Occurs at hocc
      exact RawConstellation.ofList_isSome_iff.mp hocc
    rcases (by omega : D.onRaw.presentation.map.vertex v₀ = 0 ∨
        D.onRaw.presentation.map.vertex v₀ = 1 ∨ D.onRaw.presentation.map.vertex v₀ = 2)
      with h | h | h
    · exact ⟨v₀, h⟩
    · let r : IndexedRay Q (D.onRaw.presentation.map.vertex v₀) :=
        ⟨1, starCA.2, by rw [h]; rfl, 0⟩
      obtain ⟨w, s, hd, -⟩ := edge_at_port D.onRaw hθ r (incident_of_dual D.onRaw hsat r
        (⟨2, starCE.2, rfl, 0⟩ : IndexedRay Q 0) (dual_col_iff.mpr ⟨rfl, rfl, rfl⟩))
      obtain ⟨hk, hs⟩ := Q_ray_cases s
      rw [hs] at hd
      exact ⟨w, congrArg Prod.fst
        (partner_of_dual (i := 1) (n := 0) (.inr (.inr (.inl ⟨rfl, rfl⟩))) hk hd)⟩
    · let r : IndexedRay Q (D.onRaw.presentation.map.vertex v₀) :=
        ⟨1, starEB.2, by rw [h]; rfl, 0⟩
      obtain ⟨w, s, hd, -⟩ := edge_at_port D.onRaw hθ r (incident_of_dual D.onRaw hsat r
        (⟨2, starCE.2, rfl, 1⟩ : IndexedRay Q 0) (dual_col_iff.mpr ⟨rfl, rfl, rfl⟩))
      obtain ⟨hk, hs⟩ := Q_ray_cases s
      rw [hs] at hd
      exact ⟨w, congrArg Prod.fst
        (partner_of_dual (i := 2) (n := 0) (.inr (.inr (.inr ⟨rfl, rfl⟩))) hk hd)⟩
  have hab := (c_value D.onRaw (fun r => Q_ray_cases r) rfl rfl hsat hθ hv).symm.trans
    (e_value D.onRaw hsat hθ hv)
  injection hab with h
  injection h with h
  omega

/-- **`[d]` has no colour**, so no ray of `[d]` is selected and nothing links it. -/
theorem Dc_noSelectedRay : Dc.NoSelectedRay S := by
  intro j s hs
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [(value_of_found (rfl : Dc 0 = some starD) s).2] at hs
    obtain ⟨i, -⟩ := hs
    exact Fin.elim0 i
  · have hf := s.found
    rw [show Dc j = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The entry of a class of a constellation with no link is one of its stars.** -/
theorem entry_mem_of_unlinked {L : List (RawStar σ)}
    (hR : DependencyEdge (RawConstellation.ofList L) S → False)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (RawConstellation.ofList L)) S) :
    rayInjectiveExecution hMGU d ∈ L.map (Quotient.mk _) := by
  rw [rayInjectiveExecution_unlinked hMGU hR d]
  refine List.mem_map_of_mem (List.mem_of_getElem? (i := ((unlinkedCensus hR).forward d).val) ?_)
  exact (Option.some_get _).symm

/-- **The entries of `Ex([d])` are exactly `[d]`.** -/
theorem Dc_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU Dc S s ↔ s = Quotient.mk _ starD := by
  constructor
  · rintro ⟨d, rfl⟩
    exact List.mem_singleton.mp (entry_mem_of_unlinked hMGU Dc_noSelectedRay.no_dependencyEdge d)
  · rintro rfl
    exact ⟨RayInjectiveCorrectSaturatedDiagram.single Dc_noSelectedRay.no_dependencyEdge ⟨0, rfl⟩,
      rayInjectiveExecution_single hMGU _ _⟩

/-- **The entries of `Ex(P ⊎ R)` are exactly `[d]`.** Up to presentation, `P ⊎ R` is `Q ⊎ [d]`,
with no link across, so its entries are those of `Q`, of which there is none (`Q_no_class`),
and those of `[d]`. -/
theorem union_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (P.disjointUnion R) S s ↔ s = Quotient.mk _ starD := by
  have e₁ : (RawConstellation.ofList [starCE, starCA, starEB, starD]).PresentationEquiv
      (P.disjointUnion R) := RawConstellation.ofListAppend [starCE, starCA] [starEB, starD]
  have e₂ : (RawConstellation.ofList [starCE, starCA, starEB, starD]).PresentationEquiv
      (Q.disjointUnion Dc) := RawConstellation.ofListAppend [starCE, starCA, starEB] [starD]
  rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU e₁,
    rayInjectiveExecutionEntries_presentationEquiv hMGU e₂,
    rayInjectiveExecutionEntries_disjointUnion hMGU Dc_noSelectedRay.noLinkAcross]
  exact ⟨fun h => h.elim (fun ⟨d, _⟩ => (Q_no_class d).elim) (Dc_entries hMGU s).mp,
    fun h => .inr ((Dc_entries hMGU s).mpr h)⟩

/-- **So `P ⊥^1 R`**, on sets of entries: `Ex(P ⊎ R)` has exactly one entry. -/
theorem orthogonalOne_P_R : OrthogonalOne hMGU S P R :=
  ⟨_, union_entries hMGU⟩

/-! ## `Ex(Ex(P) ⊎ R)`: `[−e(b)]` and `[d]` -/

/-- `+e(a)`, in any scope. -/
def scopedEA {V : Type} : ScopedTerm σ V :=
  .app (.colour true (1 : Fin 2).val (1 : Fin 2).isLt) fun _ => scopedA

/-- **A free ray of a saturated diagram of `P` is `+e(X)`, and a solution puts `a` for `X`**: a
free `−c(X)` or `+c(a)` could be linked, and the vertex of a free `+e(X)` has its `−c(X)`
linked to `+c(a)` (`c_value`). -/
theorem P_free_value (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw P) S)
    {θ : Fin D.onRaw.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin D.onRaw.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver D.onRaw).underlyingEquation e))
    (p : {p : RayPort D.onRaw.presentation.graph // FreePort (presentedDiagramOver D.onRaw) p}) :
    ScopedTerm.subst θ ((presentedDiagramOver D.onRaw).freeRayTerm p) = scopedEA := by
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  obtain ⟨r, hr⟩ : ∃ r : IndexedRay P (D.onRaw.presentation.map.vertex p.val.vertex),
      r.index.val = p.val.position :=
    (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p.val p.property.1
  rw [show (presentedDiagramOver D.onRaw).freeRayTerm p =
      ScopedTerm.fromTerm p.val.vertex r.value from
    DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver D.onRaw)
      ⟨p.val, r, hr, p.property⟩]
  have hfree : ¬ PortIncident (presentedDiagramOver D.onRaw) ⟨p.val.vertex, r.index.val⟩ := by
    rw [hr]
    exact p.property.2
  obtain ⟨hk, hi, hv⟩ := P_ray_cases r
  unfold KindQ at hk
  rcases hk with ⟨h0, hn⟩ | ⟨h0, hn⟩ | ⟨h1, hn⟩ | ⟨h2, -⟩
  · exact absurd (incident_of_dual D.onRaw hsat r (⟨1, starCA.2, rfl, 0⟩ : IndexedRay P 1)
      (by rw [hv, hn, h0]; exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩)) hfree
  · have hc := c_value D.onRaw (fun r => (P_ray_cases r).1.elim
      (fun h => ⟨.inl h, (P_ray_cases r).2.2⟩) fun h => ⟨.inr h, (P_ray_cases r).2.2⟩)
      rfl rfl hsat hθ h0
    rw [hv, hn, h0]
    exact congrArg (ScopedTerm.app (.colour true (1 : Fin 2).val (1 : Fin 2).isLt))
      (funext fun _ => hc)
  · exact absurd (incident_of_dual D.onRaw hsat r (⟨2, starCE.2, rfl, 0⟩ : IndexedRay P 0)
      (by rw [hv, hn, h1]; exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩)) hfree
  · omega

/-- **Every ray of `Ex(P)` is `+e(a)`, up to renaming**: it is a free ray of a saturated
diagram of `P`, actualised (`P_free_value`). By hand, `Ex(P)` is `[+e(a)]`: `P` has the one
class `[−c(X), +e(X)]` linked to `[+c(a)]`. -/
theorem executionP_ray {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU P S) j) :
    ∃ ρ : VariablePermutation, Term.rename ρ.forward r.value = col true 1 .a := by
  let o : (rayInjectiveExecutionRaw hMGU P S).Occurrence := ⟨j, by rw [r.found]; rfl⟩
  let D := (rayInjectiveExecutionRaw_occurrences hMGU).forward o
  obtain ⟨u⟩ := (presentedDiagramOver D.onRaw).principalProblemSolution_exists_of_singleMGU
    D.onRaw_correct (hMGU _)
  let P₀ : D.Presentation := ⟨presentedDiagramOver D.onRaw, D.onRaw_class, u⟩
  have hstar : (rayInjectiveExecutionRaw hMGU P S).starAt o = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  have hq : (Quotient.mk _ (⟨r.count, r.star⟩ : RawStar σ) : UnorderedAlphaStar σ) =
      P₀.outputStar := by
    rw [← hstar]
    exact (rayInjectiveExecutionRaw_starAt hMGU o).trans (rayInjectiveExecution_eq hMGU P₀)
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  refine ⟨ρ, (hρ r.index).trans ?_⟩
  change (P₀.output (P₀.diagram.freePortOrder.forward (π.forward r.index))).toSource
    (ScopeCode.forFin _) = col true 1 .a
  rw [show P₀.output (P₀.diagram.freePortOrder.forward (π.forward r.index)) = scopedEA from
    P_free_value D u.solves _]
  exact congrArg (Term.app (.colour true (1 : Fin 2).val (1 : Fin 2).isLt)) (funext fun _ =>
    congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i))

/-- **No link across `Ex(P)` and `R`**: `+e(a)` is dual neither to `−e(b)`, as `a` and `b` do
not unify, nor to `d`, which has no colour. -/
theorem executionP_noLinkAcross : (rayInjectiveExecutionRaw hMGU P S).NoLinkAcross R S := by
  intro i j r s
  obtain ⟨ρ, hρ⟩ := executionP_ray hMGU r
  have e₁ := dual_rename_iff S r.value s.value ρ VariablePermutation.identity
  have e₂ := dual_rename_iff S s.value r.value VariablePermutation.identity ρ
  rw [hρ, show VariablePermutation.identity.forward = id from rfl, Term.rename_id] at e₁ e₂
  rw [← e₁, ← e₂]
  rcases R_ray_cases s with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
      fun h => absurd (dual_col_iff.mp h) (by decide)⟩
  · exact ⟨(not_dual_dRay _).2, (not_dual_dRay _).1⟩

/-- **`R` has no link**: `−e(b)` is not dual to itself, and `d` has no colour. -/
theorem R_unlinked (d : DependencyEdge R S) : False := by
  have hd := d.dual
  rcases R_ray_cases d.left with ⟨-, hl⟩ | ⟨-, hl⟩ <;>
    rcases R_ray_cases d.right with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hl, hr] at hd
  · exact absurd (dual_col_iff.mp hd) (by decide)
  · exact (not_dual_dRay _).2 hd
  · exact (not_dual_dRay _).1 hd
  · exact (not_dual_dRay _).1 hd

/-- `[−e(b)]` and `[d]` are different entries: a variant keeps the head of each ray. -/
theorem starEB_ne_starD :
    (Quotient.mk _ starEB : UnorderedAlphaStar σ) ≠ Quotient.mk _ starD := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have hh := congrArg headOf (hρ ⟨0, Nat.zero_lt_one⟩)
  change some (Head.colour false (1 : Fin 2).val (1 : Fin 2).isLt) = some (Head.plain 4) at hh
  injection hh with hh
  cases hh

/-- **`Ex(Ex(P) ⊎ R)` has the entries `[−e(b)]` and `[d]`**: there is no link across `Ex(P)`
and `R`, so the classes of `R` are classes of the union, with the same entries, and `R` has
no link, so its classes are its two stars. By hand, the third entry is `[+e(a)]`. -/
theorem executedUnion_entries :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU P S).disjointUnion R) S
        (Quotient.mk _ starEB) ∧
      rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU P S).disjointUnion R) S
        (Quotient.mk _ starD) :=
  ⟨(rayInjectiveExecutionEntries_disjointUnion hMGU (executionP_noLinkAcross hMGU) _).mpr
      (.inr ⟨RayInjectiveCorrectSaturatedDiagram.single R_unlinked ⟨0, rfl⟩,
        rayInjectiveExecution_single hMGU R_unlinked _⟩),
    (rayInjectiveExecutionEntries_disjointUnion hMGU (executionP_noLinkAcross hMGU) _).mpr
      (.inr ⟨RayInjectiveCorrectSaturatedDiagram.single R_unlinked ⟨1, rfl⟩,
        rayInjectiveExecution_single hMGU R_unlinked _⟩)⟩

/-- **Execution invariance, the conclusion of ES2022 Lemma 5.2, fails for `⊥^1`, on sets of
entries, for a pair whose links split**: `P ⊥^1 R` holds, as `Ex(P ⊎ R)` has the one entry `[d]`,
and `Ex(P) ⊥^1 R` fails, as `Ex(Ex(P) ⊎ R)` has the two entries `[−e(b)]` and `[d]`. The pair does
not meet Lemma 5.2's premise, read as Def 3.15 prints it (`shared_variable`), so this does not
refute the printed lemma. -/
theorem execution_invariance_fails :
    OrthogonalOne hMGU S P R ∧ ¬ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU P S) R :=
  ⟨orthogonalOne_P_R hMGU, fun ⟨_, hs⟩ => starEB_ne_starD
    (((hs _).mp (executedUnion_entries hMGU).1).trans
      ((hs _).mp (executedUnion_entries hMGU).2).symm)⟩

/-- **So `R` does not see `P` and its execution alike** (`SeesExecution`, #288's predicate), for
`⊥^1`. -/
theorem not_seesExecution :
    ¬ SeesExecution (OrthogonalOne hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) P R :=
  fun h => (execution_invariance_fails hMGU).2 (h.mp (execution_invariance_fails hMGU).1)

/-! ## ES2022 Cor 5.22 -/

/-- `Φf = [−c(X), +e(X)]`. -/
def Φf : RawConstellation σ := RawConstellation.ofList [starCE]

/-- `Φa = [+c(a)]`. -/
def Φa : RawConstellation σ := RawConstellation.ofList [starCA]

/-- **`P` is `Φf ⊎ Φa`**, up to presentation. -/
noncomputable def fa_equiv : P.PresentationEquiv (Φf.disjointUnion Φa) :=
  RawConstellation.ofListAppend [starCE] [starCA]

/-- **`Φa` and `R` have no variable.** Def 3.15's `Φa ⋒ R` collects variables `X ∈ vars(r′)`, for
rays `r′` of `Φa ⊎ R`, so it is empty: Cor 5.22's premise holds. Def 3.15 is not formalised, so
that step is a reading of it, not a theorem. -/
theorem no_variable :
    (∀ {i : Nat} (r : IndexedRay Φa i) (x : Nat), ¬ r.value.HasVar x) ∧
      ∀ {i : Nat} (r : IndexedRay R i) (x : Nat), ¬ r.value.HasVar x := by
  have hA : ∀ x : Nat, ¬ (col true 0 .a : Term σ).HasVar x := by
    rintro x ⟨_, j, -⟩
    exact Fin.elim0 j
  have hB : ∀ x : Nat, ¬ (col false 1 .b : Term σ).HasVar x := by
    rintro x ⟨_, j, -⟩
    exact Fin.elim0 j
  have hD : ∀ x : Nat, ¬ (dRay : Term σ).HasVar x := by
    rintro x ⟨j, -⟩
    exact Fin.elim0 j
  refine ⟨fun {i} r x h => ?_, fun {i} r x h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [(value_of_found (rfl : Φa 0 = some starCA) r).2] at h
      exact hA x h
    · have hf := r.found
      rw [show Φa i = none from List.getElem?_eq_none (by simp; omega)] at hf
      cases hf
  · rcases R_ray_cases r with ⟨-, hv⟩ | ⟨-, hv⟩
    · rw [hv] at h
      exact hB x h
    · rw [hv] at h
      exact hD x h

/-- **ES2022 Cor 5.22 fails for `⊥^1`, on sets of entries, with no competition for a ray**: `Φa`
and `R` have no variable (`no_variable`), yet `Φf ⊥^1 Φa ⊎ R` holds and `Ex(Φf ⊎ Φa) ⊥^1 R` does
not. Each ray of `Φf ⊎ Φa ⊎ R`, other than the uncoloured `d`, has one partner
(`partner_of_dual`). -/
theorem adjunction_fails :
    OrthogonalOne hMGU S Φf (Φa.disjointUnion R) ∧
      ¬ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) R := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := S) fa_equiv
  exact ⟨(unionInvariant_orthogonalOne hMGU S Φf Φa R).mp
      ((presentationInvariant_orthogonalOne hMGU S fa_equiv R).mp
        (execution_invariance_fails hMGU).1),
    fun h => (execution_invariance_fails hMGU).2
      ((presentationInvariant_orthogonalOne hMGU S e R).mpr h)⟩

/-! ## A behaviour at two locations -/

/-- **Two locations**, `c` and `e`, whose patterns are `c(X)` and `e(X)`, colour-erased: they
have no common instance, and one variable each. -/
def Λ : Locations σ (Fin 2) where
  pattern k := .app (.plain k.val) fun _ => .var 0
  pattern_hasVar_eq _ x y hx hy := by
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact hx.symm.trans hy
  pattern_apart {k k'} h θ θ' heq := by
    have hh := congrArg headOf heq
    change some (Head.plain k.val) = some (Head.plain k'.val) at hh
    injection hh with hh
    injection hh with hh
    exact h (Fin.ext hh)

/-- **A ray `±k(X)` is at the location `k`.** -/
theorem at_col (p : Bool) (k : Fin 2) : Λ.At k (col p k .var) :=
  ⟨VariablePermutation.identity, rfl⟩

/-- **A constellation whose rays are all `±k(X)` is located at both locations.** -/
theorem locatedAt_of_cols {Ψ : RawConstellation σ}
    (h : ∀ {i : Nat} (r : IndexedRay Ψ i), ∃ p k, r.value = col p k .var) :
    Λ.LocatedAt (fun _ => True) S Ψ := fun r _ => by
  obtain ⟨p, k, hv⟩ := h r
  exact ⟨k, trivial, hv ▸ at_col p k⟩

/-- `[+c(X)]`. -/
def starPC : RawStar σ := ⟨1, fun _ => col true 0 .var⟩

/-- `[−e(X)]`. -/
def starME : RawStar σ := ⟨1, fun _ => col false 1 .var⟩

/-- `[−c(X), +e(X)]` alone, `P`'s first star. -/
def Ax : RawConstellation σ := RawConstellation.ofList [starCE]

/-- The test `T = [+c(X)] + [−e(X)]`. -/
def T : RawConstellation σ := RawConstellation.ofList [starPC, starME]

/-- The rays of `T`: `+c(X)` at `0` and `−e(X)` at `1`. -/
theorem T_ray_cases {i : Nat} (r : IndexedRay T i) :
    (i = 0 ∧ r.value = col true 0 .var) ∨ (i = 1 ∧ r.value = col false 1 .var) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · exact .inl ⟨rfl, (value_of_found (rfl : T 0 = some starPC) r).2⟩
  · exact .inr ⟨rfl, (value_of_found (rfl : T 1 = some starME) r).2⟩
  · have hf := r.found
    rw [show T i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- The rays of `Ax`: `−c(X)` at position `0` and `+e(X)` at `1`. -/
theorem Ax_ray_cases {i : Nat} (r : IndexedRay Ax i) :
    i = 0 ∧ ((r.index.val = 0 ∧ r.value = col false 0 .var) ∨
      (r.index.val = 1 ∧ r.value = col true 1 .var)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Ax 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h' | h'
    · exact ⟨rfl, .inl ⟨h', by rw [hv]; simp only [h']; rfl⟩⟩
    · exact ⟨rfl, .inr ⟨h', by rw [hv]; simp only [h']; rfl⟩⟩
  · have hf := r.found
    rw [show Ax i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- **`T` has no link**: its rays have different colours. -/
theorem T_unlinked (d : DependencyEdge T S) : False := by
  have hd := d.dual
  rcases T_ray_cases d.left with ⟨-, hl⟩ | ⟨-, hl⟩ <;>
    rcases T_ray_cases d.right with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hl, hr] at hd <;>
    exact absurd (dual_col_iff.mp hd) (by decide)

/-- **`Ax` has no link**: its rays have different colours. -/
theorem Ax_unlinked (d : DependencyEdge Ax S) : False := by
  have hd := d.dual
  obtain ⟨-, hl⟩ := Ax_ray_cases d.left
  obtain ⟨-, hr⟩ := Ax_ray_cases d.right
  rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩ <;> rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hl, hr] at hd <;>
    exact absurd (dual_col_iff.mp hd) (by decide)

/-- `T` is located at both locations. -/
theorem T_locatedAt : Λ.LocatedAt (fun _ => True) S T := locatedAt_of_cols fun r => by
  rcases T_ray_cases r with ⟨-, hv⟩ | ⟨-, hv⟩
  · exact ⟨_, _, hv⟩
  · exact ⟨_, _, hv⟩

/-- `Ax` is located at both locations. -/
theorem Ax_locatedAt : Λ.LocatedAt (fun _ => True) S Ax := locatedAt_of_cols fun r => by
  obtain ⟨-, ⟨-, hv⟩ | ⟨-, hv⟩⟩ := Ax_ray_cases r
  · exact ⟨_, _, hv⟩
  · exact ⟨_, _, hv⟩

/-- **A constellation with no link normalises, on sets of entries**: its entries are its
stars. -/
theorem normalisingEntries_of_unlinked {L : List (RawStar σ)}
    (hR : DependencyEdge (RawConstellation.ofList L) S → False) :
    NormalisingEntries hMGU S (RawConstellation.ofList L) :=
  ⟨L.map (Quotient.mk _), fun _ ⟨d, hd⟩ => hd ▸ entry_mem_of_unlinked hMGU hR d⟩

/-- `T ⊎ Ax`: `[+c(X)]` at `0`, `[−c(X), +e(X)]` at `1` and `[−e(X)]` at `2`. -/
abbrev TA : RawConstellation σ := T.disjointUnion Ax

/-- **Every ray of `T ⊎ Ax` can be linked**: `+c(X)` and `−c(X)`, and `+e(X)` and `−e(X)`. -/
theorem TA_linkable {i : Nat} (r : IndexedRay TA i) :
    ∃ d : DependencyEdge TA S, d.source = i ∧ d.left.index.val = r.index.val := by
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi
  · rcases T_ray_cases (r.relabel (RawConstellation.disjointUnion_of_even T Ax hi).symm)
      with ⟨h0, hv⟩ | ⟨h1, hv⟩
    · refine ⟨⟨i, 1, r, ⟨2, starCE.2, rfl, 0⟩, ?_⟩, rfl, rfl⟩
      rw [show r.value = col true 0 .var from hv]
      exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩
    · refine ⟨⟨i, 1, r, ⟨2, starCE.2, rfl, 1⟩, ?_⟩, rfl, rfl⟩
      rw [show r.value = col false 1 .var from hv]
      exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, ⟨hn, hv⟩ | ⟨hn, hv⟩⟩ :=
      Ax_ray_cases (r.relabel (RawConstellation.disjointUnion_of_odd T Ax hi).symm)
    · refine ⟨⟨i, 0, r, ⟨1, starPC.2, rfl, 0⟩, ?_⟩, rfl, rfl⟩
      rw [show r.value = col false 0 .var from hv]
      exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩
    · refine ⟨⟨i, 2, r, ⟨1, starME.2, rfl, 0⟩, ?_⟩, rfl, rfl⟩
      rw [show r.value = col true 1 .var from hv]
      exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩

/-- **`T ⊎ Ax` normalises, on sets of entries**: every ray can be linked, so every class is
closed, with the entry `[]`. -/
theorem TA_normalisingEntries : NormalisingEntries hMGU S TA := by
  refine ⟨[UnorderedAlphaStar.empty], fun s ⟨D, hD⟩ => ?_⟩
  have hclosed : DiagramClosed (presentedDiagramOver D.onRaw) := by
    rintro ⟨p, havail, hfree⟩
    apply (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp D.onRaw_saturated
      p hfree
    obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p havail
    obtain ⟨d, hd, hk⟩ := TA_linkable r
    exact ⟨true, d, hd, hk.trans hr⟩
  have hD' : D = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver D.onRaw)
      D.onRaw_rayInjective hclosed D.onRaw_correct :=
    Subtype.ext (Subtype.ext D.onRaw_class.symm)
  rw [← hD, hD', rayInjectiveExecution_ofClosed]
  exact List.mem_singleton_self _

/-- **The behaviour `{T}^⊥` at both locations**, on sets of entries: relative to the located
universe `𝒰_L` of normalising constellations located at `c` and `e`. -/
def behaviourAt : PreBehaviour σ :=
  PreBehaviour.orthogonalIn (Λ.NormalisingEntriesAt hMGU S fun _ => True)
    (Λ.OrthogonalFinAt hMGU S fun _ => True) fun Ψ => Ψ = T

/-- **`{T}^⊥` at both locations is a behaviour, and it contains `[−c(X), +e(X)]`**, which is
not `∅`, on sets of entries: `T` and `Ax` are located and have no link, and `T ⊎ Ax` is located
and normalises. -/
theorem behaviourAt_nonVacuous :
    PreBehaviour.IsBehaviourIn (Λ.NormalisingEntriesAt hMGU S fun _ => True)
        (Λ.OrthogonalFinAt hMGU S fun _ => True) (behaviourAt hMGU) ∧
      behaviourAt hMGU Ax ∧ Ax ≠ emptyConstellation σ := by
  refine ⟨⟨fun Ψ => Ψ = T, ?_, rfl⟩, ⟨⟨normalisingEntries_of_unlinked hMGU Ax_unlinked,
    Ax_locatedAt⟩, ?_⟩, fun h => ?_⟩
  · rintro _ rfl
    exact ⟨normalisingEntries_of_unlinked hMGU T_unlinked, T_locatedAt⟩
  · rintro _ rfl
    exact ⟨TA_normalisingEntries hMGU, Locations.LocatedAt.disjointUnion T_locatedAt Ax_locatedAt⟩
  · have h0 : some starCE = (none : Option (RawStar σ)) := congrFun h 0
    cases h0

end TranscendentalSyntax.SourceStellar.LocatedBehavioursExamples
