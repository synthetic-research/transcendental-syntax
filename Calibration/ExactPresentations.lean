import TranscendentalSyntax.ExactConstellations

/-!
# Exactness and the choice of representatives

ES2022 Def 3.9's exactness, read literally on a raw presentation
(`RawConstellation.Exact`), depends on the stars' variable names, which
Convention 2.5 takes up to α. On `[+a(X)] + [−a(X)]`:
- the presentation is exact (`exact`);
- renaming the second star's `X` to `Y` presents the same constellation
  (`renamed_same`), but not exactly (`renamed_not_exact`): its link equates
  `a(X)` with `a(Y)`;
- both presentations are skeleton-exact (`renamed_skeletonExact`), so every
  diagram over the constellation is correct, whatever presentation it is built
  on (`every_diagram_correct`).

Skeleton-exactness is only a sufficient condition for correctness: it does not
give an exact presentation. `[+p(X), +q(X)] + [−p(Y), −q(Z)]` is skeleton-exact
(`sharedApart_skeletonExact`), but no α-representative of it is exact
(`sharedApart_no_exact_representative`): renaming the second star by one
permutation cannot send both `Y` and `Z` to the variable that `X` goes to.
-/

namespace TranscendentalSyntax.SourceStellar.ExactPresentations

/-- One unary colour `a`. -/
private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

/-- `+a(X)`. -/
private def posA : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

/-- `−a(X)`. -/
private def negA : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 0)

/-- `[+a(X)] + [−a(X)]`. -/
def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨1, fun _ => posA⟩
    else if i = 1 then some ⟨1, fun _ => negA⟩ else none

/-- `a(X)`, the underlying term of both rays. -/
private def aX : Term σ := .app (.plain 0) (fun _ => .var 0)

/-- Every ray of the constellation has the underlying term `a(X)`. -/
private theorem underlying_ray {i : Nat} (r : IndexedRay Φ i) : Term.underlying r.value = aX := by
  obtain ⟨count, star, found, index⟩ := r
  have hcases : i = 0 ∨ i = 1 := by
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr h1
      · simp [Φ, h0, h1] at found
  rcases hcases with rfl | rfl
  · simp [Φ] at found
    obtain ⟨rfl, h⟩ := found
    cases h
    exact congrArg (Term.app (.plain 0)) (funext fun _ => rfl)
  · simp [Φ] at found
    obtain ⟨rfl, h⟩ := found
    cases h
    exact congrArg (Term.app (.plain 0)) (funext fun _ => rfl)

/-- **The presentation is exact.** -/
theorem exact : Φ.Exact C := fun d => (underlying_ray d.left).trans (underlying_ray d.right).symm

/-- The transposition of the variables `0` and `1`. -/
private def swap01 : VariablePermutation where
  forward x := if x = 0 then 1 else if x = 1 then 0 else x
  backward x := if x = 0 then 1 else if x = 1 then 0 else x
  leftInv x := by by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp_all
  rightInv x := by by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp_all

/-- Rename the second star's `X` to `Y`, and leave the first star alone. -/
private def ρ : Nat → VariablePermutation :=
  fun i => if i = 1 then swap01 else VariablePermutation.identity

/-- `[+a(X)] + [−a(Y)]`. -/
def renamed : RawConstellation σ := renameRawConstellation ρ Φ

/-- **It presents the same constellation.** -/
theorem renamed_same : quotientOfRaw renamed = quotientOfRaw Φ := quotientOfRaw_rename Φ ρ

/-- The link from `+a(X)` to `−a(X)`. -/
private def link : DependencyEdge Φ C where
  source := 0
  target := 1
  left := ⟨1, fun _ => posA, by simp [Φ], 0⟩
  right := ⟨1, fun _ => negA, by simp [Φ], 0⟩
  dual := by
    refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), ?_⟩
    rfl

/-- **But not exactly**: its link equates `a(X)` with `a(Y)`. -/
theorem renamed_not_exact : ¬ renamed.Exact C := by
  intro h
  have hl := h (link.rename Φ C ρ)
  change Term.underlying (Term.rename (ρ 0).forward posA) =
    Term.underlying (Term.rename (ρ 1).forward negA) at hl
  injection hl with _ hargs
  have h0 := congrFun hargs ⟨0, by decide⟩
  injection h0 with hx
  exact absurd hx (by decide)

/-- **Both presentations are skeleton-exact.** -/
theorem renamed_skeletonExact : renamed.SkeletonExact C := exact.skeletonExact.rename ρ

/-- **Every diagram over the constellation is correct**, whatever presentation it
is built on. -/
theorem every_diagram_correct (δ : DiagramOver (quotientOfRaw Φ) C) : δ.correct2022 :=
  δ.correct2022_of_exactPresentation rfl exact

/-! ## No converse -/

/-- Two unary colours, `p` (`0`) and `q` (`1`). -/
private def τ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0 ∨ f = 1

private theorem colourable_fin2 (k : Fin 2) : τ.colourable k.val := by
  have := k.isLt
  show k.val = 0 ∨ k.val = 1
  omega

/-- `[+p(X), +q(X)]`: one variable shared by both rays. -/
def centre : Star τ 2 := fun k => .app (.colour true k.val (colourable_fin2 k)) (fun _ => .var 0)

/-- `[−p(Y), −q(Z)]`: two variables. -/
def apart : Star τ 2 := fun k => .app (.colour false k.val (colourable_fin2 k)) (fun _ => .var k.val)

/-- `[+p(X), +q(X)] + [−p(Y), −q(Z)]`. -/
def sharedApart : RawConstellation τ :=
  fun i => if i = 0 then some ⟨2, centre⟩ else if i = 1 then some ⟨2, apart⟩ else none

/-- Every ray of `sharedApart` has the colour of its position: `p` at `0`, `q`
at `1`. -/
private theorem ray_shape {i : Nat} (r : IndexedRay sharedApart i) :
    ∃ (pol : Bool) (h : τ.colourable r.index.val) (x : Nat),
      r.value = .app (.colour pol r.index.val h) (fun _ => .var x) := by
  obtain ⟨count, star, found, index⟩ := r
  have hcases : i = 0 ∨ i = 1 := by
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr h1
      · simp [sharedApart, h0, h1] at found
  rcases hcases with rfl | rfl
  · simp [sharedApart] at found
    obtain ⟨rfl, h⟩ := found
    cases h
    exact ⟨true, _, 0, rfl⟩
  · simp [sharedApart] at found
    obtain ⟨rfl, h⟩ := found
    cases h
    exact ⟨false, _, index.val, rfl⟩

private theorem skeleton_colour (pol : Bool) (k : Nat) (h : τ.colourable k) (x : Nat) :
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm ()
      (Term.underlying (.app (.colour pol k h) (fun _ => .var x) : Term τ))) =
      .app (.plain k) (fun _ => .var () 0) :=
  rfl

/-- **`[+p(X), +q(X)] + [−p(Y), −q(Z)]` is skeleton-exact**: a link joins two
rays of one colour, and both have the skeleton `p(•)` or both `q(•)`. -/
theorem sharedApart_skeletonExact : sharedApart.SkeletonExact C := by
  intro d
  obtain ⟨pl, hl, xl, hvl⟩ := ray_shape d.left
  obtain ⟨pr, hr, xr, hvr⟩ := ray_shape d.right
  obtain ⟨-, -, θ, hθ⟩ := d.dual
  rw [hvl, hvr] at hθ
  have hk : d.left.index.val = d.right.index.val := by
    injection hθ with hhead
    injection hhead
  rw [hvl, hvr, skeleton_colour, skeleton_colour]
  exact congrArg (fun k => (.app (.plain k) (fun _ => .var () 0) : ScopedTerm τ Unit)) hk

/-- The `p`-link and the `q`-link from the first star to the second. -/
private def colourLink (k : Fin 2) : DependencyEdge sharedApart C where
  source := 0
  target := 1
  left := ⟨2, centre, rfl, k⟩
  right := ⟨2, apart, rfl, k⟩
  dual := ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), rfl⟩

/-- **But no α-representative of it is exact**: one permutation of the second
star would have to send `Y` and `Z` to the variable that `X` goes to. So
skeleton-exactness does not give an exact presentation. -/
theorem sharedApart_no_exact_representative (Φ' : RawConstellation τ)
    (h : quotientOfRaw sharedApart = quotientOfRaw Φ') : ¬ Φ'.Exact C := by
  obtain ⟨ρ, rfl⟩ := (quotientOfRaw_eq_iff_renaming sharedApart Φ').mp h
  intro hex
  have var_eq : ∀ k : Fin 2, (ρ 0).forward 0 = (ρ 1).forward k.val := by
    intro k
    have hk := hex ((colourLink k).rename sharedApart C ρ)
    change Term.underlying (Term.rename (ρ 0).forward (centre k)) =
      Term.underlying (Term.rename (ρ 1).forward (apart k)) at hk
    injection hk with _ hargs
    have h0 := congrFun hargs ⟨0, Nat.zero_lt_one⟩
    injection h0
  have hYZ := congrArg (ρ 1).backward ((var_eq 0).symm.trans (var_eq 1))
  rw [(ρ 1).leftInv, (ρ 1).leftInv] at hYZ
  exact absurd hYZ (by decide)

end TranscendentalSyntax.SourceStellar.ExactPresentations
