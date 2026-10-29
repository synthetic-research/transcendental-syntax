import TranscendentalSyntax.ExecutionAdjunction

/-!
# The hypotheses of the split adjunction hold with a shared variable

`ExecutionAdjunction` proves the adjunction (ES2022 Cor 5.22, thesis §69.46),
`Φf ⊥ Φa ⊎ Φb` exactly when `Ex_A(Φf ⊎ Φa) ⊥ Φb`, for `⊥^1` and `⊥^fin` on sets of entries,
when a recolouring splits the links (`RawConstellation.SplitsLinks`): `Φf ⊎ Φa` for `A`
recolours into a constellation `Φt` for a second selection `B`, and `(Φf ⊎ Φa) ⊎ Φb` for `A`
into `Φt ⊎ Φb` for `A ∪ B`. It also asks for the fragment (`Φt` and `Φb` objective, `A` and
`B` disjoint and closed under `op`), for H1′ and H2 for `B` on `Φt`, and for no ray of `Φb`
with a colour in `B`. This module checks that these hypotheses are not vacuous: they all
hold for a triple in which the variable of an axiom-shaped star, two rays sharing their
variable as an axiom's star in ES2022 Def 4.17's vehicle does, is in a link inside
`Φf ⊎ Φa` and in a link to `Φb`.

The signature has three unary colours, `c`, `c′` and `d`, and the plain constant `a`. The
triple is `Φf = [+c(X), +d(X)]`, `Φa = [−c(Y)]` and `Φb = [−d(a)]`, with `A = {±c, ±d}` and
`B = {±c′}`, and `Φt = [+c′(X), +d(X)] + [−c′(Y)]` is `Φf ⊎ Φa` with `c` recoloured to `c′`.
- **The variable is shared across the split** (`shared_variable`): in `(Φf ⊎ Φa) ⊎ Φb`,
  `+c(X)` is linked for `A` to `Φa`'s `−c(Y)`, and `+d(X)` to `Φb`'s `−d(a)`. The split
  turns the first link into a `B`-link of `Φt` and keeps the second an `A`-link.
- **The links split** (`splitsLinks`), by two recolourings proved field by field
  (`inner_recolouring`, `union_recolouring`). The constellations have the same shape. Two
  rays `±k(t)` are dual exactly when both are selected, with one colour and opposite
  polarities (`dual_col_iff`), so the links correspond (`Ψ_dual_iff`, `Ψb_dual_iff`). The
  link by `c` keeps its solutions when renamed to `c′` (`sameLinkSolutions_recolour`), and
  the link by `d` is unchanged. The rays that change, `+c(X)` and `−c(Y)`, are linked.
- **The other hypotheses hold** (`hypotheses`). `Φt` and `Φb` are objective, and `A` and
  `B` are disjoint and closed under `op`. H1′ (`renamesSelected`) follows from renaming
  links for `B` and one variable in each ray
  (`RawConstellation.RenamingLinked.renamesSelected`), and H2 (`normalising`) from bounded
  support, unique partners and renaming links
  (`RawConstellation.UniquePartners.normalising`). The one ray of `Φb`, `−d(a)`, has no
  colour in `B`.
- **So the adjunction holds for this triple** (`orthogonalOne_iff`, `orthogonalFin_iff`),
  as instances of `orthogonalOne_adjunction` and `orthogonalFin_adjunction`.
- **Both sides of `⊥^1` hold, with the one entry `[]`** (`orthogonalOne_both`). Every ray
  of `Φf ⊎ (Φa ⊎ Φb)` can be linked, so every class is closed (`U_closed`). There is a
  class: every ray has one partner for `A`, and putting `a` for every variable makes every
  diagram correct (`U_diagramsCorrect`), which replaces renaming links, since the link by
  `d` puts `a` for `X` (`RawConstellation.UniquePartners.normalising_of_diagramsCorrect`).
  So `Ex_A(Φf ⊎ (Φa ⊎ Φb))` has exactly the entry `[]` (`U_entries`). That
  `Ex_A(Ex_A(Φf ⊎ Φa) ⊎ Φb)` has it too is derived from
  `rayInjectiveExecutionEntries_adjunction`, not computed separately.

What this module does not claim:
- It is one fixture, on sets of entries. It shows that the hypotheses can hold together
  with a variable shared across the split, not that they are needed, nor which other
  constellations meet them.
- It is not an MLL proof-structure with a test: the stars translate no proof-structure
  (ES2022 Def 4.17) and no test (Def 4.27), and Prop 5.23 and ES2022 §6 are not treated.
- Nothing is refuted or proved counting classes, the reading in which ES2022 Lemma 3.17
  fails even under H1′ and H2 (`MultiplicityCounterexample`).
- ES2022's premise on shared variables (Def 3.15) and the thesis's on shared rays (§64.7)
  are not formalised, and whether they hold here is not claimed.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27, on ray-injective
diagrams, ES2020 Def 18), under `hMGU`, placed in a constellation by
`rayInjectiveExecutionRaw` (#135, gate 4). The union is #174's
`RawConstellation.disjointUnion`, and `⊥^1` and `⊥^fin` are `OrthogonalOne` and
`OrthogonalFin`, ES2022 Def 5.1 on sets of entries, which are α-classes of stars up to
reindexing (`rayInjectiveExecutionEntries`, #191). The hypotheses checked here, the split,
H1′ and H2, are the library's, not the sources'. A calibration for #58 (B1.4).
-/

namespace TranscendentalSyntax.SourceStellar.AdjunctionExample

/-! ## The constellations -/

/-- Three unary colours, `c` (`0`), `c′` (`1`) and `d` (`2`); every other symbol is a
plain constant, among them `a` (`3`). -/
def σ : Signature where
  arity := fun f => if f < 3 then 1 else 0
  colourable := fun f => f < 3

/-- The argument of a ray: the variable `0` (`X` or `Y`, by star) or the constant `a`. -/
inductive Arg where
  | var
  | a

/-- The term of an argument. -/
def Arg.term : Arg → Term σ
  | .var => .var 0
  | .a => .app (.plain 3) Fin.elim0

/-- `±k(t)`, for a colour `k` (`c`, `c′` or `d`) and an argument `t`. -/
def col (p : Bool) (k : Fin 3) (t : Arg) : Term σ :=
  .app (.colour p k.val k.isLt) (fun _ => t.term)

/-- The rays of `[+k(X), +d(X)]`, by position. -/
def rayF (k : Fin 3) : Nat → Term σ
  | 0 => col true k .var
  | _ => col true 2 .var

/-- `[+k(X), +d(X)]`, the axiom-shaped star. -/
def starF (k : Fin 3) : RawStar σ := ⟨2, fun j => rayF k j.val⟩

/-- `[−k(Y)]`. -/
def starA (k : Fin 3) : RawStar σ := ⟨1, fun _ => col false k .var⟩

/-- `[−d(a)]`. -/
def starB : RawStar σ := ⟨1, fun _ => col false 2 .a⟩

/-- `Φf = [+c(X), +d(X)]`. -/
def Φf : RawConstellation σ := RawConstellation.ofList [starF 0]

/-- `Φa = [−c(Y)]`. -/
def Φa : RawConstellation σ := RawConstellation.ofList [starA 0]

/-- `Φb = [−d(a)]`. -/
def Φb : RawConstellation σ := RawConstellation.ofList [starB]

/-- `[+k(X), +d(X)] ⊎ [−k(Y)]`, with `[+k(X), +d(X)]` at `0` and `[−k(Y)]` at `1`: `Φf ⊎ Φa`
for `c` (`Ψ 0`), and `Φt` for `c′` (`Ψ 1`). -/
abbrev Ψ (k : Fin 3) : RawConstellation σ :=
  (RawConstellation.ofList [starF k]).disjointUnion (RawConstellation.ofList [starA k])

/-- `Φt = [+c′(X), +d(X)] + [−c′(Y)]`: `Φf ⊎ Φa` with `c` recoloured to `c′`. -/
abbrev Φt : RawConstellation σ := Ψ 1

/-- `Ψ k ⊎ Φb`, with `[+k(X), +d(X)]` at `0`, `[−d(a)]` at `1` and `[−k(Y)]` at `2`:
`(Φf ⊎ Φa) ⊎ Φb` for `c` (`Ψb 0`), and `Φt ⊎ Φb` for `c′` (`Ψb 1`). -/
abbrev Ψb (k : Fin 3) : RawConstellation σ := (Ψ k).disjointUnion Φb

/-- `A`: the colours `c` and `d`, with either polarity. -/
abbrev SA : Bool → Nat → Prop := fun _ f => f = 0 ∨ f = 2

/-- `B`: the colour `c′`, with either polarity. -/
abbrev SB : Bool → Nat → Prop := fun _ f => f = 1

/-! ## Rays and links -/

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- An argument has no colour. -/
private theorem arg_not_selected {S : Bool → Nat → Prop} (t : Arg) :
    ¬ HasSelectedColour S t.term := by
  cases t
  · exact id
  · rintro ⟨i, -⟩
    exact Fin.elim0 i

/-- **A ray `±k(t)` has a selected colour exactly when `k`, with its polarity, is
selected.** -/
theorem hasSelectedColour_col_iff {S : Bool → Nat → Prop} {p : Bool} {k : Fin 3} {t : Arg} :
    HasSelectedColour S (col p k t) ↔ S p k.val :=
  ⟨fun h => Or.resolve_right h fun ⟨_, h'⟩ => arg_not_selected t h', Or.inl⟩

/-- Putting `a` for every variable sends an argument, renamed, to `a`. -/
private theorem subst_rename_arg (t : Arg) (ρ : Nat → Nat) :
    Term.subst (fun _ => Arg.a.term) (Term.rename ρ t.term) = Arg.a.term := by
  cases t
  · rfl
  · exact congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

/-- And its opposite too. -/
private theorem subst_opposite_rename_arg (t : Arg) (ρ : Nat → Nat) :
    Term.subst (fun _ => Arg.a.term) (Term.opposite (Term.rename ρ t.term)) = Arg.a.term := by
  cases t
  · rfl
  · exact congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

/-- **Two rays `±k(t)` are dual exactly when both are selected, with one colour and
opposite polarities**: their arguments, variables or `a`, always unify. -/
theorem dual_col_iff {S : Bool → Nat → Prop} {p q : Bool} {f g : Fin 3} {t u : Arg} :
    Dual S (col p f t) (col q g u) ↔ S p f.val ∧ S q g.val ∧ f = g ∧ p = !q := by
  constructor
  · rintro ⟨hf, hg, θ, hθ⟩
    have hh := congrArg headOf hθ
    change some (Head.colour p f.val f.isLt) = some (Head.colour (!q) g.val g.isLt) at hh
    injection hh with hh
    injection hh with hp hfg
    exact ⟨hasSelectedColour_col_iff.mp hf, hasSelectedColour_col_iff.mp hg, Fin.ext hfg, hp⟩
  · rintro ⟨hf, hg, rfl, rfl⟩
    exact ⟨hasSelectedColour_col_iff.mpr hf, hasSelectedColour_col_iff.mpr hg,
      fun _ => Arg.a.term, congrArg (Term.app (.colour (!q) f.val f.isLt))
        (funext fun _ => (subst_rename_arg t _).trans (subst_opposite_rename_arg u _).symm)⟩

/-- **Renaming `c` to `c′` at the heads of two rays keeps the solutions of their
equation** (`SameLinkSolutions.rename_head`): `±c(t)` and `±c(u)` become `±c′(t)` and
`±c′(u)`. -/
theorem sameLinkSolutions_recolour {p q : Bool} {t u : Arg} :
    SameLinkSolutions (col p 0 t) (col q 0 u) (col p 1 t) (col q 1 u) :=
  SameLinkSolutions.rename_head (f := 0) (g := 1) rfl
    (a := fun _ => Term.underlying t.term) (b := fun _ => Term.underlying u.term)
    (a' := fun _ => Term.underlying t.term) (b' := fun _ => Term.underlying u.term)
    rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- A ray at a known star is one of its rays, at its position. -/
private theorem value_of_found {R : RawConstellation σ} {i : Nat} {s : RawStar σ}
    (hs : R i = some s) (r : IndexedRay R i) :
    ∃ h : r.index.val < s.1, r.value = s.2 ⟨r.index.val, h⟩ := by
  have hc : r.count = s.1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have h : r.index.val < s.1 := hc ▸ r.index.isLt
  exact ⟨h, IndexedRay.value_eq_of_position r ⟨s.1, s.2, hs, ⟨r.index.val, h⟩⟩ rfl⟩

/-! ## `Ψ k`: `Φf ⊎ Φa` and `Φt` -/

/-- The rays of `Ψ k`, by star and position: `+k(X)` and `+d(X)` at `0`, and `−k(Y)` at
`1`. -/
def rayΨ (k : Fin 3) : Nat → Nat → Term σ
  | 0, n => rayF k n
  | _, _ => col false k .var

/-- The three rays of `Ψ k`. -/
def KindΨ (i n : Nat) : Prop := (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0)

/-- `Ψ k` has no star beyond `1`. -/
theorem Ψ_none {k : Fin 3} {i : Nat} (hi : 2 ≤ i) : Ψ k i = none := by
  unfold Ψ RawConstellation.disjointUnion RawConstellation.ofList
  split <;> exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)

/-- Every ray of `Ψ k` is one of its three. -/
theorem Ψ_ray_cases {k : Fin 3} {i : Nat} (r : IndexedRay (Ψ k) i) :
    KindΨ i r.index.val ∧ r.value = rayΨ k i r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Ψ k 0 = some (starF k)) r
    have h2 : r.index.val < 2 := h
    exact ⟨by unfold KindΨ; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Ψ k 1 = some (starA k)) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindΨ; omega, hv⟩
  · have hf := r.found
    rw [Ψ_none hi] at hf
    cases hf

/-- **Every ray of `Ψ k` is a colour applied to the variable `0`.** -/
theorem Ψ_col {k : Fin 3} {i : Nat} (r : IndexedRay (Ψ k) i) : ∃ p f, r.value = col p f .var := by
  obtain ⟨hl, hv⟩ := Ψ_ray_cases r
  rw [hv]
  unfold KindΨ at hl
  rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rw [hn] <;> exact ⟨_, _, rfl⟩

/-- `Ψ k` and `Ψ k'` have the same shape. -/
private theorem Ψ_shape (k k' : Fin 3) (i : Nat) :
    (Ψ k i).map Sigma.fst = (Ψ k' i).map Sigma.fst := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · rfl
  · rfl
  · rw [Ψ_none hi, Ψ_none hi]

/-- **The links of `Ψ k`**: `+k(X)` with `−k(Y)`, the same for `c` and `A` as for `c′` and
`B`. -/
theorem Ψ_dual_iff {i n j m : Nat} (hl : KindΨ i n) (hr : KindΨ j m) :
    Dual SA (rayΨ 0 i n) (rayΨ 0 j m) ↔ Dual SB (rayΨ 1 i n) (rayΨ 1 j m) := by
  unfold KindΨ at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact dual_col_iff.trans (Iff.trans (by decide) dual_col_iff.symm)

/-- The linked rays of `Ψ 0` keep their solutions in `Ψ 1`: its one link is recoloured. -/
private theorem Ψ_solutions {i n j m : Nat} (hl : KindΨ i n) (hr : KindΨ j m)
    (hd : Dual SA (rayΨ 0 i n) (rayΨ 0 j m)) :
    SameLinkSolutions (rayΨ 0 i n) (rayΨ 0 j m) (rayΨ 1 i n) (rayΨ 1 j m) := by
  unfold KindΨ at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | exact sameLinkSolutions_recolour
      | exact absurd (dual_col_iff.mp hd) (by decide)

/-- **`Φf ⊎ Φa` for `A` recolours into `Φt` for `B`** (`Ψ 0` into `Ψ 1`): the same shape and
links, the link `+c(X)`, `−c(Y)` becoming `+c′(X)`, `−c′(Y)` with the same solutions, and the
rays that change form that link. -/
theorem inner_recolouring : (Ψ 0).Recolouring (Ψ 1) SA SB where
  shape := Ψ_shape 0 1
  dual_iff r s r' s' hr hs := by
    obtain ⟨hl, hlv⟩ := Ψ_ray_cases (k := 0) r
    obtain ⟨hm, hsv⟩ := Ψ_ray_cases (k := 0) s
    rw [hlv, hsv, (Ψ_ray_cases (k := 1) r').2, (Ψ_ray_cases (k := 1) s').2, ← hr, ← hs]
    exact Ψ_dual_iff hl hm
  solutions r s r' s' hr hs hd := by
    obtain ⟨hl, hlv⟩ := Ψ_ray_cases (k := 0) r
    obtain ⟨hm, hsv⟩ := Ψ_ray_cases (k := 0) s
    rw [hlv, hsv] at hd
    rw [hlv, hsv, (Ψ_ray_cases (k := 1) r').2, (Ψ_ray_cases (k := 1) s').2, ← hr, ← hs]
    exact Ψ_solutions hl hm hd
  linkable_of_ne r r' hr hne := by
    obtain ⟨hl, hlv⟩ := Ψ_ray_cases (k := 0) r
    rw [hlv, (Ψ_ray_cases (k := 1) r').2, ← hr] at hne
    rw [hlv]
    unfold KindΨ at hl
    rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rw [hn] at hne ⊢
    · exact ⟨1, ⟨1, fun _ => col false 0 .var, rfl, 0⟩, dual_col_iff.mpr (by decide)⟩
    · exact absurd rfl hne
    · exact ⟨0, ⟨2, fun j => rayF 0 j.val, rfl, 0⟩, dual_col_iff.mpr (by decide)⟩

/-! ## `Ψb k`: `(Φf ⊎ Φa) ⊎ Φb` and `Φt ⊎ Φb` -/

/-- The rays of `Ψb k`, by star and position: `+k(X)` and `+d(X)` at `0`, `−d(a)` at `1`,
and `−k(Y)` at `2`. -/
def rayΨb (k : Fin 3) : Nat → Nat → Term σ
  | 0, n => rayF k n
  | 1, _ => col false 2 .a
  | _, _ => col false k .var

/-- The four rays of `Ψb k`. -/
def KindΨb (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0) ∨ (i = 2 ∧ n = 0)

/-- `Φb` has no star beyond `0`. -/
theorem Φb_none {i : Nat} (hi : 1 ≤ i) : Φb i = none :=
  List.getElem?_eq_none (by simp only [List.length_singleton]; omega)

/-- `Ψb k` has no star beyond `2`. -/
theorem Ψb_none {k : Fin 3} {i : Nat} (hi : 3 ≤ i) : Ψb k i = none := by
  unfold Ψb RawConstellation.disjointUnion
  split
  · exact Ψ_none (by omega)
  · exact Φb_none (by omega)

/-- Every ray of `Ψb k` is one of its four. -/
theorem Ψb_ray_cases {k : Fin 3} {i : Nat} (r : IndexedRay (Ψb k) i) :
    KindΨb i r.index.val ∧ r.value = rayΨb k i r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Ψb k 0 = some (starF k)) r
    have h2 : r.index.val < 2 := h
    exact ⟨by unfold KindΨb; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Ψb k 1 = some starB) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindΨb; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : Ψb k 2 = some (starA k)) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindΨb; omega, hv⟩
  · have hf := r.found
    rw [Ψb_none hi] at hf
    cases hf

/-- `Ψb k` and `Ψb k'` have the same shape. -/
private theorem Ψb_shape (k k' : Fin 3) (i : Nat) :
    (Ψb k i).map Sigma.fst = (Ψb k' i).map Sigma.fst := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · rfl
  · rfl
  · rfl
  · rw [Ψb_none hi, Ψb_none hi]

/-- **The links of `Ψb k`**: `+k(X)` with `−k(Y)` and `+d(X)` with `−d(a)`, the same for
`c` and `A` as for `c′` and `A ∪ B`. -/
theorem Ψb_dual_iff {i n j m : Nat} (hl : KindΨb i n) (hr : KindΨb j m) :
    Dual SA (rayΨb 0 i n) (rayΨb 0 j m) ↔
      Dual (fun p f => SA p f ∨ SB p f) (rayΨb 1 i n) (rayΨb 1 j m) := by
  unfold KindΨb at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact dual_col_iff.trans (Iff.trans (by decide) dual_col_iff.symm)

/-- The linked rays of `Ψb 0` keep their solutions in `Ψb 1`: the link by `c` is
recoloured, and the link by `d` is unchanged. -/
private theorem Ψb_solutions {i n j m : Nat} (hl : KindΨb i n) (hr : KindΨb j m)
    (hd : Dual SA (rayΨb 0 i n) (rayΨb 0 j m)) :
    SameLinkSolutions (rayΨb 0 i n) (rayΨb 0 j m) (rayΨb 1 i n) (rayΨb 1 j m) := by
  unfold KindΨb at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | exact SameLinkSolutions.of_underlying rfl rfl
      | exact sameLinkSolutions_recolour
      | exact absurd (dual_col_iff.mp hd) (by decide)

/-- **`(Φf ⊎ Φa) ⊎ Φb` for `A` recolours into `Φt ⊎ Φb` for `A ∪ B`** (`Ψb 0` into `Ψb 1`):
the same shape and links, the link by `c` recoloured and the link by `d` unchanged, and the
rays that change form the link by `c`. -/
theorem union_recolouring : (Ψb 0).Recolouring (Ψb 1) SA (fun p f => SA p f ∨ SB p f) where
  shape := Ψb_shape 0 1
  dual_iff r s r' s' hr hs := by
    obtain ⟨hl, hlv⟩ := Ψb_ray_cases (k := 0) r
    obtain ⟨hm, hsv⟩ := Ψb_ray_cases (k := 0) s
    rw [hlv, hsv, (Ψb_ray_cases (k := 1) r').2, (Ψb_ray_cases (k := 1) s').2, ← hr, ← hs]
    exact Ψb_dual_iff hl hm
  solutions r s r' s' hr hs hd := by
    obtain ⟨hl, hlv⟩ := Ψb_ray_cases (k := 0) r
    obtain ⟨hm, hsv⟩ := Ψb_ray_cases (k := 0) s
    rw [hlv, hsv] at hd
    rw [hlv, hsv, (Ψb_ray_cases (k := 1) r').2, (Ψb_ray_cases (k := 1) s').2, ← hr, ← hs]
    exact Ψb_solutions hl hm hd
  linkable_of_ne r r' hr hne := by
    obtain ⟨hl, hlv⟩ := Ψb_ray_cases (k := 0) r
    rw [hlv, (Ψb_ray_cases (k := 1) r').2, ← hr] at hne
    rw [hlv]
    unfold KindΨb at hl
    rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rw [hn] at hne ⊢
    · exact ⟨2, ⟨1, fun _ => col false 0 .var, rfl, 0⟩, dual_col_iff.mpr (by decide)⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact ⟨0, ⟨2, fun j => rayF 0 j.val, rfl, 0⟩, dual_col_iff.mpr (by decide)⟩

/-- **The links split** (`RawConstellation.SplitsLinks`): `(Φf ⊎ Φa) ⊎ Φb` for `A`
recolours into `Φt ⊎ Φb` for `A ∪ B`, and `Φf ⊎ Φa` for `A` into `Φt` for `B`. -/
theorem splitsLinks : (Φf.disjointUnion Φa).SplitsLinks Φb Φt SA SB :=
  ⟨union_recolouring, inner_recolouring⟩

/-! ## The other hypotheses -/

/-- Arguments are uncoloured. -/
theorem Arg.plainTerm : (t : Arg) → PlainTerm t.term
  | .var => .var 0
  | .a => .app 3 _ fun i => Fin.elim0 i

/-- **A ray `±k(t)` is objective**: a colour applied to a variable or to `a`. -/
theorem col_objective (p : Bool) (k : Fin 3) (t : Arg) : ObjectiveRay (col p k t) :=
  .inr ⟨p, k.val, k.isLt, fun _ => t.term, rfl, fun _ => t.plainTerm⟩

/-- **`Φt` is objective.** -/
theorem Φt_objective : Φt.Objective := fun r => by
  obtain ⟨p, f, h⟩ := Ψ_col (k := 1) r
  rw [h]
  exact col_objective p f .var

/-- The one ray of `Φb` is `−d(a)`. -/
theorem Φb_ray {j : Nat} (s : IndexedRay Φb j) : s.value = col false 2 .a := by
  rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj
  · exact (value_of_found (rfl : Φb 0 = some starB) s).2
  · have hf := s.found
    rw [Φb_none hj] at hf
    cases hf

/-- **`Φb` is objective.** -/
theorem Φb_objective : Φb.Objective := fun s => by
  rw [Φb_ray s]
  exact col_objective false 2 .a

/-- **`A` is closed under `op`.** -/
theorem SA_opClosed : OpClosed SA := fun _ _ h => h

/-- **So is `B`.** -/
theorem SB_opClosed : OpClosed SB := fun _ _ h => h

/-- **`A` and `B` are disjoint.** -/
theorem SA_SB_disjoint (p : Bool) (f : Nat) : SA p f → ¬ SB p f := by
  intro ha hb
  change f = 0 ∨ f = 2 at ha
  change f = 1 at hb
  omega

/-- **The links of `Φt` for `B` only rename**: linked rays have one colour, and every ray
has the argument `X`. -/
theorem Φt_renamingLinked : Φt.RenamingLinked SB := by
  intro i j s s' hd
  obtain ⟨p, f, hs⟩ := Ψ_col (k := 1) s
  obtain ⟨q, g, hs'⟩ := Ψ_col (k := 1) s'
  rw [hs, hs'] at hd ⊢
  obtain ⟨-, -, rfl, -⟩ := dual_col_iff.mp hd
  exact ⟨VariablePermutation.identity, (Term.rename_id _).symm⟩

/-- **Every ray of `Φt` has the one variable `X`**, those with a colour in `A` included. -/
theorem Φt_atMostOneVariable : Φt.SelectedAtMostOneVariable SA := by
  intro i r _ x y hx hy
  obtain ⟨p, f, h⟩ := Ψ_col (k := 1) r
  rw [h] at hx hy
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact (show 0 = x from hx).symm.trans (show 0 = y from hy)

/-- **H1′ for `B` on `Φt`** (`RawConstellation.RenamesSelected`), by the local condition
(`RawConstellation.RenamingLinked.renamesSelected`): renaming links for `B`, and at most one
variable in each ray with a colour in `A`. -/
theorem renamesSelected : Φt.RenamesSelected SA SB :=
  Φt_renamingLinked.renamesSelected Φt_atMostOneVariable

/-- **`Φt` has bounded support**: its stars are at `0` and `1`. -/
theorem Φt_supportBelow : Φt.SupportBelow 2 := fun i hi =>
  Nat.lt_of_not_le fun h => by
    have hn : Φt i = none := Ψ_none h
    rw [hn] at hi
    cases hi

/-- **Every ray of `Φt` with a colour in `B` has one partner**: `+c′(X)` and `−c′(Y)` are
each other's. -/
theorem Φt_uniquePartners : Φt.UniquePartners SB := by
  intro i r hsel
  obtain ⟨hl, hv⟩ := Ψ_ray_cases (k := 1) r
  rw [hv] at hsel ⊢
  unfold KindΨ at hl
  rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rw [hn] at hsel ⊢
  · refine ⟨1, ⟨1, fun _ => col false 1 .var, rfl, 0⟩, dual_col_iff.mpr (by decide),
      fun j' s' hd => ?_⟩
    obtain ⟨hm, hsv⟩ := Ψ_ray_cases (k := 1) s'
    rw [hsv] at hd
    unfold KindΨ at hm
    rcases hm with ⟨rfl, hm'⟩ | ⟨rfl, hm'⟩ | ⟨rfl, hm'⟩ <;> rw [hm'] at hd
    · exact absurd (dual_col_iff.mp hd) (by decide)
    · exact absurd (dual_col_iff.mp hd) (by decide)
    · exact ⟨rfl, hm'⟩
  · exact absurd (hasSelectedColour_col_iff.mp hsel) (by decide)
  · refine ⟨0, ⟨2, fun j => rayF 1 j.val, rfl, 0⟩, dual_col_iff.mpr (by decide),
      fun j' s' hd => ?_⟩
    obtain ⟨hm, hsv⟩ := Ψ_ray_cases (k := 1) s'
    rw [hsv] at hd
    unfold KindΨ at hm
    rcases hm with ⟨rfl, hm'⟩ | ⟨rfl, hm'⟩ | ⟨rfl, hm'⟩ <;> rw [hm'] at hd
    · exact ⟨rfl, hm'⟩
    · exact absurd (dual_col_iff.mp hd) (by decide)
    · exact absurd (dual_col_iff.mp hd) (by decide)

/-- **H2 for `B` on `Φt`** (`RawConstellation.Normalising`), from bounded support, unique
partners and renaming links (`RawConstellation.UniquePartners.normalising`). -/
theorem normalising : Φt.Normalising SB :=
  Φt_uniquePartners.normalising Φt_supportBelow Φt_renamingLinked

/-- **`Φb` has no ray for `B`.** -/
theorem Φb_noSelectedRay : Φb.NoSelectedRay SB := fun s h => by
  rw [Φb_ray s] at h
  exact absurd (hasSelectedColour_col_iff.mp h) (by decide)

/-! ## The adjunction -/

/-- **The hypotheses of `orthogonalOne_adjunction` and `orthogonalFin_adjunction` all hold**
for `Φf`, `Φa` and `Φb`, with `Φt`, `A` and `B`: the split, the fragment (objective `Φt` and
`Φb`, disjoint selections closed under `op`), H1′ and H2 for `B` on `Φt`, and no ray of `Φb`
for `B`. -/
theorem hypotheses :
    (Φf.disjointUnion Φa).SplitsLinks Φb Φt SA SB ∧ Φt.Objective ∧ Φb.Objective ∧
      OpClosed SA ∧ OpClosed SB ∧ (∀ p f, SA p f → ¬ SB p f) ∧ Φt.RenamesSelected SA SB ∧
      Φt.Normalising SB ∧ Φb.NoSelectedRay SB :=
  ⟨splitsLinks, Φt_objective, Φb_objective, SA_opClosed, SB_opClosed, SA_SB_disjoint,
    renamesSelected, normalising, Φb_noSelectedRay⟩

/-- **The variable of the axiom-shaped star is shared across the split**: in
`(Φf ⊎ Φa) ⊎ Φb` (`Ψb 0`), both rays of `[+c(X), +d(X)]`, at `0`, have the variable `X`;
`+c(X)` is linked for `A` to `−c(Y)`, at `2`, from `Φa`, so inside `Φf ⊎ Φa`, and `+d(X)` to
`−d(a)`, at `1`, from `Φb`. -/
theorem shared_variable :
    ∃ (r r' : IndexedRay (Ψb 0) 0) (s : IndexedRay (Ψb 0) 2) (s' : IndexedRay (Ψb 0) 1),
      r.index.val ≠ r'.index.val ∧ r.value.HasVar 0 ∧ r'.value.HasVar 0 ∧
        Dual SA r.value s.value ∧ Dual SA r'.value s'.value :=
  ⟨⟨2, fun j => rayF 0 j.val, rfl, 0⟩, ⟨2, fun j => rayF 0 j.val, rfl, 1⟩,
    ⟨1, fun _ => col false 0 .var, rfl, 0⟩, ⟨1, fun _ => col false 2 .a, rfl, 0⟩,
    by decide, ⟨⟨0, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, rfl⟩, dual_col_iff.mpr (by decide),
    dual_col_iff.mpr (by decide)⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **ES2022 Cor 5.22 (thesis §69.46) for `⊥^1`, on sets of entries, for this triple**: on
the ray-injective execution, under `hMGU`, `Φf ⊥^1 Φa ⊎ Φb` exactly when
`Ex_A(Φf ⊎ Φa) ⊥^1 Φb` (`orthogonalOne_adjunction`, whose hypotheses `hypotheses`
gives). -/
theorem orthogonalOne_iff :
    OrthogonalOne hMGU SA Φf (Φa.disjointUnion Φb) ↔
      OrthogonalOne hMGU SA (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) SA) Φb :=
  orthogonalOne_adjunction hMGU splitsLinks Φt_objective Φb_objective SA_opClosed SB_opClosed
    SA_SB_disjoint renamesSelected normalising Φb_noSelectedRay

/-- **ES2022 Cor 5.22 (thesis §69.46) for `⊥^fin`, on sets of entries, for this triple**:
on the ray-injective execution, under `hMGU`, `Φf ⊥^fin Φa ⊎ Φb` exactly when
`Ex_A(Φf ⊎ Φa) ⊥^fin Φb` (`orthogonalFin_adjunction`). -/
theorem orthogonalFin_iff :
    OrthogonalFin hMGU SA Φf (Φa.disjointUnion Φb) ↔
      OrthogonalFin hMGU SA (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) SA) Φb :=
  orthogonalFin_adjunction hMGU splitsLinks Φt_objective Φb_objective SA_opClosed SB_opClosed
    SA_SB_disjoint renamesSelected normalising Φb_noSelectedRay

/-! ## Both sides of `⊥^1` hold, with the one entry `[]` -/

/-- `Φf ⊎ (Φa ⊎ Φb)`, with `[+c(X), +d(X)]` at `0`, `[−c(Y)]` at `1` and `[−d(a)]` at `3`. -/
abbrev U : RawConstellation σ := Φf.disjointUnion (Φa.disjointUnion Φb)

/-- The rays of `U`, by star and position. -/
def rayU : Nat → Nat → Term σ
  | 0, n => rayF 0 n
  | 1, _ => col false 0 .var
  | _, _ => col false 2 .a

/-- The four rays of `U`. -/
def KindU (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0) ∨ (i = 3 ∧ n = 0)

/-- `U` has no star at `2` or beyond `3`. -/
theorem U_none {i : Nat} (hi : i = 2 ∨ 4 ≤ i) : U i = none := by
  unfold U RawConstellation.disjointUnion
  split
  · exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
  · split
    · exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
    · exact Φb_none (by omega)

/-- Every ray of `U` is one of its four. -/
theorem U_ray_cases {i : Nat} (r : IndexedRay U i) :
    KindU i r.index.val ∧ r.value = rayU i r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 3 ∨ (i = 2 ∨ 4 ≤ i)) with rfl | rfl | rfl | hi
  · obtain ⟨h, hv⟩ := value_of_found (rfl : U 0 = some (starF 0)) r
    have h2 : r.index.val < 2 := h
    exact ⟨by unfold KindU; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : U 1 = some (starA 0)) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindU; omega, hv⟩
  · obtain ⟨h, hv⟩ := value_of_found (rfl : U 3 = some starB) r
    have h1 : r.index.val < 1 := h
    exact ⟨by unfold KindU; omega, hv⟩
  · have hf := r.found
    rw [U_none hi] at hf
    cases hf

/-- **Every ray of `U` is `±k(t)` with `k`, with its polarity, in `A`.** -/
theorem U_col {i : Nat} (r : IndexedRay U i) : ∃ p f t, r.value = col p f t ∧ SA p f.val := by
  obtain ⟨hl, hv⟩ := U_ray_cases r
  rw [hv]
  unfold KindU at hl
  rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rw [hn] <;>
    exact ⟨_, _, _, rfl, by decide⟩

/-- **`U` has bounded support**: its stars are at `0`, `1` and `3`. -/
theorem U_supportBelow : U.SupportBelow 4 := fun i hi =>
  Nat.lt_of_not_le fun h => by
    rw [U_none (.inr h)] at hi
    cases hi

/-- The partner of each ray of `U`, as a star and a position. -/
def partnerU : Nat → Nat → Nat × Nat
  | 0, 0 => (1, 0)
  | 0, _ => (3, 0)
  | 1, _ => (0, 0)
  | _, _ => (0, 1)

/-- **Two rays of `U` are dual for `A` exactly when each is the other's partner**: `+c(X)`
and `−c(Y)`, and `+d(X)` and `−d(a)`. -/
private theorem U_dual_partner {i n j m : Nat} (hl : KindU i n) (hr : KindU j m) :
    Dual SA (rayU i n) (rayU j m) ↔ (j, m) = partnerU i n := by
  unfold KindU at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact dual_col_iff.trans (by decide)

/-- **Every ray of `U` has one partner for `A`.** -/
theorem U_uniquePartners : U.UniquePartners SA := by
  intro i r _
  obtain ⟨hl, hv⟩ := U_ray_cases r
  have key : ∀ (j : Nat) (s : IndexedRay U j),
      Dual SA r.value s.value ↔ (j, s.index.val) = partnerU i r.index.val := fun j s => by
    rw [hv, (U_ray_cases s).2]
    exact U_dual_partner hl (U_ray_cases s).1
  suffices h : ∃ (j : Nat) (s : IndexedRay U j), (j, s.index.val) = partnerU i r.index.val by
    obtain ⟨j, s, hs⟩ := h
    exact ⟨j, s, (key j s).mpr hs, fun j' s' hd =>
      Prod.mk.inj (((key j' s').mp hd).trans hs.symm)⟩
  unfold KindU at hl
  rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rw [hn]
  · exact ⟨1, ⟨1, fun _ => col false 0 .var, rfl, 0⟩, rfl⟩
  · exact ⟨3, ⟨1, fun _ => col false 2 .a, rfl, 0⟩, rfl⟩
  · exact ⟨0, ⟨2, fun j => rayF 0 j.val, rfl, 0⟩, rfl⟩
  · exact ⟨0, ⟨2, fun j => rayF 0 j.val, rfl, 1⟩, rfl⟩

/-- `a`, at any scope. -/
def scopedA {V : Type} : ScopedTerm σ V := .app (.plain 3) Fin.elim0

/-- Putting `a` for every variable sends `±k(t)`, colours erased, to `k(a)`. -/
private theorem subst_col {V : Type} (v : V) (p : Bool) (k : Fin 3) (t : Arg) :
    ScopedTerm.subst (fun _ _ => scopedA) (ScopedTerm.fromTerm v (Term.underlying (col p k t))) =
      ScopedTerm.app (.plain k.val) (fun _ => scopedA) := by
  cases t
  · rfl
  · exact congrArg (ScopedTerm.app (.plain k.val)) (funext fun _ =>
      congrArg (ScopedTerm.app (.plain 3)) (funext fun i => Fin.elim0 i))

/-- **Every diagram over `U` for `A` is correct**: putting `a` for every variable solves
every link, as linked rays have one colour. -/
theorem U_diagramsCorrect : U.DiagramsCorrect SA := fun δ =>
  ⟨fun _ _ => scopedA, fun e => by
    obtain ⟨p, f, t, hl, -⟩ := U_col (δ.presentation.map.edge e).left
    obtain ⟨q, g, u, hr, -⟩ := U_col (δ.presentation.map.edge e).right
    have hd := (δ.presentation.map.edge e).dual
    rw [hl, hr] at hd
    obtain ⟨-, -, rfl, -⟩ := dual_col_iff.mp hd
    change ScopedTerm.subst _ (ScopedTerm.fromTerm _
        (Term.underlying (δ.presentation.map.edge e).left.value)) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm _
        (Term.underlying (δ.presentation.map.edge e).right.value))
    rw [hl, hr, subst_col, subst_col]⟩

/-- **`U` is normalising for `A`**, so it has a correct saturated class
(`RawConstellation.UniquePartners.normalising_of_diagramsCorrect`). -/
theorem U_normalising : U.Normalising SA :=
  U_uniquePartners.normalising_of_diagramsCorrect U_supportBelow U_diagramsCorrect

/-- **Every ray of `U` can be linked**, to its partner. -/
private theorem U_linkable {i : Nat} (r : IndexedRay U i) :
    ∃ (out : Bool) (d : DependencyEdge U SA), cond out d.source d.target = i ∧
      cond out d.left.index.val d.right.index.val = r.index.val := by
  obtain ⟨p, f, t, hv, hf⟩ := U_col r
  obtain ⟨j, s, hd, -⟩ := U_uniquePartners r (by rw [hv]; exact hasSelectedColour_col_iff.mpr hf)
  exact ⟨true, ⟨i, j, r, s, hd⟩, rfl, rfl⟩

/-- **Every class of `U` is closed**: a free port would be linkable, against saturation. -/
theorem U_closed (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw U) SA) :
    DiagramClosed (presentedDiagramOver D.onRaw) := by
  rintro ⟨p, havail, hfree⟩
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  apply hsat p hfree
  obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p havail
  obtain ⟨out, d, hd, hk⟩ := U_linkable r
  exact ⟨out, d, hd, hk.trans hr⟩

/-- **So every entry of `Ex_A(Φf ⊎ (Φa ⊎ Φb))` is `[]`.** -/
theorem U_entry (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw U) SA) :
    rayInjectiveExecution hMGU D = UnorderedAlphaStar.empty := by
  have hD : D = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver D.onRaw)
      D.onRaw_rayInjective (U_closed D) D.onRaw_correct :=
    Subtype.ext (Subtype.ext D.onRaw_class.symm)
  exact (congrArg (rayInjectiveExecution hMGU) hD).trans
    (rayInjectiveExecution_ofClosed hMGU _ _ _ _)

/-- **`Ex_A(Φf ⊎ (Φa ⊎ Φb))` has exactly the entry `[]`**: every class has that entry, and
there is a class, `U` being normalising for `A`. -/
theorem U_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU U SA s ↔ s = UnorderedAlphaStar.empty := by
  constructor
  · rintro ⟨D, rfl⟩
    exact U_entry hMGU D
  · rintro rfl
    obtain ⟨D, -⟩ := U_normalising ⟨0, rfl⟩
    exact ⟨D, U_entry hMGU D⟩

/-- **Both sides of `⊥^1` hold, with the one entry `[]`**, on sets of entries, on the
ray-injective execution, under `hMGU`: `Ex_A(Φf ⊎ (Φa ⊎ Φb))` has exactly the entry `[]`
(`U_entries`), and so has `Ex_A(Ex_A(Φf ⊎ Φa) ⊎ Φb)`, by
`rayInjectiveExecutionEntries_adjunction`. So `Φf ⊥^1 Φa ⊎ Φb` and `Ex_A(Φf ⊎ Φa) ⊥^1 Φb`
both hold (ES2022 Def 5.1). -/
theorem orthogonalOne_both :
    (∀ s, rayInjectiveExecutionEntries hMGU (Φf.disjointUnion (Φa.disjointUnion Φb)) SA s ↔
        s = UnorderedAlphaStar.empty) ∧
      (∀ s, rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) SA).disjointUnion Φb) SA s ↔
        s = UnorderedAlphaStar.empty) ∧
      OrthogonalOne hMGU SA Φf (Φa.disjointUnion Φb) ∧
      OrthogonalOne hMGU SA (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) SA) Φb :=
  have h := rayInjectiveExecutionEntries_adjunction hMGU splitsLinks Φt_objective Φb_objective
    SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising Φb_noSelectedRay
  have h' : ∀ s, rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) SA).disjointUnion Φb) SA s ↔
        s = UnorderedAlphaStar.empty := fun s => (congrFun h s).to_iff.trans (U_entries hMGU s)
  ⟨U_entries hMGU, h', ⟨_, U_entries hMGU⟩, ⟨_, h'⟩⟩

end TranscendentalSyntax.SourceStellar.AdjunctionExample
