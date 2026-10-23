import TranscendentalSyntax.ExecutionSplitting

/-!
# Splitting a cut-like star

A calibration of `ExecutionSplitting` (#135, ES2022 Lemma 4.18's ⊗/⅋ case). The
signature has the colours `c` and `d`, the binary `·`, the constants `l` and `r`, and the
plain unary `a` and `e`. The selection is `{±c, ±d}`.

- **A split** (`splitting`). In `R = [+c(l·X), a(X)] + [+d(l·X), e(X)] + [+c(r·X), a(X)] +
  [+d(r·X), e(X)] + [−c(X), −d(X)]`, the last star, like a cut star whose rays share `X`,
  splits into `[−c(l·X), −d(l·X)]` and `[−c(r·X), −d(r·X)]` (`instantiateStar_cut`).
  - A ray of the split star is linked only with the atoms of its colour (`ray_kind`,
    `dual_col_heads`, `not_dual_plain`).
  - The link of `−k(X)` with `+k(b·X)` forces `b` (`forces_cut_atom`), and `−k(b·X)` keeps
    it (`dual_split_atom`).
- **So `R` and `R'` have equivalent executions** (`executions_split`) and the same entries
  (`entries_split`), with no class computed.
- **Beside unrelated free rays** (#210's review). In `Ru`, `R`'s first atom has a third ray
  `h(Y)`, with no colour and a variable that no link touches, and `[g(X), h(Y)]`, a star
  with no colour linked to nothing, is at `5`. The split, with `u_r` at the fresh `6`,
  still meets the contract (`splittingU`): a link of a ray of `u` reaches only the atoms
  of its colour (`linkU`), and every other star stays. So `Ru` and its split have
  equivalent executions and the same entries (`executionsU_split`, `entriesU_split`).
- **Without forcing.** The link of `−c(X)` with `+c(Y)` forces no branch (`not_forces`):
  `X = Y = Z` solves its equation with `X` a variable. By hand, splitting `[−c(X)]` in
  `[+c(Y), a(Y)] + [−c(X)]` changes the execution: its one class, with entry `[a(X)]`,
  becomes two, with entries `[a(l·X)]` and `[a(r·X)]`. That census is not formalised
  here.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU` for entries.
-/

namespace TranscendentalSyntax.SourceStellar.SplittingExamples

/-- The colours `c` (`0`) and `d` (`1`), the binary `·` (`2`), the constants `l` (`3`) and
`r` (`4`); every other symbol is plain and unary, among them `a` (`5`) and `e` (`6`). -/
def σ : Signature where
  arity := fun f => if f = 2 then 2 else if f = 3 ∨ f = 4 then 0 else 1
  colourable := fun f => f = 0 ∨ f = 1

/-- The shapes `l·Y` and `r·Y`. -/
def sh : Shapes σ where
  dot := 2
  left := 3
  right := 4
  dot_arity := rfl
  left_arity := rfl
  right_arity := rfl
  left_ne_right := by decide

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## The constellations -/

theorem colourable_c : σ.colourable 0 := Or.inl rfl
theorem colourable_d : σ.colourable 1 := Or.inr rfl

/-- `±k(t)`, for a colour `k`. -/
def col (k : Nat) (hk : σ.colourable k) (p : Bool) (t : Term σ) : Term σ :=
  .app (.colour p k hk) (fun _ => t)

/-- `f(t)`, for a plain unary `f`. -/
def plainApp (f : Nat) (t : Term σ) : Term σ :=
  .app (.plain f) (fun _ => t)

/-- `X`. -/
def X : Term σ := .var 0

/-- The atom `[+k(b·X), f(X)]`. -/
def atom (k : Nat) (hk : σ.colourable k) (b : Bool) (f : Nat) : Star σ 2 :=
  fun m => if m.val = 0 then col k hk true (sh.term b X) else plainApp f X

/-- The cut-like star `u = [−c(X), −d(X)]`. -/
def cut : RawStar σ :=
  ⟨2, fun m => if m.val = 0 then col 0 colourable_c false X else col 1 colourable_d false X⟩

/-- `R = [+c(l·X), a(X)] + [+d(l·X), e(X)] + [+c(r·X), a(X)] + [+d(r·X), e(X)] + u`. -/
def R : RawConstellation σ := fun k =>
  if k = 0 then some ⟨2, atom 0 colourable_c true 5⟩
  else if k = 1 then some ⟨2, atom 1 colourable_d true 6⟩
  else if k = 2 then some ⟨2, atom 0 colourable_c false 5⟩
  else if k = 3 then some ⟨2, atom 1 colourable_d false 6⟩
  else if k = 4 then some cut
  else none

/-- `R'`: `u` split into `u_l` at `4` and `u_r` at `5`. -/
def R' : RawConstellation σ := fun k =>
  if k = 4 then some (sh.instantiateStar true cut)
  else if k = 5 then some (sh.instantiateStar false cut)
  else R k

/-- **The split stars are `[−c(l·X), −d(l·X)]` and `[−c(r·X), −d(r·X)]`.** -/
theorem instantiateStar_cut (b : Bool) :
    sh.instantiateStar b cut =
      ⟨2, fun m => if m.val = 0 then col 0 colourable_c false (sh.term b X)
        else col 1 colourable_d false (sh.term b X)⟩ := by
  refine congrArg (Sigma.mk 2) (funext fun m => ?_)
  show sh.instantiate b
      (if m.val = 0 then col 0 colourable_c false X else col 1 colourable_d false X) =
    if m.val = 0 then col 0 colourable_c false (sh.term b X)
      else col 1 colourable_d false (sh.term b X)
  by_cases hm : m.val = 0
  · rw [ite_eq_left hm, ite_eq_left hm]
    rfl
  · rw [ite_eq_right hm, ite_eq_right hm]
    rfl

/-- The selection `{±c, ±d}`. -/
def Sel : Bool → Nat → Prop := fun _ f => f = 0 ∨ f = 1

/-! ## Rays and links -/

/-- The kinds of rays of `R`: `+k(b·X)`, a plain `f(X)`, or `−k(X)`. -/
def RayKind (t : Term σ) : Prop :=
  (∃ (k : Nat) (hk : σ.colourable k) (b : Bool), t = col k hk true (sh.term b X)) ∨
    (∃ f : Nat, t = plainApp f X) ∨
    (∃ (k : Nat) (hk : σ.colourable k), t = col k hk false X)

/-- The ray of a star at a position. -/
private theorem ray_value {k n : Nat} {star : Star σ n} {r : IndexedRay R k}
    (hs : R k = some ⟨n, star⟩) : ∃ m : Fin n, r.value = star m := by
  have hc : r.count = n := r.count_eq_of_found hs
  have hlt : r.index.val < n := hc ▸ r.index.isLt
  refine ⟨⟨r.index.val, hlt⟩, ?_⟩
  let s : IndexedRay R k :=
    { count := n, star := star, found := hs, index := ⟨r.index.val, hlt⟩ }
  exact IndexedRay.value_eq_of_position r s rfl

private theorem atom_kind (k : Nat) (hk : σ.colourable k) (b : Bool) (f : Nat) (m : Fin 2) :
    RayKind (atom k hk b f m) := by
  by_cases hm : m.val = 0
  · exact Or.inl ⟨k, hk, b, by simp [atom, hm]⟩
  · exact Or.inr (Or.inl ⟨f, by simp [atom, hm]⟩)

private theorem cut_kind (m : Fin 2) : RayKind (cut.2 m) := by
  by_cases hm : m.val = 0
  · exact Or.inr (Or.inr ⟨0, colourable_c, by simp [cut, hm]⟩)
  · exact Or.inr (Or.inr ⟨1, colourable_d, by simp [cut, hm]⟩)

/-- **Every ray of `R` is of one of the three kinds.** -/
theorem ray_kind {k : Nat} (r : IndexedRay R k) : RayKind r.value := by
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨m, hm⟩ := ray_value (r := r) (rfl : R 0 = some ⟨2, atom 0 colourable_c true 5⟩)
    rw [hm]
    exact atom_kind _ _ _ _ m
  by_cases h1 : k = 1
  · subst h1
    obtain ⟨m, hm⟩ := ray_value (r := r) (rfl : R 1 = some ⟨2, atom 1 colourable_d true 6⟩)
    rw [hm]
    exact atom_kind _ _ _ _ m
  by_cases h2 : k = 2
  · subst h2
    obtain ⟨m, hm⟩ := ray_value (r := r) (rfl : R 2 = some ⟨2, atom 0 colourable_c false 5⟩)
    rw [hm]
    exact atom_kind _ _ _ _ m
  by_cases h3 : k = 3
  · subst h3
    obtain ⟨m, hm⟩ := ray_value (r := r) (rfl : R 3 = some ⟨2, atom 1 colourable_d false 6⟩)
    rw [hm]
    exact atom_kind _ _ _ _ m
  by_cases h4 : k = 4
  · subst h4
    obtain ⟨m, hm⟩ := ray_value (r := r) (rfl : R 4 = some cut)
    rw [hm]
    exact cut_kind m
  have hn : R k = none := by simp [R, h0, h1, h2, h3, h4]
  have hf := r.found
  rw [hn] at hf
  cases hf

/-- **Every ray of `u` is `−c(X)` or `−d(X)`.** -/
theorem cut_ray (r : IndexedRay R 4) :
    ∃ (k : Nat) (hk : σ.colourable k), r.value = col k hk false X := by
  obtain ⟨m, hm⟩ := ray_value (r := r) (rfl : R 4 = some cut)
  rw [hm]
  by_cases hm0 : m.val = 0
  · exact ⟨0, colourable_c, by simp [hm0]⟩
  · exact ⟨1, colourable_d, by simp [hm0]⟩

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
theorem dual_col_heads {p q : Bool} {k k' : Nat} {hk : σ.colourable k} {hk' : σ.colourable k'}
    {t t' : Term σ} (h : Dual Sel (col k hk p t) (col k' hk' q t')) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hkk
  exact ⟨hp, hkk⟩

/-- A plain term has no colour. -/
theorem not_dual_plain {r : Term σ} (f : Nat) : ¬ Dual Sel r (plainApp f X) := by
  rintro ⟨-, ⟨_, hs⟩, -⟩
  exact hs

/-- **`−k(t)` and `+k(t')` are dual**, for a plain `t'`, when one substitution of the
renamed variables unifies `t` and `t'`. -/
theorem dual_col {k : Nat} (hk : σ.colourable k) {t t' : Term σ}
    (ht' : PlainTerm t') (θ : Nat → Term σ)
    (hθ : Term.subst θ (Term.rename (fun x => 2 * x) t) =
      Term.subst θ (Term.rename (fun x => 2 * x + 1) t')) :
    Dual Sel (col k hk false t) (col k hk true t') := by
  refine ⟨Or.inl hk, Or.inl hk, θ, ?_⟩
  show Term.app (.colour false k hk) (fun _ => Term.subst θ (Term.rename (fun x => 2 * x) t)) =
    Term.app (.colour false k hk)
      (fun _ => Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) t')))
  rw [(ht'.rename _).opposite_eq, hθ]

/-- `b·X` is plain. -/
theorem plain_termX (b : Bool) : PlainTerm (sh.term b X) :=
  sh.plain_term b X (PlainTerm.var 0)

/-- **The instance of `−k(X)` along `b` is `−k(b·X)`.** -/
theorem instantiate_cut (k : Nat) (hk : σ.colourable k) (b : Bool) :
    sh.instantiate b (col k hk false X) = col k hk false (sh.term b X) :=
  rfl

/-- **`−k(b·X)` and `+k(b·X)` are dual**, by `X ↦ X`. -/
theorem dual_split_atom (k : Nat) (hk : σ.colourable k) (b : Bool) :
    Dual Sel (col k hk false (sh.term b X)) (col k hk true (sh.term b X)) :=
  dual_col hk (plain_termX b) (fun _ => .var 0) (by
    rw [Term.subst_rename, Term.subst_rename])

/-- `k` has arity one. -/
theorem arity_colour {k : Nat} (hk : σ.colourable k) : σ.arity k = 1 := by
  rcases hk with rfl | rfl <;> rfl

/-- **The link of `−k(X)` with `+k(b·X)` forces the branch `b`**: their equation
`k(X) = k(b·X)` gives `X` the value `b·X′`. -/
theorem forces_cut_atom (k : Nat) (hk : σ.colourable k) (b : Bool) :
    sh.Forces b (col k hk false X) (col k hk true (sh.term b X)) := by
  intro V v w θ hθ
  refine ⟨θ w 0, ?_⟩
  have h1 := ScopedEquation.satisfied_app_iff.mp
    (show ScopedEquation.Satisfied θ
      ⟨.app (.plain k) fun _ => ScopedTerm.var v 0,
        .app (.plain k) fun _ => ScopedTerm.fromTerm w (Term.underlying (sh.term b X))⟩ from hθ)
    ⟨0, by
      show 0 < σ.arity k
      rw [arity_colour hk]
      decide⟩
  have h2 : ScopedTerm.subst θ (ScopedTerm.fromTerm w (Term.underlying (sh.term b X))) =
      sh.shape b (θ w 0) := by
    rw [sh.underlying_term, sh.fromTerm_term, sh.subst_shape]
    rfl
  exact h1.trans h2

/-! ## The split -/

/-- The atom ray `+k(b·X)`, at the star `atomIndex k b`. -/
def atomIndex (k : Nat) (b : Bool) : Nat :=
  (if k = 0 then 0 else 1) + (if b then 0 else 2)

theorem R_atomIndex {k : Nat} (hk : σ.colourable k) (b : Bool) :
    R (atomIndex k b) = some ⟨2, atom k hk b (if k = 0 then 5 else 6)⟩ := by
  rcases hk with rfl | rfl <;> cases b <;> rfl

/-- `+k(b·X)`, as a ray of `R`. -/
def atomRay {k : Nat} (hk : σ.colourable k) (b : Bool) : IndexedRay R (atomIndex k b) where
  count := 2
  star := atom k hk b (if k = 0 then 5 else 6)
  found := R_atomIndex hk b
  index := 0

theorem atomRay_value {k : Nat} (hk : σ.colourable k) (b : Bool) :
    (atomRay hk b).value = col k hk true (sh.term b X) :=
  rfl

/-- **The links of a ray of `u` are with the atoms of its colour**, and each forces its
atom's branch. -/
theorem link {k : Nat} (r : IndexedRay R 4) (s : IndexedRay R k) (hd : Dual Sel r.value s.value) :
    ∃ b, Dual Sel (sh.instantiate b r.value) s.value ∧ sh.Forces b r.value s.value := by
  obtain ⟨k₁, hk₁, hr⟩ := cut_ray r
  rw [hr] at hd ⊢
  rcases ray_kind s with ⟨k₂, hk₂, b, hs⟩ | ⟨f, hs⟩ | ⟨k₂, hk₂, hs⟩
  · rw [hs] at hd ⊢
    obtain rfl := (dual_col_heads hd).2
    exact ⟨b, (instantiate_cut k₁ hk₁ b).symm ▸ dual_split_atom k₁ hk₁ b,
      forces_cut_atom k₁ hk₁ b⟩
  · rw [hs] at hd
    exact absurd hd (not_dual_plain f)
  · rw [hs] at hd
    exact absurd (dual_col_heads hd).1 (by decide)

/-- **`R'` splits `R` at `u`.** -/
theorem splitting : R.Splitting R' Sel sh 4 5 cut where
  ne := by decide
  at_i := rfl
  at_j := rfl
  split_left := rfl
  split_right := rfl
  other k h4 h5 := by simp [R', h4, h5]
  nonempty := by decide
  no_self r s hd := by
    obtain ⟨k₁, hk₁, hr⟩ := cut_ray r
    obtain ⟨k₂, hk₂, hs⟩ := cut_ray s
    rw [hr, hs] at hd
    exact absurd (dual_col_heads hd).1 (by decide)
  link r s hd := link r s hd
  linkable b r := by
    obtain ⟨k, hk, hr⟩ := cut_ray r
    refine ⟨atomIndex k b, atomRay hk b, ?_⟩
    rw [hr, instantiate_cut, atomRay_value]
    exact dual_split_atom k hk b

/-- **`R` and its split have equivalent executions**, multiplicities included. -/
noncomputable def executions_split :
    (rayInjectiveExecutionRaw hMGU R Sel).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU R' Sel) :=
  rayInjectiveExecutionRaw_splitStar hMGU splitting

/-- **And the same entries.** -/
theorem entries_split :
    rayInjectiveExecutionEntries hMGU R Sel = rayInjectiveExecutionEntries hMGU R' Sel :=
  rayInjectiveExecutionEntries_splitStar hMGU splitting

/-! ## Beside unrelated free rays (#210's review) -/

/-- `Y`. -/
def Y : Term σ := .var 1

/-- The atom `[+c(l·X), a(X), h(Y)]`: `R`'s first atom with a third ray `h(Y)`, which has no
colour and a variable that no link touches. -/
def atomH : Star σ 3 := fun m =>
  if m.val = 0 then col 0 colourable_c true (sh.term true X)
  else if m.val = 1 then plainApp 5 X else plainApp 8 Y

/-- `[g(X), h(Y)]`: a star with no colour, linked to nothing. -/
def lone : Star σ 2 := fun m => if m.val = 0 then plainApp 7 X else plainApp 8 Y

/-- `Ru`: `R` with its first atom `[+c(l·X), a(X), h(Y)]`, and `[g(X), h(Y)]` at `5`. -/
def Ru : RawConstellation σ := fun k =>
  if k = 0 then some ⟨3, atomH⟩ else if k = 5 then some ⟨2, lone⟩ else R k

/-- `Ru'`: `u` split into `u_l` at `4` and `u_r` at the fresh `6`. -/
def Ru' : RawConstellation σ := fun k =>
  if k = 4 then some (sh.instantiateStar true cut)
  else if k = 6 then some (sh.instantiateStar false cut)
  else Ru k

/-- The kinds of rays of `Ru`: `+k(b·X)`, a plain `f` of a variable, or `−k(X)`. -/
def RayKindU (t : Term σ) : Prop :=
  (∃ (k : Nat) (hk : σ.colourable k) (b : Bool), t = col k hk true (sh.term b X)) ∨
    (∃ f x : Nat, t = plainApp f (.var x)) ∨
    (∃ (k : Nat) (hk : σ.colourable k), t = col k hk false X)

theorem RayKind.kindU {t : Term σ} (h : RayKind t) : RayKindU t := by
  rcases h with h | ⟨f, hf⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨f, 0, hf⟩)
  · exact .inr (.inr h)

/-- The ray of a star of `Ru` at a position. -/
private theorem rayU_value {k n : Nat} {star : Star σ n} {r : IndexedRay Ru k}
    (hs : Ru k = some ⟨n, star⟩) : ∃ m : Fin n, r.value = star m := by
  have hc : r.count = n := r.count_eq_of_found hs
  have hlt : r.index.val < n := hc ▸ r.index.isLt
  refine ⟨⟨r.index.val, hlt⟩, ?_⟩
  let s : IndexedRay Ru k :=
    { count := n, star := star, found := hs, index := ⟨r.index.val, hlt⟩ }
  exact IndexedRay.value_eq_of_position r s rfl

/-- Away from `0` and `5`, `Ru` is `R`. -/
theorem Ru_of_ne {k : Nat} (h0 : k ≠ 0) (h5 : k ≠ 5) : Ru k = R k := by
  simp [Ru, h0, h5]

/-- A ray of `Ru` away from `0` and `5`, as a ray of `R`. -/
private def toR {k : Nat} (h0 : k ≠ 0) (h5 : k ≠ 5) (r : IndexedRay Ru k) : IndexedRay R k :=
  { count := r.count, star := r.star, found := (Ru_of_ne h0 h5) ▸ r.found, index := r.index }

/-- **Every ray of `Ru` is of one of the three kinds.** -/
theorem rayU_kind {k : Nat} (r : IndexedRay Ru k) : RayKindU r.value := by
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨m, hm⟩ := rayU_value (r := r) (rfl : Ru 0 = some ⟨3, atomH⟩)
    rw [hm]
    by_cases hm0 : m.val = 0
    · exact .inl ⟨0, colourable_c, true, by simp [atomH, hm0]⟩
    · by_cases hm1 : m.val = 1
      · exact .inr (.inl ⟨5, 0, by simp [atomH, hm1]; rfl⟩)
      · exact .inr (.inl ⟨8, 1, by simp [atomH, hm0, hm1]; rfl⟩)
  by_cases h5 : k = 5
  · subst h5
    obtain ⟨m, hm⟩ := rayU_value (r := r) (rfl : Ru 5 = some ⟨2, lone⟩)
    rw [hm]
    by_cases hm0 : m.val = 0
    · exact .inr (.inl ⟨7, 0, by simp [lone, hm0]; rfl⟩)
    · exact .inr (.inl ⟨8, 1, by simp [lone, hm0]; rfl⟩)
  exact (ray_kind (toR h0 h5 r)).kindU

/-- **Every ray of `u` is `−c(X)` or `−d(X)`**, in `Ru` too. -/
theorem cutU_ray (r : IndexedRay Ru 4) :
    ∃ (k : Nat) (hk : σ.colourable k), r.value = col k hk false X :=
  cut_ray (toR (by decide) (by decide) r)

/-- A plain term of a variable has no colour. -/
theorem not_dual_plainVar {r : Term σ} (f x : Nat) : ¬ Dual Sel r (plainApp f (.var x)) := by
  rintro ⟨-, ⟨_, hs⟩, -⟩
  exact hs

/-- **The links of a ray of `u` in `Ru` are with the atoms of its colour**, and each forces
its atom's branch: the unrelated rays have no colour, so no link reaches them. -/
theorem linkU {k : Nat} (r : IndexedRay Ru 4) (s : IndexedRay Ru k)
    (hd : Dual Sel r.value s.value) :
    ∃ b, Dual Sel (sh.instantiate b r.value) s.value ∧ sh.Forces b r.value s.value := by
  obtain ⟨k₁, hk₁, hr⟩ := cutU_ray r
  rw [hr] at hd ⊢
  rcases rayU_kind s with ⟨k₂, hk₂, b, hs⟩ | ⟨f, x, hs⟩ | ⟨k₂, hk₂, hs⟩
  · rw [hs] at hd ⊢
    obtain rfl := (dual_col_heads hd).2
    exact ⟨b, (instantiate_cut k₁ hk₁ b).symm ▸ dual_split_atom k₁ hk₁ b,
      forces_cut_atom k₁ hk₁ b⟩
  · rw [hs] at hd
    exact absurd hd (not_dual_plainVar f x)
  · rw [hs] at hd
    exact absurd (dual_col_heads hd).1 (by decide)

/-- **`Ru'` splits `Ru` at `u`**, beside the unrelated free rays `h(Y)`, `g(X)` and `h(Y)`. -/
theorem splittingU : Ru.Splitting Ru' Sel sh 4 6 cut where
  ne := by decide
  at_i := rfl
  at_j := rfl
  split_left := rfl
  split_right := rfl
  other k h4 h6 := by simp [Ru', h4, h6]
  nonempty := by decide
  no_self r s hd := by
    obtain ⟨k₁, hk₁, hr⟩ := cutU_ray r
    obtain ⟨k₂, hk₂, hs⟩ := cutU_ray s
    rw [hr, hs] at hd
    exact absurd (dual_col_heads hd).1 (by decide)
  link r s hd := linkU r s hd
  linkable b r := by
    obtain ⟨k, hk, hr⟩ := cutU_ray r
    rw [hr, instantiate_cut]
    rcases hk with rfl | rfl <;> cases b
    · exact ⟨2, { count := 2, star := atom 0 colourable_c false 5, found := rfl, index := 0 },
        dual_split_atom 0 colourable_c false⟩
    · exact ⟨0, { count := 3, star := atomH, found := rfl, index := 0 },
        dual_split_atom 0 colourable_c true⟩
    · exact ⟨3, { count := 2, star := atom 1 colourable_d false 6, found := rfl, index := 0 },
        dual_split_atom 1 colourable_d false⟩
    · exact ⟨1, { count := 2, star := atom 1 colourable_d true 6, found := rfl, index := 0 },
        dual_split_atom 1 colourable_d true⟩

/-- **`Ru` and its split have equivalent executions**, multiplicities included, with the
unrelated free rays. -/
noncomputable def executionsU_split :
    (rayInjectiveExecutionRaw hMGU Ru Sel).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Ru' Sel) :=
  rayInjectiveExecutionRaw_splitStar hMGU splittingU

/-- **And the same entries.** -/
theorem entriesU_split :
    rayInjectiveExecutionEntries hMGU Ru Sel = rayInjectiveExecutionEntries hMGU Ru' Sel :=
  rayInjectiveExecutionEntries_splitStar hMGU splittingU

/-! ## Without forcing -/

/-- **The link of `−c(X)` with `+c(Y)` forces no branch**: `X = Y = Z` solves its
equation, with `X` not of a shape. -/
theorem not_forces (b : Bool) :
    ¬ sh.Forces b (col 0 colourable_c false X) (col 0 colourable_c true X) := by
  intro hf
  obtain ⟨t, ht⟩ := hf Bool true false (fun _ _ => ScopedTerm.var true 0) rfl
  unfold Shapes.shape at ht
  cases ht

end TranscendentalSyntax.SourceStellar.SplittingExamples
