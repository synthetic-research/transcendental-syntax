import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.ExecutionEntries
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.PartialExecutionFragment

/-!
# Def 3.15's condition misses a shared ray without variables

ES2022 Lemma 3.17 (p. 28) states `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)` when
`Φ ⋒_{A∪B} Φ′ = ∅`, the set of variables that Def 3.15 calls shared by `Φ` and `Φ′`.
Lemma 5.2 (p. 45) applies it, with `A ∪ B` all colours, to conclude that `Φ ⊥ Φ′`
exactly when `Ex(Φ) ⊥ Φ′`. Figure 20, the paper's reason for the condition, is
`Φ = [X, +c(X)] + [−c(l·X)]` with `Φ′ = [−c(r·X)]`, and the paper blames the variable
`X`, accessible from both. This module removes the variable: `Φ = [+c] + [−c]` and
`Φ′ = [−c]`, with `A = B` every colour. Here that is only `c`, so it gives the same
links as `{±c}`, Figure 20's `Ex_{c}`.
- **Def 3.15 sees nothing.** No ray of `Φ ⊎ Φ′` has a variable (`no_variable`).
  Def 3.15 is not formalised here; read as printed, under any of its path readings,
  it collects variables `X ∈ vars(r′)` of rays `r′`, so `Φ ⋒_{A∪B} Φ′ = ∅`. That
  last step is a reading of the definition, not a theorem.
- **The ray `+c` is shared** (`shared_ray`): it can be linked both to the `[−c]` of
  `Φ` and to that of `Φ′`. So thesis §64.7's set of shared rays, the condition of the
  thesis's Lemma 64.9, is not empty, and the thesis's statement is not refuted here.
  Like Def 3.15, §64.7 is not formalised here: that the two links put `+c` in its set
  is a reading of it, not a theorem.
- **Every star of `Ex(Φ)` is empty** (`executionΦ_count`), and `Ex(Φ)` has at least
  one occurrence (`executionΦ_occurrence`; their number is not counted): every ray of
  `Φ` can be linked, so a saturated diagram is closed (`closed_of_saturated`),
  whatever its shape.
- **So nothing links in `Ex(Φ) ⊎ Φ′`** (`executedUnion_no_edge`), and `Ex(Ex(Φ) ⊎ Φ′)`
  has the entries `[]` and `[−c]` (`empty_entry_after`, `minus_entry`). But
  **`Ex(Φ ⊎ Φ′)` has only `[]`** (`union_entries`): every ray of `Φ ⊎ Φ′` can be
  linked, and `[+c]` linked to a `[−c]` is a closed class.
- **Lemma 3.17 fails with `A = B`**, as sets of entries (`lemma3_17_fails`), so the
  two executions are not equivalent presentations either
  (`lemma3_17_fails_presentations`). **Lemma 5.2 fails for ⊥₁** (`lemma5_2_fails`):
  read on the sets of entries, `Ex(Φ ⊎ Φ′)` has exactly one entry, while
  `Ex(Ex(Φ) ⊎ Φ′)` has both `[]` and `[−c]`.

The mechanism is Figure 20's own: both `[−c]` need the one `[+c]`, and executing `Φ`
first uses it up, which leaves `Φ′`'s `[−c]` alone. The variable `X` of Figure 20
plays no part. A condition on shared variables cannot see this; one on shared rays,
like thesis §64.7, does. The example is in #184's fragment: its rays are colours
applied to no argument, and the selection is closed under `op`.

With multiplicities:
- By hand and not formalised here, `Ex(Φ ⊎ Φ′)` has two classes, one through each `[−c]`,
  and `Ex(Ex(Φ) ⊎ Φ′)` has two entries, `[]` and `[−c]`. So neither `Φ ⊥₁ Φ′` nor
  `Ex(Φ) ⊥₁ Φ′` holds, and this example does not refute Lemma 5.2 with multiplicities.
- For that, take `Φ = [+c, +d] + [−c]` and `Φ′ = [−c, −d]`, which
  `BehavioursClassesExamples` (`Calibration`) checks. Every class of `Φ ⊎ Φ′` is closed,
  and `[+c, +d]` and `[−c, −d]`, linked alternately by `c` and `d` in a cycle, give one
  class for every even length (correct diagrams may have cycles), so `Ex(Φ ⊎ Φ′)` has
  infinitely many classes, all with entry `[]`. Meanwhile `Ex(Φ)` presents `[+d]`, and
  `Ex(Ex(Φ) ⊎ Φ′)` presents `[−c]`, from one class. So with multiplicities Lemma 5.2 fails
  for ⊥₁ and ⊥_fin, and so does Lemma 5.12
  (`BehavioursClassesExamples.finClasses_lemma5_12_fails`,
  `BehavioursClassesExamples.oneClasses_lemma5_12_fails`). As sets, both sides have one
  entry, and that example refutes nothing.

Scope: ES2022's execution (Def 2.27) on ray-injective diagrams (ES2020 Def 18), with
ES2022's correctness (Def 2.23) and structural saturation (Def 2.19), as in
`Execution`. It is taken under `hMGU` and placed in a constellation by
`rayInjectiveExecutionRaw` (#135, gate 4). The union is #174's
`RawConstellation.disjointUnion`. The equalities compared are of sets of entries,
α-classes of stars up to reindexing (`rayInjectiveExecutionEntries`, #191). A
calibration for #135's gate 5, (P2).
-/

namespace TranscendentalSyntax.SourceStellar.SharedRayCounterexample

/-! ## The constellations -/

/-- One colour, `c` (`0`), with no argument. -/
def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0

/-- `+c` (`true`) and `−c` (`false`). -/
def ray (p : Bool) : Term σ := .app (.colour p 0 rfl) Fin.elim0

/-- `[+c]` and `[−c]`. -/
def star (p : Bool) : RawStar σ := ⟨1, fun _ => ray p⟩

/-- `Φ = [+c] + [−c]`. -/
def Φ : RawConstellation σ := fun i =>
  if i = 0 then some (star true) else if i = 1 then some (star false) else none

/-- `Φ′ = [−c]`. -/
def Φ' : RawConstellation σ := fun i => if i = 0 then some (star false) else none

/-- Every colour, with either polarity: here only `c`, so the same links as
`{±c}`. -/
def S : Bool → Nat → Prop := fun _ _ => True

/-- `Φ ⊎ Φ′` written out: `[+c]` at `0` and `[−c]` at `2` from `Φ`, `[−c]` at `1`
from `Φ′`. -/
def U : RawConstellation σ := fun i =>
  if i = 0 then some (star true) else if i = 1 then some (star false)
  else if i = 2 then some (star false) else none

/-- **`Φ ⊎ Φ′` is `U`.** -/
theorem union_eq : Φ.disjointUnion Φ' = U := by
  funext k
  unfold RawConstellation.disjointUnion Φ Φ' U
  by_cases h0 : k = 0
  · subst h0
    rfl
  · by_cases h1 : k = 1
    · subst h1
      rfl
    · by_cases h2 : k = 2
      · subst h2
        rfl
      · by_cases hk : k % 2 = 0
        · have ha : k / 2 ≠ 0 := by omega
          have hb : k / 2 ≠ 1 := by omega
          simp [h0, h1, h2, hk, ha, hb]
        · have ha : k / 2 ≠ 0 := by omega
          simp [h0, h1, h2, hk, ha]

/-! ## No variable, and one ray shared -/

/-- `+c` and `−c` have no variable. -/
theorem ray_noVar (p : Bool) (x : Nat) : ¬ (ray p).HasVar x := by
  rintro ⟨i, -⟩
  exact Fin.elim0 i

/-- The ray of a star `star p` found at an index. -/
private theorem value_of_found {R : RawConstellation σ} {i : Nat} (r : IndexedRay R i) {p : Bool}
    (h : R i = some (star p)) : r.value = ray p := by
  obtain ⟨n, s, hf, k⟩ := r
  rw [h] at hf
  cases hf
  rfl

/-- The stars of `Φ ⊎ Φ′` are `[+c]` and `[−c]`. -/
private theorem U_cases (i : Nat) :
    U i = some (star true) ∨ U i = some (star false) ∨ U i = none := by
  unfold U
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : i = 1
    · simp [h1]
    · by_cases h2 : i = 2
      · simp [h2]
      · simp [h0, h1, h2]

/-- **Every ray of `Φ ⊎ Φ′` is `+c` or `−c`.** -/
theorem union_ray {i : Nat} (r : IndexedRay (Φ.disjointUnion Φ') i) : ∃ p, r.value = ray p := by
  have key : ∀ {R : RawConstellation σ}, R = U → ∀ r : IndexedRay R i, ∃ p, r.value = ray p := by
    intro R hR r
    subst hR
    rcases U_cases i with h | h | h
    · exact ⟨true, value_of_found r h⟩
    · exact ⟨false, value_of_found r h⟩
    · have hf := r.found
      rw [h] at hf
      cases hf
  exact key union_eq r

/-- **No ray of `Φ ⊎ Φ′` has a variable.** Read as printed, whatever paths it
allows, ES2022 Def 3.15 puts in `Φ ⋒_{A∪B} Φ′` only variables `X` of rays `r′` of
`Φ ⊎ Φ′` (`X ∈ vars(r′)`), so that set is empty here; Def 3.15 itself is not
formalised. -/
theorem no_variable {i : Nat} (r : IndexedRay (Φ.disjointUnion Φ') i) (x : Nat) :
    ¬ r.value.HasVar x := by
  obtain ⟨p, hp⟩ := union_ray r
  rw [hp]
  exact ray_noVar p x

/-- `+c` and `−c` are dual. -/
theorem dual_ray : Dual S (ray true) (ray false) :=
  ⟨Or.inl trivial, Or.inl trivial, fun _ => .var 0,
    congrArg (Term.app (.colour true 0 rfl)) (funext fun i => Fin.elim0 i)⟩

/-- A ray is not dual to itself. -/
theorem not_dual_self (p : Bool) : ¬ Dual S (ray p) (ray p) := by
  rintro ⟨-, -, θ, hθ⟩
  injection hθ with hh
  injection hh with hp
  cases p <;> exact absurd hp (by decide)

/-- The link from the `[+c]` at `a` to the `[−c]` at `b`. -/
def link (R : RawConstellation σ) (a b : Nat) (ha : R a = some (star true))
    (hb : R b = some (star false)) : DependencyEdge R S where
  source := a
  target := b
  left := ⟨1, fun _ => ray true, ha, 0⟩
  right := ⟨1, fun _ => ray false, hb, 0⟩
  dual := dual_ray

/-- **The ray `+c` of `Φ` is shared**: in `Φ ⊎ Φ′`, which puts the `i`-th star of `Φ`
at `2i` and that of `Φ′` at `2i + 1`, the ray of `[+c]` (at `0`) is linkable both to
the `[−c]` of `Φ` (at `2`) and to that of `Φ′` (at `1`). Read as printed, thesis §64.7
counts such a ray as shared; §64.7 itself is not formalised. -/
theorem shared_ray :
    (∃ d : DependencyEdge (Φ.disjointUnion Φ') S, d.source = 0 ∧ d.target = 2) ∧
      ∃ d : DependencyEdge (Φ.disjointUnion Φ') S, d.source = 0 ∧ d.target = 1 := by
  rw [union_eq]
  exact ⟨⟨link U 0 2 rfl rfl, rfl, rfl⟩, ⟨link U 0 1 rfl rfl, rfl, rfl⟩⟩

/-! ## Saturated diagrams on these stars are closed -/

section Closed

/-- The stars of `R` are `[+c]` and `[−c]`. -/
def OfRays (R : RawConstellation σ) : Prop := ∀ i s, R i = some s → ∃ p, s = star p

/-- Renaming changes neither `+c` nor `−c`. -/
private theorem rename_ray (f : Nat → Nat) (p : Bool) : Term.rename f (ray p) = ray p :=
  congrArg (Term.app (.colour p 0 rfl)) (funext fun i => Fin.elim0 i)

private theorem renameRawStar_star (π : VariablePermutation) (p : Bool) :
    renameRawStar π (star p) = star p :=
  congrArg (Sigma.mk 1) (funext fun _ => rename_ray _ p)

variable {R : RawConstellation σ}

/-- **Such a constellation has only itself as a presentation**: renaming its
stars changes nothing. -/
private theorem raw_eq (hR : OfRays R) {R' : RawConstellation σ}
    (h : quotientOfRaw R' = quotientOfRaw R) : R' = R := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming R R').mp h.symm
  rw [← hρ]
  funext i
  change (R i).map (renameRawStar (ρ i)) = R i
  cases hi : R i with
  | none => rfl
  | some s =>
      obtain ⟨p, rfl⟩ := hR i s hi
      exact congrArg some (renameRawStar_star _ p)

/-- A dependency edge of `R` is one of any equal constellation, with the same ends. -/
private theorem edge_of_eq {R' : RawConstellation σ} (h : R' = R) (d : DependencyEdge R S) :
    ∃ d' : DependencyEdge R' S, d'.source = d.source ∧ d'.target = d.target ∧
      d'.left.index.val = d.left.index.val ∧ d'.right.index.val = d.right.index.val := by
  subst h
  exact ⟨d, rfl, rfl, rfl, rfl⟩

/-- Every star of `R` has its ray at an end of some dependency edge. -/
def AllLinkable (R : RawConstellation σ) : Prop :=
  ∀ i, (R i).isSome → ∃ (out : Bool) (d : DependencyEdge R S),
    cond out d.source d.target = i ∧ cond out d.left.index.val d.right.index.val = 0

/-- **When every ray can be linked, a saturated diagram is closed**: a free port
would be linkable, against saturation (`rayInjectiveSaturated_iff_not_linkable`).
No shape of the diagram is assumed. -/
theorem closed_of_saturated (hR : OfRays R) (hlink : AllLinkable R)
    (ε : DiagramOver (quotientOfRaw R) S) (hi : DiagramRayInjective ε)
    (hsat : RayInjectiveSaturated
      (⟨sourceDiagramOf ε, hi⟩ : RayInjectiveDiagram (quotientOfRaw R) S)) :
    DiagramClosed ε := by
  rintro ⟨p, hav, hinc⟩
  have hraw : ε.raw = R := raw_eq hR ε.identifies
  obtain ⟨r, hr⟩ := ε.rawRayAtAvailablePort p hav
  have hfound : R (ε.diagram.presentation.map.vertex p.vertex) = some ⟨r.count, r.star⟩ :=
    (congrFun hraw.symm _).trans r.found
  obtain ⟨q, hq⟩ := hR _ _ hfound
  have hpos : p.position = 0 := by
    have hc : r.count = 1 := congrArg Sigma.fst hq
    have := r.index.isLt
    omega
  obtain ⟨out, d, hd, hk⟩ := hlink _ (by rw [hfound]; rfl)
  obtain ⟨d', hs, ht, hl, hr'⟩ := edge_of_eq hraw d
  exact (rayInjectiveSaturated_iff_not_linkable ε hi).mp hsat p hinc
    ⟨out, d', by rw [hs, ht]; exact hd, by rw [hl, hr', hpos]; exact hk⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **So every entry of its execution is the empty star.** -/
theorem entry_empty (hR : OfRays R) (hlink : AllLinkable R)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU d = UnorderedAlphaStar.empty := by
  obtain ⟨⟨x, hx⟩, hsat, hc⟩ := d
  revert hx hsat hc
  refine Quotient.inductionOn x ?_
  intro ε hx hsat hc
  exact rayInjectiveExecution_ofClosed hMGU ε hx (closed_of_saturated hR hlink ε hx hsat) hc

end Closed

/-! ## `[+c]` linked to a `[−c]` is a closed class -/

section Pair

private theorem fin_one_eq_zero (e : Fin 1) : e = 0 :=
  Fin.ext (by show e.val = 0; have := e.isLt; omega)

private theorem fin_two_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- One edge between two vertices. -/
def pairGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem pairGraph_connected : pairGraph.Connected := by
  constructor
  · decide
  · intro u v
    rcases fin_two_cases u with hu | hu <;> rcases fin_two_cases v with hv | hv
    all_goals subst u; subst v
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _

variable {R : RawConstellation σ} (h0 : R 0 = some (star true)) (h1 : R 1 = some (star false))

/-- The `[+c]` at `0` linked to the `[−c]` at `1`. -/
def pairPresented : PresentedDiagram R S where
  presentation :=
    { graph := pairGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin_two_cases v with hv | hv <;> subst v
            · show (R 0).isSome
              rw [h0]
              rfl
            · show (R 1).isSome
              rw [h1]
              rfl
          edge := fun _ => link R 0 1 h0 h1
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := pairGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      have he : e = (0 : Fin 1) := fin_one_eq_zero e
      subst e
      intro hh
      have hv := congrArg (fun p => p.vertex.val) hh
      change (0 : Nat) = 1 at hv
      exact absurd hv (by decide)
    · intro e f hne
      exact False.elim (hne (Fin.ext (by
        have he := e.isLt
        have hf := f.isLt
        change e.val < 1 at he
        change f.val < 1 at hf
        omega)))

/-- The pair, as a diagram. -/
def pairDiagram : DiagramOver (quotientOfRaw R) S :=
  presentedDiagramOver (pairPresented h0 h1)

theorem pair_rayInjective : DiagramRayInjective (pairDiagram h0 h1) := by
  intro p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  change e.val < 1 at he
  change f.val < 1 at hf
  omega

/-- **The pair is closed**: both rays are linked. -/
theorem pair_closed : DiagramClosed (pairDiagram h0 h1) := by
  rintro ⟨⟨v, k⟩, hav, hinc⟩
  obtain ⟨r, hr⟩ := (pairDiagram h0 h1).rawRayAtAvailablePort ⟨v, k⟩ hav
  have hc : r.count = 1 := by
    have hf := r.found
    change R v.val = _ at hf
    rcases fin_two_cases v with hv | hv <;> subst v
    · change R 0 = _ at hf
      rw [h0] at hf
      exact (congrArg Sigma.fst (Option.some.inj hf)).symm
    · change R 1 = _ at hf
      rw [h1] at hf
      exact (congrArg Sigma.fst (Option.some.inj hf)).symm
  have hk : k = 0 := by
    have := r.index.isLt
    change r.index.val = k at hr
    omega
  subst hk
  rcases fin_two_cases v with hv | hv <;> subst hv
  · exact hinc ⟨⟨0, Nat.zero_lt_one⟩, Or.inl rfl⟩
  · exact hinc ⟨⟨0, Nat.zero_lt_one⟩, Or.inr rfl⟩

/-- **The pair is correct**: its one equation, `c = c` once colours are erased,
holds for any substitution. -/
theorem pair_correct : (pairDiagram h0 h1).correct2022 := by
  refine ⟨fun v x => .var v x, fun e => ?_⟩
  exact congrArg (ScopedTerm.app (.plain 0)) (funext fun i => Fin.elim0 i)

/-- **So it is a correct saturated class**, closed. -/
def pairClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S :=
  RayInjectiveCorrectSaturatedDiagram.ofClosed (pairDiagram h0 h1) (pair_rayInjective h0 h1)
    (pair_closed h0 h1) (pair_correct h0 h1)

/-- **Its entry is the empty star.** -/
theorem pairClass_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU (pairClass h0 h1) = UnorderedAlphaStar.empty :=
  rayInjectiveExecution_ofClosed hMGU _ _ _ _

end Pair

/-! ## `Ex(Φ)`: one empty star for each class -/

section ExecutionΦ

/-- The stars of `Φ` are `[+c]` and `[−c]`. -/
theorem Φ_ofRays : OfRays Φ := by
  intro i s h
  by_cases h0 : i = 0
  · subst h0
    change some (star true) = some s at h
    exact ⟨true, (Option.some.inj h).symm⟩
  · by_cases h1 : i = 1
    · subst h1
      change some (star false) = some s at h
      exact ⟨false, (Option.some.inj h).symm⟩
    · simp [Φ, h0, h1] at h

/-- Each ray of `Φ` can be linked to the other. -/
theorem Φ_allLinkable : AllLinkable Φ := by
  intro i hi
  by_cases h0 : i = 0
  · subst h0
    exact ⟨true, link Φ 0 1 rfl rfl, rfl, rfl⟩
  · by_cases h1 : i = 1
    · subst h1
      exact ⟨false, link Φ 0 1 rfl rfl, rfl, rfl⟩
    · simp [Φ, h0, h1] at hi

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Every star of `Ex(Φ)` is empty**: every class of `Φ` is closed, so its entry
is `[]`, and a star presenting `[]` has no ray. -/
theorem executionΦ_count (o : (rayInjectiveExecutionRaw hMGU Φ S).Occurrence) :
    ((rayInjectiveExecutionRaw hMGU Φ S).starAt o).1 = 0 := by
  obtain ⟨π, -, -⟩ := Quotient.exact ((rayInjectiveExecutionRaw_starAt hMGU o).trans
    (entry_empty hMGU Φ_ofRays Φ_allLinkable _))
  exact Nat.eq_zero_of_not_pos fun hpos => Fin.elim0 (π.forward ⟨0, hpos⟩)

/-- **`Ex(Φ)` has a star**, at the class of `[+c]` linked to `[−c]`. -/
noncomputable def executionΦ_occurrence : (rayInjectiveExecutionRaw hMGU Φ S).Occurrence :=
  (rayInjectiveExecutionRaw_occurrences hMGU).backward (pairClass (R := Φ) rfl rfl)

end ExecutionΦ

/-! ## `Ex(Ex(Φ) ⊎ Φ′)`: nothing links, so `[−c]` stays -/

section After

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- `Ex(Φ) ⊎ Φ′`. -/
noncomputable abbrev executedUnion : RawConstellation σ :=
  (rayInjectiveExecutionRaw hMGU Φ S).disjointUnion Φ'

/-- **The only ray of `Ex(Φ) ⊎ Φ′` is the `−c` of `Φ′`**: the stars of `Ex(Φ)`
have none. -/
theorem executedUnion_ray {i : Nat} (r : IndexedRay (executedUnion hMGU) i) :
    r.value = ray false := by
  have hf := r.found
  change (if i % 2 = 0 then rayInjectiveExecutionRaw hMGU Φ S (i / 2) else Φ' (i / 2)) = _ at hf
  by_cases h : i % 2 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hf
    have hocc : (rayInjectiveExecutionRaw hMGU Φ S (i / 2)).isSome := by
      rw [hf]
      rfl
    have hc := executionΦ_count hMGU ⟨i / 2, hocc⟩
    rw [show (rayInjectiveExecutionRaw hMGU Φ S).starAt ⟨i / 2, hocc⟩ = ⟨r.count, r.star⟩ from
      Option.get_of_eq_some hocc hf] at hc
    have := r.index.isLt
    change r.count = 0 at hc
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hf
    by_cases h0 : i / 2 = 0
    · have hR : executedUnion hMGU i = some (star false) := by
        change (if i % 2 = 0 then rayInjectiveExecutionRaw hMGU Φ S (i / 2) else Φ' (i / 2)) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false h), h0]
        rfl
      exact value_of_found r hR
    · simp [Φ', h0] at hf

/-- **So `Ex(Φ) ⊎ Φ′` has no link**: its one ray is not dual to itself. -/
theorem executedUnion_no_edge (d : DependencyEdge (executedUnion hMGU) S) : False := by
  have hd := d.dual
  rw [executedUnion_ray hMGU d.left, executedUnion_ray hMGU d.right] at hd
  exact not_dual_self false hd

/-- **`[−c]` is an entry of `Ex(Ex(Φ) ⊎ Φ′)`**: with no link, the class on `Φ′`'s
star is that star alone (`rayInjectiveExecution_single`). -/
theorem minus_entry :
    rayInjectiveExecutionEntries hMGU (executedUnion hMGU) S (Quotient.mk _ (star false)) :=
  ⟨RayInjectiveCorrectSaturatedDiagram.single (executedUnion_no_edge hMGU)
      ((RawConstellation.disjointUnionOccurrences _ Φ').backward (.inr ⟨0, rfl⟩)),
    (rayInjectiveExecution_single hMGU (executedUnion_no_edge hMGU) _).trans
      (congrArg (Quotient.mk _) (RawConstellation.disjointUnion_starAt_inr _ Φ' ⟨0, rfl⟩))⟩

/-- **And so is `[]`**, the star of `Ex(Φ)`. -/
theorem empty_entry_after :
    rayInjectiveExecutionEntries hMGU (executedUnion hMGU) S UnorderedAlphaStar.empty :=
  ⟨RayInjectiveCorrectSaturatedDiagram.single (executedUnion_no_edge hMGU)
      ((RawConstellation.disjointUnionOccurrences _ Φ').backward
        (.inl (executionΦ_occurrence hMGU))),
    (rayInjectiveExecution_single hMGU (executedUnion_no_edge hMGU) _).trans
      ((congrArg (Quotient.mk _) (RawConstellation.disjointUnion_starAt_inl _ Φ' _)).trans
        ((rayInjectiveExecutionRaw_starAt hMGU _).trans
          (entry_empty hMGU Φ_ofRays Φ_allLinkable _)))⟩

end After

/-! ## `Ex(Φ ⊎ Φ′)`: only the empty star -/

section Union

/-- The stars of `Φ ⊎ Φ′` are `[+c]` and `[−c]`. -/
theorem U_ofRays : OfRays U := by
  intro i s h
  rcases U_cases i with hi | hi | hi <;> rw [hi] at h
  · exact ⟨true, (Option.some.inj h).symm⟩
  · exact ⟨false, (Option.some.inj h).symm⟩
  · cases h

/-- Each ray of `Φ ⊎ Φ′` can be linked: `+c` to either `−c`. -/
theorem U_allLinkable : AllLinkable U := by
  intro i hi
  by_cases h0 : i = 0
  · subst h0
    exact ⟨true, link U 0 1 rfl rfl, rfl, rfl⟩
  · by_cases h1 : i = 1
    · subst h1
      exact ⟨false, link U 0 1 rfl rfl, rfl, rfl⟩
    · by_cases h2 : i = 2
      · subst h2
        exact ⟨false, link U 0 2 rfl rfl, rfl, rfl⟩
      · simp [U, h0, h1, h2] at hi

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The entries of `Ex(Φ ⊎ Φ′)` are exactly `[]`**: every class is closed, and
`[+c]` linked to a `[−c]` is one. -/
theorem union_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S s ↔
      s = UnorderedAlphaStar.empty := by
  rw [union_eq]
  constructor
  · rintro ⟨d, rfl⟩
    exact entry_empty hMGU U_ofRays U_allLinkable d
  · rintro rfl
    exact ⟨pairClass (R := U) rfl rfl, pairClass_entry (R := U) rfl rfl hMGU⟩

end Union

/-! ## Lemma 3.17 with `A = B` and Lemma 5.2 fail -/

section Failures

/-- `[]` is not `[−c]`: a variant keeps the number of rays. -/
theorem empty_ne_minus :
    UnorderedAlphaStar.empty ≠ (Quotient.mk _ (star false) : UnorderedAlphaStar σ) := by
  intro h
  obtain ⟨π, -, -⟩ := Quotient.exact h
  exact Fin.elim0 (π.backward ⟨0, Nat.zero_lt_one⟩)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **ES2022 Lemma 3.17 fails with `A = B`, read on the sets of entries**, although
Def 3.15's condition holds (`no_variable`): `[−c]` is an entry of
`Ex(Ex(Φ) ⊎ Φ′)` but not of `Ex(Φ ⊎ Φ′)`. -/
theorem lemma3_17_fails :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ S).disjointUnion Φ') S ≠
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S := by
  intro h
  exact empty_ne_minus
    ((union_entries hMGU _).mp ((congrFun h _).mp (minus_entry hMGU))).symm

/-- **So the two executions are not equivalent presentations either**: an
equivalence would carry the occurrence of `[−c]` to one of `Ex(Φ ⊎ Φ′)` with a
variant star. -/
theorem lemma3_17_fails_presentations :
    ¬ (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ S).disjointUnion Φ')
        S).PresentationEquivalent (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S) := by
  rintro ⟨e⟩
  obtain ⟨o, ho⟩ := (rayInjectiveExecutionEntries_iff hMGU _).mp (minus_entry hMGU)
  have h : rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S
      (Quotient.mk _ (star false)) :=
    (rayInjectiveExecutionEntries_iff hMGU _).mpr ⟨e.occurrence.forward o,
      (Quotient.sound (s := RawStar.variantSetoid σ) (e.star o).variant).symm.trans ho⟩
  exact empty_ne_minus ((union_entries hMGU _).mp h).symm

/-- **ES2022 Lemma 5.2 fails for ⊥₁, read on the sets of entries**: by Def 5.1,
`Φ₁ ⊥₁ Φ₂` when `|Ex(Φ₁ ⊎ Φ₂)| = 1`. `Ex(Φ ⊎ Φ′)` has exactly one entry, `[]`, so
`Φ ⊥₁ Φ′`; `Ex(Ex(Φ) ⊎ Φ′)` has both `[]` and `[−c]`, so not `Ex(Φ) ⊥₁ Φ′`. Def 3.15's
condition, which Lemma 5.2 assumes, holds (`no_variable`). -/
theorem lemma5_2_fails :
    (∃ s, ∀ t, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S t ↔ t = s) ∧
      ¬ ∃ s, ∀ t, rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ S).disjointUnion Φ') S t ↔ t = s :=
  ⟨⟨UnorderedAlphaStar.empty, union_entries hMGU⟩, fun ⟨_, hs⟩ =>
    empty_ne_minus (((hs _).mp (empty_entry_after hMGU)).trans
      ((hs _).mp (minus_entry hMGU)).symm)⟩

end Failures

end TranscendentalSyntax.SourceStellar.SharedRayCounterexample
