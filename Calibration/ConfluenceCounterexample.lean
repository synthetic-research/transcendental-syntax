import TranscendentalSyntax.ExecutionConstellation

/-!
# ES2022 Thm 3.18 fails as printed: a mixed link

ES2022 Thm 3.18 (p. 29) states that for disjoint sets of colours `A` and `B`
"such that `Φ ⋒_{A∪B} Φ′ = ∅`", `Ex_B(Ex_A(Φ)) = Ex_{A∪B}(Φ) = Ex_A(Ex_B(Φ))`.
The statement does not bind `Φ′`. The proof takes `Φ′ := ∅`, for which the
condition holds trivially, and applies Lemma 3.17 (p. 28),
`Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)`, to get
`Ex_{A∪B}(Ex_B(Φ)) = Ex_{A∪B}(Φ)`. Its next step is
`Ex_{A∪B}(Ex_B(Φ)) = Ex_A(Ex_B(Φ))`, "since `Ex_B(Φ)` already uses all colours
in `B`".

That step depends on how Def 2.11 (p. 11) is read. It calls two rays dual
w.r.t. `A` "when both have at least one colour `c ∈ A`" and `r = op(r′)` has a
solution, which can mean
- (a) each ray has some colour in `A`, as `Dual` formalises
  (`HasSelectedColour` on both sides); or
- (b) both rays have one and the same colour `c ∈ A`.

Under (a), a ray whose only colour is in `A` and one whose only colour is in `B`
can be `(A∪B)`-dual without being `A`-dual or `B`-dual. This module shows that
the step and the theorem then fail, for `Φ = [f(+a(X), Y)] + [f(Z, +b(W))]`,
`A = {a}` and `B = {b}`:
- the two rays are `{a, b}`-dual (`dual_SAB`), but no two rays of `Φ` are
  `{a}`-dual or `{b}`-dual (`not_dual_SA`, `not_dual_SB`);
- so for one colour every diagram is one star (`vertexCount_eq_one`), the
  correct saturated classes are the occurrences of `Φ` (`census`), and each
  entry is the star of its occurrence (`execution_entry`): the execution is `Φ`
  again, up to presentation (`executionEquiv`), and so are `Ex_B(Ex_A(Φ))` and
  `Ex_A(Ex_B(Φ))` (`execution_twice`);
- for both colours the two stars, linked, are a closed class (`pairClass`):
  correct, as `Z₁ ↦ a(X₀)`, `Y₀ ↦ b(W₁)` solves `f(a(X₀), Y₀) = f(Z₁, b(W₁))`
  (`pair_correct`), and closed, as both rays are linked (`pair_closed`), hence
  saturated. Its entry is the empty star, so `Ex_{A∪B}(Φ)` has the empty star
  (`empty_star`), which no presentation of `Φ` has.

Hence, for every hypothesis `hMGU` supplying principal unifiers:
- Thm 3.18's conclusion fails: neither `Ex_B(Ex_A(Φ))` nor `Ex_A(Ex_B(Φ))` is
  an equivalent presentation of `Ex_{A∪B}(Φ)` (`theorem3_18_fails`,
  `theorem3_18_fails_swapped`);
- the proof's step fails: `Ex_{A∪B}(Ex_B(Φ))` is not an equivalent presentation
  of `Ex_A(Ex_B(Φ))` (`proof_step_fails`);
- Lemma 3.17 with `Φ′ = ∅` is not refuted: `Ex_{A∪B}(Ex_B(Φ))` is an equivalent
  presentation of `Ex_{A∪B}(Φ)` (`lemma3_17_instance`).

Equivalent presentations (`RawConstellation.PresentationEquivalent`) may rename
each star's variables, reorder its rays and reindex the occurrences, and equal
constellations are equivalent presentations
(`RawConstellation.presentationEquivalent_of_quotient_eq`), so the executions
differ in every finer sense too. Under reading (b) the two rays have no colour
in common, so they are not dual for any colours, and this example does not bear
on Thm 3.18. Def 3.15 (shared variables) is not formalised: the proof's choice
`Φ′ := ∅` makes its condition trivial.

The two rays carry their colours inside the plain symbol `f`. Def 2.2 allows such
internal colours, but the paper says right after it (p. 9) that it only uses rays
with colours as prefix, `c(t₁, …, tₙ)` with uncoloured `tᵢ`. So this example
refutes Thm 3.18 for the rays of Def 2.2, which its "for any constellation"
covers, and not within that prefix-only fragment. There, a link joins rays
`c(…)` and `op(c)(…)`. If `A` and `B` are closed under `op`, as here, every
`(A∪B)`-link is then an `A`-link or a `B`-link, and this obstruction disappears.
If they are not, as Def 2.1's signed colours allow (`A = {+a}`, `B = {−a}`),
`[+a(X)] + [−a(Y)]` has a mixed link. Neither observation is formalised here.

Scope: ES2022's execution (Def 2.27, p. 17) on ray-injective diagrams (ES2020
Def 18), with ES2022's correctness, as in `Execution`, placed in a constellation
by `rayInjectiveExecutionRaw` (#135, gate 4). This is a calibration for #135's
gate 5.
-/

namespace TranscendentalSyntax.SourceStellar.ConfluenceCounterexample

/-! ## The constellation -/

/-- A plain binary symbol `f` (`0`) and two unary colours, `a` (`1`) and `b`
(`2`). -/
def σ : Signature where
  arity := fun f => if f = 0 then 2 else 1
  colourable := fun f => f = 1 ∨ f = 2

/-- `f(s, t)`. -/
def pair (s t : Term σ) : Term σ := .app (.plain 0) (fun i => if i.val = 0 then s else t)

/-- `+a(x)`. -/
def colA (x : Nat) : Term σ := .app (.colour true 1 (Or.inl rfl)) (fun _ => .var x)

/-- `+b(x)`. -/
def colB (x : Nat) : Term σ := .app (.colour true 2 (Or.inr rfl)) (fun _ => .var x)

/-- `f(+a(X), Y)`. -/
def rayA : Term σ := pair (colA 0) (.var 1)

/-- `f(Z, +b(W))`. -/
def rayB : Term σ := pair (.var 0) (colB 1)

/-- The ray of the star at index `i`: `rayA` at `0`, `rayB` elsewhere. -/
def base (i : Nat) : Term σ := if i = 0 then rayA else rayB

/-- `[f(+a(X), Y)] + [f(Z, +b(W))]`. -/
def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨1, fun _ => rayA⟩ else if i = 1 then some ⟨1, fun _ => rayB⟩
    else none

/-- The colour `a` is selected, with either polarity. -/
def SA : Bool → Nat → Prop := fun _ f => f = 1

/-- The colour `b` is selected. -/
def SB : Bool → Nat → Prop := fun _ f => f = 2

/-- Both colours are selected. -/
def SAB : Bool → Nat → Prop := fun _ f => f = 1 ∨ f = 2

/-- `A` and `B` are disjoint. -/
theorem SA_SB_disjoint (p : Bool) (f : Nat) : SA p f → ¬ SB p f := by
  intro ha hb
  change f = 1 at ha
  change f = 2 at hb
  omega

/-- `A ∪ B`. -/
theorem SAB_eq_union : SAB = fun p f => SA p f ∨ SB p f :=
  rfl

/-! ## Which rays are dual -/

private theorem no_colour_var {S : Bool → Nat → Prop} (x : Nat) :
    ¬ HasSelectedColour S (.var x : Term σ) := id

private theorem hasColour_pair {S : Bool → Nat → Prop} {s t : Term σ} :
    HasSelectedColour S (pair s t) → HasSelectedColour S s ∨ HasSelectedColour S t := by
  rintro ⟨i, hi⟩
  by_cases h : i.val = 0
  · left
    have : (if i.val = 0 then s else t) = s := by simp [h]
    simpa [this] using hi
  · right
    have : (if i.val = 0 then s else t) = t := by simp [h]
    simpa [this] using hi

private theorem hasColour_colA {S : Bool → Nat → Prop} {x : Nat} :
    HasSelectedColour S (colA x) → S true 1 := by
  rintro (h | ⟨_, h⟩)
  · exact h
  · exact absurd h (no_colour_var x)

private theorem hasColour_colB {S : Bool → Nat → Prop} {x : Nat} :
    HasSelectedColour S (colB x) → S true 2 := by
  rintro (h | ⟨_, h⟩)
  · exact h
  · exact absurd h (no_colour_var x)

/-- `f(Z, +b(W))` has no colour `a`. -/
private theorem rayB_not_SA : ¬ HasSelectedColour SA rayB := fun h => by
  rcases hasColour_pair h with h | h
  · exact h
  · exact absurd (hasColour_colB h) (fun h' => by simp [SA] at h')

/-- `f(+a(X), Y)` has no colour `b`. -/
private theorem rayA_not_SB : ¬ HasSelectedColour SB rayA := fun h => by
  rcases hasColour_pair h with h | h
  · exact absurd (hasColour_colA h) (fun h' => by simp [SB] at h')
  · exact h

/-- Two copies of `f(+a(X), Y)` are never dual: `+a` faces `+a`. -/
private theorem rayA_not_dual_rayA (S : Bool → Nat → Prop) : ¬ Dual S rayA rayA := by
  rintro ⟨-, -, θ, h⟩
  injection h with _ hargs
  have h0 := congrFun hargs ⟨0, by decide⟩
  injection h0 with hhead
  injection hhead with hpol
  cases hpol

/-- Two copies of `f(Z, +b(W))` are never dual: `+b` faces `+b`. -/
private theorem rayB_not_dual_rayB (S : Bool → Nat → Prop) : ¬ Dual S rayB rayB := by
  rintro ⟨-, -, θ, h⟩
  injection h with _ hargs
  have h1 := congrFun hargs ⟨1, by decide⟩
  injection h1 with hhead
  injection hhead with hpol
  cases hpol

private theorem base_cases (i : Nat) : base i = rayA ∨ base i = rayB := by
  by_cases hi : i = 0
  · left
    simp [base, hi]
  · right
    simp [base, hi]

/-- **No two rays of `Φ` are dual for the colour `a` alone.** -/
theorem not_dual_SA (i j : Nat) : ¬ Dual SA (base i) (base j) := by
  intro h
  rcases base_cases i with hi | hi <;> rcases base_cases j with hj | hj <;> rw [hi, hj] at h
  · exact rayA_not_dual_rayA SA h
  · exact rayB_not_SA h.2.1
  · exact rayB_not_SA h.1
  · exact rayB_not_SA h.1

/-- **Nor for the colour `b` alone.** -/
theorem not_dual_SB (i j : Nat) : ¬ Dual SB (base i) (base j) := by
  intro h
  rcases base_cases i with hi | hi <;> rcases base_cases j with hj | hj <;> rw [hi, hj] at h
  · exact rayA_not_SB h.1
  · exact rayA_not_SB h.1
  · exact rayA_not_SB h.2.1
  · exact rayB_not_dual_rayB SB h

/-- **But `f(+a(X), Y)` and `f(Z, +b(W))` are dual for both colours**: each has a
selected colour, and `f(+a(X), Y)` unifies with `f(Z, −b(W))`. -/
theorem dual_SAB : Dual SAB rayA rayB := by
  refine ⟨⟨⟨0, by decide⟩, Or.inl (Or.inl rfl)⟩, ⟨⟨1, by decide⟩, Or.inl (Or.inr rfl)⟩,
    fun x => if x = 1 then colA 0 else if x = 2 then
      .app (.colour false 2 (Or.inr rfl)) (fun _ => .var 3) else .var x, ?_⟩
  apply congrArg (Term.app (.plain 0))
  funext i
  have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; change i.val < 2 at this; omega
  rcases hi with hi | hi
  · have : i = ⟨0, by decide⟩ := Fin.ext hi
    subst this
    rfl
  · have : i = ⟨1, by decide⟩ := Fin.ext hi
    subst this
    rfl

/-! ## Every star has one ray -/

private theorem starAt_Φ (o : Φ.Occurrence) : Φ.starAt o = ⟨1, fun _ => base o.val⟩ := by
  obtain ⟨j, hj⟩ := o
  by_cases h0 : j = 0
  · subst h0
    rfl
  · by_cases h1 : j = 1
    · subst h1
      rfl
    · exfalso
      simp [Φ, h0, h1] at hj

private theorem count_Φ (o : Φ.Occurrence) : (Φ.starAt o).1 = 1 := by
  rw [starAt_Φ]

private theorem ray_Φ (o : Φ.Occurrence) (k : Fin (Φ.starAt o).1) :
    (Φ.starAt o).2 k = base o.val := by
  obtain ⟨j, hj⟩ := o
  by_cases h0 : j = 0
  · subst h0
    rfl
  · by_cases h1 : j = 1
    · subst h1
      rfl
    · exfalso
      simp [Φ, h0, h1] at hj

/-- A port of a diagram presented on `Φ` is at position `0`. -/
private theorem position_eq_zero {S : Bool → Nat → Prop} (δ : PresentedDiagram Φ S)
    (p : RayPort δ.presentation.graph) (hp : PortAvailable (presentedDiagramOver δ) p) :
    p.position = 0 := by
  have hlt := ((presentedDiagramOver δ).portAvailable_iff p).mp hp
  have hc := count_Φ
    (RawConstellation.PresentationEquiv.vertexOccurrence δ.presentation.map p.vertex)
  change p.position < (Φ.starAt
    (RawConstellation.PresentationEquiv.vertexOccurrence δ.presentation.map p.vertex)).1 at hlt
  omega

/-! ## For one colour, a diagram is one star -/

section OneColour

variable {S : Bool → Nat → Prop}

/-- Every ray of a representative is the ray of its star in `Φ`, renamed. -/
private theorem ray_shape {ε : DiagramOver (quotientOfRaw Φ) S} {ρ : Nat → VariablePermutation}
    (hρ : renameRawConstellation ρ Φ = ε.raw) {i : Nat} (r : IndexedRay ε.raw i) :
    (i = 0 ∨ i = 1) ∧ r.value = Term.rename (ρ i).forward (base i) := by
  by_cases h0 : i = 0
  · subst i
    have hs : ε.raw 0 = some ⟨1, renameStar (ρ 0).forward (fun _ => rayA)⟩ := by
      rw [← hρ]
      simp [renameRawConstellation, renameRawStar, Φ]
    have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hp : r.index.val = 0 := by have := r.index.isLt; omega
    let s : IndexedRay ε.raw 0 :=
      { count := 1, star := renameStar (ρ 0).forward (fun _ => rayA), found := hs, index := 0 }
    refine ⟨Or.inl rfl, ?_⟩
    rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hp)]
    rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : ε.raw 1 = some ⟨1, renameStar (ρ 1).forward (fun _ => rayB)⟩ := by
        rw [← hρ]
        simp [renameRawConstellation, renameRawStar, Φ]
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hp : r.index.val = 0 := by have := r.index.isLt; omega
      let s : IndexedRay ε.raw 1 :=
        { count := 1, star := renameStar (ρ 1).forward (fun _ => rayB), found := hs, index := 0 }
      refine ⟨Or.inr rfl, ?_⟩
      rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hp)]
      rfl
    · have hn : ε.raw i = none := by
        rw [← hρ]
        simp [renameRawConstellation, Φ, h0, h1]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- **When no two rays are dual, as for one colour, no diagram has an edge.** -/
theorem no_edge (hS : ∀ i j, ¬ Dual S (base i) (base j)) (ε : DiagramOver (quotientOfRaw Φ) S)
    (e : Fin ε.diagram.presentation.graph.edgeCount) : False := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming Φ ε.raw).mp ε.identifies.symm
  have hd := (ε.diagram.presentation.map.edge e).dual
  rw [(ray_shape hρ (ε.diagram.presentation.map.edge e).left).2,
    (ray_shape hρ (ε.diagram.presentation.map.edge e).right).2] at hd
  exact hS _ _ ((dual_rename_iff S _ _ _ _).mp hd)

theorem edgeCount_eq_zero (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (ε : DiagramOver (quotientOfRaw Φ) S) : ε.diagram.presentation.graph.edgeCount = 0 :=
  Nat.eq_zero_of_not_pos fun h => no_edge hS ε ⟨0, h⟩

/-- **So it has exactly one vertex**, being connected. -/
theorem vertexCount_eq_one (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (ε : DiagramOver (quotientOfRaw Φ) S) : ε.diagram.presentation.graph.vertexCount = 1 := by
  obtain ⟨hpos, hwalk⟩ := ε.diagram.connected
  have hall : ∀ u v : Fin ε.diagram.presentation.graph.vertexCount, u = v := by
    intro u v
    have w := hwalk u v
    induction w with
    | refl => rfl
    | step e _ _ _ => exact (no_edge hS ε e).elim
  rcases Nat.lt_or_ge 1 ε.diagram.presentation.graph.vertexCount with h | h
  · have h01 : (0 : Nat) = 1 := congrArg Fin.val (hall ⟨0, hpos⟩ ⟨1, h⟩)
    exact absurd h01 (by decide)
  · omega

end OneColour

/-! ## For one colour, the classes are the stars -/

section Census

variable {S : Bool → Nat → Prop}

/-- The one-vertex diagram on the occurrence `i`, presented on `Φ`. -/
def singlePresented (S : Bool → Nat → Prop) (i : Nat) (hi : (Φ i).isSome) :
    PresentedDiagram Φ S where
  presentation :=
    { graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩
      map :=
        { vertex := fun _ => i
          vertexDefined := fun _ => hi
          edge := Fin.elim0
          preservesSource := fun f => Fin.elim0 f
          preservesTarget := fun f => Fin.elim0 f } }
  connected := FiniteMultigraph.singleton_connected
  rayLinksSimple := ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩

/-- The one-vertex diagram on the occurrence `i`. -/
def single (S : Bool → Nat → Prop) (i : Nat) (hi : (Φ i).isSome) :
    DiagramOver (quotientOfRaw Φ) S :=
  presentedDiagramOver (singlePresented S i hi)

theorem single_rayInjective (i : Nat) (hi : (Φ i).isSome) :
    DiagramRayInjective (single S i hi) :=
  fun _ f => Fin.elim0 f

theorem single_correct (i : Nat) (hi : (Φ i).isSome) : (single S i hi).correct2022 :=
  ⟨fun v x => .var v x, fun f => Fin.elim0 f⟩

private theorem vertex_eq (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (ε : DiagramOver (quotientOfRaw Φ) S) (v w : Fin ε.diagram.presentation.graph.vertexCount) :
    v = w :=
  Fin.ext (by have h := vertexCount_eq_one hS ε; have hv := v.isLt; have hw := w.isLt; omega)

/-- A one-vertex diagram labelled `i` is the one on `i`. -/
private def singleIso (hS : ∀ i j, ¬ Dual S (base i) (base j)) {i : Nat} (hi : (Φ i).isSome)
    (ε : DiagramOver (quotientOfRaw Φ) S) (hlabel : ∀ v, ε.diagram.presentation.map.vertex v = i) :
    DiagramOverIsomorphism (single S i hi) ε where
  vertex :=
    { forward := fun _ => ⟨0, by have := vertexCount_eq_one hS ε; omega⟩
      backward := fun _ => ⟨0, Nat.zero_lt_one⟩
      leftInv := fun v => Fin.ext (by
        have := v.isLt
        change v.val < 1 at this
        change 0 = v.val
        omega)
      rightInv := fun v => vertex_eq hS ε _ _ }
  edge :=
    { forward := fun f => Fin.elim0 f
      backward := fun f => (no_edge hS ε f).elim
      leftInv := fun f => Fin.elim0 f
      rightInv := fun f => (no_edge hS ε f).elim }
  starLabel := fun _ => (hlabel _).symm
  rayLink := fun f => Fin.elim0 f

/-- **Then a one-vertex diagram is saturated**: an extension has no edge either,
so it is the same one vertex. -/
theorem single_saturated (hS : ∀ i j, ¬ Dual S (base i) (base j)) (i : Nat) (hi : (Φ i).isSome) :
    RayInjectiveSaturated (⟨sourceDiagramOf (single S i hi), single_rayInjective i hi⟩ :
      RayInjectiveDiagram (quotientOfRaw Φ) S) := by
  intro e hext
  obtain ⟨ε, hε⟩ := Quotient.exists_rep e.val
  obtain ⟨f⟩ := sourceExtension_all_presentations hext (single S i hi) ε rfl hε
  have hlabel : ∀ v, ε.diagram.presentation.map.vertex v = i := by
    intro v
    rw [vertex_eq hS ε v (f.vertex.forward ⟨0, Nat.zero_lt_one⟩)]
    exact (f.starLabel ⟨0, Nat.zero_lt_one⟩).symm
  have heq : e.val = sourceDiagramOf (single S i hi) :=
    hε.symm.trans (sourceDiagram_eq_of_iso (singleIso hS hi ε hlabel)).symm
  change SourceExtension e.val (sourceDiagramOf (single S i hi))
  rw [heq]
  exact sourceExtension_refl _

/-- Every representative presents the stars of `Φ` at the same indices. -/
private theorem isSome_raw (ε : DiagramOver (quotientOfRaw Φ) S) (j : Nat) :
    (ε.raw j).isSome = (Φ j).isSome := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming Φ ε.raw).mp ε.identifies.symm
  rw [← hρ]
  simp [renameRawConstellation]

/-- The occurrence labelling a class's one vertex. -/
private noncomputable def label (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S) : Φ.Occurrence :=
  ⟨d.val.val.rep.diagram.presentation.map.vertex
      ⟨0, by have := vertexCount_eq_one hS d.val.val.rep; omega⟩, by
    have h := d.val.val.rep.diagram.presentation.map.vertexDefined
      ⟨0, by have := vertexCount_eq_one hS d.val.val.rep; omega⟩
    unfold Occurs at h
    rwa [isSome_raw] at h⟩

private noncomputable def singleClass (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (o : Φ.Occurrence) : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S :=
  ⟨⟨sourceDiagramOf (single S o.val o.property), single_rayInjective _ _⟩,
    single_saturated hS _ _, single_correct _ _⟩

/-- **When no two rays are dual, the correct saturated classes are the
occurrences**: each is the one-vertex diagram on its star. -/
noncomputable def census (hS : ∀ i j, ¬ Dual S (base i) (base j)) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S) Φ.Occurrence where
  forward := label hS
  backward := singleClass hS
  leftInv d := Subtype.ext (Subtype.ext (by
    change sourceDiagramOf (single S (label hS d).val (label hS d).property) = d.val.val
    rw [← d.val.val.rep_class]
    exact sourceDiagram_eq_of_iso (singleIso hS _ d.val.val.rep fun v =>
      congrArg d.val.val.rep.diagram.presentation.map.vertex (vertex_eq hS _ _ _))))
  rightInv o := by
    obtain ⟨iso⟩ := Quotient.exact (SourceDiagram.rep_class
      (sourceDiagramOf (single S o.val o.property)))
    exact Subtype.ext (iso.starLabel _)

end Census

/-! ## For one colour, the execution is `Φ` again -/

section Entries

variable {S : Bool → Nat → Prop}

/-- The one ray of a one-vertex diagram is free. -/
private theorem single_free (i : Nat) (hi : (Φ i).isSome) :
    FreePort (single S i hi) ⟨⟨0, Nat.zero_lt_one⟩, 0⟩ :=
  ⟨((single S i hi).portAvailable_iff _).mpr
      (Nat.lt_of_lt_of_eq Nat.zero_lt_one (count_Φ ⟨i, hi⟩).symm),
    fun ⟨f, _⟩ => Fin.elim0 f⟩

/-- It is the only free port. -/
private theorem single_port (i : Nat) (hi : (Φ i).isSome)
    (p : {p : RayPort (single S i hi).diagram.presentation.graph // FreePort (single S i hi) p}) :
    p = ⟨⟨⟨0, Nat.zero_lt_one⟩, 0⟩, single_free i hi⟩ := by
  obtain ⟨⟨v, k⟩, hp⟩ := p
  have hk : k = 0 := position_eq_zero (singlePresented S i hi) ⟨v, k⟩ hp.1
  have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
    have := v.isLt
    change v.val < 1 at this
    change v.val = 0
    omega)
  subst hk hv
  rfl

/-- The class on `o`, presented by its own diagram, with no edge to solve. -/
private noncomputable def singlePresentation (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (o : Φ.Occurrence) : (singleClass hS o).Presentation :=
  ⟨single S o.val o.property, rfl, .ofNoEdges _ rfl⟩

private theorem substAcross_fromTerm {V W : Type} (v : V) (w : W) (t : Term σ) :
    ScopedTerm.substAcross (fun _ x => ScopedTerm.var w x) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm w t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross (fun _ x => ScopedTerm.var w x)
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- Its output is the one ray of the star on `o`. -/
private theorem single_output (hS : ∀ i j, ¬ Dual S (base i) (base j)) (o : Φ.Occurrence) :
    OutputEquivalent (singlePresentation hS o).output
      (fun _ : Unit => ScopedTerm.fromTerm (0 : Fin 1) (base o.val)) := by
  have hout : ∀ p, (singlePresentation hS o).output p =
      ScopedTerm.fromTerm p.val.vertex (base o.val) := by
    intro p
    exact (DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation
      (single S o.val o.property) rfl p).trans ((DiagramOver.freeRayTerm_eq _ p).trans
        (congrArg (ScopedTerm.fromTerm p.val.vertex) (ray_Φ o _)))
  refine ⟨⟨fun _ => (), fun _ => ⟨⟨⟨0, Nat.zero_lt_one⟩, 0⟩, single_free o.val o.property⟩,
      fun p => (single_port o.val o.property p).symm, fun _ => rfl⟩,
    ⟨fun _ x => .var 0 x, fun p => ?_⟩, ⟨fun _ x => .var ⟨0, Nat.zero_lt_one⟩ x, fun _ => ?_⟩⟩
  · rw [hout]
    exact substAcross_fromTerm _ _ _
  · rw [hout]
    exact substAcross_fromTerm _ _ _

private def unitOrder : IndexBijection (Fin 1) Unit :=
  ⟨fun _ => (), fun _ => 0, fun i => Fin.ext (by have := i.isLt; show 0 = i.val; omega),
    fun _ => rfl⟩

private theorem singleClass_entry
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hS : ∀ i j, ¬ Dual S (base i) (base j)) (o : Φ.Occurrence) :
    rayInjectiveExecution hMGU (singleClass hS o) = Quotient.mk _ (Φ.starAt o) := by
  have hcode : (ScopeCode.forFin 1).encode (0 : Fin 1) = id := funext fun x => by
    show 1 * x + 0 = x
    omega
  have hstar : outputRawStar unitOrder (ScopeCode.forFin 1)
      (fun _ : Unit => ScopedTerm.fromTerm (0 : Fin 1) (base o.val)) = Φ.starAt o := by
    rw [starAt_Φ]
    exact congrArg (Sigma.mk 1) (funext fun _ =>
      (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) (base o.val)).trans
        (by rw [hcode, Term.rename_id]))
  have h := (single_output hS o).variant.outputRawStar_variant
    (single S o.val o.property).freePortOrder unitOrder (ScopeCode.forFin _) (ScopeCode.forFin 1)
  rw [hstar] at h
  exact (rayInjectiveExecution_eq hMGU (singlePresentation hS o)).trans (Quotient.sound h)

/-- **Then the entry of a class is the star of its occurrence.** -/
theorem execution_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hS : ∀ i j, ¬ Dual S (base i) (base j))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S) :
    rayInjectiveExecution hMGU d = Quotient.mk _ (Φ.starAt ((census hS).forward d)) := by
  have h := singleClass_entry hMGU hS ((census hS).forward d)
  rwa [show singleClass hS ((census hS).forward d) = d from (census hS).leftInv d] at h

/-- A family placed in a constellation presents `Ψ` when its indices are `Ψ`'s
occurrences and its stars are variants of theirs. -/
private noncomputable def familyEquiv {ι : Type} {code : ι → Nat} (hc : Function.Injective code)
    {star : ι → RawStar σ} {Ψ : RawConstellation σ} (b : IndexBijection ι Ψ.Occurrence)
    (hv : ∀ i, (star i).Variant (Ψ.starAt (b.forward i))) :
    (RawConstellation.ofFamily code star).PresentationEquiv Ψ where
  occurrence := (RawConstellation.ofFamilyOccurrences hc star).trans b
  star o := (RawStar.VariantMap.ofEq (RawConstellation.ofFamily_starAt o)).trans
    (hv _).toVariantMap

/-- **When no two rays are dual, the execution is `Φ` again**, up to
presentation: one class for each star, whose entry is that star. -/
noncomputable def executionEquiv
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hS : ∀ i j, ¬ Dual S (base i) (base j)) :
    (rayInjectiveExecutionRaw hMGU Φ S).PresentationEquiv Φ :=
  familyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective (census hS) fun d =>
    Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans (execution_entry hMGU hS d))

end Entries

/-! ## For both colours, the two rays form a closed class -/

/-- The ray of `[f(+a(X), Y)]`. -/
def rayAAt : IndexedRay Φ 0 where
  count := 1
  star := fun _ => rayA
  found := rfl
  index := 0

/-- The ray of `[f(Z, +b(W))]`. -/
def rayBAt : IndexedRay Φ 1 where
  count := 1
  star := fun _ => rayB
  found := rfl
  index := 0

/-- The link between them, for both colours. -/
def link : DependencyEdge Φ SAB where
  source := 0
  target := 1
  left := rayAAt
  right := rayBAt
  dual := dual_SAB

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

/-- The two stars, linked. -/
def pairPresented : PresentedDiagram Φ SAB where
  presentation :=
    { graph := pairGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin_two_cases v with hv | hv <;> subst v <;> rfl
          edge := fun _ => link
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := pairGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      have he : e = (0 : Fin 1) := fin_one_eq_zero e
      subst e
      decide
    · intro e f h
      exact False.elim (h (Fin.ext (by
        have he := e.isLt
        have hf := f.isLt
        change e.val < 1 at he
        change f.val < 1 at hf
        omega)))

def pairDiagram : DiagramOver (quotientOfRaw Φ) SAB :=
  presentedDiagramOver pairPresented

theorem pair_rayInjective : DiagramRayInjective pairDiagram := by
  intro p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  change e.val < 1 at he
  change f.val < 1 at hf
  omega

/-- **The pair is closed**: both rays are linked. -/
theorem pair_closed : DiagramClosed pairDiagram := by
  rintro ⟨⟨v, k⟩, hav, hinc⟩
  have hk : k = 0 := position_eq_zero pairPresented ⟨v, k⟩ hav
  subst hk
  rcases fin_two_cases v with hv | hv <;> subst hv
  · exact hinc ⟨⟨0, Nat.zero_lt_one⟩, Or.inl rfl⟩
  · exact hinc ⟨⟨0, Nat.zero_lt_one⟩, Or.inr rfl⟩

/-- `Z₁ ↦ a(X₀)` and `Y₀ ↦ b(W₁)`. -/
def pairSolution : Fin 2 → Nat → ScopedTerm σ (Fin 2) := fun v x =>
  if v.val = 0 ∧ x = 1 then .app (.plain 2) (fun _ => .var 1 1)
  else if v.val = 1 ∧ x = 0 then .app (.plain 1) (fun _ => .var 0 0)
  else .var v x

/-- **The pair is correct**: `pairSolution` solves its equation
`f(a(X₀), Y₀) = f(Z₁, b(W₁))`. -/
theorem pair_correct : pairDiagram.correct2022 := by
  refine ⟨pairSolution, fun e => ?_⟩
  have he : e = (0 : Fin 1) := fin_one_eq_zero e
  subst he
  apply congrArg (ScopedTerm.app (.plain 0))
  funext i
  have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; change i.val < 2 at this; omega
  rcases hi with hi | hi
  · have : i = ⟨0, by decide⟩ := Fin.ext hi
    subst this
    rfl
  · have : i = ⟨1, by decide⟩ := Fin.ext hi
    subst this
    rfl

/-- **The pair is a closed class**: ray-injective, closed and correct, hence
saturated (`rayInjective_closed_implies_saturated`). -/
def pairClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SAB :=
  RayInjectiveCorrectSaturatedDiagram.ofClosed pairDiagram pair_rayInjective pair_closed
    pair_correct

/-- **Its entry is the empty star.** -/
theorem pairClass_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU pairClass = UnorderedAlphaStar.empty :=
  rayInjectiveExecution_ofClosed hMGU _ _ _ _

/-- **`Ex_{A∪B}(Φ)` has the empty star**, at the pair's occurrence. -/
theorem empty_star (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ((rayInjectiveExecutionRaw hMGU Φ SAB).starAt
      ((rayInjectiveExecutionRaw_occurrences hMGU).backward pairClass)).Variant ⟨0, Fin.elim0⟩ :=
  Quotient.exact ((rayInjectiveExecutionRaw_starAt hMGU _).trans
    ((congrArg (rayInjectiveExecution hMGU)
      ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv pairClass)).trans
      (pairClass_entry hMGU)))

/-! ## Confluence fails -/

/-- A presentation of `Φ` has no empty star, so it is not `Ex_{A∪B}(Φ)`. -/
private theorem not_equivalent (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ : RawConstellation σ} (hΨ : Ψ.PresentationEquivalent Φ) :
    ¬ Ψ.PresentationEquivalent (rayInjectiveExecutionRaw hMGU Φ SAB) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := hΨ
  obtain ⟨π, -, -⟩ := empty_star hMGU
  let g := (f.symm.trans e).symm
  exact Fin.elim0 (π.forward
    ((g.star ((rayInjectiveExecutionRaw_occurrences hMGU).backward pairClass)).rays.backward
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (count_Φ _).symm⟩))

/-- **Executing for one colour, then for another, gives `Φ` again**, up to
presentation. -/
theorem execution_twice {S₁ S₂ : Bool → Nat → Prop}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h₁ : ∀ i j, ¬ Dual S₁ (base i) (base j)) (h₂ : ∀ i j, ¬ Dual S₂ (base i) (base j)) :
    RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ S₁) S₂) Φ := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv (A := S₂) hMGU (executionEquiv hMGU h₁)
  exact ⟨e.trans (executionEquiv hMGU h₂)⟩

/-- **ES2022 Thm 3.18 fails**: `Ex_B(Ex_A(Φ))` is not `Ex_{A∪B}(Φ)`, even up to
presentation. -/
theorem theorem3_18_fails (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SA) SB)
      (rayInjectiveExecutionRaw hMGU Φ SAB) :=
  not_equivalent hMGU (execution_twice hMGU not_dual_SA not_dual_SB)

/-- Nor is `Ex_A(Ex_B(Φ))`. -/
theorem theorem3_18_fails_swapped
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SA)
      (rayInjectiveExecutionRaw hMGU Φ SAB) :=
  not_equivalent hMGU (execution_twice hMGU not_dual_SB not_dual_SA)

/-- **ES2022 Lemma 3.17 with `Φ′ = ∅` holds here**: `Ex_{A∪B}(Ex_B(Φ))` is
`Ex_{A∪B}(Φ)`, since `Ex_B(Φ)` is `Φ`. -/
theorem lemma3_17_instance (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB)
      (rayInjectiveExecutionRaw hMGU Φ SAB) :=
  rayInjectiveExecutionRaw_presentationEquiv hMGU (executionEquiv hMGU not_dual_SB)

/-- **The step of Thm 3.18's proof fails**: `Ex_{A∪B}(Ex_B(Φ))` is not
`Ex_A(Ex_B(Φ))`. -/
theorem proof_step_fails (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB)
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SA) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := lemma3_17_instance hMGU
  exact theorem3_18_fails_swapped hMGU ⟨e.symm.trans f⟩

end TranscendentalSyntax.SourceStellar.ConfluenceCounterexample
