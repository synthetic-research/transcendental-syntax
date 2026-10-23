import TranscendentalSyntax.ExecutionOneVariable

/-!
# Entries when a class's links instantiate variables

#209 computes the entry of a correct saturated class whose rays have one variable and
whose links join equal colour-erased terms: the star of its free rays. This module
drops the equality, so that a link may instantiate the variable of one of its stars, as
the links of a cut star do.

- **Links solved by an assignment** (`DiagramOver.LinksSolvedBy`,
  `RawConstellation.LinksSolvedBy`): a term at each vertex, or at each star, to put for
  the variable of its rays, under which the two rays of every edge, or of every link,
  have one colour-erased term. Equal links are solved by the variable itself everywhere
  (`RawConstellation.EqualLinked.linksSolvedBy`).
- **A principal solution** (`DiagramOver.instantiatedSolution`): when every ray has the
  one variable `0` (#209's `RawConstellation.OneVariable`), an assignment `θ` solving
  the links that is the variable itself at a vertex `o` gives a principal solution of
  the diagram's equations. It puts `θ v`, at the vertex `o`, for each vertex `v`'s
  variable (`ScopedTerm.instantiateSubst`, which is #209's `ScopedTerm.oneVariableSubst`
  when `θ` is the variable everywhere). It is principal with no further condition and
  no tree: with one variable, a link's equation gives the value of each end's variable
  from the other's (`ScopedTerm.link_value_iff`), so a solution is fixed by its value at
  `o`, the diagram being connected, and it factors through this one. The assignment
  must be the variable itself at some vertex, so a class whose solutions instantiate
  the variable of every vertex is not covered. Such an assignment also makes the
  diagram correct (`DiagramOver.correct2022_of_linksSolvedBy`), and so #202's component
  diagrams (`RawConstellation.componentDiagram_correct_of_linksSolvedBy`), whose
  correctness #202 proves from renaming links.
- **The entry** (`rayInjectiveExecution_linksSolvedBy`): the star of the free rays, each
  with its vertex's term put for its variable. Where that term is the variable at every
  free ray, the entry is the star of the free rays, unchanged
  (`rayInjectiveExecution_linksSolvedBy_freeRayValue`).
- **Matchings** (`RawConstellation.MatchingLinked`): of two linked rays, one
  colour-erased term is the other with a term `ρ`, whose only variable is `0`, put for
  its variable. Equal links are the matchings with `ρ = X`
  (`RawConstellation.EqualLinked.matchingLinked`). A matching is solved by putting `u`
  for the variable of the instance and `ρ[u]` for that of the general side, and by
  nothing else (`Term.subst_matching`, `Term.subst_matching_iff`). So along a tree whose
  matchings all instantiate the end farther from a root, composing the `ρ`s from the
  root gives an assignment solving the links. That propagation is not formalised: the
  theorems take the assignment as data. Without the orientation it can fail even on a
  tree, where a star matched from two sides is a unification problem. In
  `[a(X), +c(p(f(X)))] + [−c(p(Y)), −c(q(Y))] + [+c(q(g(Z))), b(Z)]` for `{±c}`, whose
  component is a tree and whose links are matchings, the middle star would need
  `Y = f(X)` and `Y = g(Z)`, so no assignment solves the links
  (`MatchingExamples.mismatch_not_linksSolvedBy`).
- **Cut stars** (`RawConstellation.CutMatched`): every link joins two stars outside a
  set `C` by equal colour-erased terms, or a star outside `C` to a star `j` in `C` by a
  matching that puts `ρ j` for the variable of `j`'s ray. Then `ρ j` on `C`, and the
  variable elsewhere, solves the links (`RawConstellation.CutMatched.linksSolvedBy`).
  When no free ray is at a star in `C`, the entry is the star of the free rays,
  unchanged (`rayInjectiveExecution_cutMatched`). For the classes presented on the
  constellation, it is enough that every ray of a star in `C` is linkable, since
  saturation leaves no linkable free ray (`rayInjectiveExecution_cutMatched_onRaw`).

The use is #135's T5: Def 4.27's tests of structures with cuts, and Thm 4.31 with cuts.
A test's cut star `[−c.p_u(X), −c.p_w(X)]` meets the rays `+c.p_u(g·X)` and `+c.p_w(g·X)`,
which put `g·X` for its variable from both sides, and has no free ray; the test's other
links join equal colour-erased terms `±c.p_v(g·X)`. That instantiation is not here.

Scope: the ray-injective reconstruction of ES2022's execution. The principal solution is
built without any MGU hypothesis; the entry theorems take `hMGU` only because
`rayInjectiveExecution` does. One variable means exactly one variable in every ray. New
implementation mathematics: the sources compute such entries by hand, by fusion. The
conditions are sufficient, not necessary.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Substitutions with one variable -/

section Substitution

/-- **A term at two scopes under two substitutions fixes its variables' values**: if the
images agree, each variable of the term has one value under both. -/
theorem ScopedTerm.var_eq_of_subst_eq {V : Type} (η η' : V → Nat → ScopedTerm σ V)
    (v w : V) {x : Nat} {t : Term σ} (hx : t.HasVar x)
    (h : ScopedTerm.subst η (ScopedTerm.fromTerm v t) =
      ScopedTerm.subst η' (ScopedTerm.fromTerm w t)) :
    η v x = η' w x := by
  induction t with
  | var y =>
      change y = x at hx
      subst hx
      exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hx
      have hargs := eq_of_heq (ScopedTerm.app.inj h).2
      exact ih i hi (congrFun hargs i)

/-- **The value of the variable gives the term's image**: if `t` has no variable but `0`,
and `η` gives the variable `0` at `v` the image under `κ` of `s` at `o`, then `η` gives
`t` at `v` the image under `κ` of `t` with `s` put for its variable, at `o`. -/
theorem ScopedTerm.subst_fromTerm_of_value {V : Type} (η κ : V → Nat → ScopedTerm σ V)
    (v o : V) (s : Term σ) {t : Term σ} (ht : ∀ x, t.HasVar x → x = 0)
    (hv : η v 0 = ScopedTerm.subst κ (ScopedTerm.fromTerm o s)) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v t) =
      ScopedTerm.subst κ (ScopedTerm.fromTerm o (Term.subst (fun _ => s) t)) := by
  induction t with
  | var y =>
      have hy : y = 0 := ht y rfl
      subst hy
      exact hv
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst η (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst κ
          (ScopedTerm.fromTerm o (Term.subst (fun _ => s) (args i))))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun x hx => ht x ⟨i, hx⟩)

/-- **A link's equation carries a value from one end to the other**: let `t` at `a` and
`t'` at `b` each have the variable `0` and no other. If `η` solves `t = t'`, and putting
`s` and `s'` for their variables gives one term, then `η` gives the variable at `a` the
image of `s` under `κ` exactly when it gives the variable at `b` the image of `s'`. -/
theorem ScopedTerm.link_value_iff {V : Type} (η κ : V → Nat → ScopedTerm σ V) (o a b : V)
    {t t' : Term σ} (s s' : Term σ) (ht : t.HasVar 0 ∧ ∀ x, t.HasVar x → x = 0)
    (ht' : t'.HasVar 0 ∧ ∀ x, t'.HasVar x → x = 0)
    (hs : Term.subst (fun _ => s) t = Term.subst (fun _ => s') t')
    (hη : ScopedTerm.subst η (ScopedTerm.fromTerm a t) =
      ScopedTerm.subst η (ScopedTerm.fromTerm b t')) :
    η a 0 = ScopedTerm.subst κ (ScopedTerm.fromTerm o s) ↔
      η b 0 = ScopedTerm.subst κ (ScopedTerm.fromTerm o s') := by
  constructor
  · intro ha
    have h : ScopedTerm.subst η (ScopedTerm.fromTerm b t') =
        ScopedTerm.subst (fun _ _ => ScopedTerm.subst κ (ScopedTerm.fromTerm o s'))
          (ScopedTerm.fromTerm b t') := by
      rw [← hη, ScopedTerm.subst_fromTerm_of_value η κ a o s ht.2 ha, hs,
        ScopedTerm.subst_fromTerm_of_value
          (fun _ _ => ScopedTerm.subst κ (ScopedTerm.fromTerm o s')) κ b o s' ht'.2 rfl]
    exact ScopedTerm.var_eq_of_subst_eq _ _ b b ht'.1 h
  · intro hb
    have h : ScopedTerm.subst η (ScopedTerm.fromTerm a t) =
        ScopedTerm.subst (fun _ _ => ScopedTerm.subst κ (ScopedTerm.fromTerm o s))
          (ScopedTerm.fromTerm a t) := by
      rw [hη, ScopedTerm.subst_fromTerm_of_value η κ b o s' ht'.2 hb, ← hs,
        ScopedTerm.subst_fromTerm_of_value
          (fun _ _ => ScopedTerm.subst κ (ScopedTerm.fromTerm o s)) κ a o s ht.2 rfl]
    exact ScopedTerm.var_eq_of_subst_eq _ _ a a ht.1 h

/-- **Putting the variable `0` for the variables of a term with no other changes
nothing.** -/
theorem Term.subst_var_zero_eq_self {t : Term σ} (ht : ∀ x, t.HasVar x → x = 0) :
    Term.subst (fun _ => .var 0) t = t :=
  (Term.subst_congr_hasVar _ _ fun x hx => by rw [ht x hx]).trans (Term.subst_var t)

/-- **One term for every variable is fixed by the image of a term with a variable.** -/
theorem Term.eq_of_subst_const_eq {u v : Term σ} {x : Nat} {t : Term σ} (hx : t.HasVar x)
    (h : Term.subst (fun _ => u) t = Term.subst (fun _ => v) t) : u = v := by
  induction t with
  | var y => exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hx
      have hargs := eq_of_heq (Term.app.inj h).2
      exact ih i hi (congrFun hargs i)

/-- With one variable, a ray's colour-erased term has the variable `0` and no other. -/
theorem RawConstellation.OneVariable.underlying {Φ : RawConstellation σ} (hU : Φ.OneVariable)
    {i : Nat} (r : IndexedRay Φ i) :
    (Term.underlying r.value).HasVar 0 ∧ ∀ x, (Term.underlying r.value).HasVar x → x = 0 :=
  ⟨(hU r).1.underlying, fun x hx => (hU r).2 x hx.of_underlying⟩

end Substitution

/-! ## Links solved by an assignment -/

section Assignment

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **The links of `δ` are solved by `θ`**: putting the term `θ v` for the variables of
the rays at each vertex `v` gives the two rays of every edge one colour-erased term. -/
def DiagramOver.LinksSolvedBy (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ) : Prop :=
  ∀ e, Term.subst (fun _ => θ (δ.diagram.presentation.graph.source e))
      (Term.underlying (δ.diagram.presentation.map.edge e).left.value) =
    Term.subst (fun _ => θ (δ.diagram.presentation.graph.target e))
      (Term.underlying (δ.diagram.presentation.map.edge e).right.value)

/-- **The links of `Φ` for `B` are solved by `κ`**: putting the term `κ i` for the
variables of the rays of each star `i` gives any two rays dual for `B` one colour-erased
term. -/
def RawConstellation.LinksSolvedBy (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (κ : Nat → Term σ) : Prop :=
  ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j), Dual B s.value s'.value →
    Term.subst (fun _ => κ i) (Term.underlying s.value) =
      Term.subst (fun _ => κ j) (Term.underlying s'.value)

/-- **Equal links are solved by the variable itself at every star**, the rays having one
variable. -/
theorem RawConstellation.EqualLinked.linksSolvedBy {Φ : RawConstellation σ}
    {B : Bool → Nat → Prop} (hU : Φ.OneVariable) (h : Φ.EqualLinked B) :
    Φ.LinksSolvedBy B fun _ => .var 0 :=
  fun s s' hd => by
    rw [Term.subst_var_zero_eq_self (hU.underlying s).2,
      Term.subst_var_zero_eq_self (hU.underlying s').2, h s s' hd]

/-- **An assignment on the stars solves the links of every diagram**, each vertex taking
its star's term. -/
theorem RawConstellation.LinksSolvedBy.diagram {δ : DiagramOver Ψ A} {κ : Nat → Term σ}
    (h : δ.raw.LinksSolvedBy A κ) :
    δ.LinksSolvedBy fun v => κ (δ.diagram.presentation.map.vertex v) := by
  intro e
  dsimp only
  rw [← δ.diagram.presentation.map.preservesSource e,
    ← δ.diagram.presentation.map.preservesTarget e]
  exact h _ _ (δ.diagram.presentation.map.edge e).dual

/-- **Every scope's variable `0` to the scope's term `θ v`, at the scope `o`**, and every
other variable left alone. With the variable itself everywhere it is #209's
`ScopedTerm.oneVariableSubst`. -/
def ScopedTerm.instantiateSubst {V : Type} (θ : V → Term σ) (o : V) :
    V → Nat → ScopedTerm σ V :=
  fun v x => if x = 0 then ScopedTerm.fromTerm o (θ v) else .var v x

/-- With the variable itself at every scope, it is #209's substitution. -/
theorem ScopedTerm.instantiateSubst_var_zero {V : Type} (o : V) :
    ScopedTerm.instantiateSubst (fun _ => (.var 0 : Term σ)) o = ScopedTerm.oneVariableSubst o :=
  rfl

/-- On a term whose only variable is `0`, it puts the scope's term for the variable, at
the scope `o`. -/
theorem ScopedTerm.subst_instantiateSubst_fromTerm {V : Type} (θ : V → Term σ) (o v : V)
    {t : Term σ} (ht : ∀ x, t.HasVar x → x = 0) :
    ScopedTerm.subst (ScopedTerm.instantiateSubst θ o) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm o (Term.subst (fun _ => θ v) t) := by
  induction t with
  | var y =>
      have hy : y = 0 := ht y rfl
      subst hy
      simp [ScopedTerm.fromTerm, ScopedTerm.subst, ScopedTerm.instantiateSubst, Term.subst]
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst (ScopedTerm.instantiateSubst θ o)
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm o (Term.subst (fun _ => θ v) (args i)))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun x hx => ht x ⟨i, hx⟩)

/-- **The substitution solves every edge's equation**, the links being solved by `θ` and
the rays having one variable. -/
theorem DiagramOver.instantiateSubst_solves (δ : DiagramOver Ψ A) (hU : δ.raw.OneVariable)
    {θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ} (hθ : δ.LinksSolvedBy θ)
    (o : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied (ScopedTerm.instantiateSubst θ o) (δ.underlyingEquation e) := by
  change ScopedTerm.subst (ScopedTerm.instantiateSubst θ o)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
        (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) =
    ScopedTerm.subst (ScopedTerm.instantiateSubst θ o)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
        (Term.underlying (δ.diagram.presentation.map.edge e).right.value))
  rw [ScopedTerm.subst_instantiateSubst_fromTerm _ _ _ (hU.underlying _).2,
    ScopedTerm.subst_instantiateSubst_fromTerm _ _ _ (hU.underlying _).2, hθ e]

/-- **Links solved by an assignment make a diagram correct**, its rays having one
variable. -/
theorem DiagramOver.correct2022_of_linksSolvedBy (δ : DiagramOver Ψ A)
    (hU : δ.raw.OneVariable) {θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ}
    (hθ : δ.LinksSolvedBy θ) : δ.correct2022 :=
  ⟨_, δ.instantiateSubst_solves hU hθ ⟨0, δ.diagram.connected.1⟩⟩

/-- **A principal solution from an assignment solving the links**: when every ray has the
one variable `0`, an assignment `θ` solving the links that is the variable itself at the
vertex `o` gives the solution putting `θ v`, at `o`, for each vertex `v`'s variable `0`.
It solves each edge's equation, since `θ` does. It is principal: a link's equation gives
the value of each end's variable from the other's (`ScopedTerm.link_value_iff`), so any
solution gives each vertex's variable its term with the solution's value at `o` put for
the variable, the diagram being connected, and factors through this one. -/
def DiagramOver.instantiatedSolution (δ : DiagramOver Ψ A) (hU : δ.raw.OneVariable)
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ) (hθ : δ.LinksSolvedBy θ)
    (o : Fin δ.diagram.presentation.graph.vertexCount) (ho : θ o = .var 0) :
    δ.PrincipalProblemSolution where
  substitution := ScopedTerm.instantiateSubst θ o
  solves := δ.instantiateSubst_solves hU hθ o
  principal η hη := by
    let κ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
      fun v x => if x = 0 then η o 0 else η v x
    have hval : ∀ v, η v 0 = ScopedTerm.subst κ (ScopedTerm.fromTerm o (θ v)) := by
      refine δ.diagram.connected.forall_of_closed
        (fun v => η v 0 = ScopedTerm.subst κ (ScopedTerm.fromTerm o (θ v))) o ?_ ?_
      · show η o 0 = ScopedTerm.subst κ (ScopedTerm.fromTerm o (θ o))
        rw [ho]
        simp [ScopedTerm.fromTerm, ScopedTerm.subst, κ]
      · intro e
        have he := hη e
        unfold ScopedEquation.Satisfied DiagramOver.underlyingEquation at he
        exact ScopedTerm.link_value_iff η κ o _ _ _ _ (hU.underlying _) (hU.underlying _)
          (hθ e) he
    refine ⟨κ, fun v x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [ScopedTerm.instantiateSubst, hval v]
    · simp [ScopedTerm.instantiateSubst, ScopedTerm.subst, hx, κ]

/-- **The output of the solution at a free port is the ray there with its vertex's term
put for its variable**, at the vertex `o`. -/
theorem DiagramOver.instantiatedSolution_actualisation (δ : DiagramOver Ψ A)
    (hU : δ.raw.OneVariable) (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ)
    (hθ : δ.LinksSolvedBy θ) (o : Fin δ.diagram.presentation.graph.vertexCount)
    (ho : θ o = .var 0) (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.instantiatedSolution hU θ hθ o ho).actualisation p =
      ScopedTerm.fromTerm o (Term.subst (fun _ => θ p.val.vertex) (δ.freeRayValue p)) :=
  ScopedTerm.subst_instantiateSubst_fromTerm θ o p.val.vertex ((hU _).2)

end Assignment

/-! ## The entry -/

section Entry

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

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

/-- **The entry of a class whose rays have one variable and whose links an assignment
solves**: for any representative `δ` whose raw constellation has one variable, any
assignment `θ` solving its links that is the variable itself at some vertex, and any
order `ord` of its free ports, the entry is the star of the rays at the free ports, each
with its vertex's term put for its variable, in that order. The presentation is `δ` with
the solution `DiagramOver.instantiatedSolution`. -/
theorem rayInjectiveExecution_linksSolvedBy
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable)
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ) (hθ : δ.LinksSolvedBy θ)
    (o : Fin δ.diagram.presentation.graph.vertexCount) (ho : θ o = .var 0) {n : Nat}
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, fun i =>
      Term.subst (fun _ => θ (ord.forward i).val.vertex) (δ.freeRayValue (ord.forward i))⟩ := by
  let P : d.Presentation := ⟨δ, hδ, δ.instantiatedSolution hU θ hθ o ho⟩
  let g : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} → ScopedTerm σ (Fin 1) :=
    fun p => ScopedTerm.fromTerm 0 (Term.subst (fun _ => θ p.val.vertex) (δ.freeRayValue p))
  have hout : OutputEquivalent P.output g := by
    refine ⟨IndexBijection.identity _, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
      ⟨fun _ x => .var o x, fun p => ?_⟩⟩
    · change ScopedTerm.substAcross _ ((δ.instantiatedSolution hU θ hθ o ho).actualisation p) =
        g p
      rw [δ.instantiatedSolution_actualisation hU θ hθ o ho p]
      exact substAcross_fromTerm _ _ _
    · change ScopedTerm.substAcross _ (g p) =
        (δ.instantiatedSolution hU θ hθ o ho).actualisation p
      rw [δ.instantiatedSolution_actualisation hU θ hθ o ho p]
      exact substAcross_fromTerm _ _ _
  have hcode : (ScopeCode.forFin 1).encode (0 : Fin 1) = id := funext fun x => by
    show 1 * x + 0 = x
    omega
  have hstar : outputRawStar ord (ScopeCode.forFin 1) g = ⟨n, fun i =>
      Term.subst (fun _ => θ (ord.forward i).val.vertex) (δ.freeRayValue (ord.forward i))⟩ :=
    congrArg (Sigma.mk n) (funext fun i =>
      (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) _).trans
        (by rw [hcode, Term.rename_id]))
  have h := hout.variant.outputRawStar_variant δ.freePortOrder ord (ScopeCode.forFin _)
    (ScopeCode.forFin 1)
  rw [hstar] at h
  exact (rayInjectiveExecution_eq hMGU P).trans (Quotient.sound h)

/-- **The entry is a given star**, when the free rays, in some order and each with its
vertex's term put for its variable, are its rays. -/
theorem rayInjectiveExecution_linksSolvedBy_eq
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable)
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ) (hθ : δ.LinksSolvedBy θ)
    (o : Fin δ.diagram.presentation.graph.vertexCount) (ho : θ o = .var 0) {n : Nat}
    (s : Star σ n)
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hs : ∀ i, Term.subst (fun _ => θ (ord.forward i).val.vertex)
      (δ.freeRayValue (ord.forward i)) = s i) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, s⟩ := by
  rw [rayInjectiveExecution_linksSolvedBy hMGU δ hδ hU θ hθ o ho ord]
  exact congrArg (fun t : Star σ n => (Quotient.mk _ ⟨n, t⟩ : UnorderedAlphaStar σ))
    (funext hs)

/-- **Where the assignment is the variable itself at every free ray, the entry is the star
of the free rays**, unchanged, in any order. -/
theorem rayInjectiveExecution_linksSolvedBy_freeRayValue
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable)
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ) (hθ : δ.LinksSolvedBy θ)
    (o : Fin δ.diagram.presentation.graph.vertexCount) (ho : θ o = .var 0)
    (hfree : ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      θ p.val.vertex = .var 0)
    {n : Nat}
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, fun i => δ.freeRayValue (ord.forward i)⟩ :=
  rayInjectiveExecution_linksSolvedBy_eq hMGU δ hδ hU θ hθ o ho _ ord fun i => by
    rw [hfree]
    exact Term.subst_var_zero_eq_self ((hU _).2)

/-- **In the order of `freePortOrder`**: the entry is `δ`'s star of free rays. -/
theorem rayInjectiveExecution_linksSolvedBy_freeRayStar
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable)
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Term σ) (hθ : δ.LinksSolvedBy θ)
    (o : Fin δ.diagram.presentation.graph.vertexCount) (ho : θ o = .var 0)
    (hfree : ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      θ p.val.vertex = .var 0) :
    rayInjectiveExecution hMGU d = Quotient.mk _ δ.freeRayStar :=
  rayInjectiveExecution_linksSolvedBy_freeRayValue hMGU δ hδ hU θ hθ o ho hfree
    δ.freePortOrder

end Entry

/-! ## Components -/

section Component

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N o : Nat}

/-- **A component's diagram is correct** when the rays have one variable and an
assignment solves the links: #202's correctness, with no renaming links. -/
theorem RawConstellation.componentDiagram_correct_of_linksSolvedBy (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hU : Φ.OneVariable) {κ : Nat → Term σ}
    (hκ : Φ.LinksSolvedBy B κ) (ho : (Φ o).isSome) :
    (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)).correct2022 :=
  DiagramOver.correct2022_of_linksSolvedBy _ hU
    (RawConstellation.LinksSolvedBy.diagram (δ := presentedDiagramOver
      (Φ.componentDiagram N o hN hup ho)) hκ)

end Component

/-! ## Matchings -/

section Matching

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **Matching links for `B`**: of any two rays dual for `B`, one colour-erased term is
the other with a term `ρ` put for its variables, where `ρ` has the variable `0` and no
other. -/
def RawConstellation.MatchingLinked (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    Prop :=
  ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j), Dual B s.value s'.value →
    ∃ ρ : Term σ, (ρ.HasVar 0 ∧ ∀ x, ρ.HasVar x → x = 0) ∧
      (Term.underlying s'.value = Term.subst (fun _ => ρ) (Term.underlying s.value) ∨
        Term.underlying s.value = Term.subst (fun _ => ρ) (Term.underlying s'.value))

/-- **Equal links are matchings**, with `ρ = X`, the rays having one variable. -/
theorem RawConstellation.EqualLinked.matchingLinked (hU : Φ.OneVariable)
    (h : Φ.EqualLinked B) : Φ.MatchingLinked B :=
  fun s s' hd => ⟨.var 0, ⟨rfl, fun _ hx => hx.symm⟩, .inl (by
    rw [h s s' hd, Term.subst_var_zero_eq_self (hU.underlying s').2])⟩

/-- **A matching is solved by propagating along it**: if `t'` is `t` with `ρ` put for its
variables, putting `u` for the variables of `t'` and `ρ[u]` for those of `t` gives one
term. -/
theorem Term.subst_matching {t t' ρ : Term σ} (h : t' = Term.subst (fun _ => ρ) t)
    (u : Term σ) :
    Term.subst (fun _ => Term.subst (fun _ => u) ρ) t = Term.subst (fun _ => u) t' := by
  rw [h, SourceDualDescent.subst_subst]

/-- **And only by that**, when `t` has a variable: putting `v` for the variables of `t`
and `u` for those of `t'` gives one term exactly when `v` is `ρ[u]`. -/
theorem Term.subst_matching_iff {t t' ρ : Term σ} (h : t' = Term.subst (fun _ => ρ) t)
    {x : Nat} (ht : t.HasVar x) (u v : Term σ) :
    Term.subst (fun _ => v) t = Term.subst (fun _ => u) t' ↔
      v = Term.subst (fun _ => u) ρ := by
  rw [h, SourceDualDescent.subst_subst]
  exact ⟨Term.eq_of_subst_const_eq ht, fun hv => by rw [hv]⟩

end Matching

/-! ## Cut stars -/

section CutStars

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {C : Nat → Prop}
  {ρ : Nat → Term σ}

/-- **Links through cut stars**, for the stars in `C` and their terms `ρ`: no two rays
dual for `B` are both at stars in `C`; two at stars outside `C` have one colour-erased
term; and of two at a star `i` outside `C` and a star `j` in `C`, the colour-erased term
at `i` is the one at `j` with `ρ j` put for its variable, a matching that instantiates
the variable of `j`. -/
structure RawConstellation.CutMatched (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (C : Nat → Prop) (ρ : Nat → Term σ) : Prop where
  not_both : ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
    Dual B s.value s'.value → C i → ¬ C j
  equal : ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
    Dual B s.value s'.value → ¬ C i → ¬ C j → Term.underlying s.value = Term.underlying s'.value
  matching : ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
    Dual B s.value s'.value → ¬ C i → C j →
      Term.underlying s.value = Term.subst (fun _ => ρ j) (Term.underlying s'.value)

open Classical in
/-- The **terms of the cut stars**: `ρ j` at a star `j` in `C`, the variable `0`
elsewhere. -/
noncomputable def RawConstellation.cutTerm (C : Nat → Prop) (ρ : Nat → Term σ) :
    Nat → Term σ :=
  fun i => if C i then ρ i else .var 0

theorem RawConstellation.cutTerm_of_mem {i : Nat} (hi : C i) :
    RawConstellation.cutTerm C ρ i = ρ i := by
  simp [RawConstellation.cutTerm, hi]

theorem RawConstellation.cutTerm_of_not_mem {i : Nat} (hi : ¬ C i) :
    RawConstellation.cutTerm C ρ i = .var 0 := by
  simp [RawConstellation.cutTerm, hi]

/-- **The terms of the cut stars solve the links**, the rays having one variable. -/
theorem RawConstellation.CutMatched.linksSolvedBy (hU : Φ.OneVariable)
    (h : Φ.CutMatched B C ρ) : Φ.LinksSolvedBy B (RawConstellation.cutTerm C ρ) := by
  intro i j s s' hd
  have hs := Term.subst_var_zero_eq_self (hU.underlying s).2
  have hs' := Term.subst_var_zero_eq_self (hU.underlying s').2
  by_cases hi : C i <;> by_cases hj : C j
  · exact absurd hj (h.not_both s s' hd hi)
  · rw [RawConstellation.cutTerm_of_mem hi, RawConstellation.cutTerm_of_not_mem hj, hs',
      h.matching s' s hd.symm hj hi]
  · rw [RawConstellation.cutTerm_of_not_mem hi, RawConstellation.cutTerm_of_mem hj, hs,
      h.matching s s' hd hi hj]
  · rw [RawConstellation.cutTerm_of_not_mem hi, RawConstellation.cutTerm_of_not_mem hj, hs,
      hs', h.equal s s' hd hi hj]

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **The entry of a class whose links pass through cut stars is the star of its free
rays**, unchanged, when no free ray is at a star in `C`: for any representative `δ`
whose raw constellation has one variable and links through the cut stars, in any order
of the free ports. The cut stars' terms solve the links and are the variable itself at
every free ray. If every vertex is at a star in `C`, there is no edge, and the variable
itself everywhere solves the links. -/
theorem rayInjectiveExecution_cutMatched
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable)
    {C : Nat → Prop} {ρ : Nat → Term σ} (hC : δ.raw.CutMatched A C ρ)
    (hfree : ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      ¬ C (δ.diagram.presentation.map.vertex p.val.vertex))
    {n : Nat}
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, fun i => δ.freeRayValue (ord.forward i)⟩ := by
  by_cases hout : ∃ v, ¬ C (δ.diagram.presentation.map.vertex v)
  · obtain ⟨o, ho⟩ := hout
    exact rayInjectiveExecution_linksSolvedBy_freeRayValue hMGU δ hδ hU _
      (RawConstellation.LinksSolvedBy.diagram (δ := δ) (hC.linksSolvedBy hU)) o
      (RawConstellation.cutTerm_of_not_mem ho)
      (fun p => RawConstellation.cutTerm_of_not_mem (hfree p)) ord
  · have hnone : ∀ e : Fin δ.diagram.presentation.graph.edgeCount, False := by
      intro e
      have hs : C (δ.diagram.presentation.map.edge e).source := by
        rw [δ.diagram.presentation.map.preservesSource e]
        exact Classical.byContradiction fun h => hout ⟨_, h⟩
      have ht : C (δ.diagram.presentation.map.edge e).target := by
        rw [δ.diagram.presentation.map.preservesTarget e]
        exact Classical.byContradiction fun h => hout ⟨_, h⟩
      exact hC.not_both _ _ (δ.diagram.presentation.map.edge e).dual hs ht
    exact rayInjectiveExecution_linksSolvedBy_freeRayValue hMGU δ hδ hU (fun _ => .var 0)
      (fun e => (hnone e).elim) ⟨0, δ.diagram.connected.1⟩ rfl (fun _ => rfl) ord

/-- **For a constellation whose links pass through cut stars, every entry is the star of
the free rays of its class**, presented on the constellation itself, when every ray of a
star in `C` is linkable: the class is saturated, so no free ray is linkable, and none is
at a star in `C`. -/
theorem rayInjectiveExecution_cutMatched_onRaw
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {R : RawConstellation σ} {S : Bool → Nat → Prop} (hU : R.OneVariable)
    {C : Nat → Prop} {ρ : Nat → Term σ} (hC : R.CutMatched S C ρ)
    (hlink : ∀ {i : Nat} (s : IndexedRay R i), C i →
      ∃ (j : Nat) (s' : IndexedRay R j), Dual S s.value s'.value)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU D = Quotient.mk _ (presentedDiagramOver D.onRaw).freeRayStar := by
  refine rayInjectiveExecution_cutMatched hMGU _ D.onRaw_class hU hC (fun p hp => ?_)
    (presentedDiagramOver D.onRaw).freePortOrder
  obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p.val p.property.1
  obtain ⟨j, s', hd⟩ := hlink r hp
  exact (rayInjectiveSaturated_iff_freePort_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated p.val p.property ⟨true, ⟨_, j, r, s', hd⟩, rfl, hr⟩

end CutStars

end TranscendentalSyntax.SourceStellar
