import TranscendentalSyntax.PartialExecutionNormalisation

/-!
# The entry of a class whose rays share one variable

The entry of a correct saturated class is the output star of a presentation, which
needs a principal solution of its diagram's equations. This module computes it for
a class of a common shape:
- **One variable** (`RawConstellation.OneVariable`): every ray of the constellation
  has the variable `0`, and no other.
- **Equal links** (`RawConstellation.EqualLinked`): any two rays dual for the
  selection have equal colour-erased terms. Under one variable, #199's renaming links
  are equal links, since the permutation must fix `0`
  (`RawConstellation.RenamingLinked.equalLinked`); equal links are renaming links by
  the identity (`RawConstellation.EqualLinked.renamingLinked`).

Then:
- **A principal solution** (`DiagramOver.oneVariableSolution`): send every vertex's
  variable `0` to the variable `0` of one chosen vertex, and leave every other
  variable alone (`ScopedTerm.oneVariableSubst`). It solves every link's equation,
  whose two sides are one term with the variable `0`, placed at two vertices. It is
  most general: such an equation identifies the two vertices' variables `0`
  (`ScopedTerm.var_eq_of_subst_fromTerm`), so any solution identifies all of them,
  the diagram being connected, and factors through it.
- **Its output** at a free port is the ray there, unchanged, at the chosen vertex
  (`DiagramOver.oneVariableSolution_actualisation`).
- **So the entry is the star of the free rays**, in any order of the free ports
  (`rayInjectiveExecution_oneVariable`, `rayInjectiveExecution_oneVariable_eq`): the
  rays at the free ports of any representative whose raw constellation meets the two
  conditions (`DiagramOver.freeRayValue`, `DiagramOver.freeRayStar`). For a
  constellation meeting them, this holds for every class, presented on the
  constellation itself (`rayInjectiveExecution_oneVariable_onRaw`).
- **For #202's component diagrams**, a port is free exactly when its ray has no colour
  in the selection (`RawConstellation.componentDiagram_freePort_iff`), so the entry of
  a component's class is the star of the component's rays with no colour in the
  selection.
- **Ground free rays** (`rayInjectiveExecution_ground`, `rayInjectiveExecution_ground_eq`):
  when no free ray of a class has a variable, its entry is the star of its free rays,
  whatever its links and its other rays, since any principal solution fixes a ground term
  (`ScopedTerm.subst_fromTerm_of_ground`). This covers classes that one variable
  excludes, such as those whose free rays are constants (#211's review).

The use is ES2022 Lemma 4.18's ax/cut case (#135, Thm 4.19 step 3). The translation's
rays `±c.p_w(π·X)` all have the one variable `X`. For the colour of a cut between two
atoms, each link joins `+c.p_v(X)` and `−c.p_v(X)`, which have one colour-erased term.
With #207's census, the entry of the axiom–cut–axiom class is then the star of the two
axioms' other rays, the axiom of the reduct.

Scope: the ray-injective reconstruction of ES2022's execution. The principal solution
is built without any MGU hypothesis; the entry theorems take `hMGU` only because
`rayInjectiveExecution` does. One variable means exactly one variable in every ray:
it excludes closed rays and rays with a second variable. The ground form needs neither
condition, only ground free rays; its principal solution comes from `hMGU`. New
implementation mathematics: the sources compute such entries by hand, by fusion. The
conditions are sufficient, not necessary. Where a link instantiates a variable,
the entry is in general not the star of the free rays: `[+c(f(X)), d(X)] + [−c(Y), e(Y)]`
for `{±c}` has the entry `[d(X), e(f(X))]`, which `ExecutionMatching` computes (#232).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The conditions -/

section Conditions

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **One variable**: every ray of `Φ` has the variable `0`, and no other. -/
def RawConstellation.OneVariable (Φ : RawConstellation σ) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), r.value.HasVar 0 ∧ ∀ x, r.value.HasVar x → x = 0

/-- **Equal links for `B`**: any two rays dual for `B` have equal colour-erased terms. -/
def RawConstellation.EqualLinked (Φ : RawConstellation σ) (B : Bool → Nat → Prop) : Prop :=
  ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j), Dual B s.value s'.value →
    Term.underlying s.value = Term.underlying s'.value

/-- Colour erasure keeps the variables. -/
theorem Term.HasVar.underlying {x : Nat} {t : Term σ} (h : t.HasVar x) :
    (Term.underlying t).HasVar x := by
  induction t with
  | var y => exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := h
      exact ⟨i, ih i hi⟩

/-- A renaming that fixes the variables of a term fixes the term. -/
theorem Term.rename_eq_self {ρ : Nat → Nat} {t : Term σ} (h : ∀ x, t.HasVar x → ρ x = x) :
    Term.rename ρ t = t := by
  induction t with
  | var y => exact congrArg Term.var (h y rfl)
  | app head args ih =>
      change Term.app head (fun i => Term.rename ρ (args i)) = Term.app head args
      exact congrArg (Term.app head) (funext fun i => ih i fun x hx => h x ⟨i, hx⟩)

/-- **Equal links are renaming links**, by the identity permutation. -/
theorem RawConstellation.EqualLinked.renamingLinked (h : Φ.EqualLinked B) :
    Φ.RenamingLinked B :=
  fun s s' hd => ⟨VariablePermutation.identity,
    (h s s' hd).symm.trans (Term.rename_id (Term.underlying s.value)).symm⟩

/-- **With one variable, renaming links are equal links**: the permutation carries
the variable `0` of one ray to a variable of the other, which can only be `0`, so it
fixes every variable of the first ray. -/
theorem RawConstellation.RenamingLinked.equalLinked (hU : Φ.OneVariable)
    (h : Φ.RenamingLinked B) : Φ.EqualLinked B := by
  intro i j s s' hd
  obtain ⟨π, hπ⟩ := h s s' hd
  have h0 : π.forward 0 = 0 := by
    have hv : (Term.underlying s'.value).HasVar (π.forward 0) := by
      rw [hπ]
      exact (hU s).1.underlying.rename π.forward
    exact (hU s').2 _ hv.of_underlying
  rw [hπ]
  refine (Term.rename_eq_self fun x hx => ?_).symm
  rw [(hU s).2 x hx.of_underlying]
  exact h0

end Conditions

/-! ## A principal solution -/

section Solution

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **Every scope's variable `0` to the variable `0` of the scope `o`**, and every other
variable left alone. -/
def ScopedTerm.oneVariableSubst {V : Type} (o : V) : V → Nat → ScopedTerm σ V :=
  fun v x => if x = 0 then .var o 0 else .var v x

/-- On a term whose only variable is `0`, it moves the term to the scope `o`. -/
theorem ScopedTerm.subst_oneVariableSubst_fromTerm {V : Type} (o v : V) {t : Term σ}
    (ht : ∀ x, t.HasVar x → x = 0) :
    ScopedTerm.subst (ScopedTerm.oneVariableSubst o) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm o t := by
  induction t with
  | var y =>
      have hy : y = 0 := ht y rfl
      subst hy
      simp [ScopedTerm.fromTerm, ScopedTerm.subst, ScopedTerm.oneVariableSubst]
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst (ScopedTerm.oneVariableSubst o)
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm o (args i))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun x hx => ht x ⟨i, hx⟩)

/-- **An equation between one term at two scopes identifies its variables**: a
solution gives each variable of the term one value at both scopes. -/
theorem ScopedTerm.var_eq_of_subst_fromTerm {V : Type} (η : V → Nat → ScopedTerm σ V)
    (v w : V) {x : Nat} {t : Term σ} (hx : t.HasVar x)
    (h : ScopedTerm.subst η (ScopedTerm.fromTerm v t) =
      ScopedTerm.subst η (ScopedTerm.fromTerm w t)) :
    η v x = η w x := by
  induction t with
  | var y =>
      change y = x at hx
      subst hx
      exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hx
      have hargs := eq_of_heq (ScopedTerm.app.inj h).2
      exact ih i hi (congrFun hargs i)

/-- The colour-erased terms of a link's two rays, when links are equal: one term with
only the variable `0`, which occurs. -/
private theorem edge_underlying (δ : DiagramOver Ψ A) (hU : δ.raw.OneVariable)
    (hE : δ.raw.EqualLinked A) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    Term.underlying (δ.diagram.presentation.map.edge e).left.value =
        Term.underlying (δ.diagram.presentation.map.edge e).right.value ∧
      (Term.underlying (δ.diagram.presentation.map.edge e).left.value).HasVar 0 ∧
      ∀ x, (Term.underlying (δ.diagram.presentation.map.edge e).left.value).HasVar x → x = 0 :=
  ⟨hE _ _ (δ.diagram.presentation.map.edge e).dual, (hU _).1.underlying,
    fun x hx => (hU _).2 x hx.of_underlying⟩

/-- **A principal solution of a diagram whose rays have one variable and whose links
are equal**: every vertex's variable `0` goes to the variable `0` of the vertex `o`.
It solves each link's equation, whose sides are one term at two vertices. Any
solution gives the variables `0` of a link's two vertices one value
(`ScopedTerm.var_eq_of_subst_fromTerm`), so, the diagram being connected, one value
at every vertex, and it factors through this one. -/
def DiagramOver.oneVariableSolution (δ : DiagramOver Ψ A) (hU : δ.raw.OneVariable)
    (hE : δ.raw.EqualLinked A) (o : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.PrincipalProblemSolution where
  substitution := ScopedTerm.oneVariableSubst o
  solves e := by
    obtain ⟨heq, -, hvars⟩ := edge_underlying δ hU hE e
    change ScopedTerm.subst (ScopedTerm.oneVariableSubst o)
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
          (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) =
      ScopedTerm.subst (ScopedTerm.oneVariableSubst o)
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
          (Term.underlying (δ.diagram.presentation.map.edge e).right.value))
    rw [← heq, ScopedTerm.subst_oneVariableSubst_fromTerm _ _ hvars,
      ScopedTerm.subst_oneVariableSubst_fromTerm _ _ hvars]
  principal η hη := by
    have hroot : ∀ v, η v 0 = η o 0 := by
      refine δ.diagram.connected.forall_of_closed (fun v => η v 0 = η o 0) o rfl ?_
      intro e
      obtain ⟨heq, h0, -⟩ := edge_underlying δ hU hE e
      have he : ScopedTerm.subst η (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
            (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) =
          ScopedTerm.subst η (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
            (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) := by
        have := hη e
        unfold ScopedEquation.Satisfied DiagramOver.underlyingEquation at this
        rw [← heq] at this
        exact this
      have hst := ScopedTerm.var_eq_of_subst_fromTerm η _ _ h0 he
      exact ⟨fun h => hst.symm.trans h, fun h => hst.trans h⟩
    refine ⟨fun v x => if x = 0 then η o 0 else η v x, fun v x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [ScopedTerm.oneVariableSubst, ScopedTerm.subst, hroot v]
    · simp [ScopedTerm.oneVariableSubst, ScopedTerm.subst, hx]

end Solution

/-! ## The free rays -/

section FreeRays

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The **ray at a free port**, as a term of the raw constellation. -/
noncomputable def DiagramOver.freeRayValue (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) : Term σ :=
  (Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)).value

/-- The scoped free ray is that ray, at the port's vertex. -/
theorem DiagramOver.freeRayTerm_eq_freeRayValue (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    δ.freeRayTerm p = ScopedTerm.fromTerm p.val.vertex (δ.freeRayValue p) :=
  rfl

/-- At a free-ray witness, it is the witness's ray. -/
theorem DiagramOver.freeRayValue_witness (δ : DiagramOver Ψ A) (r : δ.FreeRayWitness) :
    δ.freeRayValue ⟨r.port, r.free⟩ = r.ray.value :=
  δ.rawRayValue_unique r.port _ r.ray
    (Classical.choose_spec (δ.rawRayAtAvailablePort r.port r.free.1)) r.position_eq

/-- At a free port, given a ray of the raw constellation at its vertex's star and
position, it is that ray. -/
theorem DiagramOver.freeRayValue_eq (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (r : IndexedRay δ.raw (δ.diagram.presentation.map.vertex p.val.vertex))
    (hr : r.index.val = p.val.position) : δ.freeRayValue p = r.value :=
  δ.freeRayValue_witness ⟨p.val, r, hr, p.property⟩

/-- The **star of the free rays**, in the order `freePortOrder`. -/
noncomputable def DiagramOver.freeRayStar (δ : DiagramOver Ψ A) : RawStar σ :=
  ⟨δ.freePortList.length, fun i => δ.freeRayValue (δ.freePortOrder.forward i)⟩

/-- **The output of the solution at a free port is the ray there**, at the vertex
`o`. -/
theorem DiagramOver.oneVariableSolution_actualisation (δ : DiagramOver Ψ A)
    (hU : δ.raw.OneVariable) (hE : δ.raw.EqualLinked A)
    (o : Fin δ.diagram.presentation.graph.vertexCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.oneVariableSolution hU hE o).actualisation p =
      ScopedTerm.fromTerm o (δ.freeRayValue p) :=
  ScopedTerm.subst_oneVariableSubst_fromTerm o p.val.vertex ((hU _).2)

end FreeRays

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

/-- **The entry of a class whose rays have one variable and whose links are equal is
the star of its free rays**: for any representative `δ` whose raw constellation meets
the two conditions, and any order `ord` of its free ports, the entry is the star of
the rays at the free ports, in that order. The presentation is `δ` with the solution
`DiagramOver.oneVariableSolution`, whose output is each free ray at one vertex. -/
theorem rayInjectiveExecution_oneVariable
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable) (hE : δ.raw.EqualLinked A)
    {n : Nat}
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, fun i => δ.freeRayValue (ord.forward i)⟩ := by
  let o : Fin δ.diagram.presentation.graph.vertexCount := ⟨0, δ.diagram.connected.1⟩
  let P : d.Presentation := ⟨δ, hδ, δ.oneVariableSolution hU hE o⟩
  let g : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} → ScopedTerm σ (Fin 1) :=
    fun p => ScopedTerm.fromTerm 0 (δ.freeRayValue p)
  have hout : OutputEquivalent P.output g := by
    refine ⟨IndexBijection.identity _, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
      ⟨fun _ x => .var o x, fun p => ?_⟩⟩
    · change ScopedTerm.substAcross _ ((δ.oneVariableSolution hU hE o).actualisation p) = g p
      rw [δ.oneVariableSolution_actualisation hU hE o p]
      exact substAcross_fromTerm _ _ _
    · change ScopedTerm.substAcross _ (g p) = (δ.oneVariableSolution hU hE o).actualisation p
      rw [δ.oneVariableSolution_actualisation hU hE o p]
      exact substAcross_fromTerm _ _ _
  have hcode : (ScopeCode.forFin 1).encode (0 : Fin 1) = id := funext fun x => by
    show 1 * x + 0 = x
    omega
  have hstar : outputRawStar ord (ScopeCode.forFin 1) g =
      ⟨n, fun i => δ.freeRayValue (ord.forward i)⟩ :=
    congrArg (Sigma.mk n) (funext fun i =>
      (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) _).trans
        (by rw [hcode, Term.rename_id]))
  have h := hout.variant.outputRawStar_variant δ.freePortOrder ord (ScopeCode.forFin _)
    (ScopeCode.forFin 1)
  rw [hstar] at h
  exact (rayInjectiveExecution_eq hMGU P).trans (Quotient.sound h)

/-- **The entry is a given star**, when the rays at the free ports, in some order, are
its rays. -/
theorem rayInjectiveExecution_oneVariable_eq
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable) (hE : δ.raw.EqualLinked A)
    {n : Nat} (s : Star σ n)
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hs : ∀ i, δ.freeRayValue (ord.forward i) = s i) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, s⟩ := by
  rw [rayInjectiveExecution_oneVariable hMGU δ hδ hU hE ord]
  exact congrArg (fun t : Star σ n => (Quotient.mk _ ⟨n, t⟩ : UnorderedAlphaStar σ))
    (funext hs)

/-- **In the order of `freePortOrder`**: the entry is `δ`'s star of free rays. -/
theorem rayInjectiveExecution_oneVariable_freeRayStar
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (hU : δ.raw.OneVariable) (hE : δ.raw.EqualLinked A) :
    rayInjectiveExecution hMGU d = Quotient.mk _ δ.freeRayStar :=
  rayInjectiveExecution_oneVariable hMGU δ hδ hU hE δ.freePortOrder

/-- **For a constellation whose rays have one variable and whose links are equal,
every entry is the star of the free rays of its class**, presented on the
constellation itself (`RayInjectiveCorrectSaturatedDiagram.onRaw`). -/
theorem rayInjectiveExecution_oneVariable_onRaw
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {R : RawConstellation σ} {S : Bool → Nat → Prop} (hU : R.OneVariable)
    (hE : R.EqualLinked S) (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU D = Quotient.mk _ (presentedDiagramOver D.onRaw).freeRayStar :=
  rayInjectiveExecution_oneVariable_freeRayStar hMGU _ D.onRaw_class hU hE

end Entry

/-! ## Ground free rays -/

section Ground

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **A substitution fixes a ground term**, reified at any scope. -/
theorem ScopedTerm.subst_fromTerm_of_ground {V : Type} (η : V → Nat → ScopedTerm σ V) (v : V)
    {t : Term σ} (ht : ∀ x, ¬ t.HasVar x) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v t) = ScopedTerm.fromTerm v t := by
  induction t with
  | var y => exact absurd rfl (ht y)
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst η (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm v (args i))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun x hx => ht x ⟨i, hx⟩)

/-- **A ground term is the same at every scope.** -/
theorem ScopedTerm.fromTerm_of_ground {V : Type} (v w : V) {t : Term σ}
    (ht : ∀ x, ¬ t.HasVar x) : ScopedTerm.fromTerm v t = ScopedTerm.fromTerm w t := by
  induction t with
  | var y => exact absurd rfl (ht y)
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.fromTerm v (args i)) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (args i))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun x hx => ht x ⟨i, hx⟩)

/-- **The entry of a class whose free rays are ground is the star of its free rays**: for
any representative `δ` and any order `ord` of its free ports, when no free ray has a
variable. Any principal solution fixes a ground term, so the output at each free port is
the ray there, whatever the links and the other rays: neither one variable nor equal links
is needed. -/
theorem rayInjectiveExecution_ground
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val)
    (hG : ∀ (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) (x : Nat),
      ¬ (δ.freeRayValue p).HasVar x)
    {n : Nat}
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, fun i => δ.freeRayValue (ord.forward i)⟩ := by
  have hc : δ.correct2022 := by
    have h := d.property.2
    rw [← hδ] at h
    exact h
  obtain ⟨u⟩ := δ.principalProblemSolution_exists_of_singleMGU hc (hMGU _)
  let o : Fin δ.diagram.presentation.graph.vertexCount := ⟨0, δ.diagram.connected.1⟩
  let P : d.Presentation := ⟨δ, hδ, u⟩
  let g : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} → ScopedTerm σ (Fin 1) :=
    fun p => ScopedTerm.fromTerm 0 (δ.freeRayValue p)
  have hact : ∀ p, P.output p = ScopedTerm.fromTerm p.val.vertex (δ.freeRayValue p) :=
    fun p => ScopedTerm.subst_fromTerm_of_ground _ _ (hG p)
  have hout : OutputEquivalent P.output g := by
    refine ⟨IndexBijection.identity _, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
      ⟨fun _ x => .var o x, fun p => ?_⟩⟩
    · change ScopedTerm.substAcross _ (P.output p) = g p
      rw [hact p]
      exact substAcross_fromTerm _ _ _
    · change ScopedTerm.substAcross _ (g p) = P.output p
      rw [hact p, substAcross_fromTerm]
      exact ScopedTerm.fromTerm_of_ground _ _ (hG p)
  have hstar : outputRawStar ord (ScopeCode.forFin 1) g =
      ⟨n, fun i => δ.freeRayValue (ord.forward i)⟩ :=
    congrArg (Sigma.mk n) (funext fun i =>
      (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) _).trans
        (Term.rename_eq_self fun x hx => absurd hx (hG _ x)))
  have h := hout.variant.outputRawStar_variant δ.freePortOrder ord (ScopeCode.forFin _)
    (ScopeCode.forFin 1)
  rw [hstar] at h
  exact (rayInjectiveExecution_eq hMGU P).trans (Quotient.sound h)

/-- **The entry is a given ground star**, when the rays at the free ports, in some order,
are its rays. -/
theorem rayInjectiveExecution_ground_eq
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) {n : Nat} (s : Star σ n)
    (hg : ∀ (i : Fin n) (x : Nat), ¬ (s i).HasVar x)
    (ord : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hs : ∀ i, δ.freeRayValue (ord.forward i) = s i) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, s⟩ := by
  have hG : ∀ (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) (x : Nat),
      ¬ (δ.freeRayValue p).HasVar x := fun p x => by
    rw [← ord.rightInv p, hs]
    exact hg _ x
  rw [rayInjectiveExecution_ground hMGU δ hδ hG ord]
  exact congrArg (fun t : Star σ n => (Quotient.mk _ ⟨n, t⟩ : UnorderedAlphaStar σ))
    (funext hs)

end Ground

/-! ## The free ports of a component's diagram -/

section Component

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N o : Nat}

/-- **A port of a component's diagram is free exactly when its ray has no colour in
`B`**: every ray with a colour in `B` is at an edge, by unique partners
(`RawConstellation.exists_edge_of_dual`), and the rays at an edge's ends have colours
in `B`. -/
theorem RawConstellation.componentDiagram_freePort_iff (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (ho : (Φ o).isSome)
    (p : RayPort (Φ.componentDiagram N o hN hup ho).presentation.graph)
    (r : IndexedRay Φ ((Φ.componentDiagram N o hN hup ho).presentation.map.vertex p.vertex))
    (hr : r.index.val = p.position) :
    FreePort (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)) p ↔
      ¬ HasSelectedColour B r.value := by
  have hkey : r.key = Φ.portKey hN hup p := Prod.ext rfl hr
  have hvK : (Φ.component B N o)[p.vertex.val]'p.vertex.isLt ∈ Φ.component B N o :=
    List.getElem_mem p.vertex.isLt
  constructor
  · rintro ⟨-, hinc⟩ hsel
    apply hinc
    obtain ⟨e, he | he⟩ := Φ.exists_edge_of_dual hN hup hvK r _ (hup.dual r hsel)
    · exact ⟨e, .inl (Φ.port_eq_of_key hN hup
        ((Φ.leftPort_key hN hup e).trans (he.1.trans hkey)))⟩
    · exact ⟨e, .inr (Φ.port_eq_of_key hN hup
        ((Φ.rightPort_key hN hup e).trans (he.2.trans hkey)))⟩
  · intro hsel
    refine ⟨portAvailable_of_ray (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)) p r hr,
      ?_⟩
    rintro ⟨e, he | he⟩
    · apply hsel
      have hk : (Φ.edgeRay N o hup e).key = r.key :=
        (Φ.leftPort_key hN hup e).symm.trans ((congrArg (Φ.portKey hN hup) he).trans hkey.symm)
      rw [← IndexedRay.value_eq_of_key _ _ hk]
      exact Φ.edgeRay_selected hup e
    · apply hsel
      have hk : (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key = r.key :=
        (Φ.rightPort_key hN hup e).symm.trans ((congrArg (Φ.portKey hN hup) he).trans hkey.symm)
      rw [← IndexedRay.value_eq_of_key _ _ hk]
      exact (hup.dual _ _).2.1

end Component

end TranscendentalSyntax.SourceStellar
