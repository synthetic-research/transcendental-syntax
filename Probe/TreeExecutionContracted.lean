import Probe.TreeExecutionClasses

/-!
# Probe (#58, C3, track C): the contracted constellation of a forest with solvable links

Research probe, never merged. For a raw constellation `R` and a selection `B`, under `hMGU`:

- **The contracted constellation `Ψ = contracted hMGU R B`**: at the code of each correct saturated
  class for `B`, the free rays of the class's representative on `R` (`RayInjectiveCorrectSaturatedDiagram.onRaw`),
  in the order `freePortOrder`, each under the chosen principal solution of that representative
  (`solutionOf`), read at its vertex and reified (`vertexSubst`). It is an explicit presentation of
  the execution: `rayInjectiveExecutionRaw hMGU R B` and `Ψ` are equivalent presentations
  (`execution_presentationEquivalent`), with no hypothesis.
- **The free-ray contraction** is the library's `R.freeRayExecution B`: the same stars, with the
  free rays uninstantiated. The ray of `Ψ` at a reference is the ray of the free-ray contraction
  there, under a plain substitution (`contracted_rayRef_iff`, `freeRay_rayRef_iff`).
- **The references of the free rays** (`portRef`): the ray of `R` that the `q`-th free port of a
  class is at. Under the tree hypotheses (`SolvableForest`), two of them are one only at one class
  and one port (`portRef_inj`), and every ray of `R` with no partner is one of them, at its own
  star's class (`exists_portRef`).
- **The principal solution solves the links and factors every solution** (`vertexSubst_solves`,
  `exists_factor`): the solution of a class solves each link of its stars, and any family of star
  substitutions solving the links is, on the stars of the class, a substitution of it.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-! ## Families placed at injective codes -/

section Family

variable {ι : Type} {code : ι → Nat} {star : ι → RawStar σ}

theorem ofFamily_code (hc : Function.Injective code) (i : ι) :
    RawConstellation.ofFamily code star (code i) = some (star i) := by
  unfold RawConstellation.ofFamily
  have h : ∃ j, code j = code i := ⟨i, rfl⟩
  rw [dite_eq_left h]
  exact congrArg (fun j => some (star j)) (hc (Classical.choose_spec h))

theorem ofFamily_none {k : Nat} (h : ∀ i, code i ≠ k) : RawConstellation.ofFamily code star k = none := by
  unfold RawConstellation.ofFamily
  rw [dite_eq_right (fun ⟨i, hi⟩ => h i hi)]

/-- The rays of a star at a reference. -/
theorem rayRef_of_eq {Φ : RawConstellation σ} {k : Nat} {s : RawStar σ} (h : Φ k = some s) (p : Nat) :
    Φ.rayRef k p = if hp : p < s.1 then some (s.2 ⟨p, hp⟩) else none := by
  unfold RawConstellation.rayRef
  rw [h]

theorem rayRef_of_none {Φ : RawConstellation σ} {k : Nat} (h : Φ k = none) (p : Nat) :
    Φ.rayRef k p = none := by
  unfold RawConstellation.rayRef
  rw [h]

end Family

/-! ## The contracted constellation -/

section Contracted

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- The **chosen principal solution** of a class's representative on `R`. -/
noncomputable def solutionOf (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    (presentedDiagramOver d.onRaw).PrincipalProblemSolution :=
  Classical.choice ((presentedDiagramOver d.onRaw).principalProblemSolution_exists_of_singleMGU
    d.onRaw_correct (hMGU _))

/-- **The solution at a vertex, as a substitution of terms**: its value at each variable, reified
with the vertices' codes. Its values are plain (`plainTerm_vertexSubst`). -/
noncomputable def vertexSubst (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (v : Fin d.onRaw.presentation.graph.vertexCount) : Nat → Term σ :=
  fun x => ((solutionOf hMGU d).substitution v x).toSource (ScopeCode.forFin _)

theorem plainTerm_vertexSubst (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (v : Fin d.onRaw.presentation.graph.vertexCount) (x : Nat) :
    PlainTerm (vertexSubst hMGU d v x) :=
  PlainScopedTerm.toSource _ ((solutionOf hMGU d).plain_substitution _ _)

/-- The number of free ports of a class's representative. -/
noncomputable abbrev freeCount (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) : Nat :=
  (presentedDiagramOver d.onRaw).freePortList.length

/-- The `q`-th free port of a class's representative. -/
noncomputable abbrev freePortAt (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) :
    {p : RayPort (presentedDiagramOver d.onRaw).graph // FreePort (presentedDiagramOver d.onRaw) p} :=
  (presentedDiagramOver d.onRaw).freePortOrder.forward q

/-- **The star of a class in the contraction**: the free rays of its representative, each under
the chosen principal solution. -/
noncomputable def contractedStar (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    RawStar σ :=
  outputRawStar (presentedDiagramOver d.onRaw).freePortOrder (ScopeCode.forFin _)
    (solutionOf hMGU d).actualisation

/-- **The contracted constellation `Ψ`**: one star for each correct saturated class for `B`, at its
code, made of the free rays of the class, instantiated by the class's principal solution. -/
noncomputable def contracted (R : RawConstellation σ) (B : Bool → Nat → Prop) : RawConstellation σ :=
  RawConstellation.ofFamily
    (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B => d.val.val.natCode)
    (contractedStar hMGU)

/-- **`Ψ` presents the execution**: `Ex_B(R)` and `Ψ` are equivalent presentations, with no
hypothesis on `R`. Each star of `Ψ` is the output star of a presentation of its class. -/
theorem execution_presentationEquivalent :
    (rayInjectiveExecutionRaw hMGU R B).PresentationEquivalent (contracted hMGU R B) :=
  rayInjectiveExecutionRaw_presentationEquivalent_of hMGU
    RayInjectiveCorrectSaturatedDiagram.natCode_injective fun d =>
      (rayInjectiveExecution_eq hMGU ⟨presentedDiagramOver d.onRaw, d.onRaw_class,
        solutionOf hMGU d⟩).symm

/-- **A ray of a class's star in `Ψ`**: its free ray, under the solution at its vertex. -/
theorem contractedStar_ray (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) :
    (contractedStar hMGU d).2 q = Term.subst (vertexSubst hMGU d (freePortAt d q).val.vertex)
      ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q)) :=
  SourceDualDescent.toSource_subst_fromTerm _ _ _ _

theorem contracted_code (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    contracted hMGU R B d.val.val.natCode = some (contractedStar hMGU d) :=
  ofFamily_code RayInjectiveCorrectSaturatedDiagram.natCode_injective d

theorem freeRay_code (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    R.freeRayExecution B d.val.val.natCode = some (presentedDiagramOver d.onRaw).freeRayStar :=
  ofFamily_code RayInjectiveCorrectSaturatedDiagram.natCode_injective d

/-- **The rays of `Ψ`**, by reference. -/
theorem contracted_rayRef_iff {k p : Nat} {y : Term σ} :
    (contracted hMGU R B).rayRef k p = some y ↔
      ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freeCount d)),
        d.val.val.natCode = k ∧ q.val = p ∧
        y = Term.subst (vertexSubst hMGU d (freePortAt d q).val.vertex)
          ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q)) := by
  constructor
  · intro h
    by_cases hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
        d.val.val.natCode = k
    · obtain ⟨d, rfl⟩ := hk
      rw [rayRef_of_eq (contracted_code hMGU d)] at h
      by_cases hp : p < (contractedStar hMGU d).1
      · rw [dite_eq_left hp] at h
        refine ⟨d, ⟨p, hp⟩, rfl, rfl, ?_⟩
        rw [← Option.some.inj h]
        exact contractedStar_ray hMGU d ⟨p, hp⟩
      · rw [dite_eq_right hp] at h
        cases h
    · rw [rayRef_of_none (Φ := contracted hMGU R B) (ofFamily_none fun d hd => hk ⟨d, hd⟩)] at h
      cases h
  · rintro ⟨d, q, rfl, rfl, rfl⟩
    rw [rayRef_of_eq (contracted_code hMGU d),
      dite_eq_left (show q.val < (contractedStar hMGU d).1 from q.isLt)]
    exact congrArg some (contractedStar_ray hMGU d q)

omit hMGU in
/-- **The rays of the free-ray contraction**, by reference. -/
theorem freeRay_rayRef_iff {k p : Nat} {x : Term σ} :
    (R.freeRayExecution B).rayRef k p = some x ↔
      ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freeCount d)),
        d.val.val.natCode = k ∧ q.val = p ∧
        x = (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) := by
  constructor
  · intro h
    by_cases hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
        d.val.val.natCode = k
    · obtain ⟨d, rfl⟩ := hk
      rw [rayRef_of_eq (freeRay_code d)] at h
      by_cases hp : p < (presentedDiagramOver d.onRaw).freeRayStar.1
      · rw [dite_eq_left hp] at h
        exact ⟨d, ⟨p, hp⟩, rfl, rfl, (Option.some.inj h).symm⟩
      · rw [dite_eq_right hp] at h
        cases h
    · rw [rayRef_of_none (Φ := R.freeRayExecution B) (ofFamily_none fun d hd => hk ⟨d, hd⟩)] at h
      cases h
  · rintro ⟨d, q, rfl, rfl, rfl⟩
    rw [rayRef_of_eq (freeRay_code d),
      dite_eq_left (show q.val < (presentedDiagramOver d.onRaw).freeRayStar.1 from q.isLt)]
    rfl

/-- **The ray of `Ψ` at a reference is the ray of the free-ray contraction there, under a plain
substitution**, and the two have rays at the same references. -/
theorem contracted_rayRef_of_freeRay {k p : Nat} {x : Term σ}
    (h : (R.freeRayExecution B).rayRef k p = some x) :
    ∃ α : Nat → Term σ, (∀ z, PlainTerm (α z)) ∧
      (contracted hMGU R B).rayRef k p = some (Term.subst α x) := by
  obtain ⟨d, q, rfl, rfl, rfl⟩ := freeRay_rayRef_iff.mp h
  exact ⟨_, plainTerm_vertexSubst hMGU d _, (contracted_rayRef_iff hMGU).mpr ⟨d, q, rfl, rfl, rfl⟩⟩

theorem freeRay_rayRef_of_contracted {k p : Nat} {y : Term σ}
    (h : (contracted hMGU R B).rayRef k p = some y) :
    ∃ (x : Term σ) (α : Nat → Term σ), (∀ z, PlainTerm (α z)) ∧
      (R.freeRayExecution B).rayRef k p = some x ∧ y = Term.subst α x := by
  obtain ⟨d, q, rfl, rfl, rfl⟩ := (contracted_rayRef_iff hMGU).mp h
  exact ⟨_, _, plainTerm_vertexSubst hMGU d _, freeRay_rayRef_iff.mpr ⟨d, q, rfl, rfl, rfl⟩, rfl⟩

end Contracted

/-! ## The references of the free rays -/

section Ports

/-- **The reference in `R` of the `q`-th free ray of a class**: the star of its vertex and its
position. -/
noncomputable def portRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) : Nat × Nat :=
  (d.onRaw.presentation.map.vertex (freePortAt d q).val.vertex, (freePortAt d q).val.position)

/-- **The free ray is the ray of `R` at its reference.** -/
theorem rayRef_portRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) :
    R.rayRef (portRef d q).1 (portRef d q).2 =
      some ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q)) := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort (freePortAt d q).val
    (freePortAt d q).property.1
  rw [(presentedDiagramOver d.onRaw).freeRayValue_eq _ r hr]
  have := r.rayRef_eq
  rw [hr] at this
  exact this

/-- **The ray of `R` at a free ray's reference has no partner.** -/
theorem noPartner_portRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) {x y : Term σ} {b : Nat × Nat}
    (hx : R.rayRef (portRef d q).1 (portRef d q).2 = some x) (hy : R.rayRef b.1 b.2 = some y) :
    ¬ Dual B x y := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort (freePortAt d q).val
    (freePortAt d q).property.1
  have hfree := (freePortAt d q).property
  have e : (freePortAt d q).val = ⟨(freePortAt d q).val.vertex, r.index.val⟩ :=
    RayPort.ext' rfl hr.symm
  rw [e] at hfree
  have hno := (freePort_iff d r).mp hfree
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  have hrx : r.value = x := by
    have h1 := r.rayRef_eq
    rw [hr] at h1
    exact Option.some.inj (h1.symm.trans hx)
  rw [← hrx]
  exact hno _ s

variable (H : SolvableForest R B N)

include H in
/-- **Two free rays at one reference of `R` are one free ray**, of one class at one port: the class
is the star's class (`eq_classOf`), the vertex is the star's vertex (#151's forest lemma), and the
position is the reference's. -/
theorem portRef_inj {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {q : Fin (freeCount d)} {q' : Fin (freeCount d')} (h : portRef d q = portRef d' q') :
    d = d' ∧ q.val = q'.val := by
  have hocc : (R (portRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  let o : R.Occurrence := ⟨(portRef d q).1, hocc⟩
  have hd : d = classOf H o :=
    eq_classOf H ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d q).val.vertex, rfl⟩
  have hd' : d' = classOf H o :=
    eq_classOf H ⟨presentedDiagramOver d'.onRaw, d'.onRaw_class, (freePortAt d' q').val.vertex,
      (congrArg Prod.fst h).symm⟩
  have e : d' = d := hd'.trans hd.symm
  subst e
  refine ⟨rfl, ?_⟩
  have hv : (freePortAt d' q).val.vertex = (freePortAt d' q').val.vertex :=
    onRaw_vertex_injective H.acyclic _ (congrArg Prod.fst h)
  have hport : freePortAt d' q = freePortAt d' q' :=
    Subtype.ext (RayPort.ext' hv (congrArg Prod.snd h))
  have := congrArg (presentedDiagramOver d'.onRaw).freePortOrder.backward hport
  rw [(presentedDiagramOver d'.onRaw).freePortOrder.leftInv,
    (presentedDiagramOver d'.onRaw).freePortOrder.leftInv] at this
  rw [this]

/-- **Every ray of `R` with no partner is a free ray of its star's class.** -/
theorem exists_portRef {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) :
    ∃ q : Fin (freeCount (classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)),
      portRef (classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩) q = a := by
  let o : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩
  let d := classOf H o
  let v := vertexOf H o
  obtain ⟨r, hri, hrv⟩ := RawConstellation.exists_ray_of_rayRef hx
  have hv : d.onRaw.presentation.map.vertex v = a.1 := vertexOf_spec H o
  let r' : IndexedRay R (d.onRaw.presentation.map.vertex v) := r.castOcc hv.symm
  have hfree : FreePort (presentedDiagramOver d.onRaw) ⟨v, r'.index.val⟩ := by
    refine (freePort_iff d r').mpr fun j s hd => ?_
    exact hno (j, s.index.val) s.value s.rayRef_eq (hrv ▸ hd)
  refine ⟨(presentedDiagramOver d.onRaw).freePortOrder.backward ⟨_, hfree⟩, ?_⟩
  unfold portRef freePortAt
  rw [(presentedDiagramOver d.onRaw).freePortOrder.rightInv]
  exact Prod.ext hv hri

include H in
/-- **Every ray of `R` with no partner is a free ray of any class at its star.** -/
theorem exists_portRef_of_hasVertexAt {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x) (hd : d.HasVertexAt a.1)
    (hno : ∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) :
    ∃ q : Fin (freeCount d), portRef d q = a := by
  have e := eq_classOf H (o := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩) hd
  subst e
  exact exists_portRef H hx hno

end Ports

/-! ## The principal solution solves the links and factors every solution -/

section Principal

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The solution of a class solves the links of its stars**: a ray at a vertex, linked to a ray
of a star, is joined by an edge to a vertex at that star (saturation, and at most one partner), and
the solution, reified, makes their colour-erased terms one. -/
theorem vertexSubst_solves (hone : R.AtMostOnePartner B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount} {p j p' : Nat} {x y : Term σ}
    (hx : R.rayRef (d.onRaw.presentation.map.vertex v) p = some x) (hy : R.rayRef j p' = some y)
    (hd : Dual B x y) :
    ∃ w : Fin d.onRaw.presentation.graph.vertexCount, d.onRaw.presentation.map.vertex w = j ∧
      Term.subst (vertexSubst hMGU d v) (Term.underlying x) =
        Term.subst (vertexSubst hMGU d w) (Term.underlying y) := by
  obtain ⟨-, hsat⟩ := onRaw_facts d
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hsi, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  obtain ⟨w', q, hdq, he⟩ :=
    d.onRaw.exists_edge_of_portIncident (solutionOf hMGU d).solves r
      (d.onRaw.portIncident_of_dual hsat r s hd)
  have hdq' : Dual B r.value q.value := hdq.elim id Dual.symm
  obtain ⟨hj, hidx⟩ := hone r s q hd hdq'
  refine ⟨w', hj.symm, ?_⟩
  subst hj
  have hqs : q.value = s.value := by
    have h1 := q.rayRef_eq
    have h2 := s.rayRef_eq
    rw [hidx] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have f := (SourceDualDescent.toSource_subst_fromTerm (ScopeCode.forFin _) _ _ _).symm.trans
    ((congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) he).trans
      (SourceDualDescent.toSource_subst_fromTerm (ScopeCode.forFin _) _ _ _))
  rw [hqs] at f
  exact f

/-- Forgetting the scope of a term placed at one scope gives the term back. -/
theorem forget_fromTerm {V : Type} (w : V) (t : Term σ) :
    ScopedTerm.forget (ScopedTerm.fromTerm w t) = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget (ScopedTerm.fromTerm w (args i))) =
        Term.app head args
      exact congrArg (Term.app head) (funext ih)

/-- Decoding the reified variables, then substituting, is substituting in the scoped term and
forgetting the scopes. -/
theorem subst_toSource_forFin {n : Nat} (hn : 0 < n) (μ : Fin n → Nat → ScopedTerm σ (Fin n)) :
    ∀ s : ScopedTerm σ (Fin n),
      Term.subst (fun k => ScopedTerm.forget (μ (ScopeCode.forFinDecode n hn k).1
          (ScopeCode.forFinDecode n hn k).2)) (s.toSource (ScopeCode.forFin n)) =
        ScopedTerm.forget (ScopedTerm.subst μ s)
  | .var w y => by
      show ScopedTerm.forget (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w y)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w y)).2) = _
      rw [ScopeCode.forFinDecode_encode]
      rfl
  | .app head args => by
      change Term.app head (fun i => Term.subst _ ((args i).toSource (ScopeCode.forFin n))) =
        Term.app head (fun i => ScopedTerm.forget (ScopedTerm.subst μ (args i)))
      exact congrArg (Term.app head) (funext fun i => subst_toSource_forFin hn μ (args i))

/-- **The principal solution factors every solution**: if a family `κ` of star substitutions solves
the links of `R`, then on the stars of a class it is a substitution `τ` of the class's solution,
read at their vertices. -/
theorem exists_factor (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {κ : Nat → Nat → Term σ} (hκ : R.LinksSolvedBySubstitutions B κ) :
    ∃ τ : Nat → Term σ, ∀ (v : Fin d.onRaw.presentation.graph.vertexCount) (x : Nat),
      Term.subst τ (vertexSubst hMGU d v x) = κ (d.onRaw.presentation.map.vertex v) x := by
  let δ' := presentedDiagramOver d.onRaw
  have hn : 0 < δ'.graph.vertexCount := δ'.diagram.connected.1
  let w₀ : Fin δ'.graph.vertexCount := ⟨0, hn⟩
  let η : Fin δ'.graph.vertexCount → Nat → ScopedTerm σ (Fin δ'.graph.vertexCount) :=
    fun w x => ScopedTerm.fromTerm w₀ (κ (δ'.diagram.presentation.map.vertex w) x)
  have hη : ∀ e, ScopedEquation.Satisfied η (δ'.underlyingEquation e) := by
    intro e
    change ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.source e) _) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.target e) _)
    rw [ScopedTerm.subst_fromTerm_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w)),
      ScopedTerm.subst_fromTerm_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w))]
    congr 1
    rw [← δ'.diagram.presentation.map.preservesSource e,
      ← δ'.diagram.presentation.map.preservesTarget e]
    exact hκ _ _ (δ'.diagram.presentation.map.edge e).dual
  obtain ⟨μ, hμ⟩ := (solutionOf hMGU d).principal η hη
  refine ⟨fun k => ScopedTerm.forget (μ (ScopeCode.forFinDecode _ hn k).1
    (ScopeCode.forFinDecode _ hn k).2), fun v x => ?_⟩
  unfold vertexSubst
  rw [subst_toSource_forFin hn μ, ← hμ v x]
  exact forget_fromTerm _ _

end Principal

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
