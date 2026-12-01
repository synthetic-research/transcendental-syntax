import Experiments.CaseTyped.JointRelations
import Experiments.CaseTyped.CopyLawExecutions

/-!
# R_c⁺: the copy and discard laws (D-4)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is D-4 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "D4: DT, with VDT": "D-4: copy ⟺ fibres with at most one element;
discard ⟺ exhaustive"). It proves the target `copyLaw` of `CaseTyped.Targets` (`copyLaw_holds`)
for every execution of each cut, as the review of #486 asks: "For D4 next prove the
relation/observation statements for every IsExecution, preserving output correlations and
pads/renaming; do not infer equivalence from the one-class-per-key fact". The plan's §5 gives
`CopyLaw` D-4 and D-5; D-5 is not here.

**What it proves.**
- *Output stars under a principal solution* (`LinkDiagram.solutionAt`, `outputRay_eq`,
  `solves_solutionAt`, `exists_eq_subst_solutionAt`; the free ports, `LinkDiagram.mem_freePorts`,
  `freePortAt`; `SiteChain.mem_freePorts_iff`, `solves_of_joins`, `eq_of_solves`): an output star's
  rays are its free ports' rays under the principal solution, read unscoped and frozen at the cut,
  and every solution of the diagram's equations is an instance of the principal one.
- *Every execution of the one-cut composites* `δ_B ∘ f` and `ε_B ∘ f` (CLE's `oneCutUnion` with
  the hub `hubStar outs`, `outs` being `[(3, [l]), (3, [r])]` or `[]`): a correct saturated diagram
  is a star `k` of `f`, the wire and the hub (`oneCut_line`); under every principal solution the
  star's variables are renamed (`oneCut_renaming`: the identity on the star, with the wire and the
  hub taking its output payload, is a solution, so an instance of the principal one), nothing is
  frozen, and the output star is `[+i(π_k), −o(t_k) for o in outs]` with the star's pads, renamed
  (`oneCut_outputRay`, `oneCut_starShape`). Its joint tuples are the star's with the output copied
  to every output (`oneCut_starJointRel_iff`: (⇒) by the sorted grounding of the principal
  solution, (⇐) by principality). So every execution, under every representative and principal
  solution that `IsExecution` admits, up to `Variant`, has the joint shape, well-shaped splits and
  a star, and its joint relation is DT's `Δ(R_f(c))` (`oneCut_execution`). Its splits are
  well-shaped because two of its stars whose guards unify have a common closed instance, which
  both classes realise through their stars of `f`, whose guards then unify, so that the stars of
  `f` (`arrow_guards_apart`), and the classes (CLE's `isoRel_of_slot_zero`), are one.
- *Every execution of `(f ⅋ f) ∘ δ_A`* (CLE's `copyCutUnion`, the site chain
  `f — K — δ_A — K — f`): a correct saturated diagram has one star `k` of `f` in both copies
  (`copyCut_line`, by CLE's `copyCut_same_star`); under every principal solution both copies'
  variables are renamed, by one substitution (`copyCut_renaming`), nothing is frozen, and the
  output star is `[+i(π_k), −(3, [l])(t_k), −(3, [r])(t̃_k)]` with both copies' pads, `t̃_k` the
  second copy's renaming of `t_k` (`copyCut_outputRay`, `copyCut_starShape`). Its joint tuples are
  the pairs of tuples of the star with one input value, the two outputs instantiated independently
  (`copyCut_starJointRel_iff`). So every execution has the joint shape, well-shaped splits and a
  star, and its joint relation is DT's `R_f(c)²`, `{(x, y, y') : (x, y), (x, y') ∈ R_f}`
  (`copyCut_execution`), such a pair coming from one star of `f` (`eq_of_starJointRel_input`), so
  from one class. Here the diagonal of star indices, one `k` in both copies, stays apart from the
  diagonal of values: the relation is `R_f ×_A R_f`, not `Δ(R_f)`.
- *The copy law* (`copy_law`): every execution of `δ_B ∘ f` is `≃_c` to every execution of
  `(f ⅋ f) ∘ δ_A`, at `{(0, []) : A, (3, [l]) : B, (3, [r]) : B}`, iff `R_f` is functional. (⇐)
  by D1-d's RIT (`equivC_of_jointRel`), the two joint relations being equal when `R_f` is
  functional; (⇒) by D1-d's probes (`jointRel_of_equivC`): for `(x, y), (x, y') ∈ R_f`, the tuple
  `(x, y, y')` is in the second execution's relation, so in the first's, so `y = y'`. The
  executions exist and lie in the universe (CLE's `oneCut_executions`, `copyCut_executions`).
- *The discard law* (`discard_law`): every execution of `ε_B ∘ f` is `≃_c` to `ε_A` at
  `{(0, []) : A}` iff `f` is exhaustive at its input. With no output, the execution's joint
  relation is the domain of `R_f` (`oneCut_execution` at `outs = []`) and `ε_A`'s is `V_A`
  (`discardStar_jointRel_iff`); (⇐) by RIT, (⇒) by the single-site probe `[−i(c)]` at a value `c`
  (the joint probe with no output), which `ε_A` passes, so an execution does, so `c` is covered
  (`exhaustiveAt_iff_arrowRel`).
- *`copyLaw`* at the generated types (`copyLaw_holds`, through `SortOracle.gen`).

**Source contract.**
- DT's final report: §0, ll. 54–62 (the composites, the criterion, and the correction of
  "singleton" to "at most one"); §1.8, ll. 268–300 (the composites, ll. 275–280; the relations,
  l. 282, "R_{δ∘f}(c) = Δ(R_f(c)) and R_{(f⅋f)∘δ}(c) = R_f(c)²"; the law by D1-d and D1-b,
  ll. 284–286); §1.9, ll. 307–318 (the discard law: "An uncovered closed c separates ε∘f from
  ε_A"); §1.10, ll. 320–328 (D4).
- VDT's final report, claim 4, ll. 184–211: in the `⅋` cut "the saturated diagrams are the K²
  pairs (k, l), correct iff π_k and π_l unify, that is, iff k = l"; the criterion "δ∘f ≃_c
  (f⅋f)∘δ iff Δ(R_f(c)) = R_f(c)² for every c, iff |R_f(c)| ≤ 1"; and discard.
- The DT/GC record 7236434619 §1 (the copy and discard laws, up to `≃_c`), and the VDT record
  7238091634 (the copy law up to `≃_c`, not on the nose).
- The plan, §3, D-4; the reviews of #486 and of #488 (issuecomment-7316707339: "The discard branch
  needs its own single-site observation argument").

**What is not claimed.**
- D-5: the `×` form (`Diag_B ∘ f` and `(f × f) ∘ Diag_A`), VDT's literal form (on the nose,
  pad-free) and DT's counterexample P. Nor DT's counting form of the criterion (every fresh
  variable of a one-value sort, l. 286), or D4's four-way equivalence and K3 analogue (§1.10).
- D-3, Lemma A for the composites (H's T3), as a statement: the composites' admissibility is not
  proved. What RIT and the probes need of the executions (the joint shape, typing, well-shaped
  splits, a star, the universe) is proved directly, by `oneCut_execution`, `copyCut_execution`
  and CLE's `copyLawExecutions`.
- `dEqualsDc`, `⅋`-stages, D1-a, D1-d and D1-e at a formula's leaves, the composition of
  executions in general, and IC7. The empty candidate is excluded by hypothesis, as in the target.

**Choices made here.**
- *The relations are read on the executions*, for every representative and principal solution
  that `IsExecution` admits, through `Variant`, not on a chosen execution.
- *Joint relations on lists of output sites* (`CaseTyped.JointRelations`): `os` is
  `[(3, [l]), (3, [r])]` for both copy executions and `[]` for the discard, so D1-d serves both
  laws, the discard's single-site observation being the joint probe with no output.
- *Renamings from principality*: the principal solution is shown to rename `f`'s variables by
  exhibiting the solution that is the identity on `f`'s stars (`oneCut_renaming`,
  `copyCut_renaming`), rather than by analysing a unifier.
- *Sorted grounding* (F1's `SortOracle.sortedGrounding`) moves closed sorted instances between an
  output star's context and its star of `f`'s (`SortOracle.subst_sortedGrounding_of_isValue`).

**Choice.** The free-port and solution lemmas that mention no output ray, the one-cut port, line,
solution, free-port and renaming lemmas, `eq_of_starJointRel_input` and the discard's shape and
relation use no choice. Gate 0's `LinkDiagram.outputStar` uses `Classical.choice`, through
`outputRay`, so every statement about output rays or stars does: `LinkDiagram.outputRay_eq`,
`freePortAt` and its lemmas, `freezeRay_of_plain`, `freezeRay_siteRay`, and `oneCut_outputRay`
and the one-cut lemmas after it. CLE's `copyCutUnion` lemmas use it, through
`SiteRelocation.relocate` (`copyCut_first_input`, `copyCutChain`), so every copy-cut lemma here
does. `StarShape.evenProfiles` (`Classical.choose`) enters the executions' splits, and D1-d's RIT
and probes use choice (`CaseTyped.JointRelations`); so `oneCut_execution`, `copyCut_execution`,
`discard_law`, `copy_law` and `copyLaw_holds` use it.

**Ledger** (plan §4). Scope: base. Generated here: `copyLaw_holds`, `copy_law` and `discard_law`
(G1.D4, given S0.*, S1.syntax, S1.wire, L.hMGU). Support: the output stars and free ports
(S0.exec, S0.psh), the executions star by star (S0.exec, S0.sequent, S0.pres),
`eq_of_starJointRel_input` and `splitsWellShaped_discardStar` (S0.H3c), and the discard's shape
and relation (S1.syntax). Supplied here: nothing.

**Imports.** `CaseTyped.JointRelations` (D1-d: the shape, the joint relation, `equivC_of_jointRel`
and `jointRel_of_equivC`; through it `CaseTyped.ArrowRelations`, for `jointRel_singleton_iff`'s
`ArrowRel`, `isValue_of_arrowRel` and `exhaustiveAt_iff_arrowRel`) and
`CaseTyped.CopyLawExecutions` (CLE: the cut unions as site chains, `oneCutChain` and
`copyCutChain`, their sorting, keys and choices, `copyCut_same_star`, `oneCut_executions` and
`copyCut_executions`; through it `CaseTyped.ChainExecutions`, the site-chain theory, and
`CaseTyped.Targets`). The plan's §5 has `CopyLaw` import `Execution`, `Probes` and
`RelationalInvariance`: `Probes` is #488's `ArrowRelations`, and the other two come through these
imports. Through both, `CaseTyped.ArrowPlacement` gives the arrows' shape (`arrowShape_of_rcShaped`,
`arrow_rays`, `arrow_input_exists`, `arrow_output_exists`, `arrow_ray_unique`), one set of proofs
since the layering follow-up after D4, and `CaseTyped.Constellations` gives `inT_of_rayTyped`, which
this module's uses of `arrow_payload_inT`, its instance at the arrows' location, now take.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Output stars under a principal solution -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **The image of a vertex's variable under a principal solution, read unscoped** (support;
ledger S0.exec): the solution's term, its variables reified by `ScopeCode.forFin`. -/
noncomputable def solutionAt (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (v : Fin δ.graph.vertexCount) (y : Nat) : Term signature :=
  (u.substitution v y).toSource (ScopeCode.forFin δ.graph.vertexCount)

/-- **An output ray is its port's ray under the solution, frozen** (support; ledger S0.exec). -/
theorem outputRay_eq (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (q : δ.Port) :
    δ.outputRay u Lcut q = LocalisedStellar.freezeRay Lcut
      (Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2)) := by
  unfold outputRay solutionAt
  rw [SourceDualDescent.toSource_subst_fromTerm]

/-- **The principal solution, read unscoped, solves the diagram's equations** (support; ledger
S0.exec). -/
theorem solves_solutionAt (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    δ.Solves (δ.solutionAt u) := by
  intro e
  have h := congrArg (ScopedTerm.toSource (ScopeCode.forFin δ.graph.vertexCount)) (u.solves e)
  change ScopedTerm.toSource _ (ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)) =
    ScopedTerm.toSource _ (ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)) at h
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm] at h
  exact h

/-- **Every solution of the diagram's equations is an instance of the principal one** (support;
ledger S0.exec): `principal_unscoped`, vertex by vertex. -/
theorem exists_eq_subst_solutionAt (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hξ : δ.Solves ξ) :
    ∃ μ : Nat → Term signature, ∀ v y, ξ v y = Term.subst μ (δ.solutionAt u v y) := by
  have hn : 0 < δ.graph.vertexCount := δ.connected.1
  let code := ScopeCode.forFin δ.graph.vertexCount
  let ρ : Nat → Term signature := fun k =>
    ξ (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2
  have hρ : ∀ v y, ρ (code.encode v y) = ξ v y := fun v y => by
    show ξ (ScopeCode.forFinDecode _ hn (code.encode v y)).1
      (ScopeCode.forFinDecode _ hn (code.encode v y)).2 = ξ v y
    rw [ScopeCode.forFinDecode_encode]
  obtain ⟨-, hprin⟩ := principal_unscoped hn u
  obtain ⟨μ, hμ⟩ := hprin ρ fun e => by
    show Term.subst ρ ((ScopedTerm.fromTerm _ _).toSource code) =
      Term.subst ρ ((ScopedTerm.fromTerm _ _).toSource code)
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, Term.subst_rename,
      Term.subst_rename]
    simp only [hρ]
    exact hξ e
  refine ⟨μ, fun v y => ?_⟩
  rw [← hρ v y, hμ, unscopedSubst_encode]
  rfl

/-- **`portUsedB` decides `PortUsed`** (support; ledger S0.psh). -/
theorem portUsedB_eq_true {v : Fin δ.graph.vertexCount} {p : Nat} :
    δ.portUsedB v p = true ↔ δ.PortUsed v p := by
  unfold portUsedB PortUsed
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, -, he⟩
    rcases Bool.or_eq_true_iff.mp he with h | h
    · exact ⟨e, true, beq_iff_eq.mp h⟩
    · exact ⟨e, false, beq_iff_eq.mp h⟩
  · rintro ⟨e, b, he⟩
    refine ⟨e, List.mem_ofFn.mpr ⟨e, rfl⟩, ?_⟩
    cases b
    · exact Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr he))
    · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr he))

/-- **The free ports are the ports that end no edge** (support; ledger S0.exec). -/
theorem mem_freePorts {q : δ.Port} : q ∈ δ.freePorts ↔ ¬ δ.PortUsed q.1 q.2.val := by
  constructor
  · exact δ.not_portUsed_of_mem_freePorts
  · intro h
    unfold freePorts
    refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨q.1, rfl⟩, List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨q.2, rfl⟩, ?_⟩⟩
    cases hb : δ.portUsedB q.1 q.2.val with
    | true => exact absurd (δ.portUsedB_eq_true.mp hb) h
    | false => rfl

/-- **The free ports are listed once each** (support; ledger S0.exec). -/
theorem nodup_freePorts : δ.freePorts.Nodup := by
  unfold freePorts List.Nodup
  rw [List.pairwise_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hl
    refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun a b ha hb hab heq => ?_)
    rw [List.getElem_ofFn, List.getElem_ofFn] at heq
    have h2 := congrArg (fun x : δ.Port => x.2.val) heq
    simp only at h2
    omega
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab x hx y hy heq => ?_
    rw [List.getElem_ofFn] at hx
    rw [List.getElem_ofFn] at hy
    obtain ⟨hx, -⟩ := List.mem_filter.mp hx
    obtain ⟨hy, -⟩ := List.mem_filter.mp hy
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨p', rfl⟩ := List.mem_ofFn.mp hy
    have h1 := congrArg (fun x : δ.Port => x.1.val) heq
    simp only at h1
    omega

/-- **The port of the `j`-th ray of an output star** (support; ledger S0.exec). -/
def freePortAt (u : ScopedEquation.PrincipalFamilySolution δ.equation) (Lcut : StableSite → Prop)
    (j : Fin (δ.outputStar u Lcut).1) : δ.Port :=
  δ.freePorts[j.val]'(by
    have h := j.isLt
    simp only [outputStar, listStar, List.length_map] at h
    exact h)

/-- **The `j`-th ray of an output star is its port's output ray** (support; ledger S0.exec). -/
theorem outputStar_apply (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (j : Fin (δ.outputStar u Lcut).1) :
    (δ.outputStar u Lcut).2 j = δ.outputRay u Lcut (δ.freePortAt u Lcut j) := by
  show (δ.freePorts.map (δ.outputRay u Lcut))[j.val]'_ = _
  rw [List.getElem_map]
  rfl

theorem freePortAt_mem (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (j : Fin (δ.outputStar u Lcut).1) :
    δ.freePortAt u Lcut j ∈ δ.freePorts :=
  List.getElem_mem _

/-- **Every free port is the port of a ray of the output star** (support; ledger S0.exec). -/
theorem exists_freePortAt (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    ∃ j, δ.freePortAt u Lcut j = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hq
  have ha' : a < (δ.outputStar u Lcut).1 := by
    simp only [outputStar, listStar, List.length_map]
    exact ha
  exact ⟨⟨a, ha'⟩, rfl⟩

/-- **Two ports at one vertex and one position are one** (support; ledger S0.exec). -/
theorem port_ext {q q' : δ.Port} (h₁ : q.1 = q'.1) (h₂ : q.2.val = q'.2.val) : q = q' := by
  obtain ⟨v, p⟩ := q
  obtain ⟨v', p'⟩ := q'
  simp only at h₁ h₂
  subst h₁
  exact congrArg (Sigma.mk v) (Fin.ext h₂)

/-- **Distinct rays of an output star have distinct ports** (support; ledger S0.exec). -/
theorem freePortAt_injective (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) {j j' : Fin (δ.outputStar u Lcut).1}
    (h : δ.freePortAt u Lcut j = δ.freePortAt u Lcut j') : j = j' :=
  Fin.ext ((List.Nodup.getElem_inj δ.nodup_freePorts).mp h)

end LinkDiagram

/-! ## Freezing a ray off the cut -/

/-- **A plain ray is not frozen** (support; ledger S0.exec). -/
theorem freezeRay_of_plain {Lcut : StableSite → Prop} {x : Term signature} (h : PlainTerm x) :
    LocalisedStellar.freezeRay Lcut x = x :=
  LocalisedStellar.freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour h)

/-- **A site ray off the cut, with a plain payload, is not frozen** (support; ledger S0.exec). -/
theorem freezeRay_siteRay {Lcut : StableSite → Prop} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (hℓ : ¬ Lcut ℓ) (ht : PlainTerm t) :
    LocalisedStellar.freezeRay Lcut (LocalisedStellar.siteRay b ℓ t) =
      LocalisedStellar.siteRay b ℓ t := by
  refine LocalisedStellar.freezeRay_of_not_selected ?_
  rintro (⟨ℓ', hℓ', he⟩ | ⟨i, hi⟩)
  · exact hℓ (StableSite.colour_injective he ▸ hℓ')
  · exact PlainTerm.not_hasSelectedColour ht hi

/-! ## The free ports of a site chain -/

namespace SiteChain

variable {X : RawConstellation signature} {C : SiteChain X}

/-- **In a saturated diagram of a site chain, the used ports are the chain's ports** (support;
ledger S0.exec): every edge joins a right port to a left port (`link_cases`), and saturation uses
every port (`linkable_rPort`, `linkable_lPort`). -/
theorem portUsed_iff {δ : LinkDiagram X DualD} (hsat : δ.Saturated)
    {v : Fin δ.graph.vertexCount} {p : Nat} :
    δ.PortUsed v p ↔ (∃ t, C.RPort (δ.map.vertex v) p t) ∨ ∃ t, C.LPort (δ.map.vertex v) p t := by
  constructor
  · rintro ⟨e, b, he⟩
    obtain ⟨u, w, hsl, b', p', q', h₁, h₂, hR, hL⟩ := C.exists_joins δ e
    by_cases hb : b = b'
    · subst hb
      rw [he] at h₁
      obtain ⟨rfl, rfl⟩ := RayPort.mk.inj h₁
      exact .inl hR
    · have hb' : b = !b' := by cases b <;> cases b' <;> simp_all
      rw [hb'] at he
      rw [he] at h₂
      obtain ⟨rfl, rfl⟩ := RayPort.mk.inj h₂
      exact .inr hL
  · rintro (⟨t, hR⟩ | ⟨t, hL⟩)
    · exact hsat _ (C.linkable_rPort δ hR)
    · exact hsat _ (C.linkable_lPort δ hL)

/-- **A free port of a saturated diagram of a site chain is no chain port** (support; ledger
S0.exec). -/
theorem mem_freePorts_iff {δ : LinkDiagram X DualD} (hsat : δ.Saturated) {q : δ.Port} :
    q ∈ δ.freePorts ↔ (∀ t, ¬ C.RPort (δ.map.vertex q.1) q.2.val t) ∧
      ∀ t, ¬ C.LPort (δ.map.vertex q.1) q.2.val t := by
  rw [δ.mem_freePorts, portUsed_iff hsat]
  constructor
  · intro h
    exact ⟨fun t ht => h (.inl ⟨t, ht⟩), fun t ht => h (.inr ⟨t, ht⟩)⟩
  · rintro ⟨h₁, h₂⟩ (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact h₁ t ht
    · exact h₂ t ht

/-- **A solution slot by slot solves a diagram of a site chain** (support; ledger S0.exec): every
edge joins two facing ports (`exists_joins`). -/
theorem solves_of_joins {δ : LinkDiagram X DualD}
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    (h : ∀ e u w, C.Joins δ e u w → ∀ p t q t', C.RPort (δ.map.vertex u) p t →
      C.LPort (δ.map.vertex w) q t' → Term.subst (ξ u) t = Term.subst (ξ w) t') :
    δ.Solves ξ := by
  intro e
  obtain ⟨u, w, hJ⟩ := C.exists_joins δ e
  have hJ' := hJ
  obtain ⟨-, -, p, q, -, -, ⟨t, hR⟩, ⟨t', hL⟩⟩ := hJ'
  exact (hJ.edgeHolds_iff hR hL ξ).mpr (h e u w hJ p t q t' hR hL)

/-- **A solution of a diagram of a site chain equates facing ports** (support; ledger S0.exec). -/
theorem eq_of_solves {δ : LinkDiagram X DualD} {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    (hξ : δ.Solves ξ) {e : Fin δ.graph.edgeCount} {u w : Fin δ.graph.vertexCount}
    (hJ : C.Joins δ e u w) {p q : Nat} {t t' : Term signature}
    (hR : C.RPort (δ.map.vertex u) p t) (hL : C.LPort (δ.map.vertex w) q t') :
    Term.subst (ξ u) t = Term.subst (ξ w) t' :=
  (hJ.edgeHolds_iff hR hL ξ).mp (hξ e)

end SiteChain

/-! ## Substitutions that are renamings -/

/-- **A term that a substitution sends to a variable is a variable** (support; ledger S0.exec). -/
theorem exists_var_of_subst_eq_var {μ : Nat → Term signature} {t : Term signature} {y : Nat}
    (h : Term.subst μ t = .var y) : ∃ w, t = .var w ∧ μ w = .var y := by
  cases t with
  | var w => exact ⟨w, rfl, h⟩
  | app hd args => cases h

/-- **A substitution with a left inverse on variables is a renaming** (support; ledger S0.exec):
its image of each variable is a variable. -/
theorem plainTerm_subst_of_inv {σ μ : Nat → Term signature}
    (hinv : ∀ y, Term.subst μ (σ y) = .var y) {t : Term signature} (ht : PlainTerm t) :
    PlainTerm (Term.subst σ t) :=
  plainTerm_subst ht fun y _ => by
    obtain ⟨w, hw, -⟩ := exists_var_of_subst_eq_var (hinv y)
    rw [hw]
    exact .var w

/-- **A value is fixed by the sort projection at its sort** (support; ledger S0.pres). -/
theorem SortOracle.project_of_isValue (O : SortOracle S) (d : CaseSort S.Base → Term signature)
    {τ : CaseSort S.Base} {v : Term signature} (h : IsValue S τ v) :
    O.project d v (.sort τ) = v := by
  have e := O.project_subst d (Γ := fun _ => none) (θ := Term.var) (ζ := Term.var)
    (fun _ _ hx => by cases hx) (isValue_iff_inT_none.mp h)
  rw [Term.subst_var] at e
  exact e.symm

/-- **The sorted grounding of a substitution keeps a value it sends a term to** (support; ledger
S0.pres): for `t ∈ T_τ` under `Γ`, if `ξ t` is a value of `τ`, the sorted grounding sends `t` to
it. -/
theorem SortOracle.subst_sortedGrounding_of_isValue (O : SortOracle S) {Γ : SortCtx S}
    {ξ : Nat → Term signature} {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t)
    (hv : IsValue S τ (Term.subst ξ t)) :
    Term.subst (O.sortedGrounding Γ ξ) t = Term.subst ξ t := by
  rw [O.subst_sortedGrounding_of_inT ht, O.project_of_isValue O.dflt hv]

/-! ## The executions of the one-cut composites, star by star -/

section OneCutStars

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {outs : List StableSite}
  {hA : κ a = some A} {hf : RcShaped κ (arrowPlacement a b) f} {hne : ∃ k, (f k).isSome = true}
  {houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2}

theorem oneCutSlot_arrow (j : Nat) : oneCutSlot (4 * j) = 0 := by
  simp [oneCutSlot]

/-- **The right ports of `f`'s stars in a one-cut composite are their outputs** (support; ledger
S0.exec). -/
theorem oneCut_rPort_arrow {j p : Nat} {t : Term signature} :
    (oneCutChain hA hf hne houts).RPort (4 * j) p t ↔
      f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
  rw [oneCutChain_rPort, oneCut_rayRef_arrow, oneCutSlot_arrow]
  exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

theorem not_oneCut_lPort_arrow {j p : Nat} {t : Term signature} :
    ¬ (oneCutChain hA hf hne houts).LPort (4 * j) p t := fun h => by
  have h1 := (oneCutChain_lPort.mp h).1
  rw [oneCutSlot_arrow] at h1
  exact Nat.lt_irrefl 0 h1

theorem oneCut_rPort_wire {p : Nat} {t : Term signature} :
    (oneCutChain hA hf hne houts).RPort 2 p t ↔ p = 1 ∧ t = X := by
  rw [oneCutChain_rPort]
  constructor
  · rintro ⟨-, h⟩
    rcases oneCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨rfl, he⟩⟩ | ⟨h1, -⟩
    · exact absurd h₄ (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd h1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, oneCut_rayRef_wire_one⟩

theorem oneCut_lPort_wire {p : Nat} {t : Term signature} :
    (oneCutChain hA hf hne houts).LPort 2 p t ↔ p = 0 ∧ t = X := by
  rw [oneCutChain_lPort]
  constructor
  · rintro ⟨-, h⟩
    rcases oneCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨-, he⟩⟩ | ⟨h1, -⟩
    · exact absurd h₄ (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd h1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, oneCut_rayRef_wire_zero⟩

theorem not_oneCut_rPort_hub {p : Nat} {t : Term signature} :
    ¬ (oneCutChain hA hf hne houts).RPort 1 p t := fun h => by
  have h1 := (oneCutChain_rPort.mp h).1
  exact absurd h1 (by decide)

theorem oneCut_lPort_hub {p : Nat} {t : Term signature} :
    (oneCutChain hA hf hne houts).LPort 1 p t ↔ p = 0 ∧ t = X := by
  rw [oneCutChain_lPort]
  constructor
  · rintro ⟨-, h⟩
    rcases oneCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h2, -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨ℓ, -, he⟩⟩
    · exact absurd h₄ (by decide)
    · exact absurd h2 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, oneCut_rayRef_hub_zero⟩

/-- **The line of a saturated diagram of a one-cut composite** (support; ledger S0.exec): a star
`k` of `f`, the wire, the hub, and no other vertex. -/
theorem oneCut_line (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated) :
    ∃ (v₀ v₁ v₂ : Fin δ.graph.vertexCount) (k : Nat),
      δ.map.vertex v₀ = 4 * k ∧ (f k).isSome = true ∧ δ.map.vertex v₁ = 2 ∧
        δ.map.vertex v₂ = 1 ∧ ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ := by
  let C := oneCutChain hA hf hne houts
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hsat
  have hon := SiteChain.eq_line h₁ h₂
  have s0 : oneCutSlot (δ.map.vertex (line 0)) = 0 := h₁ 0 (show 0 < 3 by decide)
  have s1 : oneCutSlot (δ.map.vertex (line 1)) = 1 := h₁ 1 (show 1 < 3 by decide)
  have s2 : oneCutSlot (δ.map.vertex (line 2)) = 2 := h₁ 2 (show 2 < 3 by decide)
  have e0 : δ.map.vertex (line 0) % 4 = 0 ∧ (f (δ.map.vertex (line 0) / 4)).isSome = true := by
    rcases oneCut_slot_of_isSome (δ.map.vertexDefined (line 0)) with ⟨-, h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h, h'⟩
    · rw [s0] at h; cases h
    · rw [s0] at h; cases h
  have e1 : δ.map.vertex (line 1) = 2 := by
    rcases oneCut_slot_of_isSome (δ.map.vertexDefined (line 1)) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · rw [s1] at h; cases h
    · exact h
    · rw [s1] at h; cases h
  have e2 : δ.map.vertex (line 2) = 1 := by
    rcases oneCut_slot_of_isSome (δ.map.vertexDefined (line 2)) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · rw [s2] at h; cases h
    · rw [s2] at h; cases h
    · exact h
  refine ⟨line 0, line 1, line 2, δ.map.vertex (line 0) / 4, by omega, e0.2, e1, e2, fun v => ?_⟩
  have hv := hon v
  have hlt : oneCutSlot (δ.map.vertex v) < 3 := C.slot_lt _ (δ.map.vertexDefined v)
  rcases (show oneCutSlot (δ.map.vertex v) = 0 ∨ oneCutSlot (δ.map.vertex v) = 1 ∨
      oneCutSlot (δ.map.vertex v) = 2 by omega) with h | h | h
  · exact .inl (hv.trans (congrArg line h))
  · exact .inr (.inl (hv.trans (congrArg line h)))
  · exact .inr (.inr (hv.trans (congrArg line h)))

/-- **The solutions of a saturated one-cut diagram** (support; ledger S0.exec): the star's output
payload, the wire's two `X` and the hub's input `X` in one chain of equalities. -/
theorem oneCut_solves_iff (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} :
    δ.Solves ξ ↔ (∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        Term.subst (ξ v₀) t = Term.subst (ξ v₁) X) ∧
      Term.subst (ξ v₁) X = Term.subst (ξ v₂) X := by
  let C := oneCutChain hA hf hne houts
  have hs₀ : C.slot (δ.map.vertex v₀) = 0 := by
    show oneCutSlot _ = 0
    rw [hv₀, oneCutSlot_arrow]
  have hs₁ : C.slot (δ.map.vertex v₁) = 1 := by
    show oneCutSlot _ = 1
    rw [hv₁]
    rfl
  have hs₂ : C.slot (δ.map.vertex v₂) = 2 := by
    show oneCutSlot _ = 2
    rw [hv₂]
    rfl
  have hat : ∀ x i, C.slot (δ.map.vertex x) = i →
      (i = 0 → x = v₀) ∧ (i = 1 → x = v₁) ∧ (i = 2 → x = v₂) := by
    intro x i hx
    rcases hcases x with rfl | rfl | rfl
    · rw [hs₀] at hx
      subst hx
      exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hs₁] at hx
      subst hx
      exact ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
    · rw [hs₂] at hx
      subst hx
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
  have hnext : ∀ u w : Fin δ.graph.vertexCount,
      C.slot (δ.map.vertex w) = C.slot (δ.map.vertex u) + 1 →
        (u = v₀ ∧ w = v₁) ∨ (u = v₁ ∧ w = v₂) := by
    intro u w h
    have hw3 : C.slot (δ.map.vertex w) < 3 := C.slot_lt _ (δ.map.vertexDefined w)
    rcases Nat.lt_or_ge (C.slot (δ.map.vertex u)) 1 with h0 | h1
    · exact .inl ⟨(hat u 0 (by omega)).1 rfl, (hat w 1 (by omega)).2.1 rfl⟩
    · exact .inr ⟨(hat u 1 (by omega)).2.1 rfl, (hat w 2 (by omega)).2.2 rfl⟩
  constructor
  · intro hξ
    refine ⟨fun q t hq => ?_, ?_⟩
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₀)
        (by rw [hs₀]; show 0 + 1 < 3; decide)
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hnext v₀ w hJ.1
      · refine SiteChain.eq_of_solves hξ hJ (p := q) (q := 0) ?_ ?_
        · rw [hv₀]
          exact oneCut_rPort_arrow.mpr hq
        · rw [hv₁]
          exact oneCut_lPort_wire.mpr ⟨rfl, rfl⟩
      · rw [h] at hs₀
        rw [hs₀] at hs₁
        cases hs₁
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₁)
        (by rw [hs₁]; show 1 + 1 < 3; decide)
      obtain ⟨h, -⟩ | ⟨-, rfl⟩ := hnext v₁ w hJ.1
      · rw [h] at hs₁
        rw [hs₁] at hs₀
        cases hs₀
      · refine SiteChain.eq_of_solves hξ hJ (p := 1) (q := 0) ?_ ?_
        · rw [hv₁]
          exact oneCut_rPort_wire.mpr ⟨rfl, rfl⟩
        · rw [hv₂]
          exact oneCut_lPort_hub.mpr ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine SiteChain.solves_of_joins (C := C) fun e u w hJ p t q t' hR hL => ?_
    rcases hnext u w hJ.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hv₀] at hR
      rw [hv₁] at hL
      obtain ⟨-, rfl⟩ := oneCut_lPort_wire.mp hL
      exact h₁ p t (oneCut_rPort_arrow.mp hR)
    · rw [hv₁] at hR
      rw [hv₂] at hL
      obtain ⟨-, rfl⟩ := oneCut_rPort_wire.mp hR
      obtain ⟨-, rfl⟩ := oneCut_lPort_hub.mp hL
      exact h₂

/-- **The hub's outputs** (support; ledger S0.exec): `−outs[n](X)` at position `n + 1`. -/
theorem oneCut_rayRef_hub_succ {n : Nat} (hn : n < outs.length) :
    (oneCutUnion b f outs).rayRef 1 (n + 1) =
      some (LocalisedStellar.siteRay false (outs[n]'hn) X) := by
  unfold oneCutUnion
  rw [cutUnion_rayRef, ite_eq_left (show 1 % 2 = 1 by decide), hubStar, rayRef_ofList_listStar,
    ite_eq_left (show 1 / 2 = 0 by decide), List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem hn]
  rfl

/-- **A ray of the hub past its input is an output** (support; ledger S0.exec). -/
theorem oneCut_rayRef_hub_succ_cases {n : Nat} {x : Term signature}
    (h : (oneCutUnion b f outs).rayRef 1 (n + 1) = some x) :
    ∃ hn : n < outs.length, x = LocalisedStellar.siteRay false (outs[n]'hn) X := by
  unfold oneCutUnion at h
  rw [cutUnion_rayRef, ite_eq_left (show 1 % 2 = 1 by decide), hubStar, rayRef_ofList_listStar,
    ite_eq_left (show 1 / 2 = 0 by decide), List.getElem?_cons_succ, List.getElem?_map] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp hℓ
  exact ⟨hn, rfl⟩

/-- **The one-cut composite's cut sites** (support; ledger S0.exec): the two roots `(1, [])` and
`(2, [])`. -/
theorem not_cutSites_oneCut {ℓ : StableSite} (h₁ : ℓ ≠ rootSite 1) (h₂ : ℓ ≠ rootSite 2) :
    ¬ cutSites (.negAtom b) (1, []) (2, []) ℓ :=
  fun hc => hc.elim h₁ h₂

/-- **The free ports of a saturated one-cut diagram** (support; ledger S0.exec): the rays of the
star of `f` but its output, and the hub's outputs. -/
theorem oneCut_mem_freePorts (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} :
    q ∈ δ.freePorts ↔
      (q.1 = v₀ ∧ ∀ t, f.rayRef k q.2.val ≠
          some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
        (q.1 = v₂ ∧ q.2.val ≠ 0) := by
  rw [SiteChain.mem_freePorts_iff (C := oneCutChain hA hf hne houts) hsat]
  have h01 : v₀ ≠ v₁ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h02 : v₀ ≠ v₂ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h12 : v₁ ≠ v₂ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₁, hv₂] at this
    omega
  obtain ⟨v, p⟩ := q
  show ((∀ t, ¬ (oneCutChain hA hf hne houts).RPort (δ.map.vertex v) p.val t) ∧
      ∀ t, ¬ (oneCutChain hA hf hne houts).LPort (δ.map.vertex v) p.val t) ↔
    (v = v₀ ∧ ∀ t, f.rayRef k p.val ≠ some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
      (v = v₂ ∧ p.val ≠ 0)
  rcases hcases v with rfl | rfl | rfl
  · rw [hv₀]
    constructor
    · rintro ⟨hR, -⟩
      exact .inl ⟨rfl, fun t ht => hR t (oneCut_rPort_arrow.mpr ht)⟩
    · rintro (⟨-, hR⟩ | ⟨h', -⟩)
      · exact ⟨fun t ht => hR t (oneCut_rPort_arrow.mp ht), fun t ht => not_oneCut_lPort_arrow ht⟩
      · exact absurd h' h02
  · have hr := δ.rayRef_starAt v p
    rw [hv₁] at hr ⊢
    have hp : p.val = 0 ∨ p.val = 1 := by
      rcases oneCut_rayRef_cases hr with ⟨h₄, -⟩ | ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h1, -⟩
      · exact absurd h₄ (by decide)
      · exact .inl hp
      · exact .inr hp
      · exact absurd h1 (by decide)
    constructor
    · rintro ⟨hR, hL⟩
      rcases hp with hp | hp
      · exact absurd (oneCut_lPort_wire.mpr ⟨hp, rfl⟩) (hL X)
      · exact absurd (oneCut_rPort_wire.mpr ⟨hp, rfl⟩) (hR X)
    · rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact absurd h'.symm h01
      · exact absurd h' h12
  · rw [hv₂]
    constructor
    · rintro ⟨-, hL⟩
      refine .inr ⟨rfl, fun hp => hL X (oneCut_lPort_hub.mpr ⟨hp, rfl⟩)⟩
    · rintro (⟨h', -⟩ | ⟨-, hp⟩)
      · exact absurd h'.symm h02
      · exact ⟨fun t ht => not_oneCut_rPort_hub ht, fun t ht => hp (oneCut_lPort_hub.mp ht).1⟩

/-- **The principal solution renames the variables of the star of `f`** (support; ledger
S0.exec): the identity on the star, with the wire and the hub taking its output payload, is a
solution, so an instance of the principal one, whose image of each of the star's variables is
therefore a variable, which the instantiating substitution sends back. -/
theorem oneCut_renaming (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) :
    ∃ μ : Nat → Term signature, ∀ y, Term.subst μ (δ.solutionAt u v₀ y) = .var y := by
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  have h10 : v₁ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h20 : v₂ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = v₀ then Term.var else fun _ => t₀
  have hξ : δ.Solves ξ := by
    refine (oneCut_solves_iff hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mpr ⟨fun q t hq => ?_, ?_⟩
    · have ht : t = t₀ := by
        obtain rfl := arrow_ray_unique hA hf hq hq₀
        exact (LocalisedStellar.siteRay_inj (Option.some.inj (hq.symm.trans hq₀))).2.2
      subst ht
      show Term.subst (if v₀ = v₀ then Term.var else fun _ => t) t =
        Term.subst (if v₁ = v₀ then Term.var else fun _ => t) X
      rw [ite_eq_left rfl, ite_eq_right h10, Term.subst_var]
      rfl
    · show Term.subst (if v₁ = v₀ then Term.var else fun _ => t₀) X =
        Term.subst (if v₂ = v₀ then Term.var else fun _ => t₀) X
      rw [ite_eq_right h10, ite_eq_right h20]
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
  refine ⟨μ, fun y => ?_⟩
  have h := hμ v₀ y
  have e : ξ v₀ y = .var y := by
    show (if v₀ = v₀ then Term.var else fun _ => t₀) y = .var y
    rw [ite_eq_left rfl]
  rw [e] at h
  exact h.symm

/-- **The rays of an output star of a one-cut diagram** (support; ledger S0.exec): at the star of
`f`, its input ray and its pads, renamed by the solution; at the hub, its outputs, carrying the
image of `X`. Nothing is frozen. -/
theorem oneCut_outputRay (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    (q.1 = v₀ ∧ ∃ r, f.rayRef k q.2.val = some r ∧
      ((∃ π, r = LocalisedStellar.siteRay true (rootSite 0) π ∧
          δ.outputRay u (cutSites (.negAtom b) (1, []) (2, [])) q =
            LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) π)) ∨
        (PlainTerm r ∧ PlainTerm (Term.subst (δ.solutionAt u v₀) r) ∧
          δ.outputRay u (cutSites (.negAtom b) (1, []) (2, [])) q =
            Term.subst (δ.solutionAt u v₀) r))) ∨
    (q.1 = v₂ ∧ ∃ (n : Nat) (hn : n < outs.length), q.2.val = n + 1 ∧
      δ.outputRay u (cutSites (.negAtom b) (1, []) (2, [])) q =
        LocalisedStellar.siteRay false (outs[n]'hn) (Term.subst (δ.solutionAt u v₂) X)) := by
  obtain ⟨μ, hμ⟩ := oneCut_renaming hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  have hsol := (oneCut_solves_iff hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mp
    (δ.solves_solutionAt u)
  have hhub : Term.subst (δ.solutionAt u v₂) X = Term.subst (δ.solutionAt u v₀) t₀ :=
    ((hsol.1 q₀ t₀ hq₀).trans hsol.2).symm
  have hplain₀ : ∀ {r : Term signature}, PlainTerm r →
      PlainTerm (Term.subst (δ.solutionAt u v₀) r) :=
    fun hr => plainTerm_subst_of_inv hμ hr
  obtain ⟨v, p⟩ := q
  have hr := δ.rayRef_starAt v p
  rcases (oneCut_mem_freePorts hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mp hq with
    ⟨rfl, hnot⟩ | ⟨rfl, hp0⟩
  · rw [hv₀, oneCut_rayRef_arrow] at hr
    refine .inl ⟨rfl, _, hr, ?_⟩
    rw [LinkDiagram.outputRay_eq]
    rcases arrow_rays hA hf hr with ⟨π, he, hπ⟩ | ⟨t, he, -⟩ | hpl
    · refine .inl ⟨π, he, ?_⟩
      show LocalisedStellar.freezeRay _ (Term.subst _ ((δ.starAt _).2 p)) = _
      rw [he, LocalisedStellar.subst_siteRay]
      exact freezeRay_siteRay (not_cutSites_oneCut (by decide) (by decide)) (hplain₀ hπ)
    · exact absurd (he ▸ hr) (hnot t)
    · refine .inr ⟨hpl, hplain₀ hpl, ?_⟩
      exact freezeRay_of_plain (hplain₀ hpl)
  · rw [hv₂] at hr
    obtain ⟨n, hpn⟩ : ∃ n, p.val = n + 1 := ⟨p.val - 1, by have : p.val ≠ 0 := hp0; omega⟩
    rw [hpn] at hr
    obtain ⟨hn, he⟩ := oneCut_rayRef_hub_succ_cases hr
    have hℓ := List.getElem_mem hn
    refine .inr ⟨rfl, n, hn, hpn, ?_⟩
    rw [LinkDiagram.outputRay_eq]
    show LocalisedStellar.freezeRay _ (Term.subst _ ((δ.starAt _).2 p)) = _
    rw [he, LocalisedStellar.subst_siteRay]
    refine freezeRay_siteRay (not_cutSites_oneCut (houts _ hℓ).2.1 (houts _ hℓ).2.2) ?_
    rw [hhub]
    exact hplain₀ (plainTerm_of_typed_rayRef hf.typed hq₀)

/-- **The hub's input carries the output payload of the star of `f`** (support; ledger S0.exec),
under the principal solution. -/
theorem oneCut_hub_eq (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q₀ : Nat} {t₀ : Term signature}
    (hq₀ : f.rayRef k q₀ = some (LocalisedStellar.siteRay false (rootSite 1) t₀)) :
    Term.subst (δ.solutionAt u v₂) X = Term.subst (δ.solutionAt u v₀) t₀ := by
  have hsol := (oneCut_solves_iff hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mp
    (δ.solves_solutionAt u)
  exact ((hsol.1 q₀ t₀ hq₀).trans hsol.2).symm

/-- **The site rays of a one-cut output star** (support; ledger S0.exec): the input ray of the
star of `f`, renamed, and the hub's outputs, carrying the image of `X`. -/
theorem oneCut_outputStar_siteRay (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {j : Fin (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).1} {c : Bool}
    {ℓ : StableSite} {w : Term signature}
    (hj : (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j =
      LocalisedStellar.siteRay c ℓ w) :
    (c = true ∧ ℓ = rootSite 0 ∧ ∃ p π, f.rayRef k p =
        some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        w = Term.subst (δ.solutionAt u v₀) π) ∨
      (c = false ∧ ℓ ∈ outs ∧ w = Term.subst (δ.solutionAt u v₂) X) := by
  rw [LinkDiagram.outputStar_apply] at hj
  rcases oneCut_outputRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases
      (δ.freePortAt_mem u _ j) with
    ⟨-, r, hr, ⟨π, rfl, he⟩ | ⟨-, hpl, he⟩⟩ | ⟨-, n, hn, -, he⟩
  · rw [he] at hj
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hj
    exact .inl ⟨rfl, rfl, _, π, hr, rfl⟩
  · rw [he] at hj
    rw [hj] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hj
    exact .inr ⟨rfl, List.getElem_mem hn, rfl⟩

/-- **The output star holds the star of `f`'s input ray, renamed** (support; ledger S0.exec). -/
theorem oneCut_outputStar_input (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {p : Nat} {π : Term signature}
    (hp : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) :
    ∃ j, (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j =
      LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) π) := by
  have hr : (oneCutUnion b f outs).rayRef (δ.map.vertex v₀) p =
      some (LocalisedStellar.siteRay true (rootSite 0) π) := by
    rw [hv₀, oneCut_rayRef_arrow]
    exact hp
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v₀)).symm] at hr
  obtain ⟨i, hi, rfl⟩ := exists_of_starRayAt hr
  have hq : (⟨v₀, i⟩ : δ.Port) ∈ δ.freePorts := by
    refine (oneCut_mem_freePorts hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mpr
      (.inl ⟨rfl, fun t ht => ?_⟩)
    rw [hp] at ht
    exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).1 (by decide)
  obtain ⟨j, hj⟩ := δ.exists_freePortAt u (cutSites (.negAtom b) (1, []) (2, [])) hq
  refine ⟨j, ?_⟩
  rw [LinkDiagram.outputStar_apply, hj]
  rcases oneCut_outputRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases hq with
    ⟨-, r, hr', ⟨π', rfl, he⟩ | ⟨hpl, -, -⟩⟩ | ⟨h', -⟩
  · rw [he]
    rw [hp] at hr'
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rfl
  · rw [hp] at hr'
    rw [← Option.some.inj hr'] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₀, hv₂] at this
    omega

/-- **The output star holds each hub output, carrying the image of `X`** (support; ledger
S0.exec). -/
theorem oneCut_outputStar_output (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {n : Nat} (hn : n < outs.length) :
    ∃ j, (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j =
      LocalisedStellar.siteRay false (outs[n]'hn) (Term.subst (δ.solutionAt u v₂) X) := by
  have hr : (oneCutUnion b f outs).rayRef (δ.map.vertex v₂) (n + 1) =
      some (LocalisedStellar.siteRay false (outs[n]'hn) X) := by
    rw [hv₂]
    exact oneCut_rayRef_hub_succ hn
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v₂)).symm] at hr
  obtain ⟨i, hi, hiv⟩ := exists_of_starRayAt hr
  have hq : (⟨v₂, i⟩ : δ.Port) ∈ δ.freePorts :=
    (oneCut_mem_freePorts hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mpr
      (.inr ⟨rfl, by show i.val ≠ 0; omega⟩)
  obtain ⟨j, hj⟩ := δ.exists_freePortAt u (cutSites (.negAtom b) (1, []) (2, [])) hq
  refine ⟨j, ?_⟩
  rw [LinkDiagram.outputStar_apply, hj]
  rcases oneCut_outputRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases hq with
    ⟨h', -⟩ | ⟨-, n', hn', hin', he⟩
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₀, hv₂] at this
    omega
  · have hnn : n' = n := by
      have : i.val = n' + 1 := hin'
      omega
    subst hnn
    exact he

/-- **One ray of each signed site in a one-cut output star** (support; ledger S0.exec), when the
hub's outputs are distinct sites. -/
theorem oneCut_outputStar_uniq (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) (hnd : outs.Nodup)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {j j' : Fin (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).1} {c : Bool}
    {ℓ : StableSite} {w w' : Term signature}
    (hj : (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j =
      LocalisedStellar.siteRay c ℓ w)
    (hj' : (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j' =
      LocalisedStellar.siteRay c ℓ w') : j = j' := by
  refine δ.freePortAt_injective u _ ?_
  rw [LinkDiagram.outputStar_apply] at hj hj'
  have hv₀₂ : v₀ ≠ v₂ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  rcases oneCut_outputRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases
      (δ.freePortAt_mem u _ j) with
    ⟨h₁, r, hr, ⟨π, rfl, he⟩ | ⟨-, hpl, he⟩⟩ | ⟨h₁, n, hn, hpn, he⟩ <;>
    rcases oneCut_outputRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases
        (δ.freePortAt_mem u _ j') with
      ⟨h₁', r', hr', ⟨π', rfl, he'⟩ | ⟨-, hpl', he'⟩⟩ | ⟨h₁', n', hn', hpn', he'⟩
  · exact δ.port_ext (h₁.trans h₁'.symm) (arrow_ray_unique hA hf hr hr')
  · rw [he'] at hj'
    rw [hj'] at hpl'
    exact absurd hpl' LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    rw [he'] at hj'
    obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj hj
    exact absurd (LocalisedStellar.siteRay_inj hj').1 (by decide)
  · rw [he] at hj
    rw [hj] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    rw [hj] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    rw [hj] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    rw [he'] at hj'
    exact absurd
      ((LocalisedStellar.siteRay_inj hj).1.trans (LocalisedStellar.siteRay_inj hj').1.symm)
      (by decide)
  · rw [he'] at hj'
    rw [hj'] at hpl'
    exact absurd hpl' LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    rw [he'] at hj'
    have hℓ := (LocalisedStellar.siteRay_inj hj).2.1
    have hℓ' := (LocalisedStellar.siteRay_inj hj').2.1
    have hnn : n = n' := (List.Nodup.getElem_inj hnd).mp (hℓ.trans hℓ'.symm)
    exact δ.port_ext (h₁.trans h₁'.symm) (by rw [hpn, hpn', hnn])

/-- **A one-cut output star has the shape with the hub's outputs** (support; ledger S0.sequent):
the input ray of the star of `f` and the hub's outputs, once each, and pads. -/
theorem oneCut_starShape (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) (hnd : outs.Nodup)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) outs (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) := by
  obtain ⟨v₀, v₁, v₂, k, hv₀, hk, hv₁, hv₂, hcases⟩ := oneCut_line hA hf hne houts hsat
  refine ⟨fun {j c ℓ w} hj => ?_, ?_, fun o ho => ?_, fun hj hj' =>
    oneCut_outputStar_uniq hA hf hne houts hnd hsat u hv₀ hk hv₁ hv₂ hcases hj hj'⟩
  · rcases oneCut_outputStar_siteRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases hj with
      ⟨hc, hℓ, -⟩ | ⟨hc, hℓ, -⟩
    · exact .inl ⟨hc, hℓ⟩
    · exact .inr ⟨hc, hℓ⟩
  · obtain ⟨p, π, hp⟩ := arrow_input_exists hA hf hk
    obtain ⟨j, hj⟩ := oneCut_outputStar_input hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases hp
    exact ⟨j, _, hj⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp ho
    obtain ⟨j, hj⟩ := oneCut_outputStar_output hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases hn
    exact ⟨j, _, hj⟩

/-- **The joint tuples of a one-cut output star** (support; ledger S0.sequent; DT report §1.8
(b), l. 282: "R_{δ∘f}(c) = Δ(R_f(c))"): the tuples of the star `k` of `f` that the diagram passes
through, its output value copied to every output of the hub. Through the sorted grounding of the
principal solution (⇒), and through principality (⇐): a sorted ground instance of the star,
with the wire and the hub taking its output value, is a solution of the diagram, so an instance
of the principal one. -/
theorem oneCut_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLo : ∀ ℓ ∈ outs, L.sites ℓ ∧ L.sortAt ℓ = some B)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {s : RawStar signature} (hs : f k = some s)
    (v : Nat → Term signature) :
    StarJointRel S L (rootSite 0) outs (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) v ↔
      ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues (v 0) y) ∧
        ∀ n, n < outs.length → v (n + 1) = y := by
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
  obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
  have hin_eq : ∀ (j : Fin s.1) (π : Term signature),
      s.2 j = LocalisedStellar.siteRay true (rootSite 0) π → π = π₀ := fun j π hj => by
    have h : f.rayRef k j.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
    obtain rfl := arrow_ray_unique hA hf h hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans hp₀))).2.2
  have hout_eq : ∀ (j : Fin s.1) (t : Term signature),
      s.2 j = LocalisedStellar.siteRay false (rootSite 1) t → t = t₀ := fun j t hj => by
    have h : f.rayRef k j.val = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
    obtain rfl := arrow_ray_unique hA hf h hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans hq₀))).2.2
  have hhub := oneCut_hub_eq hA hf hne houts hδ.2 u hv₀ hv₁ hv₂ hcases hq₀
  have h20 : v₂ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h10 : v₁ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  constructor
  · rintro ⟨Γ, hΓ, τ, hτ, hin, hout⟩
    obtain ⟨Γf, hΓf⟩ := arrow_typed hf hk
    have hΓs : ∀ j, RayTyped S (arrowLocation κ a b) Γf (s.2 j) := fun j =>
      hΓf j.val _ (by rw [rayRef_eq_rayAt hs, starRayAt_val])
    have hπk : InT S (restrictCtx Γf s) A π₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ RayTyped.restrictCtx hΓs i₀)
    have htk : InT S (restrictCtx Γf s) B t₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hi₁ ▸ RayTyped.restrictCtx hΓs i₁)
    let ξ : Nat → Term signature := fun y => Term.subst τ (δ.solutionAt u v₀ y)
    have hξ : ∀ t : Term signature,
        Term.subst ξ t = Term.subst τ (Term.subst (δ.solutionAt u v₀) t) :=
      fun t => (SourceDualDescent.subst_subst τ _ t).symm
    obtain ⟨j₀, hj₀⟩ := oneCut_outputStar_input hA hf hne houts hδ.2 u hv₀ hk hv₁ hv₂ hcases hp₀
    have hv0 := hin j₀ _ hj₀
    have hA0 : IsValue S A (Term.subst ξ π₀) := by
      rw [hξ]
      exact isValue_subst_of_closedSorted hτ (inT_of_rayTyped hLA (hj₀ ▸ hΓ j₀))
    refine ⟨Term.subst (O.sortedGrounding (restrictCtx Γf s) ξ) t₀,
      ⟨restrictCtx Γf s, RayTyped.restrictCtx hΓs, O.sortedGrounding (restrictCtx Γf s) ξ,
        O.closedSorted_sortedGrounding (fun x s' hx => sortInhabited_of_restrictCtx hΓs hx) ξ,
        fun j π hj => ?_, fun n hn j t hj => ?_⟩, fun n hn => ?_⟩
    · rw [hin_eq j π hj]
      show _ = v 0
      rw [O.subst_sortedGrounding_of_isValue hπk hA0, hξ, hv0]
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rw [hout_eq j t hj]
      rfl
    · obtain ⟨jn, hjn⟩ :=
        oneCut_outputStar_output hA hf hne houts hδ.2 u hv₀ hk hv₁ hv₂ hcases hn
      have hvn := hout n hn jn _ hjn
      have hBn : IsValue S B (Term.subst ξ t₀) := by
        rw [hξ, ← hhub]
        exact isValue_subst_of_closedSorted hτ
          (inT_of_rayTyped (hLo _ (List.getElem_mem hn)).2 (hjn ▸ hΓ jn))
      rw [O.subst_sortedGrounding_of_isValue htk hBn, hξ, ← hhub, hvn]
  · rintro ⟨y, ⟨Γ', hΓ', θ', hθ', hin', hout'⟩, hvy⟩
    have hθπ : Term.subst θ' π₀ = v 0 := hin' i₀ π₀ hi₀
    have hθt : Term.subst θ' t₀ = y := hout' 0 (by decide) i₁ t₀ hi₁
    have hv0A : IsValue S A (v 0) := by
      rw [← hθπ]
      exact isValue_subst_of_closedSorted hθ'
        (inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ hΓ' i₀))
    have hyB : IsValue S B y := by
      rw [← hθt]
      exact isValue_subst_of_closedSorted hθ'
        (inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hi₁ ▸ hΓ' i₁))
    let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
      if w = v₀ then θ' else fun _ => y
    have hξ : δ.Solves ξ := by
      refine (oneCut_solves_iff hA hf hne houts hδ.2 hv₀ hv₁ hv₂ hcases).mpr
        ⟨fun q t hq => ?_, ?_⟩
      · obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
        show Term.subst (if v₀ = v₀ then θ' else fun _ => y) t =
          Term.subst (if v₁ = v₀ then θ' else fun _ => y) X
        rw [ite_eq_left rfl, ite_eq_right h10, hout_eq i t hi, hθt]
        rfl
      · show Term.subst (if v₁ = v₀ then θ' else fun _ => y) X =
          Term.subst (if v₂ = v₀ then θ' else fun _ => y) X
        rw [ite_eq_right h10, ite_eq_right h20]
    obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
    obtain ⟨ΓO, hΓO⟩ := SiteChain.outputStar_starTyped (oneCutChain hA hf hne houts)
      (oneCutSorted hB hLi hLA hLo (hinh B)) O K hinh hδ u
    refine ⟨restrictCtx ΓO _, RayTyped.restrictCtx hΓO, O.sortedGrounding (restrictCtx ΓO _) μ,
      O.closedSorted_sortedGrounding (fun x s' hx => sortInhabited_of_restrictCtx hΓO hx) μ,
      fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
    · rcases oneCut_outputStar_siteRay hA hf hne houts hδ.2 u hv₀ hk hv₁ hv₂ hcases hj with
        ⟨-, -, p, π, hp, rfl⟩ | ⟨hc, -, -⟩
      · have hππ : π = π₀ := by
          obtain rfl := arrow_ray_unique hA hf hp hp₀
          exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
        subst hππ
        have hT : InT S (restrictCtx ΓO _) A (Term.subst (δ.solutionAt u v₀) π) :=
          inT_of_rayTyped hLA (hj ▸ RayTyped.restrictCtx hΓO j)
        have hval : Term.subst μ (Term.subst (δ.solutionAt u v₀) π) = Term.subst θ' π := by
          rw [SourceDualDescent.subst_subst]
          refine Term.subst_congr_hasVar _ _ fun z _ => ?_
          rw [← hμ v₀ z]
          show (if v₀ = v₀ then θ' else fun _ => y) z = θ' z
          rw [ite_eq_left rfl]
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval, hθπ]; exact hv0A), hval, hθπ]
      · cases hc
    · rcases oneCut_outputStar_siteRay hA hf hne houts hδ.2 u hv₀ hk hv₁ hv₂ hcases hj with
        ⟨hc, -, -⟩ | ⟨-, -, rfl⟩
      · cases hc
      · have hT : InT S (restrictCtx ΓO _) B (Term.subst (δ.solutionAt u v₂) X) :=
          inT_of_rayTyped (hLo _ (List.getElem_mem hn)).2 (hj ▸ RayTyped.restrictCtx hΓO j)
        have hval : Term.subst μ (Term.subst (δ.solutionAt u v₂) X) = y := by
          show Term.subst μ (δ.solutionAt u v₂ 0) = y
          rw [← hμ v₂ 0]
          show (if v₂ = v₀ then θ' else fun _ => y) 0 = y
          rw [ite_eq_right h20]
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact hyB), hval, hvy n hn]

end OneCutStars

/-! ## The executions of the one-cut composites -/

section OneCutExecutions

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {outs : List StableSite} {E : RawConstellation signature}

/-- **Every star of `f` keys an occurrence of every execution of a one-cut composite** (support;
ledger S0.exec): the path through it is a correct saturated diagram, so the class of a
representative, whose star in the first slot is the same. -/
theorem oneCut_exists_occurrence (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {rep : E.Occurrence → LinkDiagram (oneCutUnion b f outs) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (oneCutUnion b f outs) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    {k : Nat} (hk : (f k).isSome = true) :
    ∃ (o : E.Occurrence) (v₀ : Fin (rep o).graph.vertexCount), (rep o).map.vertex v₀ = 4 * k := by
  let C := oneCutChain hA hf hne houts
  obtain ⟨hc, -, θ, hθ⟩ := oneCut_choice (hA := hA) (hf := hf) (hne := hne) (houts := houts)
    (oneCut_isSome_arrow hk) (oneCutSlot_arrow k)
  obtain ⟨δ, hδ, hvert⟩ := C.exists_chainDiagram (show 0 < 3 by decide) hc hθ
  obtain ⟨o, ho⟩ := hcov δ hδ
  obtain ⟨w, hw⟩ := C.exists_slot_zero hδ.2
  obtain ⟨w', hw'⟩ := C.exists_slot_zero (hcs o).2
  have hs := C.sameSlots_of_isoRel (hcs o).2 ho w w' (hw.trans hw'.symm)
  refine ⟨o, w', ?_⟩
  rw [← hs, hvert w, hw]
  rfl

/-- **Every execution of a one-cut composite, star by star** (support; ledger S0.exec; DT report
§1.8 (b), l. 282): for every representative and every principal solution that `IsExecution` admits,
each star of the execution has the joint shape with the hub's outputs, and its joint tuples are
those of the star `k` of `f` of its class, with the output copied to every output of the hub; and
two occurrences whose classes pass through one star of `f` are one. -/
theorem oneCut_execution_stars (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) (hnd : outs.Nodup)
    {L : Location S} (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLo : ∀ ℓ ∈ outs, L.sites ℓ ∧ L.sortAt ℓ = some B)
    {rep : E.Occurrence → LinkDiagram (oneCutUnion b f outs) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (1, []) (2, [])))) :
    (∀ o : E.Occurrence, ∃ (k : Nat) (s : RawStar signature) (v₀ : Fin (rep o).graph.vertexCount),
      f k = some s ∧ (rep o).map.vertex v₀ = 4 * k ∧
      StarShape (rootSite 0) outs (E.starAt o) ∧
      ∀ v, StarJointRel S L (rootSite 0) outs (E.starAt o) v ↔
        ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
          (pairValues (v 0) y) ∧ ∀ n, n < outs.length → v (n + 1) = y) ∧
    ∀ (o o' : E.Occurrence) (k : Nat) (v₀ : Fin (rep o).graph.vertexCount)
      (v₀' : Fin (rep o').graph.vertexCount), (rep o).map.vertex v₀ = 4 * k →
        (rep o').map.vertex v₀' = 4 * k → o = o' := by
  refine ⟨fun o => ?_, fun o o' k v₀ v₀' h h' => ?_⟩
  · obtain ⟨u, hu⟩ := hvar o
    obtain ⟨v₀, v₁, v₂, k, hv₀, hk, hv₁, hv₂, hcases⟩ := oneCut_line hA hf hne houts (hcs o).2
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    refine ⟨k, s, v₀, hs, hv₀,
      (oneCut_starShape hA hf hne houts hnd (hcs o).2 u).variant hu.symm, fun v => ?_⟩
    rw [← oneCut_starJointRel_iff O K hinh hA hB hf hne houts hLi hLA hLo (hcs o) u hv₀ hk hv₁
      hv₂ hcases hs v]
    exact ⟨StarJointRel.variant S hu, StarJointRel.variant S hu.symm⟩
  · refine hiso o o' ((oneCutChain hA hf hne houts).isoRel_of_slot_zero oneCut_keyedBy (hcs o)
      (hcs o') ?_ ?_ (h.trans h'.symm))
    · show oneCutSlot _ = 0
      rw [h, oneCutSlot_arrow]
    · show oneCutSlot _ = 0
      rw [h', oneCutSlot_arrow]

/-- **The star of an occurrence** (support; ledger S0.exec). -/
theorem starAt_eq_of_eq_some {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (h : Φ k = some s) : Φ.starAt ⟨k, by rw [h]; rfl⟩ = s :=
  Option.get_of_eq_some _ h

/-- **Every execution of a one-cut composite** (support; ledger S0.exec; DT report §1.8 (b), l. 282:
"R_{δ∘f}(c) = Δ(R_f(c))"; the review of #486: the relations "for every IsExecution, preserving
output correlations and pads/renaming"): for every representative and every principal solution
that `IsExecution` admits, the execution has the joint shape with the hub's outputs, well-shaped
splits and a star, and its joint relation is `R_f` with the output copied to every output of the
hub. Its splits are well-shaped because two of its stars' guards that unify have a common closed
instance, which both stars' classes realise through their stars of `f`, whose guards therefore
unify, so that the stars of `f`, and the classes, are one. -/
theorem oneCut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) (hnd : outs.Nodup)
    {L : Location S} (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLo : ∀ ℓ ∈ outs, L.sites ℓ ∧ L.sortAt ℓ = some B)
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (RawConstellation.ofList [hubStar outs])
      E) (hET : Typed S L E) :
    JointShape (rootSite 0) outs E ∧ SplitsWellShaped L E ∧ (∃ k, Occurs E k) ∧
      ∀ v, JointRel S L (rootSite 0) outs E v ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) y ∧
          ∀ n, n < outs.length → v (n + 1) = y := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := hE
  obtain ⟨per, keyinj⟩ := oneCut_execution_stars O K hinh hA hB hf hne houts hnd hLi hLA hLo hcs
    hiso hvar
  have hJS : JointShape (rootSite 0) outs E := JointShape.of_starShape fun k s hk => by
    obtain ⟨-, -, -, -, -, hsh, -⟩ := per ⟨k, by rw [hk]; rfl⟩
    rwa [starAt_eq_of_eq_some hk] at hsh
  refine ⟨hJS, ⟨fun k d _ p p' g g' h h' => hJS.uniq h h',
    fun k k' d hk hk' hne' p p' g g' h h' hu => ?_,
    fun k d d' hd hd' =>
      (eq_of_isAlternative_joint hJS hd).trans (eq_of_isAlternative_joint hJS hd').symm,
    fun k k' d s s' _ _ hs hs' => ?_⟩, ?_, fun v => ?_⟩
  · obtain rfl := eq_of_isAlternative_joint hJS hk
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h')
    obtain ⟨κ₁, s₁, v₁, hs₁, hv₁, hsh, hrel⟩ := per ⟨k, by rw [hs]; rfl⟩
    obtain ⟨κ₂, s₂, v₂, hs₂, hv₂, hsh', hrel'⟩ := per ⟨k', by rw [hs']; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hsh hrel
    rw [starAt_eq_of_eq_some hs'] at hsh' hrel'
    obtain ⟨Γ, hΓ⟩ := hET k s hs
    obtain ⟨Γ', hΓ'⟩ := hET k' s' hs'
    have h₀ := h
    have h₀' := h'
    unfold GuardAt at h₀ h₀'
    rw [rayRef_eq_rayAt hs] at h₀
    rw [rayRef_eq_rayAt hs'] at h₀'
    obtain ⟨jg, hjg, -⟩ := exists_of_starRayAt h₀
    obtain ⟨jg', hjg', -⟩ := exists_of_starRayAt h₀'
    have hg : InT S (restrictCtx Γ s) A g :=
      inT_of_rayTyped hLA (hjg ▸ RayTyped.restrictCtx hΓ jg)
    have hg' : InT S (restrictCtx Γ' s') A g' :=
      inT_of_rayTyped hLA (hjg' ▸ RayTyped.restrictCtx hΓ' jg')
    obtain ⟨α, β, hαβ⟩ := hu
    have hθ := O.closedSorted_sortedGrounding (Γ := restrictCtx Γ s)
      (fun x s₀ hx => sortInhabited_of_restrictCtx hΓ hx) α
    have hθ' := O.closedSorted_sortedGrounding (Γ := restrictCtx Γ' s')
      (fun x s₀ hx => sortInhabited_of_restrictCtx hΓ' hx) β
    have heq : Term.subst (O.sortedGrounding (restrictCtx Γ s) α) g =
        Term.subst (O.sortedGrounding (restrictCtx Γ' s') β) g' := by
      rw [O.subst_sortedGrounding_of_inT hg, O.subst_sortedGrounding_of_inT hg', hαβ]
    obtain ⟨w, hw, hwg⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ) hθ
    obtain ⟨w', hw', hwg'⟩ := hsh'.exists_starJointRel S (RayTyped.restrictCtx hΓ') hθ'
    have hw0 : w 0 = w' 0 := by rw [← hwg jg g hjg, ← hwg' jg' g' hjg', heq]
    obtain ⟨y, ⟨Γ₁, -, θ₁, -, hin₁, -⟩, -⟩ := (hrel w).mp hw
    obtain ⟨y', ⟨Γ₂, -, θ₂, -, hin₂, -⟩, -⟩ := (hrel' w').mp hw'
    obtain ⟨p₁, π₁, hp₁⟩ := arrow_input_exists hA hf (k := κ₁) (by rw [hs₁]; rfl)
    obtain ⟨p₂, π₂, hp₂⟩ := arrow_input_exists hA hf (k := κ₂) (by rw [hs₂]; rfl)
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs₁ p₁).symm.trans hp₁)
    obtain ⟨i₂, hi₂, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs₂ p₂).symm.trans hp₂)
    have e₁ : Term.subst θ₁ π₁ = w 0 := hin₁ i₁ π₁ hi₁
    have e₂ : Term.subst θ₂ π₂ = w' 0 := hin₂ i₂ π₂ hi₂
    have hunif : LocalisedStellar.Unifiable π₁ π₂ := ⟨θ₁, θ₂, by rw [e₁, e₂, hw0]⟩
    have hκ : κ₁ = κ₂ :=
      Decidable.byContradiction fun hne'' => arrow_guards_apart hA hf hne'' hp₁ hp₂ hunif
    subst hκ
    exact hne' (congrArg Subtype.val (keyinj ⟨k, _⟩ ⟨k', _⟩ κ₁ v₁ v₂ hv₁ hv₂))
  · obtain ⟨-, -, -, -, -, hsh, -⟩ := per ⟨k, by rw [hs]; rfl⟩
    obtain ⟨-, -, -, -, -, hsh', -⟩ := per ⟨k', by rw [hs']; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hsh
    rw [starAt_eq_of_eq_some hs'] at hsh'
    exact hsh.evenProfiles hsh'
  · obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨o, -, -⟩ := oneCut_exists_occurrence hA hf ⟨k₀, hk₀⟩ houts hcs hcov hk₀
    exact ⟨o.val, o.property⟩
  · constructor
    · rintro ⟨k, s, hk, hsv⟩
      obtain ⟨κ₁, s₁, -, hs₁, -, -, hrel⟩ := per ⟨k, by rw [hk]; rfl⟩
      rw [starAt_eq_of_eq_some hk] at hrel
      obtain ⟨y, hy, hvy⟩ := (hrel v).mp hsv
      exact ⟨y, (jointRel_singleton_iff (arrowShape_of_rcShaped hA hB hf)
        (pairValues (v 0) y)).mp ⟨κ₁, s₁, hs₁, hy⟩, hvy⟩
    · rintro ⟨y, hxy, hvy⟩
      obtain ⟨κ₁, s₁, hs₁, hy⟩ := (jointRel_singleton_iff (arrowShape_of_rcShaped hA hB hf)
        (pairValues (v 0) y)).mpr hxy
      obtain ⟨o, v₀, hv₀⟩ := oneCut_exists_occurrence hA hf hne houts hcs hcov (k := κ₁)
        (by rw [hs₁]; rfl)
      obtain ⟨κ₂, s₂, v₀', hs₂, hv₀', -, hrel⟩ := per o
      have hvv : v₀ = v₀' := (oneCutChain hA hf hne houts).vertex_eq_of_slot (hcs o).2
        (show oneCutSlot _ = oneCutSlot _ by rw [hv₀, hv₀', oneCutSlot_arrow, oneCutSlot_arrow])
      subst hvv
      have hκ : κ₂ = κ₁ := by omega
      subst hκ
      rw [hs₂] at hs₁
      cases hs₁
      exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel v).mpr ⟨y, hy, hvy⟩⟩

end OneCutExecutions

/-! ## The discard law -/

section Discard

/-- **The discard `ε = [+i(X)]` has the shape with no output** (support; ledger S1.syntax). -/
theorem discardStar_jointShape (i : StableSite) : JointShape i [] (discardStar i) where
  sign h := by
    obtain ⟨-, -, he⟩ := LocalisedStellar.oneRay_rayRef h
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl⟩
  input k hk := by
    have hk0 : k = 0 := by
      have := RawConstellation.ofList_isSome_iff.mp hk
      simp only [List.length_singleton] at this
      omega
    subst hk0
    exact ⟨0, X, rfl⟩
  output _ _ o ho := nomatch ho
  uniq h h' := by
    obtain ⟨-, rfl, -⟩ := LocalisedStellar.oneRay_rayRef h
    obtain ⟨-, rfl, -⟩ := LocalisedStellar.oneRay_rayRef h'
    rfl

/-- **The discard has no split** (support; ledger S0.H3c): it has one star. -/
theorem splitsWellShaped_discardStar {L : Location S} (i : StableSite) :
    SplitsWellShaped L (discardStar i) := by
  have hnot : ∀ {k d}, ¬ IsAlternative L (discardStar i) k d := by
    rintro k d ⟨-, ⟨p, u, hp⟩, k', hne, ⟨p', u', hp'⟩⟩
    obtain ⟨rfl, -, -⟩ := LocalisedStellar.oneRay_rayRef hp
    obtain ⟨rfl, -, -⟩ := LocalisedStellar.oneRay_rayRef hp'
    exact hne rfl
  exact ⟨fun _ _ h => absurd h hnot, fun _ _ _ h => absurd h hnot, fun _ _ _ h => absurd h hnot,
    fun _ _ _ _ _ h => absurd h hnot⟩

/-- **The joint relation of the discard is every value** (support; ledger S1.syntax): `X`, of the
input's sort, takes any closed value. -/
theorem discardStar_jointRel_iff {A : CaseSort S.Base} {i : StableSite}
    (hA : SortInhabited S A) (v : Nat → Term signature) :
    JointRel S (Location.single i A) i [] (discardStar i) v ↔ IsValue S A (v 0) := by
  constructor
  · intro h
    exact (isValue_of_jointRel (os := []) (τo := A) (single_sortAt_self i A)
      (fun _ h' => nomatch h')
      (discardStar_jointShape i) h).1
  · intro hv
    refine ⟨0, unaryStar (LocalisedStellar.siteRay true i X), rfl, fun _ => some A,
      fun _ => .inl ⟨true, i, X, rfl, rfl, .inl ⟨A, single_sortAt_self i A, .var ⟨rfl, hA⟩⟩⟩,
      fun _ => v 0, fun _ _ hx => ?_, fun j π hj => ?_, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    · cases hx
      exact hv
    · have h' : LocalisedStellar.siteRay true i X = LocalisedStellar.siteRay true i π := hj
      rw [← (LocalisedStellar.siteRay_inj h').2.2]
      rfl

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **D-4, the discard law** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire, L.hMGU; DT
report §1.9, ll. 307–318; DT/GC record 7236434619 §1; the review of #488: "the discard branch
needs its own single-site observation argument"): with principal unifiers, for a non-empty
R_c-shaped `f : A → B`, every execution of `ε_B ∘ f` is `≃_c` to `ε_A` at `{i : A}` iff `f` is
exhaustive at its input. Every execution has the shape with the input alone, well-shaped splits
and a star, and its joint relation is the domain of `R_f` (`oneCut_execution`); `ε_A`'s is `V_A`.
(⇐) RIT along the correspondence of the two (`equivC_of_jointRel`); (⇒) the point `[−i(c)]` at a
value `c` of `A`, the single-site probe, which `ε_A` passes, so an execution passes it, so `c` is
in the domain of `R_f` (`jointRel_of_equivC`). -/
theorem discard_law (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true) :
    (∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
        EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0))) ↔
      ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f := by
  have houts₀ : ∀ ℓ ∈ ([] : List StableSite),
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := fun _ h => nomatch h
  have hLi : (Location.single (rootSite 0) A : Location S).sites (rootSite 0) := rfl
  have hLA := single_sortAt_self (S := S) (rootSite 0) A
  have hLo : ∀ ℓ ∈ ([] : List StableSite),
      (Location.single (rootSite 0) A : Location S).sites ℓ ∧
        (Location.single (rootSite 0) A : Location S).sortAt ℓ = some B := fun _ h => nomatch h
  obtain ⟨⟨E₀, hE₀⟩, hU⟩ := oneCut_executions hMGU O K hinh hA hB hf hne houts₀ hLi hLA hLo
  rw [discardStar_eq_hub]
  have hsites : [rootSite 0].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have hi : (Location.single (rootSite 0) A : Location S).sites (rootSite 0) ∧
      (Location.single (rootSite 0) A : Location S).sortAt (rootSite 0) = some A := ⟨hLi, hLA⟩
  have hεU : UniverseOne (Location.single (rootSite 0) A) (discardStar (rootSite 0)) :=
    (testUniverse_discardStar (hinh A)).1
  have hε₀ : Occurs (discardStar (rootSite 0)) 0 := rfl
  have hfsh := arrowShape_of_rcShaped hA hB hf
  constructor
  · intro h
    obtain ⟨hJS, hsp, ⟨k₀, hk₀⟩, hrel⟩ :=
      oneCut_execution O K hinh hA hB hf hne houts₀ List.nodup_nil hLi hLA hLo hE₀ (hU E₀ hE₀).1
    refine (exhaustiveAt_iff_arrowRel hfsh).mpr fun c hc => ?_
    have hJε : JointRel S (Location.single (rootSite 0) A) (rootSite 0) []
        (discardStar (rootSite 0)) (fun _ => c) := (discardStar_jointRel_iff (hinh A) _).mpr hc
    obtain ⟨y, hy, -⟩ := (hrel _).mp (jointRel_of_equivC (τo := B) O hsites hi hLo
      (discardStar_jointShape _) hJS hεU (hU E₀ hE₀) (splitsWellShaped_discardStar _) hsp hε₀
      hk₀ (h E₀ hE₀).symm hJε)
    exact ⟨y, hy⟩
  · intro hex E hE
    obtain ⟨hJS, hsp, ⟨k₀, hk₀⟩, hrel⟩ :=
      oneCut_execution O K hinh hA hB hf hne houts₀ List.nodup_nil hLi hLA hLo hE (hU E hE).1
    refine equivC_of_jointRel (os := []) O ⟨A, hLi, hLA⟩ (fun _ h' => nomatch h') hJS
      (discardStar_jointShape _) (hU E hE) hεU hsp (splitsWellShaped_discardStar _) hk₀ hε₀
      fun v => ?_
    rw [hrel v, discardStar_jointRel_iff (hinh A)]
    constructor
    · rintro ⟨y, hy, -⟩
      exact (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA)
        (arrowLocation_sortAt_output.trans hB) hy).1
    · intro hv
      obtain ⟨y, hy⟩ := (exhaustiveAt_iff_arrowRel hfsh).mp hex _ hv
      exact ⟨y, hy, fun n hn => absurd hn (Nat.not_lt_zero n)⟩

end Discard

/-! ## The executions of `(f ⅋ f) ∘ δ_A`, star by star -/

section CopyCutStars

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}
  {hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left} {hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left}
  {hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right}
  {hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right}
  {hA : κ a = some A} {hf : RcShaped κ (arrowPlacement a b) f} {hne : ∃ k, (f k).isSome = true}

theorem copyCutSlot_first (j : Nat) : copyCutSlot (4 * j + 1) = 0 := by
  have h : (4 * j + 1) % 4 = 1 := by omega
  simp [copyCutSlot, h]

theorem copyCutSlot_second (j : Nat) : copyCutSlot (4 * j + 3) = 4 := by
  have h : (4 * j + 3) % 4 = 3 := by omega
  simp [copyCutSlot, h]

/-- **The right ports of the first copy's stars are their inputs** (support; ledger S0.exec). -/
theorem copyCut_rPort_first {j p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort (4 * j + 1) p t ↔
      f.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) t) := by
  rw [copyCutChain_rPort, copyCutSlot_first]
  constructor
  · rintro ⟨-, h⟩
    rw [show copyCutSgn 0 = true from rfl, show copyCutSite 0 = leafSite 5 .left from rfl,
      ← hρ₀i] at h
    have h' := copyCut_first_input hA hf (show (4 * j + 1) % 4 = 1 by omega) h
    rwa [show (4 * j + 1) / 4 = j by omega] at h'
  · intro h
    refine ⟨by decide, ?_⟩
    rw [copyCut_rayRef_first, relocate_rayRef_siteRay ρ₀ h, hρ₀i]
    rfl

theorem not_copyCut_lPort_first {j p : Nat} {t : Term signature} :
    ¬ (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort (4 * j + 1) p t := fun h => by
  have h1 := (copyCutChain_lPort.mp h).1
  rw [copyCutSlot_first] at h1
  exact Nat.lt_irrefl 0 h1

/-- **The left ports of the second copy's stars are their inputs** (support; ledger S0.exec). -/
theorem copyCut_lPort_second {j p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort (4 * j + 3) p t ↔
      f.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) t) := by
  rw [copyCutChain_lPort, copyCutSlot_second]
  constructor
  · rintro ⟨-, h⟩
    rw [show (!copyCutSgn (4 - 1)) = true from rfl,
      show copyCutSite (4 - 1) = leafSite 5 .right from rfl, ← hρ₁i] at h
    have h' := copyCut_second_input hA hf (show (4 * j + 3) % 4 = 3 by omega) h
    rwa [show (4 * j + 3) / 4 = j by omega] at h'
  · intro h
    refine ⟨by decide, ?_⟩
    rw [copyCut_rayRef_second, relocate_rayRef_siteRay ρ₁ h, hρ₁i]
    rfl

theorem not_copyCut_rPort_second {j p : Nat} {t : Term signature} :
    ¬ (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort (4 * j + 3) p t := fun h => by
  have h1 := (copyCutChain_rPort.mp h).1
  rw [copyCutSlot_second] at h1
  exact absurd h1 (by decide)

theorem copyCut_rPort_wire_l {p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort 2 p t ↔ p = 0 ∧ t = X := by
  rw [copyCutChain_rPort]
  constructor
  · rintro ⟨-, h⟩
    rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h0, -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨-, he⟩⟩ |
        ⟨h6, -⟩
    · exact absurd h₄ (by decide)
    · exact absurd h₄ (by decide)
    · exact absurd h0 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd h6 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, copyCut_rayRef_wire_l 0⟩

theorem copyCut_lPort_wire_l {p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort 2 p t ↔ p = 1 ∧ t = X := by
  rw [copyCutChain_lPort]
  constructor
  · rintro ⟨-, h⟩
    rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h0, -⟩ | ⟨-, ⟨-, he⟩ | ⟨rfl, he⟩⟩ |
        ⟨h6, -⟩
    · exact absurd h₄ (by decide)
    · exact absurd h₄ (by decide)
    · exact absurd h0 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd h6 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, copyCut_rayRef_wire_l 1⟩

theorem copyCut_rPort_hub {p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort 0 p t ↔ p = 2 ∧ t = X := by
  rw [copyCutChain_rPort]
  constructor
  · rintro ⟨-, h⟩
    rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ |
        ⟨-, ⟨-, he⟩ | ⟨-, he⟩ | ⟨rfl, he⟩⟩ | ⟨h2, -⟩ | ⟨h6, -⟩
    · exact absurd h₄ (by decide)
    · exact absurd h₄ (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd h2 (by decide)
    · exact absurd h6 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, copyCut_rayRef_hub_two⟩

theorem copyCut_lPort_hub {p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort 0 p t ↔ p = 1 ∧ t = X := by
  rw [copyCutChain_lPort]
  constructor
  · rintro ⟨-, h⟩
    rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ |
        ⟨-, ⟨-, he⟩ | ⟨rfl, he⟩ | ⟨-, he⟩⟩ | ⟨h2, -⟩ | ⟨h6, -⟩
    · exact absurd h₄ (by decide)
    · exact absurd h₄ (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h6 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, copyCut_rayRef_hub_one⟩

theorem copyCut_rPort_wire_r {p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort 6 p t ↔ p = 1 ∧ t = X := by
  rw [copyCutChain_rPort]
  constructor
  · rintro ⟨-, h⟩
    rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩ |
        ⟨-, ⟨-, he⟩ | ⟨rfl, he⟩⟩
    · exact absurd h₄ (by decide)
    · exact absurd h₄ (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, copyCut_rayRef_wire_r 1⟩

theorem copyCut_lPort_wire_r {p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort 6 p t ↔ p = 0 ∧ t = X := by
  rw [copyCutChain_lPort]
  constructor
  · rintro ⟨-, h⟩
    rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩ |
        ⟨-, ⟨rfl, he⟩ | ⟨-, he⟩⟩
    · exact absurd h₄ (by decide)
    · exact absurd h₄ (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h2 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, copyCut_rayRef_wire_r 0⟩

/-- **The line of a correct saturated diagram of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): a
star `k` of `f` in the first copy, the left wire, `δ_A`, the right wire, the same star in the
second copy (`copyCut_same_star`), and no other vertex. -/
theorem copyCut_line (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ : δ.CorrectSaturated) :
    ∃ (v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount) (k : Nat),
      δ.map.vertex v₀ = 4 * k + 1 ∧ (f k).isSome = true ∧ δ.map.vertex v₁ = 2 ∧
        δ.map.vertex v₂ = 0 ∧ δ.map.vertex v₃ = 6 ∧ δ.map.vertex v₄ = 4 * k + 3 ∧
        ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄ := by
  let C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hδ.2
  have hon := SiteChain.eq_line h₁ h₂
  have s : ∀ i, i < 5 → copyCutSlot (δ.map.vertex (line i)) = i := h₁
  obtain ⟨e0, hk⟩ : δ.map.vertex (line 0) % 4 = 1 ∧
      (f (δ.map.vertex (line 0) / 4)).isSome = true := by
    have := s 0 (by decide)
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 0)) with ⟨-, h, h'⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h, h'⟩
    all_goals omega
  have e1 : δ.map.vertex (line 1) = 2 := by
    have := s 1 (by decide)
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 1)) with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> omega
  have e2 : δ.map.vertex (line 2) = 0 := by
    have := s 2 (by decide)
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 2)) with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have e3 : δ.map.vertex (line 3) = 6 := by
    have := s 3 (by decide)
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 3)) with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  have e4 : δ.map.vertex (line 4) = δ.map.vertex (line 0) + 2 :=
    copyCut_same_star hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ (s 0 (by decide)) (s 4 (by decide))
  refine ⟨line 0, line 1, line 2, line 3, line 4, δ.map.vertex (line 0) / 4, by omega, hk, e1,
    e2, e3, by omega, fun v => ?_⟩
  have hv := hon v
  have hlt : copyCutSlot (δ.map.vertex v) < 5 := C.slot_lt _ (δ.map.vertexDefined v)
  rcases (show copyCutSlot (δ.map.vertex v) = 0 ∨ copyCutSlot (δ.map.vertex v) = 1 ∨
      copyCutSlot (δ.map.vertex v) = 2 ∨ copyCutSlot (δ.map.vertex v) = 3 ∨
      copyCutSlot (δ.map.vertex v) = 4 by omega) with h | h | h | h | h
  · exact .inl (hv.trans (congrArg line h))
  · exact .inr (.inl (hv.trans (congrArg line h)))
  · exact .inr (.inr (.inl (hv.trans (congrArg line h))))
  · exact .inr (.inr (.inr (.inl (hv.trans (congrArg line h)))))
  · exact .inr (.inr (.inr (.inr (hv.trans (congrArg line h)))))

/-- **The solutions of a saturated diagram of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): the
first copy's input payload, the left wire's two `X`, `δ_A`'s `X`, the right wire's two `X` and the
second copy's input payload in one chain of equalities. -/
theorem copyCut_solves_iff (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0) (hv₃ : δ.map.vertex v₃ = 6)
    (hv₄ : δ.map.vertex v₄ = 4 * k + 3) {ξ : Fin δ.graph.vertexCount → Nat → Term signature} :
    δ.Solves ξ ↔ (∀ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
        Term.subst (ξ v₀) π = Term.subst (ξ v₁) X) ∧
      Term.subst (ξ v₁) X = Term.subst (ξ v₂) X ∧ Term.subst (ξ v₂) X = Term.subst (ξ v₃) X ∧
      ∀ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
        Term.subst (ξ v₃) X = Term.subst (ξ v₄) π := by
  let C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne
  have hs₀ : C.slot (δ.map.vertex v₀) = 0 := by
    show copyCutSlot _ = 0
    rw [hv₀, copyCutSlot_first]
  have hs₁ : C.slot (δ.map.vertex v₁) = 1 := by
    show copyCutSlot _ = 1
    rw [hv₁]
    rfl
  have hs₂ : C.slot (δ.map.vertex v₂) = 2 := by
    show copyCutSlot _ = 2
    rw [hv₂]
    rfl
  have hs₃ : C.slot (δ.map.vertex v₃) = 3 := by
    show copyCutSlot _ = 3
    rw [hv₃]
    rfl
  have hs₄ : C.slot (δ.map.vertex v₄) = 4 := by
    show copyCutSlot _ = 4
    rw [hv₄, copyCutSlot_second]
  constructor
  · intro hξ
    refine ⟨fun p π hp => ?_, ?_, ?_, fun p π hp => ?_⟩
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₀)
        (by rw [hs₀]; show 0 + 1 < 5; decide)
      obtain rfl : w = v₁ := C.vertex_eq_of_slot hsat (by rw [hJ.1, hs₀, hs₁])
      refine SiteChain.eq_of_solves hξ hJ (p := p) (q := 1) ?_ ?_
      · rw [hv₀]
        exact copyCut_rPort_first.mpr hp
      · rw [hv₁]
        exact copyCut_lPort_wire_l.mpr ⟨rfl, rfl⟩
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₁)
        (by rw [hs₁]; show 1 + 1 < 5; decide)
      obtain rfl : w = v₂ := C.vertex_eq_of_slot hsat (by rw [hJ.1, hs₁, hs₂])
      refine SiteChain.eq_of_solves hξ hJ (p := 0) (q := 1) ?_ ?_
      · rw [hv₁]
        exact copyCut_rPort_wire_l.mpr ⟨rfl, rfl⟩
      · rw [hv₂]
        exact copyCut_lPort_hub.mpr ⟨rfl, rfl⟩
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₂)
        (by rw [hs₂]; show 2 + 1 < 5; decide)
      obtain rfl : w = v₃ := C.vertex_eq_of_slot hsat (by rw [hJ.1, hs₂, hs₃])
      refine SiteChain.eq_of_solves hξ hJ (p := 2) (q := 0) ?_ ?_
      · rw [hv₂]
        exact copyCut_rPort_hub.mpr ⟨rfl, rfl⟩
      · rw [hv₃]
        exact copyCut_lPort_wire_r.mpr ⟨rfl, rfl⟩
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₃)
        (by rw [hs₃]; show 3 + 1 < 5; decide)
      obtain rfl : w = v₄ := C.vertex_eq_of_slot hsat (by rw [hJ.1, hs₃, hs₄])
      refine SiteChain.eq_of_solves hξ hJ (p := 1) (q := p) ?_ ?_
      · rw [hv₃]
        exact copyCut_rPort_wire_r.mpr ⟨rfl, rfl⟩
      · rw [hv₄]
        exact copyCut_lPort_second.mpr hp
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine SiteChain.solves_of_joins (C := C) fun e u w hJ p t q t' hR hL => ?_
    have hw5 : C.slot (δ.map.vertex w) < 5 := C.slot_lt _ (δ.map.vertexDefined w)
    have hsl := hJ.1
    rcases (show C.slot (δ.map.vertex u) = 0 ∨ C.slot (δ.map.vertex u) = 1 ∨
        C.slot (δ.map.vertex u) = 2 ∨ C.slot (δ.map.vertex u) = 3 by omega) with hu | hu | hu | hu
    · obtain rfl : u = v₀ := C.vertex_eq_of_slot hsat (hu.trans hs₀.symm)
      obtain rfl : w = v₁ := C.vertex_eq_of_slot hsat (by rw [hsl, hu, hs₁])
      rw [hv₀] at hR
      rw [hv₁] at hL
      obtain ⟨-, rfl⟩ := copyCut_lPort_wire_l.mp hL
      exact h₁ p t (copyCut_rPort_first.mp hR)
    · obtain rfl : u = v₁ := C.vertex_eq_of_slot hsat (hu.trans hs₁.symm)
      obtain rfl : w = v₂ := C.vertex_eq_of_slot hsat (by rw [hsl, hu, hs₂])
      rw [hv₁] at hR
      rw [hv₂] at hL
      obtain ⟨-, rfl⟩ := copyCut_rPort_wire_l.mp hR
      obtain ⟨-, rfl⟩ := copyCut_lPort_hub.mp hL
      exact h₂
    · obtain rfl : u = v₂ := C.vertex_eq_of_slot hsat (hu.trans hs₂.symm)
      obtain rfl : w = v₃ := C.vertex_eq_of_slot hsat (by rw [hsl, hu, hs₃])
      rw [hv₂] at hR
      rw [hv₃] at hL
      obtain ⟨-, rfl⟩ := copyCut_rPort_hub.mp hR
      obtain ⟨-, rfl⟩ := copyCut_lPort_wire_r.mp hL
      exact h₃
    · obtain rfl : u = v₃ := C.vertex_eq_of_slot hsat (hu.trans hs₃.symm)
      obtain rfl : w = v₄ := C.vertex_eq_of_slot hsat (by rw [hsl, hu, hs₄])
      rw [hv₃] at hR
      rw [hv₄] at hL
      obtain ⟨-, rfl⟩ := copyCut_rPort_wire_r.mp hR
      exact h₄ q t' (copyCut_lPort_second.mp hL)

/-- **The free ports of a saturated diagram of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): the
rays of the two copies but their inputs, and `δ_A`'s input. -/
theorem copyCut_mem_freePorts (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0) (hv₃ : δ.map.vertex v₃ = 6)
    (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {q : δ.Port} :
    q ∈ δ.freePorts ↔
      (q.1 = v₀ ∧ ∀ π, f.rayRef k q.2.val ≠
          some (LocalisedStellar.siteRay true (rootSite 0) π)) ∨
        (q.1 = v₂ ∧ q.2.val = 0) ∨
        (q.1 = v₄ ∧ ∀ π, f.rayRef k q.2.val ≠
          some (LocalisedStellar.siteRay true (rootSite 0) π)) := by
  rw [SiteChain.mem_freePorts_iff (C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne) hsat]
  have hne' : ∀ {x y : Fin δ.graph.vertexCount}, δ.map.vertex x ≠ δ.map.vertex y → x ≠ y :=
    fun h e => h (congrArg δ.map.vertex e)
  have h02 : v₀ ≠ v₂ := hne' (by rw [hv₀, hv₂]; omega)
  have h04 : v₀ ≠ v₄ := hne' (by rw [hv₀, hv₄]; omega)
  have h24 : v₂ ≠ v₄ := hne' (by rw [hv₂, hv₄]; omega)
  have h10 : v₁ ≠ v₀ := hne' (by rw [hv₁, hv₀]; omega)
  have h12 : v₁ ≠ v₂ := hne' (by rw [hv₁, hv₂]; omega)
  have h14 : v₁ ≠ v₄ := hne' (by rw [hv₁, hv₄]; omega)
  have h30 : v₃ ≠ v₀ := hne' (by rw [hv₃, hv₀]; omega)
  have h32 : v₃ ≠ v₂ := hne' (by rw [hv₃, hv₂]; omega)
  have h34 : v₃ ≠ v₄ := hne' (by rw [hv₃, hv₄]; omega)
  obtain ⟨v, p⟩ := q
  show ((∀ t, ¬ (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort (δ.map.vertex v) p.val t) ∧
      ∀ t, ¬ (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort (δ.map.vertex v) p.val t) ↔
    (v = v₀ ∧ ∀ π, f.rayRef k p.val ≠ some (LocalisedStellar.siteRay true (rootSite 0) π)) ∨
      (v = v₂ ∧ p.val = 0) ∨
      (v = v₄ ∧ ∀ π, f.rayRef k p.val ≠ some (LocalisedStellar.siteRay true (rootSite 0) π))
  rcases hcases v with rfl | rfl | rfl | rfl | rfl
  · rw [hv₀]
    constructor
    · rintro ⟨hR, -⟩
      exact .inl ⟨rfl, fun π hπ => hR π (copyCut_rPort_first.mpr hπ)⟩
    · rintro (⟨-, hR⟩ | ⟨h', -⟩ | ⟨h', -⟩)
      · exact ⟨fun t ht => hR t (copyCut_rPort_first.mp ht),
          fun t ht => not_copyCut_lPort_first ht⟩
      · exact absurd h' h02
      · exact absurd h' h04
  · have hr := δ.rayRef_starAt v p
    rw [hv₁] at hr ⊢
    have hp : p.val = 0 ∨ p.val = 1 := by
      rcases copyCut_rayRef_cases hr with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h0, -⟩ |
          ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h6, -⟩
      · exact absurd h₄ (by decide)
      · exact absurd h₄ (by decide)
      · exact absurd h0 (by decide)
      · exact .inl hp
      · exact .inr hp
      · exact absurd h6 (by decide)
    constructor
    · rintro ⟨hR, hL⟩
      rcases hp with hp | hp
      · exact absurd (copyCut_rPort_wire_l.mpr ⟨hp, rfl⟩) (hR X)
      · exact absurd (copyCut_lPort_wire_l.mpr ⟨hp, rfl⟩) (hL X)
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
      · exact absurd h' h10
      · exact absurd h' h12
      · exact absurd h' h14
  · have hr := δ.rayRef_starAt v p
    rw [hv₂] at hr ⊢
    have hp : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by
      rcases copyCut_rayRef_cases hr with ⟨h₄, -⟩ | ⟨h₄, -⟩ |
          ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h2, -⟩ | ⟨h6, -⟩
      · exact absurd h₄ (by decide)
      · exact absurd h₄ (by decide)
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr hp)
      · exact absurd h2 (by decide)
      · exact absurd h6 (by decide)
    constructor
    · rintro ⟨hR, hL⟩
      rcases hp with hp | hp | hp
      · exact .inr (.inl ⟨rfl, hp⟩)
      · exact absurd (copyCut_lPort_hub.mpr ⟨hp, rfl⟩) (hL X)
      · exact absurd (copyCut_rPort_hub.mpr ⟨hp, rfl⟩) (hR X)
    · rintro (⟨h', -⟩ | ⟨-, hp⟩ | ⟨h', -⟩)
      · exact absurd h'.symm h02
      · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · have := (copyCut_rPort_hub.mp ht).1
          omega
        · have := (copyCut_lPort_hub.mp ht).1
          omega
      · exact absurd h' h24
  · have hr := δ.rayRef_starAt v p
    rw [hv₃] at hr ⊢
    have hp : p.val = 0 ∨ p.val = 1 := by
      rcases copyCut_rayRef_cases hr with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩ |
          ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩
      · exact absurd h₄ (by decide)
      · exact absurd h₄ (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h2 (by decide)
      · exact .inl hp
      · exact .inr hp
    constructor
    · rintro ⟨hR, hL⟩
      rcases hp with hp | hp
      · exact absurd (copyCut_lPort_wire_r.mpr ⟨hp, rfl⟩) (hL X)
      · exact absurd (copyCut_rPort_wire_r.mpr ⟨hp, rfl⟩) (hR X)
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
      · exact absurd h' h30
      · exact absurd h' h32
      · exact absurd h' h34
  · rw [hv₄]
    constructor
    · rintro ⟨-, hL⟩
      exact .inr (.inr ⟨rfl, fun π hπ => hL π (copyCut_lPort_second.mpr hπ)⟩)
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨-, hL⟩)
      · exact absurd h'.symm h04
      · exact absurd h'.symm h24
      · exact ⟨fun t ht => not_copyCut_rPort_second ht,
          fun t ht => hL t (copyCut_lPort_second.mp ht)⟩

/-- **The principal solution renames the variables of both copies** (support; ledger S0.exec):
the identity on both copies, with the wires and `δ_A` taking the star's input payload, is a
solution, so an instance of the principal one, whose image of each of the copies' variables is
therefore a variable, which the instantiating substitution sends back. -/
theorem copyCut_renaming (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3) :
    ∃ μ : Nat → Term signature, (∀ y, Term.subst μ (δ.solutionAt u v₀ y) = .var y) ∧
      ∀ y, Term.subst μ (δ.solutionAt u v₄ y) = .var y := by
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  have hπ : ∀ {p : Nat} {π : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if δ.map.vertex w % 2 = 1 then Term.var else fun _ => π₀
  have hξo : ∀ w, δ.map.vertex w % 2 = 1 → ξ w = Term.var := fun w hw => by
    show (if δ.map.vertex w % 2 = 1 then Term.var else fun _ => π₀) = Term.var
    rw [ite_eq_left hw]
  have hξe : ∀ w, δ.map.vertex w % 2 = 0 → ξ w = fun _ => π₀ := fun w hw => by
    show (if δ.map.vertex w % 2 = 1 then Term.var else fun _ => π₀) = fun _ => π₀
    rw [ite_eq_right (show ¬ δ.map.vertex w % 2 = 1 by omega)]
  have hξ₀ := hξo v₀ (by omega)
  have hξ₁ := hξe v₁ (by omega)
  have hξ₂ := hξe v₂ (by omega)
  have hξ₃ := hξe v₃ (by omega)
  have hξ₄ := hξo v₄ (by omega)
  have hξ : δ.Solves ξ := by
    refine (copyCut_solves_iff hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄).mpr
      ⟨fun p π hp => ?_, ?_, ?_, fun p π hp => ?_⟩
    · rw [hξ₀, hξ₁, hπ hp, Term.subst_var]
      rfl
    · rw [hξ₁, hξ₂]
    · rw [hξ₂, hξ₃]
    · rw [hξ₃, hξ₄, hπ hp, Term.subst_var]
      rfl
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
  refine ⟨μ, fun y => ?_, fun y => ?_⟩
  · have h := hμ v₀ y
    rw [hξ₀] at h
    exact h.symm
  · have h := hμ v₄ y
    rw [hξ₄] at h
    exact h.symm

/-- **`δ_A`'s input carries both copies' input payloads** (support; ledger S0.exec), under the
principal solution. -/
theorem copyCut_hub_eq (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0) (hv₃ : δ.map.vertex v₃ = 6)
    (hv₄ : δ.map.vertex v₄ = 4 * k + 3) {p₀ : Nat} {π₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀)) :
    Term.subst (δ.solutionAt u v₂) X = Term.subst (δ.solutionAt u v₀) π₀ ∧
      Term.subst (δ.solutionAt u v₂) X = Term.subst (δ.solutionAt u v₄) π₀ := by
  have hsol := (copyCut_solves_iff hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄).mp
    (δ.solves_solutionAt u)
  exact ⟨((hsol.1 p₀ π₀ hp₀).trans hsol.2.1).symm, hsol.2.2.1.trans (hsol.2.2.2 p₀ π₀ hp₀)⟩

/-- **The rays of an output star of a diagram of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): at
each copy, the star's output, at the copy's output site, and its pads, renamed by the solution; at
`δ_A`, its input, carrying the image of `X`. Nothing is frozen. -/
theorem copyCut_outputRay (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {q : δ.Port}
    (hq : q ∈ δ.freePorts) :
    (q.1 = v₀ ∧ ∃ r, f.rayRef k q.2.val = some r ∧
      ((∃ t, r = LocalisedStellar.siteRay false (rootSite 1) t ∧
          δ.outputRay u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) q =
            LocalisedStellar.siteRay false (leafSite 3 .left)
              (Term.subst (δ.solutionAt u v₀) t)) ∨
        (PlainTerm r ∧ PlainTerm (Term.subst (δ.solutionAt u v₀) r) ∧
          δ.outputRay u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) q =
            Term.subst (δ.solutionAt u v₀) r))) ∨
    (q.1 = v₂ ∧ q.2.val = 0 ∧
      δ.outputRay u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) q =
        LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₂) X)) ∨
    (q.1 = v₄ ∧ ∃ r, f.rayRef k q.2.val = some r ∧
      ((∃ t, r = LocalisedStellar.siteRay false (rootSite 1) t ∧
          δ.outputRay u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) q =
            LocalisedStellar.siteRay false (leafSite 3 .right)
              (Term.subst (δ.solutionAt u v₄) t)) ∨
        (PlainTerm r ∧ PlainTerm (Term.subst (δ.solutionAt u v₄) r) ∧
          δ.outputRay u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) q =
            Term.subst (δ.solutionAt u v₄) r))) := by
  obtain ⟨μ, hμ₀, hμ₄⟩ :=
    copyCut_renaming hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  have hhub := (copyCut_hub_eq hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hv₁ hv₂ hv₃ hv₄ hp₀).1
  have hplain₀ : ∀ {r : Term signature}, PlainTerm r →
      PlainTerm (Term.subst (δ.solutionAt u v₀) r) := fun hr => plainTerm_subst_of_inv hμ₀ hr
  have hplain₄ : ∀ {r : Term signature}, PlainTerm r →
      PlainTerm (Term.subst (δ.solutionAt u v₄) r) := fun hr => plainTerm_subst_of_inv hμ₄ hr
  obtain ⟨v, p⟩ := q
  have hr := δ.rayRef_starAt v p
  rcases (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄
      hcases).mp hq with ⟨rfl, hnot⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hnot⟩
  · rw [hv₀, copyCut_rayRef_first] at hr
    refine .inl ⟨rfl, ?_⟩
    rcases relocate_arrow_rays hA hf ρ₀ hr with ⟨π, -, hfp, -⟩ | ⟨t, he, hfp, ht⟩ | ⟨hpl, hfp⟩
    · exact absurd hfp (hnot π)
    · refine ⟨_, hfp, .inl ⟨t, rfl, ?_⟩⟩
      rw [LinkDiagram.outputRay_eq]
      show LocalisedStellar.freezeRay _ (Term.subst _ ((δ.starAt _).2 p)) = _
      rw [he, LocalisedStellar.subst_siteRay, hρ₀o]
      exact freezeRay_siteRay (not_cutSites_par (.inl rfl)) (hplain₀ ht)
    · refine ⟨_, hfp, .inr ⟨hpl, hplain₀ hpl, ?_⟩⟩
      rw [LinkDiagram.outputRay_eq]
      exact freezeRay_of_plain (hplain₀ hpl)
  · rw [hv₂] at hr
    have he : (δ.starAt v).2 p = LocalisedStellar.siteRay true (rootSite 0) X := by
      rcases copyCut_rayRef_cases hr with ⟨h₄, -⟩ | ⟨h₄, -⟩ |
          ⟨-, ⟨-, he⟩ | ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h2, -⟩ | ⟨h6, -⟩
      · exact absurd h₄ (by decide)
      · exact absurd h₄ (by decide)
      · exact he
      · exact absurd (hp0.symm.trans hp) (by decide)
      · exact absurd (hp0.symm.trans hp) (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h6 (by decide)
    refine .inr (.inl ⟨rfl, hp0, ?_⟩)
    rw [LinkDiagram.outputRay_eq]
    show LocalisedStellar.freezeRay _ (Term.subst _ ((δ.starAt _).2 p)) = _
    rw [he, LocalisedStellar.subst_siteRay]
    refine freezeRay_siteRay (not_cutSites_par (.inr (.inr rfl))) ?_
    rw [hhub]
    exact hplain₀ (plainTerm_of_typed_rayRef hf.typed hp₀)
  · rw [hv₄, copyCut_rayRef_second] at hr
    refine .inr (.inr ⟨rfl, ?_⟩)
    rcases relocate_arrow_rays hA hf ρ₁ hr with ⟨π, -, hfp, -⟩ | ⟨t, he, hfp, ht⟩ | ⟨hpl, hfp⟩
    · exact absurd hfp (hnot π)
    · refine ⟨_, hfp, .inl ⟨t, rfl, ?_⟩⟩
      rw [LinkDiagram.outputRay_eq]
      show LocalisedStellar.freezeRay _ (Term.subst _ ((δ.starAt _).2 p)) = _
      rw [he, LocalisedStellar.subst_siteRay, hρ₁o]
      exact freezeRay_siteRay (not_cutSites_par (.inr (.inl rfl))) (hplain₄ ht)
    · refine ⟨_, hfp, .inr ⟨hpl, hplain₄ hpl, ?_⟩⟩
      rw [LinkDiagram.outputRay_eq]
      exact freezeRay_of_plain (hplain₄ hpl)

/-- **The site rays of an output star of `(f ⅋ f) ∘ δ_A`, with their ports** (support; ledger
S0.exec): `δ_A`'s input, carrying the image of `X`, and each copy's output, renamed. -/
theorem copyCut_outputStar_siteRay (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    {j : Fin (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).1}
    {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hj : (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
      LocalisedStellar.siteRay c ℓ w) :
    (c = true ∧ ℓ = rootSite 0 ∧ w = Term.subst (δ.solutionAt u v₂) X ∧
        (δ.freePortAt u _ j).1 = v₂ ∧ (δ.freePortAt u _ j).2.val = 0) ∨
      (c = false ∧ ℓ = leafSite 3 .left ∧ (δ.freePortAt u _ j).1 = v₀ ∧ ∃ t,
        f.rayRef k (δ.freePortAt u _ j).2.val =
          some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
        w = Term.subst (δ.solutionAt u v₀) t) ∨
      (c = false ∧ ℓ = leafSite 3 .right ∧ (δ.freePortAt u _ j).1 = v₄ ∧ ∃ t,
        f.rayRef k (δ.freePortAt u _ j).2.val =
          some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
        w = Term.subst (δ.solutionAt u v₄) t) := by
  rw [LinkDiagram.outputStar_apply] at hj
  rcases copyCut_outputRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases
      (δ.freePortAt_mem u _ j) with
    ⟨h₁, r, hr, ⟨t, rfl, he⟩ | ⟨-, hpl, he⟩⟩ | ⟨h₁, h₂, he⟩ |
      ⟨h₁, r, hr, ⟨t, rfl, he⟩ | ⟨-, hpl, he⟩⟩
  · rw [he] at hj
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hj
    exact .inr (.inl ⟨rfl, rfl, h₁, t, hr, rfl⟩)
  · rw [he] at hj
    rw [hj] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · rw [he] at hj
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hj
    exact .inl ⟨rfl, rfl, rfl, h₁, h₂⟩
  · rw [he] at hj
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hj
    exact .inr (.inr ⟨rfl, rfl, h₁, t, hr, rfl⟩)
  · rw [he] at hj
    rw [hj] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain

/-- **The output star holds `δ_A`'s input, carrying the image of `X`** (support; ledger S0.exec).
-/
theorem copyCut_outputStar_input (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) :
    ∃ j, (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
      LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₂) X) := by
  have hr : (copyCutUnion a ρ₀ ρ₁ f).rayRef (δ.map.vertex v₂) 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) X) := by
    rw [hv₂]
    exact copyCut_rayRef_hub 0
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v₂)).symm] at hr
  obtain ⟨i, -, hi⟩ := exists_of_starRayAt hr
  have hq : (⟨v₂, i⟩ : δ.Port) ∈ δ.freePorts :=
    (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄ hcases).mpr
      (.inr (.inl ⟨rfl, hi⟩))
  obtain ⟨j, hj⟩ :=
    δ.exists_freePortAt u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) hq
  refine ⟨j, ?_⟩
  rw [LinkDiagram.outputStar_apply, hj]
  rcases copyCut_outputRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases
      hq with ⟨h', -⟩ | ⟨-, -, he⟩ | ⟨h', -⟩
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₀, hv₂] at this
    omega
  · exact he
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₂, hv₄] at this
    omega

/-- **The output star holds the first copy's output, renamed** (support; ledger S0.exec). -/
theorem copyCut_outputStar_left (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {p : Nat} {t : Term signature}
    (hp : f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t)) :
    ∃ j, (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
      LocalisedStellar.siteRay false (leafSite 3 .left) (Term.subst (δ.solutionAt u v₀) t) := by
  have hr : (copyCutUnion a ρ₀ ρ₁ f).rayRef (δ.map.vertex v₀) p =
      some (LocalisedStellar.siteRay false (leafSite 3 .left) t) := by
    rw [hv₀, copyCut_rayRef_first, relocate_rayRef_siteRay ρ₀ hp, hρ₀o]
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v₀)).symm] at hr
  obtain ⟨i, -, rfl⟩ := exists_of_starRayAt hr
  have hq : (⟨v₀, i⟩ : δ.Port) ∈ δ.freePorts := by
    refine (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄
      hcases).mpr (.inl ⟨rfl, fun π hπ => ?_⟩)
    rw [hp] at hπ
    exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hπ)).1 (by decide)
  obtain ⟨j, hj⟩ :=
    δ.exists_freePortAt u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) hq
  refine ⟨j, ?_⟩
  rw [LinkDiagram.outputStar_apply, hj]
  rcases copyCut_outputRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases
      hq with ⟨-, r, hr', ⟨t', rfl, he⟩ | ⟨hpl, -, -⟩⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · rw [he]
    rw [hp] at hr'
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rfl
  · rw [hp] at hr'
    rw [← Option.some.inj hr'] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₀, hv₂] at this
    omega
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₀, hv₄] at this
    omega

/-- **The output star holds the second copy's output, renamed** (support; ledger S0.exec). -/
theorem copyCut_outputStar_right (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {p : Nat} {t : Term signature}
    (hp : f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t)) :
    ∃ j, (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
      LocalisedStellar.siteRay false (leafSite 3 .right) (Term.subst (δ.solutionAt u v₄) t) := by
  have hr : (copyCutUnion a ρ₀ ρ₁ f).rayRef (δ.map.vertex v₄) p =
      some (LocalisedStellar.siteRay false (leafSite 3 .right) t) := by
    rw [hv₄, copyCut_rayRef_second, relocate_rayRef_siteRay ρ₁ hp, hρ₁o]
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v₄)).symm] at hr
  obtain ⟨i, -, rfl⟩ := exists_of_starRayAt hr
  have hq : (⟨v₄, i⟩ : δ.Port) ∈ δ.freePorts := by
    refine (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄
      hcases).mpr (.inr (.inr ⟨rfl, fun π hπ => ?_⟩))
    rw [hp] at hπ
    exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hπ)).1 (by decide)
  obtain ⟨j, hj⟩ :=
    δ.exists_freePortAt u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) hq
  refine ⟨j, ?_⟩
  rw [LinkDiagram.outputStar_apply, hj]
  rcases copyCut_outputRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases
      hq with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, r, hr', ⟨t', rfl, he⟩ | ⟨hpl, -, -⟩⟩
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₀, hv₄] at this
    omega
  · exfalso
    have := congrArg δ.map.vertex h'
    simp only at this
    rw [hv₂, hv₄] at this
    omega
  · rw [he]
    rw [hp] at hr'
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rfl
  · rw [hp] at hr'
    rw [← Option.some.inj hr'] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain

/-- **One ray of each signed site in an output star of `(f ⅋ f) ∘ δ_A`** (support; ledger
S0.exec). -/
theorem copyCut_outputStar_uniq (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    {j j' : Fin (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).1}
    {c : Bool} {ℓ : StableSite} {w w' : Term signature}
    (hj : (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
      LocalisedStellar.siteRay c ℓ w)
    (hj' : (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j' =
      LocalisedStellar.siteRay c ℓ w') : j = j' := by
  refine δ.freePortAt_injective u _ ?_
  rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄
      hcases hj with
    ⟨-, rfl, -, h₁, h₂⟩ | ⟨-, rfl, h₁, t, ht, -⟩ | ⟨-, rfl, h₁, t, ht, -⟩ <;>
  rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄
      hcases hj' with
    ⟨-, h, -, h₁', h₂'⟩ | ⟨-, h, h₁', t', ht', -⟩ | ⟨-, h, h₁', t', ht', -⟩
  · exact δ.port_ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact δ.port_ext (h₁.trans h₁'.symm) (arrow_ray_unique hA hf ht ht')
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact δ.port_ext (h₁.trans h₁'.symm) (arrow_ray_unique hA hf ht ht')

/-- **An output star of `(f ⅋ f) ∘ δ_A` has the shape with the two copies' outputs** (support;
ledger S0.sequent): `δ_A`'s input and the two copies' outputs, once each, and pads. -/
theorem copyCut_starShape (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [leafSite 3 .left, leafSite 3 .right]
      (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))) := by
  obtain ⟨v₀, v₁, v₂, v₃, v₄, k, hv₀, hk, hv₁, hv₂, hv₃, hv₄, hcases⟩ :=
    copyCut_line hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  refine ⟨fun {j c ℓ w} hj => ?_, ?_, fun o ho => ?_, fun hj hj' =>
    copyCut_outputStar_uniq hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases hj
      hj'⟩
  · rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁ hv₂ hv₃ hv₄
        hcases hj with ⟨hc, hℓ, -⟩ | ⟨hc, hℓ, -⟩ | ⟨hc, hℓ, -⟩
    · exact .inl ⟨hc, hℓ⟩
    · exact .inr ⟨hc, by rw [hℓ]; simp⟩
    · exact .inr ⟨hc, by rw [hℓ]; simp⟩
  · obtain ⟨j, hj⟩ := copyCut_outputStar_input hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁
      hv₂ hv₃ hv₄ hcases
    exact ⟨j, _, hj⟩
  · rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨j, hj⟩ := copyCut_outputStar_left hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁
        hv₂ hv₃ hv₄ hcases hq₀
      exact ⟨j, _, hj⟩
    · rcases List.mem_singleton.mp ho with rfl
      obtain ⟨j, hj⟩ := copyCut_outputStar_right hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk
        hv₁ hv₂ hv₃ hv₄ hcases hq₀
      exact ⟨j, _, hj⟩

/-- **The joint tuples of an output star of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.sequent; DT
report §1.8 (b), l. 282: "R_{(f⅋f)∘δ}(c) = R_f(c)²"): the pairs of tuples of the star `k` of `f`
that the diagram passes through, in both copies, with one input value. Through the sorted
grounding of the principal solution, one copy at a time (⇒), and through principality (⇐): two
sorted ground instances of the star, one per copy, with the wires and `δ_A` taking their common
input value, are a solution of the diagram, so an instance of the principal one. The two copies'
outputs are instantiated independently: the shared index `k` is not a shared value. -/
theorem copyCut_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLl : L.sites (leafSite 3 .left)) (hLlB : L.sortAt (leafSite 3 .left) = some B)
    (hLr : L.sites (leafSite 3 .right)) (hLrB : L.sortAt (leafSite 3 .right) = some B)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {s : RawStar signature}
    (hs : f k = some s) (v : Nat → Term signature) :
    StarJointRel S L (rootSite 0) [leafSite 3 .left, leafSite 3 .right]
        (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))) v ↔
      StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues (v 0) (v 1)) ∧
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
          (pairValues (v 0) (v 2)) := by
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
  obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
  have hin_eq : ∀ {p : Nat} {π : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun h => by
    obtain rfl := arrow_ray_unique hA hf h hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans hp₀))).2.2
  have hout_eq : ∀ {p : Nat} {t : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) → t = t₀ := fun h => by
    obtain rfl := arrow_ray_unique hA hf h hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans hq₀))).2.2
  have hstar : ∀ (j : Fin s.1), f.rayRef k j.val = some (s.2 j) := fun j => by
    rw [rayRef_eq_rayAt hs, starRayAt_val]
  obtain ⟨hhub₀, hhub₄⟩ :=
    copyCut_hub_eq hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hv₁ hv₂ hv₃ hv₄ hp₀
  constructor
  · rintro ⟨Γ, hΓ, τ, hτ, hin, hout⟩
    obtain ⟨Γf, hΓf⟩ := arrow_typed hf hk
    have hΓs : ∀ j, RayTyped S (arrowLocation κ a b) Γf (s.2 j) := fun j => hΓf j.val _ (hstar j)
    have hπk : InT S (restrictCtx Γf s) A π₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ RayTyped.restrictCtx hΓs i₀)
    have htk : InT S (restrictCtx Γf s) B t₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hB)
        (hi₁ ▸ RayTyped.restrictCtx hΓs i₁)
    obtain ⟨j₀, hj₀⟩ := copyCut_outputStar_input hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁
      hv₂ hv₃ hv₄ hcases
    obtain ⟨j₁, hj₁⟩ := copyCut_outputStar_left hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁
      hv₂ hv₃ hv₄ hcases hq₀
    obtain ⟨j₂, hj₂⟩ := copyCut_outputStar_right hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁
      hv₂ hv₃ hv₄ hcases hq₀
    have hv0 : Term.subst τ (Term.subst (δ.solutionAt u v₂) X) = v 0 := hin j₀ _ hj₀
    have hv1 : Term.subst τ (Term.subst (δ.solutionAt u v₀) t₀) = v 1 :=
      hout 0 (by decide) j₁ _ hj₁
    have hv2 : Term.subst τ (Term.subst (δ.solutionAt u v₄) t₀) = v 2 :=
      hout 1 (by decide) j₂ _ hj₂
    have hA0 : IsValue S A (v 0) := by
      rw [← hv0]
      exact isValue_subst_of_closedSorted hτ (inT_of_rayTyped hLA (hj₀ ▸ hΓ j₀))
    have hB1 : IsValue S B (v 1) := by
      rw [← hv1]
      exact isValue_subst_of_closedSorted hτ (inT_of_rayTyped hLlB (hj₁ ▸ hΓ j₁))
    have hB2 : IsValue S B (v 2) := by
      rw [← hv2]
      exact isValue_subst_of_closedSorted hτ (inT_of_rayTyped hLrB (hj₂ ▸ hΓ j₂))
    -- one copy at a time: the sorted grounding of its renaming
    have side : ∀ (w : Fin δ.graph.vertexCount) (y : Term signature),
        Term.subst τ (Term.subst (δ.solutionAt u w) π₀) = v 0 →
        Term.subst τ (Term.subst (δ.solutionAt u w) t₀) = y → IsValue S B y →
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues (v 0) y) := by
      intro w y e0 ey hy
      let ξ : Nat → Term signature := fun z => Term.subst τ (δ.solutionAt u w z)
      have hξ : ∀ t : Term signature,
          Term.subst ξ t = Term.subst τ (Term.subst (δ.solutionAt u w) t) :=
        fun t => (SourceDualDescent.subst_subst τ _ t).symm
      refine ⟨restrictCtx Γf s, RayTyped.restrictCtx hΓs, O.sortedGrounding (restrictCtx Γf s) ξ,
        O.closedSorted_sortedGrounding (fun x s' hx => sortInhabited_of_restrictCtx hΓs hx) ξ,
        fun j π hj => ?_, fun n hn j t hj => ?_⟩
      · have hπ : π = π₀ := hin_eq (by rw [hstar j, hj])
        subst hπ
        show _ = v 0
        rw [O.subst_sortedGrounding_of_isValue hπk (by rw [hξ, e0]; exact hA0), hξ, e0]
      · have hn0 : n = 0 := by simp at hn; exact hn
        subst hn0
        have ht : t = t₀ := hout_eq (by rw [hstar j, hj]; rfl)
        subst ht
        show _ = y
        rw [O.subst_sortedGrounding_of_isValue htk (by rw [hξ, ey]; exact hy), hξ, ey]
    exact ⟨side v₀ (v 1) (by rw [← hhub₀]; exact hv0) hv1 hB1,
      side v₄ (v 2) (by rw [← hhub₄]; exact hv0) hv2 hB2⟩
  · rintro ⟨⟨Γ₁, hΓ₁, θ₁, hθ₁, hin₁, hout₁⟩, ⟨Γ₂, hΓ₂, θ₂, hθ₂, hin₂, hout₂⟩⟩
    have e₁ : Term.subst θ₁ π₀ = v 0 := hin₁ i₀ π₀ hi₀
    have e₂ : Term.subst θ₂ π₀ = v 0 := hin₂ i₀ π₀ hi₀
    have f₁ : Term.subst θ₁ t₀ = v 1 := hout₁ 0 (by decide) i₁ t₀ hi₁
    have f₂ : Term.subst θ₂ t₀ = v 2 := hout₂ 0 (by decide) i₁ t₀ hi₁
    have hA0 : IsValue S A (v 0) := by
      rw [← e₁]
      exact isValue_subst_of_closedSorted hθ₁
        (inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ hΓ₁ i₀))
    have hB1 : IsValue S B (v 1) := by
      rw [← f₁]
      exact isValue_subst_of_closedSorted hθ₁
        (inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hi₁ ▸ hΓ₁ i₁))
    have hB2 : IsValue S B (v 2) := by
      rw [← f₂]
      exact isValue_subst_of_closedSorted hθ₂
        (inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hi₁ ▸ hΓ₂ i₁))
    let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
      if δ.map.vertex w = 4 * k + 1 then θ₁ else if δ.map.vertex w = 4 * k + 3 then θ₂
      else fun _ => v 0
    have hξ₀ : ξ v₀ = θ₁ := by
      show (if δ.map.vertex v₀ = 4 * k + 1 then θ₁ else if δ.map.vertex v₀ = 4 * k + 3 then θ₂
        else fun _ => v 0) = θ₁
      rw [hv₀, ite_eq_left rfl]
    have hξ₄ : ξ v₄ = θ₂ := by
      show (if δ.map.vertex v₄ = 4 * k + 1 then θ₁ else if δ.map.vertex v₄ = 4 * k + 3 then θ₂
        else fun _ => v 0) = θ₂
      rw [hv₄, ite_eq_right (show ¬ 4 * k + 3 = 4 * k + 1 by omega), ite_eq_left rfl]
    have hξc : ∀ w, δ.map.vertex w % 2 = 0 → ξ w = fun _ => v 0 := fun w hw => by
      show (if δ.map.vertex w = 4 * k + 1 then θ₁ else if δ.map.vertex w = 4 * k + 3 then θ₂
        else fun _ => v 0) = fun _ => v 0
      rw [ite_eq_right (show ¬ δ.map.vertex w = 4 * k + 1 by omega),
        ite_eq_right (show ¬ δ.map.vertex w = 4 * k + 3 by omega)]
    have hξ₁ := hξc v₁ (by omega)
    have hξ₂ := hξc v₂ (by omega)
    have hξ₃ := hξc v₃ (by omega)
    have hξ : δ.Solves ξ := by
      refine (copyCut_solves_iff hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 hv₀ hv₁ hv₂ hv₃ hv₄).mpr
        ⟨fun p π hp => ?_, ?_, ?_, fun p π hp => ?_⟩
      · rw [hξ₀, hξ₁, hin_eq hp, e₁]
        rfl
      · rw [hξ₁, hξ₂]
      · rw [hξ₂, hξ₃]
      · rw [hξ₃, hξ₄, hin_eq hp, e₂]
        rfl
    obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
    have hval : ∀ (w : Fin δ.graph.vertexCount) (t : Term signature),
        Term.subst μ (Term.subst (δ.solutionAt u w) t) = Term.subst (ξ w) t := fun w t => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun z _ => (hμ w z).symm
    obtain ⟨ΓO, hΓO⟩ := SiteChain.outputStar_starTyped
      (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne)
      (copyCutSorted hB hLi hLA hLl hLlB hLr hLrB (hinh A)) O K hinh hδ u
    refine ⟨restrictCtx ΓO _, RayTyped.restrictCtx hΓO, O.sortedGrounding (restrictCtx ΓO _) μ,
      O.closedSorted_sortedGrounding (fun x s' hx => sortInhabited_of_restrictCtx hΓO hx) μ,
      fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
    · rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁ hv₂ hv₃
          hv₄ hcases hj with ⟨-, -, rfl, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
      · have hT : InT S (restrictCtx ΓO _) A (Term.subst (δ.solutionAt u v₂) X) :=
          inT_of_rayTyped hLA (hj ▸ RayTyped.restrictCtx hΓO j)
        have hv : Term.subst μ (Term.subst (δ.solutionAt u v₂) X) = v 0 := by
          rw [hval, hξ₂]
          rfl
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hv]; exact hA0), hv]
      · cases hc
      · cases hc
    · rcases (show n = 0 ∨ n = 1 by simp at hn; omega) with rfl | rfl
      · have hj' : (δ.outputStar u
            (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
            LocalisedStellar.siteRay false (leafSite 3 .left) t' := hj
        show _ = v 1
        rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁ hv₂ hv₃
            hv₄ hcases hj' with ⟨hc, -⟩ | ⟨-, -, -, t, ht, rfl⟩ | ⟨-, hℓ, -⟩
        · cases hc
        · have hT : InT S (restrictCtx ΓO _) B (Term.subst (δ.solutionAt u v₀) t) :=
            inT_of_rayTyped hLlB (hj' ▸ RayTyped.restrictCtx hΓO j)
          obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs _).symm.trans ht)
          have hv : Term.subst μ (Term.subst (δ.solutionAt u v₀) t) = v 1 := by
            rw [hval, hξ₀]
            exact hout₁ 0 (by decide) i t hi
          rw [O.subst_sortedGrounding_of_isValue hT (by rw [hv]; exact hB1), hv]
        · exact absurd hℓ (by decide)
      · have hj' : (δ.outputStar u
            (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
            LocalisedStellar.siteRay false (leafSite 3 .right) t' := hj
        show _ = v 2
        rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ.2 u hv₀ hk hv₁ hv₂ hv₃
            hv₄ hcases hj' with ⟨hc, -⟩ | ⟨-, hℓ, -⟩ | ⟨-, -, -, t, ht, rfl⟩
        · cases hc
        · exact absurd hℓ (by decide)
        · have hT : InT S (restrictCtx ΓO _) B (Term.subst (δ.solutionAt u v₄) t) :=
            inT_of_rayTyped hLrB (hj' ▸ RayTyped.restrictCtx hΓO j)
          obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs _).symm.trans ht)
          have hv : Term.subst μ (Term.subst (δ.solutionAt u v₄) t) = v 2 := by
            rw [hval, hξ₄]
            exact hout₂ 0 (by decide) i t hi
          rw [O.subst_sortedGrounding_of_isValue hT (by rw [hv]; exact hB2), hv]

end CopyCutStars

/-! ## The executions of `(f ⅋ f) ∘ δ_A` -/

section CopyCutExecutions

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation} {E : RawConstellation signature}

/-- **Two stars of an R_c-shaped `f` whose joint tuples share an input value are one** (support;
ledger S0.H3c): their input guards have a common instance, and the guards of distinct stars do
not unify (`arrow_guards_apart`). -/
theorem eq_of_starJointRel_input (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} {s s' : RawStar signature} (hs : f k = some s) (hs' : f k' = some s')
    {v v' : Nat → Term signature}
    (h : StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s v)
    (h' : StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s' v')
    (h0 : v 0 = v' 0) : k = k' := by
  obtain ⟨-, -, θ, -, hin, -⟩ := h
  obtain ⟨-, -, θ', -, hin', -⟩ := h'
  obtain ⟨p, π, hp⟩ := arrow_input_exists hA hf (k := k) (by rw [hs]; rfl)
  obtain ⟨p', π', hp'⟩ := arrow_input_exists hA hf (k := k') (by rw [hs']; rfl)
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨i', hi', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs' p').symm.trans hp')
  have hunif : LocalisedStellar.Unifiable π π' :=
    ⟨θ, θ', by rw [hin i π hi, hin' i' π' hi', h0]⟩
  exact Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp hp' hunif

/-- **Every star of `f` keys an occurrence of every execution of `(f ⅋ f) ∘ δ_A`** (support;
ledger S0.exec): the path through it, in both copies, is a correct saturated diagram, so the class
of a representative, whose star in the first slot is the same. -/
theorem copyCut_exists_occurrence (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {rep : E.Occurrence → LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    {k : Nat} (hk : (f k).isSome = true) :
    ∃ (o : E.Occurrence) (v₀ : Fin (rep o).graph.vertexCount),
      (rep o).map.vertex v₀ = 4 * k + 1 := by
  let C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne
  obtain ⟨hc, -, θ, hθ⟩ := copyCut_choice (hρ₀i := hρ₀i) (hρ₀o := hρ₀o) (hρ₁i := hρ₁i)
    (hρ₁o := hρ₁o) (hA := hA) (hf := hf) (hne := hne) (copyCut_isSome_first hk)
    (copyCutSlot_first k)
  obtain ⟨δ, hδ, hvert⟩ := C.exists_chainDiagram (show 0 < 5 by decide) hc hθ
  obtain ⟨o, ho⟩ := hcov δ hδ
  obtain ⟨w, hw⟩ := C.exists_slot_zero hδ.2
  obtain ⟨w', hw'⟩ := C.exists_slot_zero (hcs o).2
  have hs := C.sameSlots_of_isoRel (hcs o).2 ho w w' (hw.trans hw'.symm)
  refine ⟨o, w', ?_⟩
  rw [← hs, hvert w, hw]
  rfl

/-- **Every execution of `(f ⅋ f) ∘ δ_A`, star by star** (support; ledger S0.exec; DT report
§1.8 (b), l. 282): for every representative and every principal solution that `IsExecution` admits,
each star of the execution has the joint shape with the two copies' outputs, and its joint tuples
are the pairs of tuples of the star `k` of `f` of its class with one input value; and two
occurrences whose classes pass through one star of `f` are one. -/
theorem copyCut_execution_stars (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLl : L.sites (leafSite 3 .left)) (hLlB : L.sortAt (leafSite 3 .left) = some B)
    (hLr : L.sites (leafSite 3 .right)) (hLrB : L.sortAt (leafSite 3 .right) = some B)
    {rep : E.Occurrence → LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant
        ((rep o).outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])))) :
    (∀ o : E.Occurrence, ∃ (k : Nat) (s : RawStar signature) (v₀ : Fin (rep o).graph.vertexCount),
      f k = some s ∧ (rep o).map.vertex v₀ = 4 * k + 1 ∧
      StarShape (rootSite 0) [leafSite 3 .left, leafSite 3 .right] (E.starAt o) ∧
      ∀ v, StarJointRel S L (rootSite 0) [leafSite 3 .left, leafSite 3 .right] (E.starAt o) v ↔
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
            (pairValues (v 0) (v 1)) ∧
          StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
            (pairValues (v 0) (v 2))) ∧
    ∀ (o o' : E.Occurrence) (k : Nat) (v₀ : Fin (rep o).graph.vertexCount)
      (v₀' : Fin (rep o').graph.vertexCount), (rep o).map.vertex v₀ = 4 * k + 1 →
        (rep o').map.vertex v₀' = 4 * k + 1 → o = o' := by
  refine ⟨fun o => ?_, fun o o' k v₀ v₀' h h' => ?_⟩
  · obtain ⟨u, hu⟩ := hvar o
    obtain ⟨v₀, v₁, v₂, v₃, v₄, k, hv₀, hk, hv₁, hv₂, hv₃, hv₄, hcases⟩ :=
      copyCut_line hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs o)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    refine ⟨k, s, v₀, hs, hv₀,
      (copyCut_starShape hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs o) u).variant hu.symm,
      fun v => ?_⟩
    rw [← copyCut_starJointRel_iff O K hinh hρ₀i hρ₀o hρ₁i hρ₁o hA hB hf hne hLi hLA hLl hLlB hLr
      hLrB (hcs o) u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases hs v]
    exact ⟨StarJointRel.variant S hu, StarJointRel.variant S hu.symm⟩
  · refine hiso o o' ((copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).isoRel_of_slot_zero
      copyCut_keyedBy (hcs o) (hcs o') ?_ ?_ (h.trans h'.symm))
    · show copyCutSlot _ = 0
      rw [h, copyCutSlot_first]
    · show copyCutSlot _ = 0
      rw [h', copyCutSlot_first]

/-- **Every execution of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec; DT report §1.8 (b), l. 282:
"R_{(f⅋f)∘δ}(c) = R_f(c)²"; the review of #486: the relations "for every IsExecution, preserving
output correlations and pads/renaming"): for every representative and every principal solution
that `IsExecution` admits, the execution has the joint shape with the two copies' outputs,
well-shaped splits and a star, and its joint relation is the pairs of tuples of `R_f` with one
input value. Such a pair comes from one star of `f` (`eq_of_starJointRel_input`), so from one
class; the splits are well-shaped as for the one-cut composites (`oneCut_execution`). -/
theorem copyCut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLl : L.sites (leafSite 3 .left)) (hLlB : L.sortAt (leafSite 3 .left) = some B)
    (hLr : L.sites (leafSite 3 .right)) (hLrB : L.sortAt (leafSite 3 .right) = some B)
    (hE : WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
      (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E)
    (hET : Typed S L E) :
    JointShape (rootSite 0) [leafSite 3 .left, leafSite 3 .right] E ∧ SplitsWellShaped L E ∧
      (∃ k, Occurs E k) ∧
      ∀ v, JointRel S L (rootSite 0) [leafSite 3 .left, leafSite 3 .right] E v ↔
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) (v 1) ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) (v 2) := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := hE
  obtain ⟨per, keyinj⟩ := copyCut_execution_stars O K hinh hρ₀i hρ₀o hρ₁i hρ₁o hA hB hf hne hLi
    hLA hLl hLlB hLr hLrB hcs hiso hvar
  have hfsh := arrowShape_of_rcShaped hA hB hf
  have hJS : JointShape (rootSite 0) [leafSite 3 .left, leafSite 3 .right] E :=
    JointShape.of_starShape fun k s hk => by
      obtain ⟨-, -, -, -, -, hsh, -⟩ := per ⟨k, by rw [hk]; rfl⟩
      rwa [starAt_eq_of_eq_some hk] at hsh
  refine ⟨hJS, ⟨fun k d _ p p' g g' h h' => hJS.uniq h h',
    fun k k' d hk hk' hne' p p' g g' h h' hu => ?_,
    fun k d d' hd hd' =>
      (eq_of_isAlternative_joint hJS hd).trans (eq_of_isAlternative_joint hJS hd').symm,
    fun k k' d s s' _ _ hs hs' => ?_⟩, ?_, fun v => ?_⟩
  · obtain rfl := eq_of_isAlternative_joint hJS hk
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h')
    obtain ⟨κ₁, s₁, v₁, hs₁, hv₁, hsh, hrel⟩ := per ⟨k, by rw [hs]; rfl⟩
    obtain ⟨κ₂, s₂, v₂, hs₂, hv₂, hsh', hrel'⟩ := per ⟨k', by rw [hs']; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hsh hrel
    rw [starAt_eq_of_eq_some hs'] at hsh' hrel'
    obtain ⟨Γ, hΓ⟩ := hET k s hs
    obtain ⟨Γ', hΓ'⟩ := hET k' s' hs'
    have h₀ := h
    have h₀' := h'
    unfold GuardAt at h₀ h₀'
    rw [rayRef_eq_rayAt hs] at h₀
    rw [rayRef_eq_rayAt hs'] at h₀'
    obtain ⟨jg, hjg, -⟩ := exists_of_starRayAt h₀
    obtain ⟨jg', hjg', -⟩ := exists_of_starRayAt h₀'
    have hg : InT S (restrictCtx Γ s) A g :=
      inT_of_rayTyped hLA (hjg ▸ RayTyped.restrictCtx hΓ jg)
    have hg' : InT S (restrictCtx Γ' s') A g' :=
      inT_of_rayTyped hLA (hjg' ▸ RayTyped.restrictCtx hΓ' jg')
    obtain ⟨α, β, hαβ⟩ := hu
    have hθ := O.closedSorted_sortedGrounding (Γ := restrictCtx Γ s)
      (fun x s₀ hx => sortInhabited_of_restrictCtx hΓ hx) α
    have hθ' := O.closedSorted_sortedGrounding (Γ := restrictCtx Γ' s')
      (fun x s₀ hx => sortInhabited_of_restrictCtx hΓ' hx) β
    have heq : Term.subst (O.sortedGrounding (restrictCtx Γ s) α) g =
        Term.subst (O.sortedGrounding (restrictCtx Γ' s') β) g' := by
      rw [O.subst_sortedGrounding_of_inT hg, O.subst_sortedGrounding_of_inT hg', hαβ]
    obtain ⟨w, hw, hwg⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ) hθ
    obtain ⟨w', hw', hwg'⟩ := hsh'.exists_starJointRel S (RayTyped.restrictCtx hΓ') hθ'
    have hw0 : w 0 = w' 0 := by rw [← hwg jg g hjg, ← hwg' jg' g' hjg', heq]
    obtain rfl : κ₁ = κ₂ :=
      eq_of_starJointRel_input hA hf hs₁ hs₂ ((hrel w).mp hw).1 ((hrel' w').mp hw').1 hw0
    exact hne' (congrArg Subtype.val (keyinj ⟨k, _⟩ ⟨k', _⟩ κ₁ v₁ v₂ hv₁ hv₂))
  · obtain ⟨-, -, -, -, -, hsh, -⟩ := per ⟨k, by rw [hs]; rfl⟩
    obtain ⟨-, -, -, -, -, hsh', -⟩ := per ⟨k', by rw [hs']; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hsh
    rw [starAt_eq_of_eq_some hs'] at hsh'
    exact hsh.evenProfiles hsh'
  · obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨o, -, -⟩ :=
      copyCut_exists_occurrence hρ₀i hρ₀o hρ₁i hρ₁o hA hf ⟨k₀, hk₀⟩ hcs hcov hk₀
    exact ⟨o.val, o.property⟩
  · constructor
    · rintro ⟨k, s, hk, hsv⟩
      obtain ⟨κ₁, s₁, -, hs₁, -, -, hrel⟩ := per ⟨k, by rw [hk]; rfl⟩
      rw [starAt_eq_of_eq_some hk] at hrel
      obtain ⟨h₁, h₂⟩ := (hrel v).mp hsv
      exact ⟨(jointRel_singleton_iff hfsh (pairValues (v 0) (v 1))).mp ⟨κ₁, s₁, hs₁, h₁⟩,
        (jointRel_singleton_iff hfsh (pairValues (v 0) (v 2))).mp ⟨κ₁, s₁, hs₁, h₂⟩⟩
    · rintro ⟨hx₁, hx₂⟩
      obtain ⟨κ₁, s₁, hs₁, h₁⟩ :=
        (jointRel_singleton_iff hfsh (pairValues (v 0) (v 1))).mpr hx₁
      obtain ⟨κ₂, s₂, hs₂, h₂⟩ :=
        (jointRel_singleton_iff hfsh (pairValues (v 0) (v 2))).mpr hx₂
      obtain rfl : κ₁ = κ₂ := eq_of_starJointRel_input hA hf hs₁ hs₂ h₁ h₂ rfl
      rw [hs₁] at hs₂
      cases hs₂
      obtain ⟨o, v₀, hv₀⟩ := copyCut_exists_occurrence hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hcs hcov
        (k := κ₁) (by rw [hs₁]; rfl)
      obtain ⟨κ₃, s₃, v₀', hs₃, hv₀', -, hrel⟩ := per o
      have hvv : v₀ = v₀' := (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).vertex_eq_of_slot
        (hcs o).2 (show copyCutSlot _ = copyCutSlot _ by
          rw [hv₀, hv₀', copyCutSlot_first, copyCutSlot_first])
      subst hvv
      have hκ : κ₃ = κ₁ := by omega
      subst hκ
      rw [hs₃] at hs₁
      cases hs₁
      exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel v).mpr ⟨h₁, h₂⟩⟩

end CopyCutExecutions

/-! ## The copy law, and the target -/

section CopyLaw

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **D-4, the copy law** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire, L.hMGU; DT
report §0, ll. 54–61, and §1.8, ll. 268–300; DT/GC record 7236434619 §1, as VDT corrects it,
7238091634; the review of #488: "D4 must compare one input with two output sites"): with
principal unifiers, for a non-empty R_c-shaped `f : A → B` and the copy law's two relocations,
every execution of `δ_B ∘ f` is `≃_c` to every execution of `(f ⅋ f) ∘ δ_A`, at
`{(0, []) : A, (3, [l]) : B, (3, [r]) : B}`, iff `R_f` is functional (every fibre has at most
one element). Both executions have the joint shape with the input `(0, [])` and the outputs
`(3, [l])`, `(3, [r])`, well-shaped splits and a star; the first's joint relation is `Δ(R_f)`
(`oneCut_execution`), the second's `R_f ×_A R_f` (`copyCut_execution`). (⇐) RIT along the
correspondence of the two (`equivC_of_jointRel`), since the two relations agree when `R_f` is
functional; (⇒) for `(x, y), (x, y') ∈ R_f`, the joint probe at `(x, y, y')` and the three
sites, which the second execution passes, so the first passes it, so `y = y'`
(`jointRel_of_equivC`). -/
theorem copy_law (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂) ↔
      ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  have hnd : [leafSite 3 .left, leafSite 3 .right].Nodup := by decide
  have hsites : (rootSite 0 :: [leafSite 3 .left, leafSite 3 .right]).Nodup := by decide
  have hLi : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (rootSite 0) := .inl rfl
  have hLA : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (rootSite 0) = some A := by
    simp [Location.union, Location.single]
  have hLl : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (leafSite 3 .left) := .inr (.inl rfl)
  have hLlB : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (leafSite 3 .left) = some B := by
    simp [Location.union, Location.single, leafSite, rootSite]
  have hLr : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (leafSite 3 .right) := .inr (.inr rfl)
  have hLrB : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (leafSite 3 .right) = some B := by
    simp [Location.union, Location.single, leafSite, rootSite]
  have hLo : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
        (Location.single (leafSite 3 .right) B))).sites ℓ ∧
      ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
        (Location.single (leafSite 3 .right) B))).sortAt ℓ = some B := by
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ
    · exact ⟨hLl, hLlB⟩
    · rcases List.mem_singleton.mp hℓ with rfl
      exact ⟨hLr, hLrB⟩
  obtain ⟨⟨E₁, hE₁⟩, hU₁⟩ := oneCut_executions hMGU O K hinh hA hB hf hne houts hLi hLA hLo
  obtain ⟨⟨E₂, hE₂⟩, hU₂⟩ := copyCut_executions hMGU O K hinh hρ₀i hρ₀o hρ₁i hρ₁o hA hB hf hne
    hLi hLA hLl hLlB hLr hLrB
  constructor
  · intro h x y y' hy hy'
    obtain ⟨hJ₁, hsp₁, ⟨k₁, hk₁⟩, hrel₁⟩ :=
      oneCut_execution O K hinh hA hB hf hne houts hnd hLi hLA hLo hE₁ (hU₁ E₁ hE₁).1
    obtain ⟨hJ₂, hsp₂, ⟨k₂, hk₂⟩, hrel₂⟩ :=
      copyCut_execution O K hinh hρ₀i hρ₀o hρ₁i hρ₁o hA hB hf hne hLi hLA hLl hLlB hLr hLrB hE₂
        (hU₂ E₂ hE₂).1
    let w : Nat → Term signature := fun n => match n with
      | 0 => x
      | 1 => y
      | _ => y'
    have hw : JointRel S _ (rootSite 0) [leafSite 3 .left, leafSite 3 .right] E₂ w :=
      (hrel₂ w).mpr ⟨hy, hy'⟩
    obtain ⟨y₀, -, hy₀⟩ := (hrel₁ w).mp (jointRel_of_equivC (τo := B) O hsites ⟨hLi, hLA⟩ hLo hJ₂
      hJ₁ (hU₂ E₂ hE₂) (hU₁ E₁ hE₁) hsp₂ hsp₁ hk₂ hk₁ (h E₁ E₂ hE₁ hE₂).symm hw)
    have e₁ : y = y₀ := hy₀ 0 (by decide)
    have e₂ : y' = y₀ := hy₀ 1 (by decide)
    exact e₁.trans e₂.symm
  · intro hfun E₁ E₂ hE₁ hE₂
    obtain ⟨hJ₁, hsp₁, ⟨k₁, hk₁⟩, hrel₁⟩ :=
      oneCut_execution O K hinh hA hB hf hne houts hnd hLi hLA hLo hE₁ (hU₁ E₁ hE₁).1
    obtain ⟨hJ₂, hsp₂, ⟨k₂, hk₂⟩, hrel₂⟩ :=
      copyCut_execution O K hinh hρ₀i hρ₀o hρ₁i hρ₁o hA hB hf hne hLi hLA hLl hLlB hLr hLrB hE₂
        (hU₂ E₂ hE₂).1
    refine equivC_of_jointRel O ⟨A, hLi, hLA⟩ (fun o ho => ⟨B, (hLo o ho).1, (hLo o ho).2⟩) hJ₁
      hJ₂ (hU₁ E₁ hE₁) (hU₂ E₂ hE₂) hsp₁ hsp₂ hk₁ hk₂ fun v => ?_
    rw [hrel₁ v, hrel₂ v]
    constructor
    · rintro ⟨y, hy, hv⟩
      have e₁ : v 1 = y := hv 0 (by decide)
      have e₂ : v 2 = y := hv 1 (by decide)
      rw [e₁, e₂]
      exact ⟨hy, hy⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨v 1, h₁, fun n hn => ?_⟩
      rcases (show n = 0 ∨ n = 1 by simp at hn; omega) with rfl | rfl
      · rfl
      · exact hfun _ _ _ h₂ h₁

end CopyLaw

/-- **`copyLaw` holds** (generated; ledger G1.D4; DT report §1.8, ll. 268–300, and §1.9, ll.
307–318; the review of #488): both clauses, over the generated sorts (`SortOracle.gen`,
`SortCode.gen`, `sortInhabited_gen`): the copy law (`copy_law`) and the discard law
(`discard_law`). -/
theorem copyLaw_holds : copyLaw := by
  intro hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨copy_law hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne hρ₀i hρ₀o hρ₁i
    hρ₁o, discard_law hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne⟩

end TranscendentalSyntax.MLL.CaseTyped
