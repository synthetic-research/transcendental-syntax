import Experiments.CaseTyped.JointRelations
import Experiments.CaseTyped.CopyLawExecutions
import TranscendentalSyntax.FreeTermLifts

/-!
# R_c⁺: hub chains, the three-slot cut unions of D-5's `×` form

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the layer under D-5's `×` form: the four cut
unions that the form composes, `f ∘ π₁`, `f ∘ π₂`, `Diag_B ∘ f` and `(f × f) ∘ Diag_A`, are hub
chains, read here once for all.

**What it proves.**
- *Hub chains* (`HubChain`): a site chain with three slots, an arrow side's stars in the first, the
  wire `[+w(X), −w'(X)]` in the middle and one hub in the last. A diagram has one line
  (`HubChain.exists_line`, `HubChain.Line`), keyed by its first star (`HubChain.keyedBy`); a line
  is solved exactly when its two joins are (`HubChain.Line.solves_iff`,
  `HubChain.chainSolves_key_iff`), and its free ports are the first star's rays off its right
  port and the hub's off its left port (`HubChain.Line.mem_freePorts_iff`).
- *Output stars, typed*: under every principal solution, through the principal sorted context
  (`SiteChain.exists_principalCtx`, `SiteChain.outputRay_of_free`), each output ray is a free ray
  renamed, unfrozen and typed (`HubChain.Line.outputStar_ray`, `exists_output_of_free₀`,
  `exists_output_of_freeHub`), the star has the shape of its free site rays
  (`HubChain.Line.starShape`), and its joint tuples are those of the solutions of the line, both
  ways (`HubChain.Line.starJointRel_of_solutions`, `solutions_of_starJointRel`).
- *Executions*: one exists under `HMGU` (`HubChain.exists_execution`), every key with a solvable
  choice keys an occurrence (`HubChain.exists_occurrence_of_key`), and a property of the output
  stars that variants keep holds of every star of every execution at its key, the key injective
  (`HubChain.execution_keys`); the splits of an execution with one input are well-shaped when the
  guards of distinct keys do not unify (`splitsWellShaped_of_inputs`).
- *Output variables in the input, star by star* (`OutputVarsInInput`, kept by variants,
  `OutputVarsInInput.variant`): the variables of a star's `−o` payloads occur in its `+i`
  payloads, B19's determinacy read at two sites of one star. The output star of a line has the
  property when its input comes from the hub and its output from the first star, the first star's
  output variables lie in its right port's payload, and the hub's left port's variables lie in its
  free payload (`HubChain.Line.outputVarsInInput`). Moved here from `CaseTyped.ProductPairing`,
  their statements unchanged (the review of #519, item 7).
- *The two constructors*: `upChain`, for `hub ⊎ K ⊎ Φ` with `Φ` an `UpArrow` (an input at the
  cut's second address, once in each star, its other site rays elsewhere), and `downChain`, for
  `Φ ⊎ K ⊎ hub` with `Φ` a `DownArrow`; with their cut unions' rays, ports, free rays, supports
  and sorted contexts (`upSorted`, `downSorted`). The hubs are two-ray stars (`twoRayStar`), and
  the projections and the diagonal are such stars (`projFirstStar_eq`, `projSecondStar_eq`,
  `diagStar_eq`).

**Source contract.** The review of #493, §2: "Every execution of f∘π_j should have a nonempty,
typed finite single-leaf arrow shape ... and the correct per-source-key normal form"; "Use the
actual scoped principal solutions, not a chosen representative". DT's final report, l. 58 and
l. 273 (the composites and `f × f`); TFb's record 7230026267 §2 (R7). The site chains and their
principal solutions are `CaseTyped.ChainExecutions`', as `CaseTyped.CopyLawExecutions` uses them
for the `⅋` form.

**What is not claimed.** Nothing about the `×` form's laws: this is a layer. Hubs with more rays,
or chains of more slots, are not treated; `CaseTyped.CopyLaw`'s one-cut and two-copy chains stay
its own. That `OutputVarsInInput` is determinacy: on a typed star at the arrows' sites it is, by
`CaseTyped.LiteralCopyLaw`'s `determinate_iff_outputs`, which this module does not import.

**Choices made here.**
- *One generic three-slot layer*, rather than four separate treatments: the review of #493 (§5)
  asks for no new generic categorical framework, and this is not one, only the site-chain reading
  that the four cuts share.
- *The key of an execution is a function*, taken by `Classical.choose` one occurrence at a time
  (`HubChain.execution_keys`), and *an execution is built* with partial keys, by cases on the
  solvability of each key (`HubChain.exists_execution`), since `(f × f) ∘ Diag_A` has unsolvable
  keys, the off-diagonal pairs.
- *`OutputVarsInInput` is owned here for now* (the review of #519, item 7: "OutputVarsInInput and
  variant to a common payload/determinacy owner, generic HubChain.Line lemma to HubChains"): the
  line's lemma is stated with it, and this module is the lowest that uses it. Its owner by subject
  would be the determinacy criterion's module, which other work is editing, and which this module
  does not import.

**Choice.** The output stars (through Gate 0's `outputStar`), the executions and their keys
(`Classical.choose`), the chains `upChain` and `downChain`, their port and free-ray lemmas and
sorted contexts (through `CaseTyped.ChainExecutions`' site chains), `SiteChain.outputRay_of_free`
and `splitsWellShaped_of_inputs` use `Classical.choice`, and so does
`HubChain.Line.outputVarsInInput`, through the output star. The lines, keys and solvability
lemmas, the cut unions' rays, supports and slots, the hubs, `UpArrow` and `DownArrow`,
`OutputVarsInInput` and `OutputVarsInInput.variant` use none.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing. Support rows
(S0.exec; the sorted contexts S0.universe, the splits S0.H3c, the hubs S1.syntax;
`OutputVarsInInput` and `OutputVarsInInput.variant` S0.sequent), proved; the structures `HubChain`,
`HubChain.Line`, `UpArrow` and `DownArrow` share their rows with their fields and namespaces,
`HubChain.Line.outputVarsInInput` among them.

**Imports.** `CaseTyped.JointRelations`, for the joint shapes and relations (`StarShape`,
`StarJointRel`, `JointShape`); `CaseTyped.CopyLawExecutions`, for the cut unions' layout
(`cutUnion_rayRef`), and through it `CaseTyped.ChainExecutions` (`SiteChain`, `principal_unscoped`,
`exists_chainDiagram`, the principal sorted contexts), `CaseTyped.ErasureInvariance`
(`exists_of_hasVar_rename`) and `CaseTyped.RelationalInvariance`
(`exists_hasVar_of_hasVar_subst`). The main library's `TranscendentalSyntax.FreeTermLifts`, for
`FreeTermLifts.hasVar_subst`, the variables of a substituted term, in the line's lemma.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Hub chains -/

/-- **A hub chain** (support; ledger S0.exec): a site chain with three slots, one star in the middle
slot, the wire, whose rays are its two ports, each with the payload `X`, and one star in the last
slot, the hub. The stars of the first slot are an arrow's. The four cut unions of D-5's `×` form,
`f ∘ π₁`, `f ∘ π₂`, `Diag_B ∘ f` and `(f × f) ∘ Diag_A`, are hub chains, with the hub the
projection or the diagonal. -/
structure HubChain (U : RawConstellation signature) where
  /-- The site chain. -/
  C : SiteChain U
  /-- Three slots. -/
  three : C.n = 3
  /-- The wire. -/
  wire : Nat
  /-- The hub. -/
  hub : Nat
  /-- The wire occurs. -/
  wire_occurs : Occurs U wire
  /-- The hub occurs. -/
  hub_occurs : Occurs U hub
  /-- The wire is in the middle slot. -/
  slot_wire : C.slot wire = 1
  /-- The hub is in the last slot. -/
  slot_hub : C.slot hub = 2
  /-- The wire is the middle slot's one star. -/
  eq_wire : ∀ k, Occurs U k → C.slot k = 1 → k = wire
  /-- The hub is the last slot's one star. -/
  eq_hub : ∀ k, Occurs U k → C.slot k = 2 → k = hub
  /-- The wire's right port carries `X`. -/
  wire_rPort : ∀ p t, C.RPort wire p t → t = X
  /-- The wire's left port carries `X`. -/
  wire_lPort : ∀ p t, C.LPort wire p t → t = X
  /-- The wire's rays are its ports. -/
  wire_ports : ∀ p x, U.rayRef wire p = some x → (∃ t, C.RPort wire p t) ∨ ∃ t, C.LPort wire p t

namespace HubChain

variable {U : RawConstellation signature} (H : HubChain U)

theorem slot_lt_three {k : Nat} (hk : Occurs U k) : H.C.slot k < 3 :=
  H.three ▸ H.C.slot_lt k hk

/-- **The key of a class** (support; ledger S0.exec): the first slot's star, the wire, the hub. -/
def key (k j : Nat) : Nat := if j = 0 then k else if j = 1 then H.wire else H.hub

/-- **The line of a saturated diagram of a hub chain** (support; ledger S0.exec): a star of the
first slot, the wire and the hub, one vertex each. -/
structure Line (δ : LinkDiagram U DualD) where
  /-- The vertex in the first slot. -/
  v₀ : Fin δ.graph.vertexCount
  /-- The wire's vertex. -/
  v₁ : Fin δ.graph.vertexCount
  /-- The hub's vertex. -/
  v₂ : Fin δ.graph.vertexCount
  slot₀ : H.C.slot (δ.map.vertex v₀) = 0
  wire₁ : δ.map.vertex v₁ = H.wire
  hub₂ : δ.map.vertex v₂ = H.hub
  cases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂

variable {H}

/-- **Every saturated diagram of a hub chain is a line** (support; ledger S0.exec). -/
theorem exists_line {δ : LinkDiagram U DualD} (hsat : δ.Saturated) : Nonempty (H.Line δ) := by
  obtain ⟨line, h₁, h₂⟩ := H.C.exists_line hsat
  have hon := SiteChain.eq_line h₁ h₂
  have hn := H.three
  have s0 : H.C.slot (δ.map.vertex (line 0)) = 0 := h₁ 0 (by omega)
  have s1 : H.C.slot (δ.map.vertex (line 1)) = 1 := h₁ 1 (by omega)
  have s2 : H.C.slot (δ.map.vertex (line 2)) = 2 := h₁ 2 (by omega)
  refine ⟨⟨line 0, line 1, line 2, s0, H.eq_wire _ (δ.map.vertexDefined _) s1,
    H.eq_hub _ (δ.map.vertexDefined _) s2, fun v => ?_⟩⟩
  have hv := hon v
  have hlt : H.C.slot (δ.map.vertex v) < 3 := H.slot_lt_three (δ.map.vertexDefined v)
  rcases (show H.C.slot (δ.map.vertex v) = 0 ∨ H.C.slot (δ.map.vertex v) = 1 ∨
      H.C.slot (δ.map.vertex v) = 2 by omega) with h | h | h
  · exact .inl (hv.trans (congrArg line h))
  · exact .inr (.inl (hv.trans (congrArg line h)))
  · exact .inr (.inr (hv.trans (congrArg line h)))

namespace Line

variable {δ : LinkDiagram U DualD} (l : H.Line δ)

theorem slot₁ : H.C.slot (δ.map.vertex l.v₁) = 1 := by rw [l.wire₁, H.slot_wire]

theorem slot₂ : H.C.slot (δ.map.vertex l.v₂) = 2 := by rw [l.hub₂, H.slot_hub]

theorem v₀_ne_v₁ : l.v₀ ≠ l.v₁ := fun h => by
  have := l.slot₁
  rw [← h, l.slot₀] at this
  cases this

theorem v₀_ne_v₂ : l.v₀ ≠ l.v₂ := fun h => by
  have := l.slot₂
  rw [← h, l.slot₀] at this
  cases this

theorem v₁_ne_v₂ : l.v₁ ≠ l.v₂ := fun h => by
  have := l.slot₂
  rw [← h, l.slot₁] at this
  cases this

/-- **The vertex in a slot** (support; ledger S0.exec). -/
theorem eq_v₀ {v : Fin δ.graph.vertexCount} (h : H.C.slot (δ.map.vertex v) = 0) : v = l.v₀ := by
  rcases l.cases v with rfl | rfl | rfl
  · rfl
  · rw [l.slot₁] at h; cases h
  · rw [l.slot₂] at h; cases h

theorem eq_v₁ {v : Fin δ.graph.vertexCount} (h : H.C.slot (δ.map.vertex v) = 1) : v = l.v₁ := by
  rcases l.cases v with rfl | rfl | rfl
  · rw [l.slot₀] at h; cases h
  · rfl
  · rw [l.slot₂] at h; cases h

theorem eq_v₂ {v : Fin δ.graph.vertexCount} (h : H.C.slot (δ.map.vertex v) = 2) : v = l.v₂ := by
  rcases l.cases v with rfl | rfl | rfl
  · rw [l.slot₀] at h; cases h
  · rw [l.slot₁] at h; cases h
  · rfl

/-- **The star at each vertex is the key's** (support; ledger S0.exec). -/
theorem vertex_eq_key (v : Fin δ.graph.vertexCount) :
    δ.map.vertex v = H.key (δ.map.vertex l.v₀) (H.C.slot (δ.map.vertex v)) := by
  rcases l.cases v with rfl | rfl | rfl
  · rw [l.slot₀]
    rfl
  · rw [l.slot₁, l.wire₁]
    rfl
  · rw [l.slot₂, l.hub₂]
    rfl

/-- **The solutions of a saturated diagram of a hub chain** (support; ledger S0.exec): the first
star's right port and the wire's `X` agree, and the wire's `X` and the hub's left port. -/
theorem solves_iff (hsat : δ.Saturated) {ξ : Fin δ.graph.vertexCount → Nat → Term signature} :
    δ.Solves ξ ↔ (∀ p t, H.C.RPort (δ.map.vertex l.v₀) p t →
        Term.subst (ξ l.v₀) t = Term.subst (ξ l.v₁) X) ∧
      ∀ q t, H.C.LPort H.hub q t → Term.subst (ξ l.v₁) X = Term.subst (ξ l.v₂) t := by
  have hn := H.three
  have hnext : ∀ u w : Fin δ.graph.vertexCount,
      H.C.slot (δ.map.vertex w) = H.C.slot (δ.map.vertex u) + 1 →
        (u = l.v₀ ∧ w = l.v₁) ∨ (u = l.v₁ ∧ w = l.v₂) := by
    intro u w h
    have hw3 : H.C.slot (δ.map.vertex w) < 3 := H.slot_lt_three (δ.map.vertexDefined w)
    rcases Nat.lt_or_ge (H.C.slot (δ.map.vertex u)) 1 with h0 | h1
    · exact .inl ⟨l.eq_v₀ (by omega), l.eq_v₁ (by omega)⟩
    · exact .inr ⟨l.eq_v₁ (by omega), l.eq_v₂ (by omega)⟩
  -- the wire's left port, and its right port
  obtain ⟨qL, tL, hqL⟩ := H.C.left H.wire H.wire_occurs (by rw [H.slot_wire]; decide)
  have hLw : H.C.LPort H.wire qL tL := ⟨by rw [H.slot_wire]; decide, hqL⟩
  obtain ⟨qR, tR, hqR⟩ := H.C.right H.wire H.wire_occurs (by rw [H.slot_wire, hn]; decide)
  have hRw : H.C.RPort H.wire qR tR := ⟨by rw [H.slot_wire, hn]; decide, hqR⟩
  have htL := H.wire_lPort _ _ hLw
  have htR := H.wire_rPort _ _ hRw
  subst htL htR
  constructor
  · intro hξ
    refine ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · obtain ⟨e, w, hJ⟩ := H.C.exists_joins_right hsat (u := l.v₀)
        (by rw [l.slot₀, hn]; decide)
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hnext l.v₀ w hJ.1
      · exact SiteChain.eq_of_solves hξ hJ hR
          (show H.C.LPort (δ.map.vertex l.v₁) qL X by rw [l.wire₁]; exact hLw)
      · exact absurd h l.v₀_ne_v₁
    · obtain ⟨e, w, hJ⟩ := H.C.exists_joins_right hsat (u := l.v₁)
        (by rw [l.slot₁, hn]; decide)
      obtain ⟨h, -⟩ | ⟨-, rfl⟩ := hnext l.v₁ w hJ.1
      · exact absurd h.symm l.v₀_ne_v₁
      · exact SiteChain.eq_of_solves hξ hJ
          (show H.C.RPort (δ.map.vertex l.v₁) qR X by rw [l.wire₁]; exact hRw)
          (show H.C.LPort (δ.map.vertex l.v₂) q t by rw [l.hub₂]; exact hL)
  · rintro ⟨h₁, h₂⟩
    refine SiteChain.solves_of_joins (C := H.C) fun e u w hJ p t q t' hR hL => ?_
    rcases hnext u w hJ.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [l.wire₁] at hL
      rw [H.wire_lPort _ _ hL]
      exact h₁ p t hR
    · rw [l.wire₁] at hR
      rw [l.hub₂] at hL
      rw [H.wire_rPort _ _ hR]
      exact h₂ q t' hL

/-- **The free ports of a saturated diagram of a hub chain** (support; ledger S0.exec): the rays of
the first star but its right port, and the rays of the hub but its left port. -/
theorem mem_freePorts_iff (hsat : δ.Saturated) {q : δ.Port} :
    q ∈ δ.freePorts ↔ (q.1 = l.v₀ ∧ ∀ t, ¬ H.C.RPort (δ.map.vertex l.v₀) q.2.val t) ∨
      (q.1 = l.v₂ ∧ ∀ t, ¬ H.C.LPort H.hub q.2.val t) := by
  rw [SiteChain.mem_freePorts_iff (C := H.C) hsat]
  obtain ⟨v, p⟩ := q
  show ((∀ t, ¬ H.C.RPort (δ.map.vertex v) p.val t) ∧ ∀ t, ¬ H.C.LPort (δ.map.vertex v) p.val t) ↔
    (v = l.v₀ ∧ ∀ t, ¬ H.C.RPort (δ.map.vertex l.v₀) p.val t) ∨
      (v = l.v₂ ∧ ∀ t, ¬ H.C.LPort H.hub p.val t)
  rcases l.cases v with rfl | rfl | rfl
  · constructor
    · rintro ⟨hR, -⟩
      exact .inl ⟨rfl, hR⟩
    · rintro (⟨-, hR⟩ | ⟨h, -⟩)
      · refine ⟨hR, fun t hL => ?_⟩
        have := hL.1
        rw [l.slot₀] at this
        exact Nat.lt_irrefl 0 this
      · exact absurd h l.v₀_ne_v₂
  · constructor
    · rintro ⟨hR, hL⟩
      have hr := δ.rayRef_starAt l.v₁ p
      rw [l.wire₁] at hr hR hL
      rcases H.wire_ports _ _ hr with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact absurd ht (hR t)
      · exact absurd ht (hL t)
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h.symm l.v₀_ne_v₁
      · exact absurd h l.v₁_ne_v₂
  · constructor
    · rintro ⟨-, hL⟩
      rw [l.hub₂] at hL
      exact .inr ⟨rfl, hL⟩
    · rintro (⟨h, -⟩ | ⟨-, hL⟩)
      · exact absurd h.symm l.v₀_ne_v₂
      · refine ⟨fun t hR => ?_, by rw [l.hub₂]; exact hL⟩
        have := hR.1
        rw [l.slot₂, H.three] at this
        exact absurd this (by decide)

end Line

/-- **The classes of a hub chain are keyed by their first star** (support; ledger S0.exec). -/
theorem keyedBy : H.C.KeyedBy H.key := by
  intro δ hδ v w hv
  obtain ⟨l⟩ := exists_line (H := H) hδ.2
  rw [l.eq_v₀ hv]
  exact l.vertex_eq_key w

/-- **A chain solution of a key** (support; ledger S0.exec): the first star's right port, the
wire's `X` and the hub's left port in one chain of equalities. -/
theorem chainSolves_key_iff {k : Nat} {θ : Nat → Nat → Term signature} :
    H.C.ChainSolves θ (H.key k) ↔
      (∀ p t, H.C.RPort k p t → Term.subst (θ 0) t = Term.subst (θ 1) X) ∧
      ∀ q t, H.C.LPort H.hub q t → Term.subst (θ 1) X = Term.subst (θ 2) t := by
  have hn := H.three
  have k0 : H.key k 0 = k := rfl
  have k1 : H.key k 1 = H.wire := rfl
  have k2 : H.key k 2 = H.hub := rfl
  obtain ⟨qL, tL, hqL⟩ := H.C.left H.wire H.wire_occurs (by rw [H.slot_wire]; decide)
  have hLw : H.C.LPort H.wire qL tL := ⟨by rw [H.slot_wire]; decide, hqL⟩
  obtain ⟨qR, tR, hqR⟩ := H.C.right H.wire H.wire_occurs (by rw [H.slot_wire, hn]; decide)
  have hRw : H.C.RPort H.wire qR tR := ⟨by rw [H.slot_wire, hn]; decide, hqR⟩
  have htL := H.wire_lPort _ _ hLw
  have htR := H.wire_rPort _ _ hRw
  subst htL htR
  constructor
  · intro h
    refine ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · have := h 0 (by rw [hn]; decide) p t qL X (by rw [k0]; exact hR) (by rw [k1]; exact hLw)
      exact this
    · exact h 1 (by rw [hn]; decide) qR X q t (by rw [k1]; exact hRw) (by rw [k2]; exact hL)
  · rintro ⟨h₁, h₂⟩ i hi p t q u hR hL
    rw [hn] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [k1] at hL
      rw [H.wire_lPort _ _ hL]
      exact h₁ p t hR
    · rw [k1] at hR
      rw [k2] at hL
      rw [H.wire_rPort _ _ hR]
      exact h₂ q u hL

/-- **A key is a choice** (support; ledger S0.exec). -/
theorem choice_key {k : Nat} (hk : Occurs U k) (h0 : H.C.slot k = 0) : H.C.Choice (H.key k) := by
  intro i hi
  rw [H.three] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact ⟨hk, h0⟩
  · exact ⟨H.wire_occurs, H.slot_wire⟩
  · exact ⟨H.hub_occurs, H.slot_hub⟩

/-- **A first star whose right port meets the hub's left port keys a solvable choice** (support;
ledger S0.exec). -/
theorem exists_chainSolves_key {k : Nat} (hkocc : Occurs U k) (hk : H.C.slot k = 0)
    {α β : Nat → Term signature}
    (h : ∀ p t q u, H.C.RPort k p t → H.C.LPort H.hub q u → Term.subst α t = Term.subst β u) :
    ∃ θ, H.C.ChainSolves θ (H.key k) := by
  have hlt : H.C.slot k + 1 < H.C.n := by rw [hk, H.three]; decide
  obtain ⟨p₀, t₀, hp₀⟩ := H.C.right k hkocc hlt
  have hR₀ : H.C.RPort k p₀ t₀ := ⟨hlt, hp₀⟩
  refine ⟨fun i => if i = 0 then α else if i = 1 then (fun _ => Term.subst α t₀) else β,
    H.chainSolves_key_iff.mpr ⟨fun p t hR => ?_, fun q u hL => ?_⟩⟩
  · obtain ⟨-, rfl⟩ := hR.unique hR₀
    rfl
  · exact h p₀ t₀ q u hR₀ hL

end HubChain

/-! ## The principal solution of a sorted site chain, and its output rays -/

namespace SiteChain

variable {U : RawConstellation signature}

/-- **A sort context of a star of a sorted site chain** (support; ledger S0.universe): the typing
that `Sorted.ctx` asks of the star `k`, with the context named. -/
def SortedCtx (C : SiteChain U) {L : Location S} {Lcut : StableSite → Prop} (SC : C.Sorted L Lcut)
    (k : Nat) (Γ : SortCtx S) : Prop :=
  (∀ p t, C.RPort k p t → InT S Γ (SC.sort (C.slot k)) t) ∧
    (∀ p t, C.LPort k p t → InT S Γ (SC.sort (C.slot k - 1)) t) ∧
    ∀ p x, U.rayRef k p = some x → (∀ t, ¬ C.RPort k p t) → (∀ t, ¬ C.LPort k p t) →
      RayTyped S L Γ x ∧ ∀ b ℓ t, x = LocalisedStellar.siteRay b ℓ t → ¬ Lcut ℓ

/-- **One sort context types the whole image of a principal solution** (support; ledger
S0.universe): for contexts of the diagram's stars, each as `Sorted.ctx` asks, the principal
solution, read at each vertex, sends each sorted variable into the terms of its sort, and each
unsorted one to an unsorted variable (`SortOracle.principal_typing`, on the diagram's equations).
The first half of `SiteChain.outputStar_starTyped`'s proof, with the context returned. -/
theorem exists_principalCtx (C : SiteChain U) {L : Location S} {Lcut : StableSite → Prop}
    (SC : C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    {δ : LinkDiagram U DualD} (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Γv : Fin δ.graph.vertexCount → SortCtx S) (hΓv : ∀ v, C.SortedCtx SC (δ.map.vertex v) (Γv v)) :
    ∃ Γ' : SortCtx S, (∀ v y s, Γv v y = some s → InT S Γ' s (δ.solutionAt u v y)) ∧
      ∀ v y, Γv v y = none → ∃ w, δ.solutionAt u v y = .var w ∧ Γ' w = none := by
  have hn : 0 < δ.graph.vertexCount := δ.connected.1
  let code := ScopeCode.forFin δ.graph.vertexCount
  let Γun : SortCtx S := fun k =>
    Γv (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2
  have hΓun : ∀ v y, Γun (code.encode v y) = Γv v y := fun v y => by
    show Γv (ScopeCode.forFinDecode _ hn (code.encode v y)).1
      (ScopeCode.forFinDecode _ hn (code.encode v y)).2 = Γv v y
    rw [ScopeCode.forFinDecode_encode]
  let σ := unscopedSubst hn u.substitution
  let E : Fin δ.graph.edgeCount → Term signature × Term signature := fun e =>
    (Term.rename (code.encode (δ.graph.source e)) (rayPayload (δ.endRay e false)),
      Term.rename (code.encode (δ.graph.target e)) (rayPayload (δ.endRay e true)))
  have hedge : ∀ e, ∃ (b₁ b₂ : Bool) (ℓ : StableSite) (t₁ t₂ : Term signature)
      (τ : CaseSort S.Base),
      δ.endRay e false = LocalisedStellar.siteRay b₁ ℓ t₁ ∧
        δ.endRay e true = LocalisedStellar.siteRay b₂ ℓ t₂ ∧
        InT S (Γv (δ.graph.source e)) τ t₁ ∧ InT S (Γv (δ.graph.target e)) τ t₂ := by
    intro e
    obtain ⟨u₀, w₀, hsl, b, p, q, h₁, h₂, ⟨t, hR⟩, ⟨t', hL⟩⟩ := C.exists_joins δ e
    have hsw : C.slot (δ.map.vertex w₀) - 1 = C.slot (δ.map.vertex u₀) := by omega
    have e₁ : δ.endRay e b = LocalisedStellar.siteRay (C.sgn (C.slot (δ.map.vertex u₀)))
        (C.site (C.slot (δ.map.vertex u₀))) t := by
      have h := δ.rayRef_endPort e b
      rw [h₁] at h
      exact Option.some.inj (h.symm.trans hR.2)
    have e₂ : δ.endRay e (!b) = LocalisedStellar.siteRay (!C.sgn (C.slot (δ.map.vertex u₀)))
        (C.site (C.slot (δ.map.vertex u₀))) t' := by
      have h := δ.rayRef_endPort e (!b)
      rw [h₂] at h
      have h' := hL.2
      rw [hsw] at h'
      exact Option.some.inj (h.symm.trans h')
    have i₁ : InT S (Γv u₀) (SC.sort (C.slot (δ.map.vertex u₀))) t := (hΓv u₀).1 p t hR
    have i₂ : InT S (Γv w₀) (SC.sort (C.slot (δ.map.vertex u₀))) t' := by
      rw [← hsw]
      exact (hΓv w₀).2.1 q t' hL
    have hv₁ := congrArg RayPort.vertex h₁
    have hv₂ := congrArg RayPort.vertex h₂
    cases b
    · change δ.graph.source e = u₀ at hv₁
      change δ.graph.target e = w₀ at hv₂
      rw [hv₁, hv₂]
      exact ⟨_, _, _, _, _, _, e₁, e₂, i₁, i₂⟩
    · change δ.graph.target e = u₀ at hv₁
      change δ.graph.source e = w₀ at hv₂
      rw [hv₁, hv₂]
      exact ⟨_, _, _, _, _, _, e₂, e₁, i₂, i₁⟩
  have hE : ∀ e, ∃ τ, InT S Γun τ (E e).1 ∧ InT S Γun τ (E e).2 := by
    intro e
    obtain ⟨b₁, b₂, ℓ, t₁, t₂, τ, e₁, e₂, i₁, i₂⟩ := hedge e
    refine ⟨τ, ?_, ?_⟩
    · show InT S Γun τ (Term.rename _ (rayPayload (δ.endRay e false)))
      rw [e₁, rayPayload_siteRay]
      exact inT_rename i₁ (hΓun _)
    · show InT S Γun τ (Term.rename _ (rayPayload (δ.endRay e true)))
      rw [e₂, rayPayload_siteRay]
      exact inT_rename i₂ (hΓun _)
  have hsame : ∀ ρ : Nat → Term signature, ∀ e,
      Term.subst ρ ((δ.equation e).lhs.toSource code) =
          Term.subst ρ ((δ.equation e).rhs.toSource code) ↔
        Term.subst ρ (E e).1 = Term.subst ρ (E e).2 := by
    intro ρ e
    obtain ⟨b₁, b₂, ℓ, t₁, t₂, τ, e₁, e₂, i₁, i₂⟩ := hedge e
    show Term.subst ρ ((ScopedTerm.fromTerm _ (Term.underlying (δ.endRay e false))).toSource code) =
        Term.subst ρ ((ScopedTerm.fromTerm _ (Term.underlying (δ.endRay e true))).toSource code) ↔
      Term.subst ρ (Term.rename _ (rayPayload (δ.endRay e false))) =
        Term.subst ρ (Term.rename _ (rayPayload (δ.endRay e true)))
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, e₁, e₂, rayPayload_siteRay,
      rayPayload_siteRay]
    exact subst_rename_underlying_iff (InTWith.plainTerm i₁) (InTWith.plainTerm i₂) _ _ ρ
  obtain ⟨hσ, hprin⟩ := principal_unscoped hn u
  obtain ⟨Γ', hΓ'₁, hΓ'₂⟩ := O.principal_typing K E hE (σ := σ)
    (fun e => (hsame σ e).mp (hσ e))
    (fun ρ hρ => hprin ρ fun e => (hsame ρ e).mpr (hρ e))
  have henc : ∀ v y, σ (code.encode v y) = δ.solutionAt u v y := fun v y =>
    unscopedSubst_encode hn u.substitution v y
  refine ⟨Γ', fun v y s hs => ?_, fun v y hy => ?_⟩
  · rw [← henc]
    exact hΓ'₁ _ s ((hΓun v y).trans hs) (hinh s)
  · rw [← henc]
    exact hΓ'₂ _ ((hΓun v y).trans hy)

/-- **An output ray of a free port is its ray under the principal solution, unfrozen and typed**
(support; ledger S0.exec, S0.universe), in a sorted site chain, under a context of the principal
solution's image; and it is a site ray only when the port's ray is one, of the same sign and site.
The second half of `SiteChain.outputStar_starTyped`'s proof, port by port. -/
theorem outputRay_of_free (C : SiteChain U) {L : Location S} {Lcut : StableSite → Prop}
    (SC : C.Sorted L Lcut) {δ : LinkDiagram U DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Γv : Fin δ.graph.vertexCount → SortCtx S} (hΓv : ∀ v, C.SortedCtx SC (δ.map.vertex v) (Γv v))
    {Γ' : SortCtx S} (hσs : ∀ v y s, Γv v y = some s → InT S Γ' s (δ.solutionAt u v y))
    (hσn : ∀ v y, Γv v y = none → ∃ w, δ.solutionAt u v y = .var w ∧ Γ' w = none)
    {q : δ.Port} (hq : q ∈ δ.freePorts) :
    δ.outputRay u Lcut q = Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2) ∧
      RayTyped S L Γ' (Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2)) ∧
      ∀ c ℓ w, Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2) =
          LocalisedStellar.siteRay c ℓ w →
        ∃ t, (δ.starAt q.1).2 q.2 = LocalisedStellar.siteRay c ℓ t ∧
          w = Term.subst (δ.solutionAt u q.1) t := by
  obtain ⟨v, p⟩ := q
  have hfree := δ.not_portUsed_of_mem_freePorts hq
  have hnR : ∀ t, ¬ C.RPort (δ.map.vertex v) p.val t := fun t hR =>
    hfree (hsat _ (C.linkable_rPort δ hR))
  have hnL : ∀ t, ¬ C.LPort (δ.map.vertex v) p.val t := fun t hL =>
    hfree (hsat _ (C.linkable_lPort δ hL))
  obtain ⟨hr, hcut⟩ := (hΓv v).2.2 p.val _ (δ.rayRef_starAt v p) hnR hnL
  have htyped : RayTyped S L Γ' (Term.subst (δ.solutionAt u v) ((δ.starAt v).2 p)) :=
    hr.subst (fun y s _ hs => hσs v y s hs) (fun y _ hs => hσn v y hs)
  have hplain : ∀ {r : Term signature}, R00Payload S (Γv v) r →
      PlainTerm (Term.subst (δ.solutionAt u v) r) := fun {r} hpad =>
    plainTerm_subst hpad.1 fun y hy => by
      obtain ⟨w, hw, -⟩ := hσn v y (hpad.2.1 y hy)
      rw [hw]
      exact .var w
  refine ⟨?_, htyped, fun c ℓ w he => ?_⟩
  · rw [LinkDiagram.outputRay_eq, LocalisedStellar.freezeRay_of_not_selected]
    refine not_selected_of_rayTyped htyped fun b ℓ t he => ?_
    rcases hr with ⟨b₀, ℓ₀, t₀, hr₀, -, -⟩ | hpad
    · rw [hr₀, LocalisedStellar.subst_siteRay] at he
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact hcut b₀ ℓ₀ t₀ hr₀
    · have hp := hplain hpad
      rw [he] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain
  · rcases hr with ⟨b₀, ℓ₀, t₀, hr₀, -, -⟩ | hpad
    · show ∃ t, (δ.starAt v).2 p = _ ∧ _
      rw [hr₀, LocalisedStellar.subst_siteRay] at he
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
      exact ⟨t₀, hr₀, rfl⟩
    · have hp := hplain hpad
      rw [he] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain

end SiteChain

/-! ## A star's output variables in its input -/

/-- **The variables of a star's `−o` payloads occur in its `+i` payloads** (support; ledger
S0.sequent; B19's determinacy, read star by star at two sites, every variable counted): what an
execution's output star inherits from its first star and its hub. At the arrows' sites, on a typed
star, it is determinacy (`CaseTyped.LiteralCopyLaw`'s `determinate_iff_outputs`). Moved here from
`CaseTyped.ProductPairing` with its variant transport and the line's lemma
(`OutputVarsInInput.variant`, `HubChain.Line.outputVarsInInput`), their statements unchanged (the
review of #519, item 7): this module is the lowest that uses it. -/
def OutputVarsInInput (i o : StableSite) (s : RawStar signature) : Prop :=
  ∀ j j' π t, s.2 j = LocalisedStellar.siteRay true i π →
    s.2 j' = LocalisedStellar.siteRay false o t → ∀ x, t.HasVar x → π.HasVar x

/-- **Variants keep it** (support; ledger S0.sequent): a permutation of the variables carries the
inclusion of variables over. No choice. -/
theorem OutputVarsInInput.variant {i o : StableSite} {s s' : RawStar signature}
    (h : OutputVarsInInput i o s') (hv : s.Variant s') : OutputVarsInInput i o s := by
  obtain ⟨e, ρ, hρ⟩ := hv
  intro j j' π t hj hj' x hx
  have h₁ : s'.2 (e.forward j) = LocalisedStellar.siteRay true i (Term.rename ρ.forward π) := by
    rw [← hρ, hj, LocalisedStellar.rename_siteRay]
  have h₂ : s'.2 (e.forward j') = LocalisedStellar.siteRay false o (Term.rename ρ.forward t) := by
    rw [← hρ, hj', LocalisedStellar.rename_siteRay]
  obtain ⟨y, hy, hyx⟩ := exists_of_hasVar_rename (h _ _ _ _ h₁ h₂ _ (hx.rename ρ.forward))
  have hyx' : y = x := by
    have := congrArg ρ.backward hyx
    rwa [ρ.leftInv, ρ.leftInv] at this
  rwa [hyx'] at hy

/-! ## The output star of a line -/

namespace HubChain

variable {U : RawConstellation signature} (H : HubChain U)

/-- **A free ray of a first-slot star** (support; ledger S0.exec): a ray of star `k` other than its
right port. -/
def Free₀ (k p : Nat) (x : Term signature) : Prop :=
  U.rayRef k p = some x ∧ ∀ t, ¬ H.C.RPort k p t

/-- **A free ray of the hub** (support; ledger S0.exec): a ray of the hub other than its left port.
-/
def FreeHub (p : Nat) (x : Term signature) : Prop :=
  U.rayRef H.hub p = some x ∧ ∀ t, ¬ H.C.LPort H.hub p t

variable {H}

namespace Line

variable {δ : LinkDiagram U DualD} (l : H.Line δ)

/-- **The rays of an output star of a line** (support; ledger S0.exec): each is the ray of a free
port under the principal solution, unfrozen and typed, at the first star or at the hub. -/
theorem outputStar_ray {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Γv : Fin δ.graph.vertexCount → SortCtx S}
    (hΓv : ∀ v, H.C.SortedCtx SC (δ.map.vertex v) (Γv v))
    {Γ' : SortCtx S} (hσs : ∀ v y s, Γv v y = some s → InT S Γ' s (δ.solutionAt u v y))
    (hσn : ∀ v y, Γv v y = none → ∃ w, δ.solutionAt u v y = .var w ∧ Γ' w = none)
    (j : Fin (δ.outputStar u Lcut).1) :
    RayTyped S L Γ' ((δ.outputStar u Lcut).2 j) ∧
      ((∃ p x, H.Free₀ (δ.map.vertex l.v₀) p x ∧ (δ.freePortAt u Lcut j).1 = l.v₀ ∧
          (δ.freePortAt u Lcut j).2.val = p ∧
          (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x ∧
          ∀ c ℓ w, Term.subst (δ.solutionAt u l.v₀) x = LocalisedStellar.siteRay c ℓ w →
            ∃ t, x = LocalisedStellar.siteRay c ℓ t ∧ w = Term.subst (δ.solutionAt u l.v₀) t) ∨
        (∃ p x, H.FreeHub p x ∧ (δ.freePortAt u Lcut j).1 = l.v₂ ∧
          (δ.freePortAt u Lcut j).2.val = p ∧
          (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x ∧
          ∀ c ℓ w, Term.subst (δ.solutionAt u l.v₂) x = LocalisedStellar.siteRay c ℓ w →
            ∃ t, x = LocalisedStellar.siteRay c ℓ t ∧ w = Term.subst (δ.solutionAt u l.v₂) t)) := by
  have hq := δ.freePortAt_mem u Lcut j
  obtain ⟨he, hty, hsite⟩ := H.C.outputRay_of_free SC hsat u hΓv hσs hσn hq
  have hr := δ.rayRef_starAt (δ.freePortAt u Lcut j).1 (δ.freePortAt u Lcut j).2
  rw [LinkDiagram.outputStar_apply, he]
  generalize (δ.starAt (δ.freePortAt u Lcut j).1).2 (δ.freePortAt u Lcut j).2 = x₀ at hr hsite hty ⊢
  refine ⟨hty, ?_⟩
  rcases (l.mem_freePorts_iff hsat).mp hq with ⟨h0, hR⟩ | ⟨h2, hL⟩
  · rw [show δ.map.vertex (δ.freePortAt u Lcut j).1 = δ.map.vertex l.v₀ from
      congrArg _ h0] at hr
    refine .inl ⟨_, x₀, ⟨hr, hR⟩, h0, rfl, by rw [h0], fun c ℓ w hw => ?_⟩
    rw [← h0] at hw ⊢
    exact hsite c ℓ w hw
  · rw [show δ.map.vertex (δ.freePortAt u Lcut j).1 = δ.map.vertex l.v₂ from
      congrArg _ h2, l.hub₂] at hr
    refine .inr ⟨_, x₀, ⟨hr, hL⟩, h2, rfl, by rw [h2], fun c ℓ w hw => ?_⟩
    rw [← h2] at hw ⊢
    exact hsite c ℓ w hw

/-- **A free ray of the first star is a ray of the output star** (support; ledger S0.exec), under
the principal solution. -/
theorem exists_output_of_free₀ {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Γv : Fin δ.graph.vertexCount → SortCtx S}
    (hΓv : ∀ v, H.C.SortedCtx SC (δ.map.vertex v) (Γv v))
    {Γ' : SortCtx S} (hσs : ∀ v y s, Γv v y = some s → InT S Γ' s (δ.solutionAt u v y))
    (hσn : ∀ v y, Γv v y = none → ∃ w, δ.solutionAt u v y = .var w ∧ Γ' w = none)
    {p : Nat} {x : Term signature} (h : H.Free₀ (δ.map.vertex l.v₀) p x) :
    ∃ j : Fin (δ.outputStar u Lcut).1,
      (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x ∧
        (δ.freePortAt u Lcut j).1 = l.v₀ ∧ (δ.freePortAt u Lcut j).2.val = p := by
  have hr : U.rayRef (δ.map.vertex l.v₀) p = some x := h.1
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined l.v₀)).symm] at hr
  obtain ⟨i, hi, hip⟩ := exists_of_starRayAt hr
  have hq : (⟨l.v₀, i⟩ : δ.Port) ∈ δ.freePorts :=
    (l.mem_freePorts_iff hsat).mpr (.inl ⟨rfl, by rw [hip]; exact h.2⟩)
  obtain ⟨j, hj⟩ := δ.exists_freePortAt u Lcut hq
  refine ⟨j, ?_, by rw [hj], by rw [hj]; exact hip⟩
  rw [LinkDiagram.outputStar_apply, hj, (H.C.outputRay_of_free SC hsat u hΓv hσs hσn hq).1]
  exact congrArg _ hi

/-- **A free ray of the hub is a ray of the output star** (support; ledger S0.exec), under the
principal solution. -/
theorem exists_output_of_freeHub {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Γv : Fin δ.graph.vertexCount → SortCtx S}
    (hΓv : ∀ v, H.C.SortedCtx SC (δ.map.vertex v) (Γv v))
    {Γ' : SortCtx S} (hσs : ∀ v y s, Γv v y = some s → InT S Γ' s (δ.solutionAt u v y))
    (hσn : ∀ v y, Γv v y = none → ∃ w, δ.solutionAt u v y = .var w ∧ Γ' w = none)
    {p : Nat} {x : Term signature} (h : H.FreeHub p x) :
    ∃ j : Fin (δ.outputStar u Lcut).1,
      (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x ∧
        (δ.freePortAt u Lcut j).1 = l.v₂ ∧ (δ.freePortAt u Lcut j).2.val = p := by
  have hr : U.rayRef (δ.map.vertex l.v₂) p = some x := by rw [l.hub₂]; exact h.1
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined l.v₂)).symm] at hr
  obtain ⟨i, hi, hip⟩ := exists_of_starRayAt hr
  have hq : (⟨l.v₂, i⟩ : δ.Port) ∈ δ.freePorts :=
    (l.mem_freePorts_iff hsat).mpr (.inr ⟨rfl, by rw [hip]; exact h.2⟩)
  obtain ⟨j, hj⟩ := δ.exists_freePortAt u Lcut hq
  refine ⟨j, ?_, by rw [hj], by rw [hj]; exact hip⟩
  rw [LinkDiagram.outputStar_apply, hj, (H.C.outputRay_of_free SC hsat u hΓv hσs hσn hq).1]
  exact congrArg _ hi

/-- **The shape of an output star of a line** (support; ledger S0.sequent), from the site profile
of the free rays of its first star and of the hub: each a `+` ray at `i` or a `−` ray at an output,
one of each signed site across the two stars. -/
theorem starShape {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {i : StableSite} {os : List StableSite}
    (hsign₀ : ∀ p c ℓ t, H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay c ℓ t) →
      (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ ∈ os))
    (hsignH : ∀ p c ℓ t, H.FreeHub p (LocalisedStellar.siteRay c ℓ t) →
      (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ ∈ os))
    (hin : (∃ p π, H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay true i π)) ∨
      ∃ p π, H.FreeHub p (LocalisedStellar.siteRay true i π))
    (hout : ∀ o ∈ os, (∃ p t, H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay false o t)) ∨
      ∃ p t, H.FreeHub p (LocalisedStellar.siteRay false o t))
    (huniq₀ : ∀ p p' c ℓ t t', H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay c ℓ t) →
      H.Free₀ (δ.map.vertex l.v₀) p' (LocalisedStellar.siteRay c ℓ t') → p = p')
    (huniqH : ∀ p p' c ℓ t t', H.FreeHub p (LocalisedStellar.siteRay c ℓ t) →
      H.FreeHub p' (LocalisedStellar.siteRay c ℓ t') → p = p')
    (hcross : ∀ p p' c ℓ t t', H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay c ℓ t) →
      H.FreeHub p' (LocalisedStellar.siteRay c ℓ t') → False) :
    StarShape i os (δ.outputStar u Lcut) := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  have ray := l.outputStar_ray SC hsat u hΓv hσs hσn
  refine ⟨fun {j c ℓ w} hj => ?_, ?_, fun o ho => ?_, fun {j j' c ℓ w w'} hj hj' => ?_⟩
  · rcases (ray j).2 with ⟨p, x, hx, -, -, he, hs⟩ | ⟨p, x, hx, -, -, he, hs⟩
    · rw [he] at hj
      obtain ⟨t, rfl, -⟩ := hs c ℓ w hj
      exact hsign₀ p c ℓ t hx
    · rw [he] at hj
      obtain ⟨t, rfl, -⟩ := hs c ℓ w hj
      exact hsignH p c ℓ t hx
  · rcases hin with ⟨p, π, hp⟩ | ⟨p, π, hp⟩
    · obtain ⟨j, hj, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn hp
      exact ⟨j, _, by rw [hj, LocalisedStellar.subst_siteRay]⟩
    · obtain ⟨j, hj, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn hp
      exact ⟨j, _, by rw [hj, LocalisedStellar.subst_siteRay]⟩
  · rcases hout o ho with ⟨p, t, hp⟩ | ⟨p, t, hp⟩
    · obtain ⟨j, hj, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn hp
      exact ⟨j, _, by rw [hj, LocalisedStellar.subst_siteRay]⟩
    · obtain ⟨j, hj, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn hp
      exact ⟨j, _, by rw [hj, LocalisedStellar.subst_siteRay]⟩
  · refine δ.freePortAt_injective u Lcut ?_
    rcases (ray j).2 with ⟨p, x, hx, h1, h2, he, hs⟩ | ⟨p, x, hx, h1, h2, he, hs⟩ <;>
      rcases (ray j').2 with ⟨p', x', hx', h1', h2', he', hs'⟩ | ⟨p', x', hx', h1', h2', he', hs'⟩
    · rw [he] at hj
      rw [he'] at hj'
      obtain ⟨t, rfl, -⟩ := hs c ℓ w hj
      obtain ⟨t', rfl, -⟩ := hs' c ℓ w' hj'
      exact δ.port_ext (h1.trans h1'.symm) (by rw [h2, h2', huniq₀ p p' c ℓ t t' hx hx'])
    · rw [he] at hj
      rw [he'] at hj'
      obtain ⟨t, rfl, -⟩ := hs c ℓ w hj
      obtain ⟨t', rfl, -⟩ := hs' c ℓ w' hj'
      exact (hcross p p' c ℓ t t' hx hx').elim
    · rw [he] at hj
      rw [he'] at hj'
      obtain ⟨t, rfl, -⟩ := hs c ℓ w hj
      obtain ⟨t', rfl, -⟩ := hs' c ℓ w' hj'
      exact (hcross p' p c ℓ t' t hx' hx).elim
    · rw [he] at hj
      rw [he'] at hj'
      obtain ⟨t, rfl, -⟩ := hs c ℓ w hj
      obtain ⟨t', rfl, -⟩ := hs' c ℓ w' hj'
      exact δ.port_ext (h1.trans h1'.symm) (by rw [h2, h2', huniqH p p' c ℓ t t' hx hx'])

/-- **The joint tuples of an output star, from solutions of its line** (support; ledger S0.sequent):
two closed substitutions, `α` of the first star and `β` of the hub, that agree across the wire,
give the tuples their free rays read, at the input `i` and the outputs `os`. Through principality:
`α`, `β` and the wire's value solve the diagram, so they are an instance of the principal
solution, whose sorted grounding is a closed sorted instance of the output star. -/
theorem starJointRel_of_solutions {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {i : StableSite} {os : List StableSite} {τi τo : CaseSort S.Base}
    (hi : L.sortAt i = some τi) (ho : ∀ o ∈ os, L.sortAt o = some τo)
    {v : Nat → Term signature} (hv0 : IsValue S τi (v 0))
    (hvo : ∀ n, n < os.length → IsValue S τo (v (n + 1)))
    {α β : Nat → Term signature}
    (hport : ∀ p t q t', H.C.RPort (δ.map.vertex l.v₀) p t → H.C.LPort H.hub q t' →
      Term.subst α t = Term.subst β t')
    (hin₀ : ∀ p π, H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay true i π) →
      Term.subst α π = v 0)
    (hinH : ∀ p π, H.FreeHub p (LocalisedStellar.siteRay true i π) → Term.subst β π = v 0)
    (hout₀ : ∀ n (hn : n < os.length) p t,
      H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay false (os[n]'hn) t) →
        Term.subst α t = v (n + 1))
    (houtH : ∀ n (hn : n < os.length) p t,
      H.FreeHub p (LocalisedStellar.siteRay false (os[n]'hn) t) → Term.subst β t = v (n + 1)) :
    StarJointRel S L i os (δ.outputStar u Lcut) v := by
  have hn := H.three
  have hlt : H.C.slot (δ.map.vertex l.v₀) + 1 < H.C.n := by rw [l.slot₀, hn]; decide
  obtain ⟨p₀, t₀, hp₀⟩ := H.C.right _ (δ.map.vertexDefined l.v₀) hlt
  have hR₀ : H.C.RPort (δ.map.vertex l.v₀) p₀ t₀ := ⟨hlt, hp₀⟩
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then α else if w = l.v₂ then β else fun _ => Term.subst α t₀
  have hξ₀ : ξ l.v₀ = α := ite_eq_left rfl
  have hξ₂ : ξ l.v₂ = β := by
    show (if l.v₂ = l.v₀ then α else if l.v₂ = l.v₂ then β else _) = β
    rw [ite_eq_right l.v₀_ne_v₂.symm, ite_eq_left rfl]
  have hξ₁ : ξ l.v₁ = fun _ => Term.subst α t₀ := by
    show (if l.v₁ = l.v₀ then α else if l.v₁ = l.v₂ then β else _) = _
    rw [ite_eq_right l.v₀_ne_v₁.symm, ite_eq_right l.v₁_ne_v₂]
  have hsol : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · obtain ⟨-, rfl⟩ := hR.unique hR₀
      rw [hξ₀, hξ₁]
      rfl
    · rw [hξ₁, hξ₂]
      exact hport p₀ t₀ q t hR₀ hL
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsol
  have hμv : ∀ w, (fun z => Term.subst μ (δ.solutionAt u w z)) = ξ w := fun w =>
    funext fun z => (hμ w z).symm
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  have ray := l.outputStar_ray SC hsat u hΓv hσs hσn
  refine ⟨Γ', fun j => (ray j).1, O.sortedGrounding Γ' μ,
    O.closedSorted_sortedGrounding (fun _ s _ => hinh s) μ, fun j π hj => ?_, fun n hn j t hj => ?_⟩
  · have hT : InT S Γ' τi π := inT_of_rayTyped hi (hj ▸ (ray j).1)
    rcases (ray j).2 with ⟨p, x, hx, -, -, he, hs⟩ | ⟨p, x, hx, -, -, he, hs⟩
    · rw [he] at hj
      obtain ⟨π₀, rfl, rfl⟩ := hs true i π hj
      have hval : Term.subst μ (Term.subst (δ.solutionAt u l.v₀) π₀) = v 0 := by
        rw [SourceDualDescent.subst_subst, hμv, hξ₀]
        exact hin₀ p π₀ hx
      rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact hv0), hval]
    · rw [he] at hj
      obtain ⟨π₀, rfl, rfl⟩ := hs true i π hj
      have hval : Term.subst μ (Term.subst (δ.solutionAt u l.v₂) π₀) = v 0 := by
        rw [SourceDualDescent.subst_subst, hμv, hξ₂]
        exact hinH p π₀ hx
      rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact hv0), hval]
  · have hT : InT S Γ' τo t := inT_of_rayTyped (ho _ (List.getElem_mem hn)) (hj ▸ (ray j).1)
    rcases (ray j).2 with ⟨p, x, hx, -, -, he, hs⟩ | ⟨p, x, hx, -, -, he, hs⟩
    · rw [he] at hj
      obtain ⟨t₁, rfl, rfl⟩ := hs false _ t hj
      have hval : Term.subst μ (Term.subst (δ.solutionAt u l.v₀) t₁) = v (n + 1) := by
        rw [SourceDualDescent.subst_subst, hμv, hξ₀]
        exact hout₀ n hn p t₁ hx
      rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact hvo n hn), hval]
    · rw [he] at hj
      obtain ⟨t₁, rfl, rfl⟩ := hs false _ t hj
      have hval : Term.subst μ (Term.subst (δ.solutionAt u l.v₂) t₁) = v (n + 1) := by
        rw [SourceDualDescent.subst_subst, hμv, hξ₂]
        exact houtH n hn p t₁ hx
      rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact hvo n hn), hval]

/-- **Solutions of a line, from the joint tuples of its output star** (support; ledger
S0.sequent): a closed sorted instance of the output star, grounded at the principal solution's
image, gives closed sorted substitutions of the first star and of the hub, under any of their
contexts as `Sorted.ctx` asks, that agree across the wire and read the tuple at the free rays. -/
theorem solutions_of_starJointRel {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {i : StableSite} {os : List StableSite} {τi τo : CaseSort S.Base}
    (hi : L.sortAt i = some τi) (ho : ∀ o ∈ os, L.sortAt o = some τo)
    {Γ₀ Γ₂ : SortCtx S} (hΓ₀ : H.C.SortedCtx SC (δ.map.vertex l.v₀) Γ₀)
    (hΓ₂ : H.C.SortedCtx SC H.hub Γ₂) {v : Nat → Term signature}
    (h : StarJointRel S L i os (δ.outputStar u Lcut) v) :
    ∃ α β, ClosedSorted S Γ₀ α ∧ ClosedSorted S Γ₂ β ∧
      (∀ p t q t', H.C.RPort (δ.map.vertex l.v₀) p t → H.C.LPort H.hub q t' →
        Term.subst α t = Term.subst β t') ∧
      (∀ p π, H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay true i π) →
        Term.subst α π = v 0) ∧
      (∀ p π, H.FreeHub p (LocalisedStellar.siteRay true i π) → Term.subst β π = v 0) ∧
      (∀ n (hn : n < os.length) p t,
        H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay false (os[n]'hn) t) →
          Term.subst α t = v (n + 1)) ∧
      ∀ n (hn : n < os.length) p t,
        H.FreeHub p (LocalisedStellar.siteRay false (os[n]'hn) t) → Term.subst β t = v (n + 1) := by
  obtain ⟨ΓO, hΓO, τ, hτ, hin, hout⟩ := h
  obtain ⟨Γ₁, hΓ₁⟩ := SC.ctx H.wire H.wire_occurs
  let Γv : Fin δ.graph.vertexCount → SortCtx S := fun w =>
    if w = l.v₀ then Γ₀ else if w = l.v₂ then Γ₂ else Γ₁
  have hΓv₀ : Γv l.v₀ = Γ₀ := ite_eq_left rfl
  have hΓv₂ : Γv l.v₂ = Γ₂ := by
    show (if l.v₂ = l.v₀ then Γ₀ else if l.v₂ = l.v₂ then Γ₂ else Γ₁) = Γ₂
    rw [ite_eq_right l.v₀_ne_v₂.symm, ite_eq_left rfl]
  have hΓv₁ : Γv l.v₁ = Γ₁ := by
    show (if l.v₁ = l.v₀ then Γ₀ else if l.v₁ = l.v₂ then Γ₂ else Γ₁) = Γ₁
    rw [ite_eq_right l.v₀_ne_v₁.symm, ite_eq_right l.v₁_ne_v₂]
  have hΓv : ∀ w, H.C.SortedCtx SC (δ.map.vertex w) (Γv w) := by
    intro w
    rcases l.cases w with rfl | rfl | rfl
    · rw [hΓv₀]
      exact hΓ₀
    · rw [hΓv₁, l.wire₁]
      exact hΓ₁
    · rw [hΓv₂, l.hub₂]
      exact hΓ₂
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  have ray := l.outputStar_ray SC hsat u hΓv hσs hσn
  have hτ' := O.closedSorted_sortedGrounding (Γ := Γ') (fun _ s _ => hinh s) τ
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  -- the value of a ray of the output star, read through the grounded instance
  have hread : ∀ (w : Fin δ.graph.vertexCount) (c : Bool) (ℓ : StableSite) (τℓ : CaseSort S.Base)
      (t : Term signature) (j : Fin (δ.outputStar u Lcut).1), L.sortAt ℓ = some τℓ →
      (δ.outputStar u Lcut).2 j =
        LocalisedStellar.siteRay c ℓ (Term.subst (δ.solutionAt u w) t) →
      Term.subst (O.sortedGrounding Γ' τ) (Term.subst (δ.solutionAt u w) t) =
        Term.subst τ (Term.subst (δ.solutionAt u w) t) := by
    intro w c ℓ τℓ t j hℓ hj
    have hT' : InT S Γ' τℓ (Term.subst (δ.solutionAt u w) t) := inT_of_rayTyped hℓ (hj ▸ (ray j).1)
    have hTO : InT S ΓO τℓ (Term.subst (δ.solutionAt u w) t) := inT_of_rayTyped hℓ (hj ▸ hΓO j)
    exact O.subst_sortedGrounding_of_isValue hT' (isValue_subst_of_closedSorted hτ hTO)
  refine ⟨fun y => Term.subst (O.sortedGrounding Γ' τ) (δ.solutionAt u l.v₀ y),
    fun y => Term.subst (O.sortedGrounding Γ' τ) (δ.solutionAt u l.v₂ y),
    fun y s hy => isValue_subst_of_closedSorted hτ' (hσs l.v₀ y s (by rw [hΓv₀]; exact hy)),
    fun y s hy => isValue_subst_of_closedSorted hτ' (hσs l.v₂ y s (by rw [hΓv₂]; exact hy)),
    fun p t q t' hR hL => ?_, fun p π hp => ?_, fun p π hp => ?_, fun n hn p t hp => ?_,
    fun n hn p t hp => ?_⟩
  · rw [← SourceDualDescent.subst_subst, ← SourceDualDescent.subst_subst, hsol.1 p t hR,
      hsol.2 q t' hL]
  · obtain ⟨j, hj, -, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn hp
    rw [LocalisedStellar.subst_siteRay] at hj
    rw [← SourceDualDescent.subst_subst, hread l.v₀ true i τi π j hi hj]
    exact hin j _ hj
  · obtain ⟨j, hj, -, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn hp
    rw [LocalisedStellar.subst_siteRay] at hj
    rw [← SourceDualDescent.subst_subst, hread l.v₂ true i τi π j hi hj]
    exact hin j _ hj
  · obtain ⟨j, hj, -, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn hp
    rw [LocalisedStellar.subst_siteRay] at hj
    rw [← SourceDualDescent.subst_subst,
      hread l.v₀ false _ τo t j (ho _ (List.getElem_mem hn)) hj]
    exact hout n hn j _ hj
  · obtain ⟨j, hj, -, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn hp
    rw [LocalisedStellar.subst_siteRay] at hj
    rw [← SourceDualDescent.subst_subst,
      hread l.v₂ false _ τo t j (ho _ (List.getElem_mem hn)) hj]
    exact hout n hn j _ hj

/-- **A correct saturated line solves its key** (support; ledger S0.exec). -/
theorem exists_chainSolves (hδ : δ.CorrectSaturated) :
    ∃ θ, H.C.ChainSolves θ (H.key (δ.map.vertex l.v₀)) := by
  obtain ⟨θ, hθ⟩ := H.C.exists_chainSolves hδ.2 hδ.1
  refine ⟨θ, fun i hi p t q u hR hL => ?_⟩
  rw [H.three] at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hR' : H.C.RPort (δ.map.vertex l.v₀) p t := hR
    have hL' : H.C.LPort (δ.map.vertex l.v₁) q u := by rw [l.wire₁]; exact hL
    have h := hθ l.v₀ l.v₁ (by rw [l.slot₀, l.slot₁]) p t q u hR' hL'
    rwa [l.slot₀, l.slot₁] at h
  · have hR' : H.C.RPort (δ.map.vertex l.v₁) p t := by rw [l.wire₁]; exact hR
    have hL' : H.C.LPort (δ.map.vertex l.v₂) q u := by rw [l.hub₂]; exact hL
    have h := hθ l.v₁ l.v₂ (by rw [l.slot₁, l.slot₂]) p t q u hR' hL'
    rwa [l.slot₁, l.slot₂] at h

/-- **The output star of a line has its output's variables in its input** (support; ledger
S0.exec), when the input comes from the hub and the output from the first star, the first star's
output variables lie in its right port's payload, and the hub's left port's variables lie in its
free payload: the principal solution equates the two ports' images across the wire. -/
theorem outputVarsInInput {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {i o : StableSite}
    (hin₀ : ∀ p π, ¬ H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay true i π))
    (houtH : ∀ p t, ¬ H.FreeHub p (LocalisedStellar.siteRay false o t))
    (hfirst : ∀ p tR q t, H.C.RPort (δ.map.vertex l.v₀) p tR →
      H.Free₀ (δ.map.vertex l.v₀) q (LocalisedStellar.siteRay false o t) →
      ∀ x, t.HasVar x → tR.HasVar x)
    (hhub : ∀ q tL p g, H.C.LPort H.hub q tL →
      H.FreeHub p (LocalisedStellar.siteRay true i g) → ∀ x, tL.HasVar x → g.HasVar x) :
    OutputVarsInInput i o (δ.outputStar u Lcut) := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  have ray := l.outputStar_ray SC hsat u hΓv hσs hσn
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hlt : H.C.slot (δ.map.vertex l.v₀) + 1 < H.C.n := by rw [l.slot₀, H.three]; decide
  obtain ⟨pR, tR, hpR⟩ := H.C.right _ (δ.map.vertexDefined l.v₀) hlt
  have hR : H.C.RPort (δ.map.vertex l.v₀) pR tR := ⟨hlt, hpR⟩
  have hgt : 0 < H.C.slot H.hub := by rw [H.slot_hub]; decide
  obtain ⟨qL, tL, hqL⟩ := H.C.left H.hub H.hub_occurs hgt
  have hL : H.C.LPort H.hub qL tL := ⟨hgt, hqL⟩
  have hlink : Term.subst (δ.solutionAt u l.v₀) tR = Term.subst (δ.solutionAt u l.v₂) tL :=
    (hsol.1 pR tR hR).trans (hsol.2 qL tL hL)
  intro j j' π t hj hj' x hx
  rcases (ray j).2 with ⟨p, y, hy, -, -, he, hs⟩ | ⟨p, y, hy, -, -, he, hs⟩
  · rw [he] at hj
    obtain ⟨π₀, rfl, -⟩ := hs true i π hj
    exact absurd hy (hin₀ p π₀)
  · rw [he] at hj
    obtain ⟨g, rfl, rfl⟩ := hs true i π hj
    rcases (ray j').2 with ⟨p', y', hy', -, -, he', hs'⟩ | ⟨p', y', hy', -, -, he', hs'⟩
    · rw [he'] at hj'
      obtain ⟨t₀, rfl, rfl⟩ := hs' false o t hj'
      obtain ⟨z, hz, hxz⟩ := exists_hasVar_of_hasVar_subst hx
      have hxR : (Term.subst (δ.solutionAt u l.v₀) tR).HasVar x :=
        FreeTermLifts.hasVar_subst.mpr ⟨z, hfirst pR tR p' t₀ hR hy' z hz, hxz⟩
      rw [hlink] at hxR
      obtain ⟨w, hw, hxw⟩ := exists_hasVar_of_hasVar_subst hxR
      exact FreeTermLifts.hasVar_subst.mpr ⟨w, hhub qL tL p g hL hy w hw, hxw⟩
    · rw [he'] at hj'
      obtain ⟨t₀, rfl, -⟩ := hs' false o t hj'
      exact absurd hy' (houtH p' t₀)

end Line

/-! ## Executions of a hub chain -/

/-- **A hub chain has an execution** (support; ledger S0.exec), under `HMGU`, when its support is
finite: one star for each first-slot star that keys a solvable choice, the output star of its line
under a principal solution. Unlike `SiteChain.exists_execution`, a first-slot star may key no
correct diagram, as `(f × f) ∘ Diag_A`'s stars with apart factors do; whether it does is decided by
excluded middle, so with choice. -/
theorem exists_execution (H : HubChain U) (hMGU : HMGU) (Lcut : StableSite → Prop) {M : Nat}
    (hM : U.SupportBelow M) : ∃ E, IsExecution DualD Lcut U E := by
  have hfam : ∀ i : Fin M, ∃ x : Option (Σ δ : LinkDiagram U DualD,
      ScopedEquation.PrincipalFamilySolution δ.equation),
      (∀ y, x = some y → y.1.CorrectSaturated ∧
        ∀ v, y.1.map.vertex v = H.key i.val (H.C.slot (y.1.map.vertex v))) ∧
      (x.isSome = true ↔ ((U i.val).isSome = true ∧ H.C.slot i.val = 0 ∧
        ∃ θ, H.C.ChainSolves θ (H.key i.val))) := by
    intro i
    by_cases hi : (U i.val).isSome = true ∧ H.C.slot i.val = 0 ∧
        ∃ θ, H.C.ChainSolves θ (H.key i.val)
    · obtain ⟨hk, h0, θ, hθ⟩ := hi
      obtain ⟨δ, hδ, hv⟩ :=
        H.C.exists_chainDiagram (by rw [H.three]; decide) (H.choice_key hk h0) hθ
      obtain ⟨u⟩ := ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
        (hMGU δ.graph.vertexCount) δ.graph.edgeCount δ.equation hδ.1
      refine ⟨some ⟨δ, u⟩, fun y hy => ?_, ⟨fun _ => ⟨hk, h0, θ, hθ⟩, fun _ => rfl⟩⟩
      cases hy
      exact ⟨hδ, hv⟩
    · refine ⟨none, fun y hy => ?_, ⟨fun h => ?_, fun h => absurd h hi⟩⟩
      · cases hy
      · cases h
  obtain ⟨F, hF⟩ := exists_fin_family hfam
  let E : RawConstellation signature := fun k =>
    if h : k < M then (F ⟨k, h⟩).map (fun y => y.1.outputStar y.2 Lcut) else none
  have hlt : ∀ o : E.Occurrence, o.val < M := fun o => by
    have h := o.property
    by_cases hk : o.val < M
    · exact hk
    · have h' : E o.val = none := dite_eq_right hk
      rw [h'] at h
      cases h
  have hsome : ∀ o : E.Occurrence, (F ⟨o.val, hlt o⟩).isSome = true := fun o => by
    have h := o.property
    have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
      dite_eq_left (hlt o)
    rw [h', Option.isSome_map] at h
    exact h
  let rep : E.Occurrence → LinkDiagram U DualD := fun o => ((F ⟨o.val, hlt o⟩).get (hsome o)).1
  have hrep : ∀ o, (rep o).CorrectSaturated ∧
      ∀ v, (rep o).map.vertex v = H.key o.val (H.C.slot ((rep o).map.vertex v)) := fun o =>
    (hF ⟨o.val, hlt o⟩).1 _ (Option.some_get (hsome o)).symm
  have hkocc : ∀ o : E.Occurrence, (U o.val).isSome = true ∧ H.C.slot o.val = 0 := fun o =>
    let h := (hF ⟨o.val, hlt o⟩).2.mp (hsome o)
    ⟨h.1, h.2.1⟩
  have hzero : ∀ o : E.Occurrence, ∃ v, H.C.slot ((rep o).map.vertex v) = 0 ∧
      (rep o).map.vertex v = o.val := fun o => by
    obtain ⟨v, hv⟩ := H.C.exists_slot_zero (hrep o).1.2
    refine ⟨v, hv, ?_⟩
    rw [(hrep o).2 v, hv]
    rfl
  refine ⟨E, rep, fun o => (hrep o).1, fun o o' hoo => ?_, fun δ hδ => ?_, fun o => ?_⟩
  · obtain ⟨v, hv, hvk⟩ := hzero o
    obtain ⟨v', hv', hvk'⟩ := hzero o'
    have hs := H.C.sameSlots_of_isoRel (hrep o').1.2 hoo v v' (by rw [hv, hv'])
    exact Subtype.ext (hvk.symm.trans (hs.trans hvk'))
  · obtain ⟨l⟩ := exists_line (H := H) hδ.2
    have hkM : δ.map.vertex l.v₀ < M := hM _ (δ.map.vertexDefined l.v₀)
    have hsk : (F ⟨δ.map.vertex l.v₀, hkM⟩).isSome = true :=
      (hF ⟨δ.map.vertex l.v₀, hkM⟩).2.mpr
        ⟨δ.map.vertexDefined l.v₀, l.slot₀, l.exists_chainSolves hδ⟩
    have hEk : (E (δ.map.vertex l.v₀)).isSome = true := by
      have h' : E (δ.map.vertex l.v₀) = (F ⟨δ.map.vertex l.v₀, hkM⟩).map
          (fun y => y.1.outputStar y.2 Lcut) := dite_eq_left hkM
      rw [h', Option.isSome_map]
      exact hsk
    let o : E.Occurrence := ⟨δ.map.vertex l.v₀, hEk⟩
    obtain ⟨w, hw, hwk⟩ := hzero o
    exact ⟨o, H.C.isoRel_of_slot_zero H.keyedBy hδ (hrep o).1 l.slot₀ hw hwk.symm⟩
  · refine ⟨((F ⟨o.val, hlt o⟩).get (hsome o)).2, ?_⟩
    have hE : E o.val = some ((rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut) := by
      have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
        dite_eq_left (hlt o)
      rw [h', option_map_eq_some_get _ _ (hsome o)]
    have hs : E.starAt o = (rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut :=
      Option.get_of_eq_some o.property hE
    rw [hs]
    exact RawStar.Variant.refl _

/-- **Two occurrences of an execution with one first star are one** (support; ledger S0.exec):
their representatives are isomorphic, the classes being keyed by the first star. -/
theorem eq_of_key {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram U DualD} (hcs : ∀ o, (rep o).CorrectSaturated)
    (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o') {o o' : E.Occurrence}
    {v : Fin (rep o).graph.vertexCount} {v' : Fin (rep o').graph.vertexCount}
    (hv : H.C.slot ((rep o).map.vertex v) = 0) (hv' : H.C.slot ((rep o').map.vertex v') = 0)
    (h : (rep o).map.vertex v = (rep o').map.vertex v') : o = o' :=
  hiso o o' (H.C.isoRel_of_slot_zero H.keyedBy (hcs o) (hcs o') hv hv' h)

/-- **Every first star that keys a solvable choice keys an occurrence of every execution**
(support; ledger S0.exec): its line is a correct saturated diagram, so in the class of a
representative, whose first star is the same. -/
theorem exists_occurrence_of_key {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram U DualD} (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram U DualD, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o))
    {k : Nat} (hk : Occurs U k) (h0 : H.C.slot k = 0) (hθ : ∃ θ, H.C.ChainSolves θ (H.key k)) :
    ∃ (o : E.Occurrence) (l : H.Line (rep o)), (rep o).map.vertex l.v₀ = k := by
  obtain ⟨θ, hθ⟩ := hθ
  obtain ⟨δ, hδ, hvert⟩ := H.C.exists_chainDiagram (by rw [H.three]; decide) (H.choice_key hk h0) hθ
  obtain ⟨o, ho⟩ := hcov δ hδ
  obtain ⟨l⟩ := exists_line (H := H) hδ.2
  obtain ⟨l'⟩ := exists_line (H := H) (hcs o).2
  have hs := H.C.sameSlots_of_isoRel (hcs o).2 ho l.v₀ l'.v₀ (l.slot₀.trans l'.slot₀.symm)
  refine ⟨o, l', ?_⟩
  rw [← hs, hvert l.v₀, l.slot₀]
  rfl

variable (H) in
/-- **Every execution of a hub chain, keyed by its first stars** (support; ledger S0.exec): a
property `P k s` of the output stars `s` of the lines through the first star `k`, under every
principal solution, that variants keep, holds of every star of every execution at its key; the key
is injective, and every first star that keys a solvable choice is a key. The key is a function, so
it is taken by `Classical.choose`, one occurrence at a time. -/
theorem execution_keys {Lcut : StableSite → Prop} {E : RawConstellation signature}
    (hE : IsExecution DualD Lcut U E) (P : Nat → RawStar signature → Prop)
    (hP : ∀ (δ : LinkDiagram U DualD) (l : H.Line δ)
      (u : ScopedEquation.PrincipalFamilySolution δ.equation),
      δ.CorrectSaturated → P (δ.map.vertex l.v₀) (δ.outputStar u Lcut))
    (hPv : ∀ k (s s' : RawStar signature), s.Variant s' → P k s' → P k s) :
    ∃ key : E.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ o, Occurs U (key o) ∧ H.C.slot (key o) = 0 ∧ P (key o) (E.starAt o)) ∧
      ∀ k, Occurs U k → H.C.slot k = 0 → (∃ θ, H.C.ChainSolves θ (H.key k)) → ∃ o, key o = k := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := hE
  have hex : ∀ o : E.Occurrence, ∃ k, (∃ l : H.Line (rep o), (rep o).map.vertex l.v₀ = k) ∧
      Occurs U k ∧ H.C.slot k = 0 ∧ P k (E.starAt o) := by
    intro o
    obtain ⟨l⟩ := exists_line (H := H) (hcs o).2
    obtain ⟨u, hu⟩ := hvar o
    exact ⟨_, ⟨l, rfl⟩, (rep o).map.vertexDefined l.v₀, l.slot₀,
      hPv _ _ _ hu (hP (rep o) l u (hcs o))⟩
  refine ⟨fun o => Classical.choose (hex o), fun o o' h => ?_, fun o => ?_, fun k hk h0 hθ => ?_⟩
  · obtain ⟨⟨l, hl⟩, -, -, -⟩ := Classical.choose_spec (hex o)
    obtain ⟨⟨l', hl'⟩, -, -, -⟩ := Classical.choose_spec (hex o')
    exact H.eq_of_key hcs hiso l.slot₀ l'.slot₀ (hl.trans (h.trans hl'.symm))
  · exact (Classical.choose_spec (hex o)).2
  · obtain ⟨o, l', hl'⟩ := H.exists_occurrence_of_key hcs hcov hk h0 hθ
    refine ⟨o, ?_⟩
    obtain ⟨⟨l, hl⟩, -, -, -⟩ := Classical.choose_spec (hex o)
    show Classical.choose (hex o) = k
    rw [← hl, ← hl', l.eq_v₀ l'.slot₀]

end HubChain

/-! ## Well-shaped splits of an execution with one input -/

/-- **Splits well-shaped from the inputs' keys** (support; ledger S0.H3c): a typed constellation
whose stars have the shape with the input `i`, and in which two stars that realise a common input
value are one, has well-shaped splits: two of its stars whose guards unify have a common closed
instance, by the sorted grounding of the unifier, so they are one. -/
theorem splitsWellShaped_of_inputs (O : SortOracle S) {L : Location S} {i : StableSite}
    {os : List StableSite} {τi : CaseSort S.Base} (hi : L.sortAt i = some τi)
    {E : RawConstellation signature} (hsh : ∀ k s, E k = some s → StarShape i os s)
    (hET : Typed S L E)
    (hinj : ∀ k k' s s' (w w' : Nat → Term signature), E k = some s → E k' = some s' →
      StarJointRel S L i os s w → StarJointRel S L i os s' w' → w 0 = w' 0 → k = k') :
    SplitsWellShaped L E := by
  have hJS : JointShape i os E := JointShape.of_starShape hsh
  refine ⟨fun k d _ p p' g g' h h' => hJS.uniq h h',
    fun k k' d hk hk' hne' p p' g g' h h' hu => ?_,
    fun k d d' hd hd' =>
      (eq_of_isAlternative_joint hJS hd).trans (eq_of_isAlternative_joint hJS hd').symm,
    fun k k' d s s' _ _ hs hs' => (hsh k s hs).evenProfiles (hsh k' s' hs')⟩
  obtain rfl := eq_of_isAlternative_joint hJS hk
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h')
  obtain ⟨Γ, hΓ⟩ := hET k s hs
  obtain ⟨Γ', hΓ'⟩ := hET k' s' hs'
  have h₀ := h
  have h₀' := h'
  unfold GuardAt at h₀ h₀'
  rw [rayRef_eq_rayAt hs] at h₀
  rw [rayRef_eq_rayAt hs'] at h₀'
  obtain ⟨jg, hjg, -⟩ := exists_of_starRayAt h₀
  obtain ⟨jg', hjg', -⟩ := exists_of_starRayAt h₀'
  have hg : InT S (restrictCtx Γ s) τi g := inT_of_rayTyped hi (hjg ▸ RayTyped.restrictCtx hΓ jg)
  have hg' : InT S (restrictCtx Γ' s') τi g' :=
    inT_of_rayTyped hi (hjg' ▸ RayTyped.restrictCtx hΓ' jg')
  obtain ⟨α, β, hαβ⟩ := hu
  have hθ := O.closedSorted_sortedGrounding (Γ := restrictCtx Γ s)
    (fun x s₀ hx => sortInhabited_of_restrictCtx hΓ hx) α
  have hθ' := O.closedSorted_sortedGrounding (Γ := restrictCtx Γ' s')
    (fun x s₀ hx => sortInhabited_of_restrictCtx hΓ' hx) β
  have heq : Term.subst (O.sortedGrounding (restrictCtx Γ s) α) g =
      Term.subst (O.sortedGrounding (restrictCtx Γ' s') β) g' := by
    rw [O.subst_sortedGrounding_of_inT hg, O.subst_sortedGrounding_of_inT hg', hαβ]
  obtain ⟨w, hw, hwg⟩ := (hsh k s hs).exists_starJointRel S (RayTyped.restrictCtx hΓ) hθ
  obtain ⟨w', hw', hwg'⟩ := (hsh k' s' hs').exists_starJointRel S (RayTyped.restrictCtx hΓ') hθ'
  have hw0 : w 0 = w' 0 := by rw [← hwg jg g hjg, ← hwg' jg' g' hjg', heq]
  exact hne' (hinj k k' s s' w w' hs hs' hw hw' hw0)

/-! ## The hubs: stars with one `+` ray and one `−` ray -/

/-- **The star `[+a(s), −b(t)]`** (support; ledger S1.syntax): the shape of the projections and of
the diagonal (`projFirstStar_eq`, `projSecondStar_eq`, `diagStar_eq`). -/
def twoRayStar (a : StableSite) (s : Term signature) (b : StableSite) (t : Term signature) :
    RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true a s,
    LocalisedStellar.siteRay false b t]]

theorem projFirstStar_eq (p q : StableSite) :
    projFirstStar p q = twoRayStar p (pairTerm X (.var 1)) q X := rfl

theorem projSecondStar_eq (p q : StableSite) :
    projSecondStar p q = twoRayStar p (pairTerm X (.var 1)) q (.var 1) := rfl

theorem diagStar_eq (i o : StableSite) : diagStar i o = twoRayStar i X o (pairTerm X X) := rfl

section TwoRay

variable {a b : StableSite} {s t : Term signature}

theorem twoRayStar_rayRef {k p : Nat} {x : Term signature}
    (h : (twoRayStar a s b t).rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true a s) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false b t)) := by
  unfold twoRayStar at h
  rw [rayRef_ofList_listStar] at h
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at h
    refine ⟨hk, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | _ + 2, h => simp at h
  · rw [ite_eq_right hk] at h
    cases h

theorem twoRayStar_rayRef_zero :
    (twoRayStar a s b t).rayRef 0 0 = some (LocalisedStellar.siteRay true a s) := by
  unfold twoRayStar
  rw [rayRef_ofList_listStar]
  rfl

theorem twoRayStar_rayRef_one :
    (twoRayStar a s b t).rayRef 0 1 = some (LocalisedStellar.siteRay false b t) := by
  unfold twoRayStar
  rw [rayRef_ofList_listStar]
  rfl

theorem twoRayStar_isSome {k : Nat} (h : (twoRayStar a s b t k).isSome = true) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [twoRayStar, RawConstellation.ofList] at h

end TwoRay

/-! ## The upstream hub chain `hub ⊎ K ⊎ Φ`

The hub's `−` ray is cut against the arrow side's input: `f ∘ π_j` and `(f × f) ∘ Diag_A`. -/

/-- **The arrow side of an upstream hub chain** (support; ledger S0.exec): every star holds one
`+` ray at `w'`, its input, where the wire's `−` ray meets it; its other rays are `−` rays at sites
apart from the cut and from the hub's free site `ℓh`, or pads; every payload plain. -/
structure UpArrow (w w' : SequentVertex) (ℓh : StableSite) (Φ : RawConstellation signature) :
    Prop where
  /-- Its rays. -/
  rays : ∀ j p x, Φ.rayRef j p = some x →
    (∃ π, x = LocalisedStellar.siteRay true (.address w') π ∧ PlainTerm π) ∨
      (∃ ℓ t, x = LocalisedStellar.siteRay false ℓ t ∧ PlainTerm t ∧ ℓ ≠ .address w ∧
        ℓ ≠ .address w' ∧ ℓ ≠ ℓh) ∨ PlainTerm x
  /-- An input in every star. -/
  input : ∀ j, Occurs Φ j →
    ∃ p π, Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π)
  /-- One input in every star. -/
  uniq : ∀ j p p' π π', Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π) →
    Φ.rayRef j p' = some (LocalisedStellar.siteRay true (.address w') π') → p = p'

/-- **The slots of an upstream hub chain** (support; ledger S0.exec): the arrow side's stars, the
wire, the hub. -/
def upSlot (k : Nat) : Nat := if k % 2 = 1 then 0 else if k = 2 then 1 else 2

/-- **The boundary sites of an upstream hub chain** (support; ledger S0.exec): the arrow side's
input `w'`, then the hub's output `w`. -/
def upSite (w w' : SequentVertex) (j : Nat) : StableSite :=
  if j = 0 then .address w' else .address w

section Upstream

variable {a : Nat} {w w' : SequentVertex} {ℓh : StableSite} {g h : Term signature}
  {Φ : RawConstellation signature}

theorem upSlot_arrow {k : Nat} (h₁ : k % 2 = 1) : upSlot k = 0 := by simp [upSlot, h₁]

theorem upSite_cases {i : Nat} (hi : i + 1 < 3) :
    (i = 0 ∧ upSite w w' i = .address w') ∨ (i = 1 ∧ upSite w w' i = .address w) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem upCut_rayRef_cases {k p : Nat} {x : Term signature}
    (hx : (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef k p = some x) :
    (k % 2 = 1 ∧ Φ.rayRef (k / 2) p = some x) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (.address w) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (.address w') X))) ∨
      (k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true ℓh g) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (.address w) h))) := by
  rw [cutUnion_rayRef] at hx
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at hx
    exact .inl ⟨h₁, hx⟩
  · rw [ite_eq_right h₁] at hx
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at hx
      obtain ⟨hk, hp⟩ := twoRayStar_rayRef hx
      exact .inr (.inr ⟨by omega, hp⟩)
    · rw [ite_eq_right h₂] at hx
      obtain ⟨hk, hp⟩ := wire_negAtom_rayRef a w w' hx
      exact .inr (.inl ⟨by omega, hp⟩)

theorem upCut_rayRef_arrow (j p : Nat) :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef (2 * j + 1) p =
      Φ.rayRef j p := by
  rw [cutUnion_rayRef, ite_eq_left (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega]

theorem upCut_rayRef_wire_zero :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef 2 0 =
      some (LocalisedStellar.siteRay true (.address w) X) := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_zero a w w'

theorem upCut_rayRef_wire_one :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef 2 1 =
      some (LocalisedStellar.siteRay false (.address w') X) := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_one a w w'

theorem upCut_rayRef_hub_zero :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef 0 0 =
      some (LocalisedStellar.siteRay true ℓh g) := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 0 % 2 = 1 by decide),
    ite_eq_left (show 0 % 4 = 0 by decide)]
  exact twoRayStar_rayRef_zero

theorem upCut_rayRef_hub_one :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (.address w) h) := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 0 % 2 = 1 by decide),
    ite_eq_left (show 0 % 4 = 0 by decide)]
  exact twoRayStar_rayRef_one

theorem upCut_isSome {k : Nat}
    (hk : (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ k).isSome = true) :
    (k % 2 = 1 ∧ (Φ (k / 2)).isSome = true) ∨ k = 2 ∨ k = 0 := by
  rw [cutUnion_apply] at hk
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at hk
    exact .inl ⟨h₁, hk⟩
  · rw [ite_eq_right h₁] at hk
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at hk
      have := twoRayStar_isSome hk
      exact .inr (.inr (by omega))
    · rw [ite_eq_right h₂] at hk
      have := wire_negAtom_isSome a w w' hk
      exact .inr (.inl (by omega))

theorem upCut_isSome_arrow {j : Nat} (hj : (Φ j).isSome = true) :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ (2 * j + 1)).isSome = true := by
  rw [cutUnion_apply, ite_eq_left (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega]
  exact hj

theorem upCut_isSome_wire :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ 2).isSome = true := by
  rw [cutUnion_apply, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  rfl

theorem upCut_isSome_hub :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ 0).isSome = true := by
  rw [cutUnion_apply, ite_eq_right (show ¬ 0 % 2 = 1 by decide),
    ite_eq_left (show 0 % 4 = 0 by decide)]
  rfl

/-- **An upstream cut union is a site chain** (support; ledger S0.exec): the arrow side, the wire
and the hub, linked at `w'` and at `w`. -/
def upSiteChain (hΦ : UpArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) :
    SiteChain (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) where
  n := 3
  slot := upSlot
  site := upSite w w'
  sgn _ := true
  slot_lt k _ := by
    unfold upSlot
    split
    · omega
    · split <;> omega
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hne
      exact ⟨2 * j + 1, upCut_isSome_arrow hj, upSlot_arrow (by omega)⟩
    · exact ⟨2, upCut_isSome_wire, rfl⟩
    · exact ⟨0, upCut_isSome_hub, rfl⟩
  site_inj i j hi hj hij := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · exact absurd hij.symm hww
    · exact absurd hij hww
    · rfl
  shape k p x hx := by
    rcases upCut_rayRef_cases hx with ⟨-, hΦx⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
        ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · rcases hΦ.rays _ _ _ hΦx with ⟨π, rfl, hπ⟩ | ⟨ℓ, t, rfl, ht, -⟩ | hp
      · exact .inr ⟨_, _, _, rfl, hπ⟩
      · exact .inr ⟨_, _, _, rfl, ht⟩
      · exact .inl hp
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, hg⟩
    · exact .inr ⟨_, _, _, rfl, hh⟩
  boundary k p bb i t hi hx := by
    rcases upSite_cases (w := w) (w' := w') hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rw [hs] at hx <;>
      rcases upCut_rayRef_cases hx with ⟨h₁, hΦx⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩
    · rcases hΦ.rays _ _ _ hΦx with ⟨π, he, -⟩ | ⟨ℓ, t', he, -, -, h₂ℓ, -⟩ | hp
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inl ⟨upSlot_arrow h₁, rfl⟩
      · obtain ⟨-, hs', -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd hs'.symm h₂ℓ
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hww
    · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hℓw'
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hww
    · rcases hΦ.rays _ _ _ hΦx with ⟨π, he, -⟩ | ⟨ℓ, t', he, -, h₁ℓ, -, -⟩ | hp
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 hww
      · obtain ⟨-, hs', -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd hs'.symm h₁ℓ
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1 hww
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hℓw
    · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  opposite k p bb ℓ t k' p' t' hx hx' := by
    by_cases h₁ : ℓ = .address w'
    · exact ⟨0, by decide, h₁⟩
    by_cases h₂ : ℓ = .address w
    · exact ⟨1, by decide, h₂⟩
    have quiet : ∀ {k p : Nat} {bb : Bool} {t : Term signature},
        (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef k p =
          some (LocalisedStellar.siteRay bb ℓ t) → bb = decide (ℓ = ℓh) := by
      intro k p bb t hx
      rcases upCut_rayRef_cases hx with ⟨-, hΦx⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩
      · rcases hΦ.rays _ _ _ hΦx with ⟨π, he, -⟩ | ⟨ℓ', t', he, -, -, -, h₃⟩ | hp
        · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₁
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          simp [h₃]
        · exact absurd hp LocalisedStellar.siteRay_not_plain
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₂
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₁
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₂
    have e₁ := quiet hx
    have e₂ := quiet hx'
    rw [← e₁] at e₂
    cases bb <;> simp at e₂
  unique k p p' bb i t t' hi hx hx' := by
    by_cases hk : k % 2 = 1
    · rw [← show 2 * (k / 2) + 1 = k by omega, upCut_rayRef_arrow] at hx hx'
      rcases hΦ.rays _ _ _ hx with ⟨π, he, -⟩ | ⟨ℓ, t₁, he, -, h₁ℓ, h₂ℓ, -⟩ | hp
      · obtain ⟨rfl, hs, rfl⟩ := LocalisedStellar.siteRay_inj he
        rw [hs] at hx'
        exact hΦ.uniq _ _ _ _ _ (hs ▸ hx) hx'
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases upSite_cases (w := w) (w' := w') hi with ⟨-, hs'⟩ | ⟨-, hs'⟩ <;> rw [hs'] at hs
        · exact absurd hs.symm h₂ℓ
        · exact absurd hs.symm h₁ℓ
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · have pos : ∀ {q : Nat} {t₀ : Term signature},
          (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef k q =
            some (LocalisedStellar.siteRay bb (upSite w w' i) t₀) → q = if bb then 0 else 1 := by
        intro q t₀ hq
        rcases upCut_rayRef_cases hq with ⟨h₁, -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
            ⟨-, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩
        · exact absurd h₁ hk
        all_goals (obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he; rfl)
      rw [pos hx, pos hx']
  right k hk hs := by
    rcases upCut_isSome hk with ⟨h₁, hΦk⟩ | rfl | rfl
    · obtain ⟨p, π, hp⟩ := hΦ.input _ hΦk
      refine ⟨p, π, ?_⟩
      rw [upSlot_arrow h₁, ← show 2 * (k / 2) + 1 = k by omega, upCut_rayRef_arrow]
      exact hp
    · exact ⟨0, X, upCut_rayRef_wire_zero⟩
    · exact absurd hs (by decide)
  left k hk hs := by
    rcases upCut_isSome hk with ⟨h₁, -⟩ | rfl | rfl
    · rw [upSlot_arrow h₁] at hs
      exact absurd hs (Nat.lt_irrefl 0)
    · exact ⟨1, X, upCut_rayRef_wire_one⟩
    · exact ⟨1, h, upCut_rayRef_hub_one⟩
  unify k j p q t u hjk hj hp hq := by
    rcases upCut_isSome (RawConstellation.isSome_of_rayRef hp) with ⟨h₁, -⟩ | rfl | rfl
    · have hj2 : j = 2 := by
        rcases upCut_isSome (RawConstellation.isSome_of_rayRef hq) with ⟨h₁', -⟩ | h' | h'
        · rw [upSlot_arrow h₁', upSlot_arrow h₁] at hjk
          cases hjk
        · exact h'
        · subst h'
          rw [upSlot_arrow h₁] at hjk
          cases hjk
      subst hj2
      rcases upCut_rayRef_cases hq with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
      · exact absurd h' (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact (LocalisedStellar.unifiable_X t).symm
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact (LocalisedStellar.unifiable_X t).symm
      · exact absurd h' (by decide)
    · rcases upCut_rayRef_cases hp with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
      · exact absurd h' (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · exact absurd h' (by decide)
    · have h0 : upSlot 0 = 2 := rfl
      rw [h0] at hjk
      omega

/-- **An upstream cut union is a hub chain** (support; ledger S0.exec): the wire at `2`, the hub at
`0`. -/
def upChain (hΦ : UpArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) :
    HubChain (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) where
  C := upSiteChain hΦ hne hww hℓw hℓw' hg hh
  three := rfl
  wire := 2
  hub := 0
  wire_occurs := upCut_isSome_wire
  hub_occurs := upCut_isSome_hub
  slot_wire := rfl
  slot_hub := rfl
  eq_wire k hk h1 := by
    rcases upCut_isSome hk with ⟨h₁, -⟩ | h' | h'
    · have h1' : upSlot k = 1 := h1
      rw [upSlot_arrow h₁] at h1'
      cases h1'
    · exact h'
    · subst h'
      exact absurd (show upSlot 0 = 1 from h1) (by decide)
  eq_hub k hk h2 := by
    rcases upCut_isSome hk with ⟨h₁, -⟩ | h' | h'
    · have h2' : upSlot k = 2 := h2
      rw [upSlot_arrow h₁] at h2'
      cases h2'
    · subst h'
      exact absurd (show upSlot 2 = 2 from h2) (by decide)
    · exact h'
  wire_rPort p t hR := by
    rcases upCut_rayRef_cases hR.2 with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
    · exact absurd h' (by decide)
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact absurd h' (by decide)
  wire_lPort p t hL := by
    rcases upCut_rayRef_cases hL.2 with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
    · exact absurd h' (by decide)
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact absurd h' (by decide)
  wire_ports p x hx := by
    rcases upCut_rayRef_cases hx with ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h', -⟩
    · exact absurd h' (by decide)
    · exact .inl ⟨X, show upSlot 2 + 1 < 3 by decide, upCut_rayRef_wire_zero⟩
    · exact .inr ⟨X, show 0 < upSlot 2 by decide, upCut_rayRef_wire_one⟩
    · exact absurd h' (by decide)

theorem upChain_slot (hΦ : UpArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) (k : Nat) :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.slot k = upSlot k := rfl

/-- **The right ports of an upstream chain's arrow side are its inputs** (support; ledger S0.exec).
-/
theorem upChain_rPort_arrow {hΦ : UpArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {j p : Nat}
    {t : Term signature} :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.RPort (2 * j + 1) p t ↔
      Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') t) := by
  show upSlot (2 * j + 1) + 1 < 3 ∧ _ = some (LocalisedStellar.siteRay true
    (upSite w w' (upSlot (2 * j + 1))) t) ↔ _
  rw [upSlot_arrow (by omega), upCut_rayRef_arrow]
  exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- **The left port of an upstream chain's hub is its output** (support; ledger S0.exec). -/
theorem upChain_lPort_hub {hΦ : UpArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {q : Nat}
    {t : Term signature} :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.LPort 0 q t ↔ q = 1 ∧ t = h := by
  constructor
  · rintro ⟨-, hq⟩
    rcases upCut_rayRef_cases hq with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨rfl, he⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact absurd (show (!true) = true from (LocalisedStellar.siteRay_inj he).1) (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨show 0 < upSlot 0 by decide, upCut_rayRef_hub_one⟩

/-- **The free rays of an upstream chain's arrow side** (support; ledger S0.exec): its rays other
than its input. -/
theorem upChain_free₀ {hΦ : UpArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {j p : Nat}
    {x : Term signature} :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).Free₀ (2 * j + 1) p x ↔
      Φ.rayRef j p = some x ∧ ∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π := by
  unfold HubChain.Free₀
  rw [upCut_rayRef_arrow]
  constructor
  · rintro ⟨hx, hR⟩
    refine ⟨hx, fun π hπ => hR π (upChain_rPort_arrow.mpr (hπ ▸ hx))⟩
  · rintro ⟨hx, hπ⟩
    refine ⟨hx, fun t hR => ?_⟩
    have h' := upChain_rPort_arrow.mp hR
    rw [hx] at h'
    exact hπ t (Option.some.inj h')

/-- **The free ray of an upstream chain's hub** (support; ledger S0.exec): its `+` ray `+ℓh(g)`. -/
theorem upChain_freeHub {hΦ : UpArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {p : Nat}
    {x : Term signature} :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).FreeHub p x ↔
      p = 0 ∧ x = LocalisedStellar.siteRay true ℓh g := by
  unfold HubChain.FreeHub
  constructor
  · rintro ⟨hx, hL⟩
    have hx' : (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef 0 p =
        some x := hx
    rcases upCut_rayRef_cases hx' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact ⟨rfl, rfl⟩
    · exact absurd (upChain_lPort_hub.mpr ⟨rfl, rfl⟩) (hL h)
  · rintro ⟨rfl, rfl⟩
    refine ⟨upCut_rayRef_hub_zero, fun t hL => ?_⟩
    obtain ⟨h', -⟩ := upChain_lPort_hub.mp hL
    cases h'

/-- **An upstream chain is sorted** (support; ledger S0.universe): one sort `σ` at both boundaries,
the arrow side typed at `L` with its inputs in `T_σ`, the wire's variable of sort `σ`, and the hub
with its output in `T_σ` and its free ray typed at `L`; the cut sites are `w` and `w'`. -/
def upSorted {L : Location S} (hΦ : UpArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) (σ : CaseSort S.Base)
    (hσ : SortInhabited S σ)
    (hΦT : ∀ j, Occurs Φ j → ∃ Γ : SortCtx S,
      (∀ p π, Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π) →
        InT S Γ σ π) ∧
      ∀ p x, Φ.rayRef j p = some x → (∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π) →
        RayTyped S L Γ x)
    (hhT : ∃ Γ : SortCtx S, InT S Γ σ h ∧ RayTyped S L Γ (LocalisedStellar.siteRay true ℓh g)) :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.Sorted L (cutSites (.negAtom a) w w') where
  sort _ := σ
  ctx k hk := by
    have hcut : ∀ ℓ, ℓ ≠ .address w → ℓ ≠ .address w' → ¬ cutSites (.negAtom a) w w' ℓ :=
      fun ℓ h₁ h₂ hc => hc.elim h₁ h₂
    rcases upCut_isSome hk with ⟨h₁, hΦk⟩ | rfl | rfl
    · obtain ⟨Γ, hΓin, hΓ⟩ := hΦT _ hΦk
      have hk' : k = 2 * (k / 2) + 1 := by omega
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR _ => ?_⟩
      · rw [hk'] at hR
        exact hΓin p t (upChain_rPort_arrow.mp hR)
      · have := hL.1
        have h0 : upSlot k = 0 := upSlot_arrow h₁
        change 0 < upSlot k at this
        rw [h0] at this
        exact absurd this (Nat.lt_irrefl 0)
      · rw [hk', upCut_rayRef_arrow] at hx
        have hnot : ∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π := fun π hπ =>
          hnR π (by rw [hk']; exact upChain_rPort_arrow.mpr (hπ ▸ hx))
        refine ⟨hΓ p x hx hnot, fun bb ℓ t he => ?_⟩
        rcases hΦ.rays _ _ _ hx with ⟨π, he', -⟩ | ⟨ℓ', t', he', -, h₁ℓ, h₂ℓ, -⟩ | hp
        · exact absurd he' (hnot π)
        · rw [he'] at he
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut _ h₁ℓ h₂ℓ
        · rw [he] at hp
          exact absurd hp LocalisedStellar.siteRay_not_plain
    · refine ⟨fun y => if y = 0 then some σ else none, fun p t hR => ?_, fun p t hL => ?_,
        fun p x hx hnR hnL => ?_⟩
      · rw [(upChain hΦ hne hww hℓw hℓw' hg hh).wire_rPort p t hR]
        exact inT_X hσ
      · rw [(upChain hΦ hne hww hℓw hℓw' hg hh).wire_lPort p t hL]
        exact inT_X hσ
      · rcases (upChain hΦ hne hww hℓw hℓw' hg hh).wire_ports p x hx with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact absurd ht (hnR t)
        · exact absurd ht (hnL t)
    · obtain ⟨Γ, hΓh, hΓg⟩ := hhT
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx _ hnL => ?_⟩
      · exact absurd (show upSlot 0 + 1 < 3 from hR.1) (by decide)
      · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
        exact hΓh
      · rcases upCut_rayRef_cases hx with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · refine ⟨hΓg, fun bb ℓ t he => ?_⟩
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut _ hℓw hℓw'
        · exact absurd (upChain_lPort_hub.mpr ⟨rfl, rfl⟩) (hnL h)

/-- **A first-slot star of an upstream chain is a star of its arrow side** (support; ledger
S0.exec). -/
theorem upCut_slot_zero {k : Nat}
    (hk : (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ k).isSome = true)
    (h0 : upSlot k = 0) : ∃ j, k = 2 * j + 1 ∧ (Φ j).isSome = true := by
  rcases upCut_isSome hk with ⟨h₁, hj⟩ | rfl | rfl
  · exact ⟨k / 2, by omega, hj⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

/-- **The support of an upstream cut union** (support; ledger S0.exec). -/
theorem upCut_supportBelow {N : Nat} (hN : Φ.SupportBelow N) :
    (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).SupportBelow (2 * N + 3) := by
  intro k hk
  rcases upCut_isSome hk with ⟨h₁, hj⟩ | rfl | rfl
  · have := hN _ hj
    omega
  · omega
  · omega

/-- **A context of a star of the arrow side, as `upSorted` asks** (support; ledger S0.universe):
the typing of `upSorted`'s `ctx`, for a named context. -/
theorem upSorted_sortedCtx_arrow {L : Location S} {hΦ : UpArrow w w' ℓh Φ}
    {hne : ∃ j, Occurs Φ j} {hww : (StableSite.address w) ≠ .address w'}
    {hℓw : ℓh ≠ .address w} {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h}
    {σ : CaseSort S.Base} {hσ : SortInhabited S σ}
    {hΦT : ∀ j, Occurs Φ j → ∃ Γ : SortCtx S,
      (∀ p π, Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π) →
        InT S Γ σ π) ∧
      ∀ p x, Φ.rayRef j p = some x → (∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π) →
        RayTyped S L Γ x}
    {hhT : ∃ Γ : SortCtx S, InT S Γ σ h ∧ RayTyped S L Γ (LocalisedStellar.siteRay true ℓh g)}
    {j : Nat} {Γ : SortCtx S}
    (hΓin : ∀ p π, Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π) →
      InT S Γ σ π)
    (hΓ : ∀ p x, Φ.rayRef j p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π) → RayTyped S L Γ x) :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.SortedCtx
      (upSorted hΦ hne hww hℓw hℓw' hg hh σ hσ hΦT hhT) (2 * j + 1) Γ := by
  refine ⟨fun p t hR => hΓin p t (upChain_rPort_arrow.mp hR), fun p t hL => ?_,
    fun p x hx hnR _ => ?_⟩
  · have := hL.1
    change 0 < upSlot (2 * j + 1) at this
    rw [upSlot_arrow (by omega)] at this
    exact absurd this (Nat.lt_irrefl 0)
  · rw [upCut_rayRef_arrow] at hx
    have hnot : ∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π := fun π hπ =>
      hnR π (upChain_rPort_arrow.mpr (hπ ▸ hx))
    refine ⟨hΓ p x hx hnot, fun bb ℓ t he => ?_⟩
    rcases hΦ.rays _ _ _ hx with ⟨π, he', -⟩ | ⟨ℓ', t', he', -, h₁ℓ, h₂ℓ, -⟩ | hp
    · exact absurd he' (hnot π)
    · rw [he'] at he
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact fun hc => hc.elim h₁ℓ h₂ℓ
    · rw [he] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **A context of the hub, as `upSorted` asks** (support; ledger S0.universe). -/
theorem upSorted_sortedCtx_hub {L : Location S} {hΦ : UpArrow w w' ℓh Φ}
    {hne : ∃ j, Occurs Φ j} {hww : (StableSite.address w) ≠ .address w'}
    {hℓw : ℓh ≠ .address w} {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h}
    {σ : CaseSort S.Base} {hσ : SortInhabited S σ}
    {hΦT : ∀ j, Occurs Φ j → ∃ Γ : SortCtx S,
      (∀ p π, Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π) →
        InT S Γ σ π) ∧
      ∀ p x, Φ.rayRef j p = some x → (∀ π, x ≠ LocalisedStellar.siteRay true (.address w') π) →
        RayTyped S L Γ x}
    {hhT : ∃ Γ : SortCtx S, InT S Γ σ h ∧ RayTyped S L Γ (LocalisedStellar.siteRay true ℓh g)}
    {Γ : SortCtx S} (hΓh : InT S Γ σ h)
    (hΓg : RayTyped S L Γ (LocalisedStellar.siteRay true ℓh g)) :
    (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.SortedCtx
      (upSorted hΦ hne hww hℓw hℓw' hg hh σ hσ hΦT hhT) 0 Γ := by
  refine ⟨fun p t hR => ?_, fun p t hL => ?_, fun p x hx _ hnL => ?_⟩
  · exact absurd (show upSlot 0 + 1 < 3 from hR.1) (by decide)
  · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
    exact hΓh
  · rcases upCut_rayRef_cases hx with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · refine ⟨hΓg, fun bb ℓ t he => ?_⟩
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact fun hc => hc.elim hℓw hℓw'
    · exact absurd (upChain_lPort_hub.mpr ⟨rfl, rfl⟩) (hnL h)

end Upstream

/-! ## The downstream hub chain `Φ ⊎ K ⊎ hub`

The arrow side's output is cut against the hub's `+` ray: `Diag_B ∘ f`. -/

/-- **The arrow side of a downstream hub chain** (support; ledger S0.exec): every star holds one
`−` ray at `w`, its output, where the wire's `+` ray meets it; its other rays are `+` rays at sites
apart from the cut and from the hub's free site `ℓh`, or pads; every payload plain. -/
structure DownArrow (w w' : SequentVertex) (ℓh : StableSite) (Φ : RawConstellation signature) :
    Prop where
  /-- Its rays. -/
  rays : ∀ j p x, Φ.rayRef j p = some x →
    (∃ t, x = LocalisedStellar.siteRay false (.address w) t ∧ PlainTerm t) ∨
      (∃ ℓ π, x = LocalisedStellar.siteRay true ℓ π ∧ PlainTerm π ∧ ℓ ≠ .address w ∧
        ℓ ≠ .address w' ∧ ℓ ≠ ℓh) ∨ PlainTerm x
  /-- An output in every star. -/
  output : ∀ j, Occurs Φ j →
    ∃ p t, Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t)
  /-- One output in every star. -/
  uniq : ∀ j p p' t t', Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t) →
    Φ.rayRef j p' = some (LocalisedStellar.siteRay false (.address w) t') → p = p'

/-- **The slots of a downstream hub chain** (support; ledger S0.exec): the arrow side's stars, the
wire, the hub. -/
def downSlot (k : Nat) : Nat := if k % 4 = 0 then 0 else if k = 2 then 1 else 2

/-- **The boundary sites of a downstream hub chain** (support; ledger S0.exec): the arrow side's
output `w`, then the hub's input `w'`. -/
def downSite (w w' : SequentVertex) (j : Nat) : StableSite :=
  if j = 0 then .address w else .address w'

section Downstream

variable {b : Nat} {w w' : SequentVertex} {ℓh : StableSite} {g h : Term signature}
  {Φ : RawConstellation signature}

theorem downSlot_arrow {k : Nat} (h₁ : k % 4 = 0) : downSlot k = 0 := by simp [downSlot, h₁]

theorem downSite_cases {i : Nat} (hi : i + 1 < 3) :
    (i = 0 ∧ downSite w w' i = .address w) ∨ (i = 1 ∧ downSite w w' i = .address w') := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem downCut_rayRef_cases {k p : Nat} {x : Term signature}
    (hx : (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef k p = some x) :
    (k % 4 = 0 ∧ Φ.rayRef (k / 4) p = some x) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (.address w) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (.address w') X))) ∨
      (k = 1 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (.address w') h) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false ℓh g))) := by
  rw [cutUnion_rayRef] at hx
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at hx
    obtain ⟨hk, hp⟩ := twoRayStar_rayRef hx
    exact .inr (.inr ⟨by omega, hp⟩)
  · rw [ite_eq_right h₁] at hx
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at hx
      exact .inl ⟨h₂, hx⟩
    · rw [ite_eq_right h₂] at hx
      obtain ⟨hk, hp⟩ := wire_negAtom_rayRef b w w' hx
      exact .inr (.inl ⟨by omega, hp⟩)

theorem downCut_rayRef_arrow (j p : Nat) :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef (4 * j) p =
      Φ.rayRef j p := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega]

theorem downCut_rayRef_wire_zero :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef 2 0 =
      some (LocalisedStellar.siteRay true (.address w) X) := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_zero b w w'

theorem downCut_rayRef_wire_one :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef 2 1 =
      some (LocalisedStellar.siteRay false (.address w') X) := by
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_one b w w'

theorem downCut_rayRef_hub_zero :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef 1 0 =
      some (LocalisedStellar.siteRay true (.address w') h) := by
  rw [cutUnion_rayRef, ite_eq_left (show 1 % 2 = 1 by decide)]
  exact twoRayStar_rayRef_zero

theorem downCut_rayRef_hub_one :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef 1 1 =
      some (LocalisedStellar.siteRay false ℓh g) := by
  rw [cutUnion_rayRef, ite_eq_left (show 1 % 2 = 1 by decide)]
  exact twoRayStar_rayRef_one

theorem downCut_isSome {k : Nat}
    (hk : (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g) k).isSome = true) :
    (k % 4 = 0 ∧ (Φ (k / 4)).isSome = true) ∨ k = 2 ∨ k = 1 := by
  rw [cutUnion_apply] at hk
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at hk
    have := twoRayStar_isSome hk
    exact .inr (.inr (by omega))
  · rw [ite_eq_right h₁] at hk
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at hk
      exact .inl ⟨h₂, hk⟩
    · rw [ite_eq_right h₂] at hk
      have := wire_negAtom_isSome b w w' hk
      exact .inr (.inl (by omega))

theorem downCut_isSome_arrow {j : Nat} (hj : (Φ j).isSome = true) :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g) (4 * j)).isSome = true := by
  rw [cutUnion_apply, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega]
  exact hj

theorem downCut_isSome_wire :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g) 2).isSome = true := by
  rw [cutUnion_apply, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  rfl

theorem downCut_isSome_hub :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g) 1).isSome = true := by
  rw [cutUnion_apply, ite_eq_left (show 1 % 2 = 1 by decide)]
  rfl

/-- **A downstream cut union is a site chain** (support; ledger S0.exec): the arrow side, the wire
and the hub, linked at `w` and at `w'`. -/
def downSiteChain (hΦ : DownArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) :
    SiteChain (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)) where
  n := 3
  slot := downSlot
  site := downSite w w'
  sgn _ := false
  slot_lt k _ := by
    unfold downSlot
    split
    · omega
    · split <;> omega
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hne
      exact ⟨4 * j, downCut_isSome_arrow hj, downSlot_arrow (by omega)⟩
    · exact ⟨2, downCut_isSome_wire, rfl⟩
    · exact ⟨1, downCut_isSome_hub, rfl⟩
  site_inj i j hi hj hij := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · exact absurd hij hww
    · exact absurd hij.symm hww
    · rfl
  shape k p x hx := by
    rcases downCut_rayRef_cases hx with ⟨-, hΦx⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
        ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · rcases hΦ.rays _ _ _ hΦx with ⟨t, rfl, ht⟩ | ⟨ℓ, π, rfl, hπ, -⟩ | hp
      · exact .inr ⟨_, _, _, rfl, ht⟩
      · exact .inr ⟨_, _, _, rfl, hπ⟩
      · exact .inl hp
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, hh⟩
    · exact .inr ⟨_, _, _, rfl, hg⟩
  boundary k p bb i t hi hx := by
    rcases downSite_cases (w := w) (w' := w') hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rw [hs] at hx <;>
      rcases downCut_rayRef_cases hx with ⟨h₁, hΦx⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩
    · rcases hΦ.rays _ _ _ hΦx with ⟨t', he, -⟩ | ⟨ℓ, π, he, -, h₁ℓ, -, -⟩ | hp
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inl ⟨downSlot_arrow h₁, rfl⟩
      · obtain ⟨-, hs', -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd hs'.symm h₁ℓ
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1 hww
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1 hww
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hℓw
    · rcases hΦ.rays _ _ _ hΦx with ⟨t', he, -⟩ | ⟨ℓ, π, he, -, -, h₂ℓ, -⟩ | hp
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hww
      · obtain ⟨-, hs', -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd hs'.symm h₂ℓ
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hww
    · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1.symm hℓw'
  opposite k p bb ℓ t k' p' t' hx hx' := by
    by_cases h₁ : ℓ = .address w
    · exact ⟨0, by decide, h₁⟩
    by_cases h₂ : ℓ = .address w'
    · exact ⟨1, by decide, h₂⟩
    have quiet : ∀ {k p : Nat} {bb : Bool} {t : Term signature},
        (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef k p =
          some (LocalisedStellar.siteRay bb ℓ t) → bb = !decide (ℓ = ℓh) := by
      intro k p bb t hx
      rcases downCut_rayRef_cases hx with ⟨-, hΦx⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩
      · rcases hΦ.rays _ _ _ hΦx with ⟨t', he, -⟩ | ⟨ℓ', π, he, -, -, -, h₃⟩ | hp
        · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₁
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          simp [h₃]
        · exact absurd hp LocalisedStellar.siteRay_not_plain
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₁
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₂
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 h₂
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp
    have e₁ := quiet hx
    have e₂ := quiet hx'
    rw [← e₁] at e₂
    cases bb <;> simp at e₂
  unique k p p' bb i t t' hi hx hx' := by
    by_cases hk : k % 4 = 0
    · rw [← show 4 * (k / 4) = k by omega, downCut_rayRef_arrow] at hx hx'
      rcases hΦ.rays _ _ _ hx with ⟨t₁, he, -⟩ | ⟨ℓ, π, he, -, h₁ℓ, h₂ℓ, -⟩ | hp
      · obtain ⟨rfl, hs, rfl⟩ := LocalisedStellar.siteRay_inj he
        rw [hs] at hx'
        exact hΦ.uniq _ _ _ _ _ (hs ▸ hx) hx'
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases downSite_cases (w := w) (w' := w') hi with ⟨-, hs'⟩ | ⟨-, hs'⟩ <;> rw [hs'] at hs
        · exact absurd hs.symm h₁ℓ
        · exact absurd hs.symm h₂ℓ
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · have pos : ∀ {q : Nat} {t₀ : Term signature},
          (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef k q =
            some (LocalisedStellar.siteRay bb (downSite w w' i) t₀) →
            q = if bb then 0 else 1 := by
        intro q t₀ hq
        rcases downCut_rayRef_cases hq with ⟨h₁, -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
            ⟨-, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩
        · exact absurd h₁ hk
        all_goals (obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he; rfl)
      rw [pos hx, pos hx']
  right k hk hs := by
    rcases downCut_isSome hk with ⟨h₁, hΦk⟩ | rfl | rfl
    · obtain ⟨p, t, hp⟩ := hΦ.output _ hΦk
      refine ⟨p, t, ?_⟩
      rw [downSlot_arrow h₁, ← show 4 * (k / 4) = k by omega, downCut_rayRef_arrow]
      exact hp
    · exact ⟨1, X, downCut_rayRef_wire_one⟩
    · exact absurd hs (by decide)
  left k hk hs := by
    rcases downCut_isSome hk with ⟨h₁, -⟩ | rfl | rfl
    · rw [downSlot_arrow h₁] at hs
      exact absurd hs (Nat.lt_irrefl 0)
    · exact ⟨0, X, downCut_rayRef_wire_zero⟩
    · exact ⟨0, h, downCut_rayRef_hub_zero⟩
  unify k j p q t u hjk hj hp hq := by
    rcases downCut_isSome (RawConstellation.isSome_of_rayRef hp) with ⟨h₁, -⟩ | rfl | rfl
    · have hj2 : j = 2 := by
        rcases downCut_isSome (RawConstellation.isSome_of_rayRef hq) with ⟨h₁', -⟩ | h' | h'
        · rw [downSlot_arrow h₁', downSlot_arrow h₁] at hjk
          cases hjk
        · exact h'
        · subst h'
          rw [downSlot_arrow h₁] at hjk
          cases hjk
      subst hj2
      rcases downCut_rayRef_cases hq with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
      · exact absurd h' (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact (LocalisedStellar.unifiable_X t).symm
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact (LocalisedStellar.unifiable_X t).symm
      · exact absurd h' (by decide)
    · rcases downCut_rayRef_cases hp with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
      · exact absurd h' (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · exact absurd h' (by decide)
    · have h1 : downSlot 1 = 2 := rfl
      rw [h1] at hjk
      omega

/-- **A downstream cut union is a hub chain** (support; ledger S0.exec): the wire at `2`, the hub
at `1`. -/
def downChain (hΦ : DownArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) :
    HubChain (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)) where
  C := downSiteChain hΦ hne hww hℓw hℓw' hg hh
  three := rfl
  wire := 2
  hub := 1
  wire_occurs := downCut_isSome_wire
  hub_occurs := downCut_isSome_hub
  slot_wire := rfl
  slot_hub := rfl
  eq_wire k hk h1 := by
    rcases downCut_isSome hk with ⟨h₁, -⟩ | h' | h'
    · have h1' : downSlot k = 1 := h1
      rw [downSlot_arrow h₁] at h1'
      cases h1'
    · exact h'
    · subst h'
      exact absurd (show downSlot 1 = 1 from h1) (by decide)
  eq_hub k hk h2 := by
    rcases downCut_isSome hk with ⟨h₁, -⟩ | h' | h'
    · have h2' : downSlot k = 2 := h2
      rw [downSlot_arrow h₁] at h2'
      cases h2'
    · subst h'
      exact absurd (show downSlot 2 = 2 from h2) (by decide)
    · exact h'
  wire_rPort p t hR := by
    rcases downCut_rayRef_cases hR.2 with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
    · exact absurd h' (by decide)
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact absurd h' (by decide)
  wire_lPort p t hL := by
    rcases downCut_rayRef_cases hL.2 with ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h', -⟩
    · exact absurd h' (by decide)
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact (LocalisedStellar.siteRay_inj he).2.2
    · exact absurd h' (by decide)
  wire_ports p x hx := by
    rcases downCut_rayRef_cases hx with ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h', -⟩
    · exact absurd h' (by decide)
    · exact .inr ⟨X, show 0 < downSlot 2 by decide, downCut_rayRef_wire_zero⟩
    · exact .inl ⟨X, show downSlot 2 + 1 < 3 by decide, downCut_rayRef_wire_one⟩
    · exact absurd h' (by decide)

/-- **The right ports of a downstream chain's arrow side are its outputs** (support; ledger
S0.exec). -/
theorem downChain_rPort_arrow {hΦ : DownArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {j p : Nat}
    {t : Term signature} :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).C.RPort (4 * j) p t ↔
      Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t) := by
  show downSlot (4 * j) + 1 < 3 ∧ _ = some (LocalisedStellar.siteRay false
    (downSite w w' (downSlot (4 * j))) t) ↔ _
  rw [downSlot_arrow (by omega), downCut_rayRef_arrow]
  exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- **The left port of a downstream chain's hub is its input** (support; ledger S0.exec). -/
theorem downChain_lPort_hub {hΦ : DownArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {q : Nat}
    {t : Term signature} :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).C.LPort 1 q t ↔ q = 0 ∧ t = h := by
  constructor
  · rintro ⟨-, hq⟩
    rcases downCut_rayRef_cases hq with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨-, he⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (show (!false) = false from (LocalisedStellar.siteRay_inj he).1) (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨show 0 < downSlot 1 by decide, downCut_rayRef_hub_zero⟩

/-- **The free rays of a downstream chain's arrow side** (support; ledger S0.exec): its rays other
than its output. -/
theorem downChain_free₀ {hΦ : DownArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {j p : Nat}
    {x : Term signature} :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).Free₀ (4 * j) p x ↔
      Φ.rayRef j p = some x ∧ ∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t := by
  unfold HubChain.Free₀
  rw [downCut_rayRef_arrow]
  constructor
  · rintro ⟨hx, hR⟩
    refine ⟨hx, fun t ht => hR t (downChain_rPort_arrow.mpr (ht ▸ hx))⟩
  · rintro ⟨hx, ht⟩
    refine ⟨hx, fun t hR => ?_⟩
    have h' := downChain_rPort_arrow.mp hR
    rw [hx] at h'
    exact ht t (Option.some.inj h')

/-- **The free ray of a downstream chain's hub** (support; ledger S0.exec): its `−` ray `−ℓh(g)`. -/
theorem downChain_freeHub {hΦ : DownArrow w w' ℓh Φ} {hne : ∃ j, Occurs Φ j}
    {hww : (StableSite.address w) ≠ .address w'} {hℓw : ℓh ≠ .address w}
    {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h} {p : Nat}
    {x : Term signature} :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).FreeHub p x ↔
      p = 1 ∧ x = LocalisedStellar.siteRay false ℓh g := by
  unfold HubChain.FreeHub
  constructor
  · rintro ⟨hx, hL⟩
    have hx' : (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).rayRef 1 p =
        some x := hx
    rcases downCut_rayRef_cases hx' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact absurd (downChain_lPort_hub.mpr ⟨rfl, rfl⟩) (hL h)
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨downCut_rayRef_hub_one, fun t hL => ?_⟩
    obtain ⟨h', -⟩ := downChain_lPort_hub.mp hL
    cases h'

/-- **A downstream chain is sorted** (support; ledger S0.universe): one sort `σ` at both
boundaries, the arrow side typed at `L` with its outputs in `T_σ`, the wire's variable of sort
`σ`, and the hub with its input in `T_σ` and its free ray typed at `L`; the cut sites are `w` and
`w'`. -/
def downSorted {L : Location S} (hΦ : DownArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) (σ : CaseSort S.Base)
    (hσ : SortInhabited S σ)
    (hΦT : ∀ j, Occurs Φ j → ∃ Γ : SortCtx S,
      (∀ p t, Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t) →
        InT S Γ σ t) ∧
      ∀ p x, Φ.rayRef j p = some x → (∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t) →
        RayTyped S L Γ x)
    (hhT : ∃ Γ : SortCtx S, InT S Γ σ h ∧ RayTyped S L Γ (LocalisedStellar.siteRay false ℓh g)) :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).C.Sorted L (cutSites (.negAtom b) w w') where
  sort _ := σ
  ctx k hk := by
    have hcut : ∀ ℓ, ℓ ≠ .address w → ℓ ≠ .address w' → ¬ cutSites (.negAtom b) w w' ℓ :=
      fun ℓ h₁ h₂ hc => hc.elim h₁ h₂
    rcases downCut_isSome hk with ⟨h₁, hΦk⟩ | rfl | rfl
    · obtain ⟨Γ, hΓout, hΓ⟩ := hΦT _ hΦk
      have hk' : k = 4 * (k / 4) := by omega
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR _ => ?_⟩
      · rw [hk'] at hR
        exact hΓout p t (downChain_rPort_arrow.mp hR)
      · have := hL.1
        have h0 : downSlot k = 0 := downSlot_arrow h₁
        change 0 < downSlot k at this
        rw [h0] at this
        exact absurd this (Nat.lt_irrefl 0)
      · rw [hk', downCut_rayRef_arrow] at hx
        have hnot : ∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t := fun t ht =>
          hnR t (by rw [hk']; exact downChain_rPort_arrow.mpr (ht ▸ hx))
        refine ⟨hΓ p x hx hnot, fun bb ℓ t he => ?_⟩
        rcases hΦ.rays _ _ _ hx with ⟨t', he', -⟩ | ⟨ℓ', π, he', -, h₁ℓ, h₂ℓ, -⟩ | hp
        · exact absurd he' (hnot t')
        · rw [he'] at he
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut _ h₁ℓ h₂ℓ
        · rw [he] at hp
          exact absurd hp LocalisedStellar.siteRay_not_plain
    · refine ⟨fun y => if y = 0 then some σ else none, fun p t hR => ?_, fun p t hL => ?_,
        fun p x hx hnR hnL => ?_⟩
      · rw [(downChain hΦ hne hww hℓw hℓw' hg hh).wire_rPort p t hR]
        exact inT_X hσ
      · rw [(downChain hΦ hne hww hℓw hℓw' hg hh).wire_lPort p t hL]
        exact inT_X hσ
      · rcases (downChain hΦ hne hww hℓw hℓw' hg hh).wire_ports p x hx with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact absurd ht (hnR t)
        · exact absurd ht (hnL t)
    · obtain ⟨Γ, hΓh, hΓg⟩ := hhT
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx _ hnL => ?_⟩
      · exact absurd (show downSlot 1 + 1 < 3 from hR.1) (by decide)
      · obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
        exact hΓh
      · rcases downCut_rayRef_cases hx with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd (downChain_lPort_hub.mpr ⟨rfl, rfl⟩) (hnL h)
        · refine ⟨hΓg, fun bb ℓ t he => ?_⟩
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut _ hℓw hℓw'

/-- **A first-slot star of a downstream chain is a star of its arrow side** (support; ledger
S0.exec). -/
theorem downCut_slot_zero {k : Nat}
    (hk : (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g) k).isSome = true)
    (h0 : downSlot k = 0) : ∃ j, k = 4 * j ∧ (Φ j).isSome = true := by
  rcases downCut_isSome hk with ⟨h₁, hj⟩ | rfl | rfl
  · exact ⟨k / 4, by omega, hj⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

/-- **The support of a downstream cut union** (support; ledger S0.exec). -/
theorem downCut_supportBelow {N : Nat} (hN : Φ.SupportBelow N) :
    (cutUnion (.negAtom b) w w' Φ (twoRayStar (.address w') h ℓh g)).SupportBelow (4 * N + 3) := by
  intro k hk
  rcases downCut_isSome hk with ⟨h₁, hj⟩ | rfl | rfl
  · have := hN _ hj
    omega
  · omega
  · omega

/-- **A context of a star of the arrow side, as `downSorted` asks** (support; ledger S0.universe).
-/
theorem downSorted_sortedCtx_arrow {L : Location S} {hΦ : DownArrow w w' ℓh Φ}
    {hne : ∃ j, Occurs Φ j} {hww : (StableSite.address w) ≠ .address w'}
    {hℓw : ℓh ≠ .address w} {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h}
    {σ : CaseSort S.Base} {hσ : SortInhabited S σ}
    {hΦT : ∀ j, Occurs Φ j → ∃ Γ : SortCtx S,
      (∀ p t, Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t) →
        InT S Γ σ t) ∧
      ∀ p x, Φ.rayRef j p = some x → (∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t) →
        RayTyped S L Γ x}
    {hhT : ∃ Γ : SortCtx S, InT S Γ σ h ∧ RayTyped S L Γ (LocalisedStellar.siteRay false ℓh g)}
    {j : Nat} {Γ : SortCtx S}
    (hΓout : ∀ p t, Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t) →
      InT S Γ σ t)
    (hΓ : ∀ p x, Φ.rayRef j p = some x →
      (∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t) → RayTyped S L Γ x) :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).C.SortedCtx
      (downSorted hΦ hne hww hℓw hℓw' hg hh σ hσ hΦT hhT) (4 * j) Γ := by
  refine ⟨fun p t hR => hΓout p t (downChain_rPort_arrow.mp hR), fun p t hL => ?_,
    fun p x hx hnR _ => ?_⟩
  · have := hL.1
    change 0 < downSlot (4 * j) at this
    rw [downSlot_arrow (by omega)] at this
    exact absurd this (Nat.lt_irrefl 0)
  · rw [downCut_rayRef_arrow] at hx
    have hnot : ∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t := fun t ht =>
      hnR t (downChain_rPort_arrow.mpr (ht ▸ hx))
    refine ⟨hΓ p x hx hnot, fun bb ℓ t he => ?_⟩
    rcases hΦ.rays _ _ _ hx with ⟨t', he', -⟩ | ⟨ℓ', π, he', -, h₁ℓ, h₂ℓ, -⟩ | hp
    · exact absurd he' (hnot t')
    · rw [he'] at he
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact fun hc => hc.elim h₁ℓ h₂ℓ
    · rw [he] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **A context of the hub, as `downSorted` asks** (support; ledger S0.universe). -/
theorem downSorted_sortedCtx_hub {L : Location S} {hΦ : DownArrow w w' ℓh Φ}
    {hne : ∃ j, Occurs Φ j} {hww : (StableSite.address w) ≠ .address w'}
    {hℓw : ℓh ≠ .address w} {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h}
    {σ : CaseSort S.Base} {hσ : SortInhabited S σ}
    {hΦT : ∀ j, Occurs Φ j → ∃ Γ : SortCtx S,
      (∀ p t, Φ.rayRef j p = some (LocalisedStellar.siteRay false (.address w) t) →
        InT S Γ σ t) ∧
      ∀ p x, Φ.rayRef j p = some x → (∀ t, x ≠ LocalisedStellar.siteRay false (.address w) t) →
        RayTyped S L Γ x}
    {hhT : ∃ Γ : SortCtx S, InT S Γ σ h ∧ RayTyped S L Γ (LocalisedStellar.siteRay false ℓh g)}
    {Γ : SortCtx S} (hΓh : InT S Γ σ h)
    (hΓg : RayTyped S L Γ (LocalisedStellar.siteRay false ℓh g)) :
    (downChain (b := b) hΦ hne hww hℓw hℓw' hg hh).C.SortedCtx
      (downSorted hΦ hne hww hℓw hℓw' hg hh σ hσ hΦT hhT) 1 Γ := by
  refine ⟨fun p t hR => ?_, fun p t hL => ?_, fun p x hx _ hnL => ?_⟩
  · exact absurd (show downSlot 1 + 1 < 3 from hR.1) (by decide)
  · obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
    exact hΓh
  · rcases downCut_rayRef_cases hx with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact absurd (downChain_lPort_hub.mpr ⟨rfl, rfl⟩) (hnL h)
    · refine ⟨hΓg, fun bb ℓ t he => ?_⟩
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact fun hc => hc.elim hℓw hℓw'

end Downstream

end TranscendentalSyntax.MLL.CaseTyped
