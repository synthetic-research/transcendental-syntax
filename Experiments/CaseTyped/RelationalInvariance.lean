import Experiments.CaseTyped.Grounding

/-!
# R_c⁺: relational invariance (F2)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is F2, the second foundation lemma of the R_c⁺ Lean
plan (issuecomment-7284732686, §0 Finding 3 and §3, "F: foundations"): relational invariance (RIT),
"If a bijection of bundles preserves sides, the skeleton and the ground port relations, then the
verdicts agree". It generalises H's proof of η-ref, steps 1–5 (H report ll. 349–355), with VH's
repairs (VH report ll. 40–72, 275–283).

**What it defines.**
- *Ground port relations* (`StarGround`, `GroundPortRel`): the tuples of ground rays, position by
  position, that a star realises over its sorted ground instances.
- *Labelled isomorphisms* (`LabelledIso`): isomorphisms of diagrams over two constellations,
  relative to a relation on stars and one on rays; shadow isomorphisms are an instance
  (`ShadowIso.toLabelledIso`), and they compose and invert (`LabelledIso.trans`,
  `LabelledIso.symm`).
- *Relational correspondences* (`RelationalCorrespondence`): RIT's data, a bijection of the two
  pairs' skeletons given star by star and ray by ray, keeping the partner structure and the ground
  port relations.

**What it proves.**
- *Ground correctness depends on a star only through its ground port relation*
  (`LinkDiagram.groundCorrect_iff_groundPortRel`), and a typed star's sorted ground instance stays
  typed (`StarGround.starTyped_instance`), with no variable left (`StarGround.ground_instance`).
- *Diagrams transfer* (`RelationalCorrespondence.transfer`): a correct saturated diagram of the
  first pair has one of the second over the same graph, its vertices and rays standing for the
  original's (H's steps 2–4: collapse, lift, correctness both ways, saturation both ways).
- *Shadows coincide* (`RelationalCorrespondence.shadowEquiv_transfer`), so *classes correspond*
  (`RelationalCorrespondence.shadowClassCount_iff`, through `ClassCount.transfer`), and finiteness
  transfers (H's step 5).
- *RIT* (`RelationalCorrespondence.psh_iff`): for two pairs in `𝒰_c` at one location, a relational
  correspondence gives them the same verdict; forwards it needs only the target pair in `𝒰_c`
  (`RelationalCorrespondence.psh_of`). `psh_iff_of_oracle` is the same with a sort oracle and no
  choice.

**The hypotheses of RIT, and VH's counterexamples** (VH report ll. 59–70; the fixtures
`Fixtures.fixtureA1`, `fixtureA1b`, `fixtureA2` and `fixtureA3` of `CaseTyped.Targets`).
- *The target pair in `𝒰_c`* (`PairUniverseCore`). A1: `σ = [+d1(u), +d2(u)]` and its refinement
  at `u` correspond (one star for two, positions kept, the same partners and ground tuples, and
  the labels' bijection), the source pair is in `𝒰_c` and passes, but in the target each copy is
  an alternative of two splits, so H3_c (i) fails. A1b: the refinement's split at `d2` has
  unifiable guards, H3_c (i) again.
- *A skeleton-preserving bijection* (the clauses `vertexLabel` and `endLabel`). A2: refining
  `σ = [+i(u), −y(l), −y(r)]` puts both `−y` rays in one bundle; their two keys become one, so no
  correspondence keeps the end labels apart (and H3_c (ii) fails in the target).
- *Typing* (in `PairUniverseCore`, and through the sorted ground instances). A3: the ill-sorted
  `σ = [+i(u), −y(u)]` has no sorted ground instance, so its ground port relation is empty and no
  correspondence relates it to its refinement; read with unsorted instances one would, and only the
  typing of the pair would separate the verdicts.

**Choices made here.**
- *The bijection of bundles is given ray by ray* (`RelationalCorrespondence.port`), with the
  skeleton's keys corresponding through the labels (`vertexLabel`, `endLabel`): an alternative may
  hold two rays of one bundle (`Fixtures.fixtureTwoRaysCountTwice`), where a bijection of keys does
  not say which ray stands for which, and at an R00 site a ray's partners depend on its payload, so
  the partner structure is asked ray by ray.
- *Sides are not asked to be kept*: they are part of the labels (`VertexLabel.alt`), which the
  skeleton clauses keep up to the bijection; the proof never uses them otherwise.
- *Ground port relations over sorted ground instances*, as F1 grounds diagrams (`StarGround`, the
  star form of `LinkDiagram.SortedGroundAt`), so an ill-sorted star realises nothing.

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence`
at 934b2761, cited by the plan's labels (§0), and the #58 records by comment id.
- η-ref's setting, claim and proof (H report ll. 340–358): "1. The graph … 2. Diagrams … collapse
  onto diagrams … and saturation is preserved both ways. 3. Correctness, collapse direction … 4.
  Correctness, lift direction … 5. The count. Shadows coincide, so classes up to alternatives
  correspond bijectively, and finiteness transfers. 6. The universe."
- VH's verification of it (VH report ll. 40–58), its counterexamples A1–A3 (ll. 59–70), and the
  repairs (ll. 275–283), in particular 1 (η-ref's hypotheses) and 6 ("≃_c ⊇ ~E: holds between typed
  constellations, or with plain rays exempt from sorting").
- The plan's statement (§0 Finding 3; §3, F2) and its trace shadow (§1.2).
- The executors: `vh` (`skel`, `h3c_ok`, `partners`, `verdict`, ll. 224–231, 269–286, 432–460) and
  `rc` (`skel_ray`, `h3c`, ll. 362–385), for the skeleton and the shadows.

**What is not claimed.** That the target pair is in `𝒰_c`: RIT assumes it (VH's step 6 is false in
general, A1). Anything about diagram classes (execution's), as opposed to shadow classes. Anything
needing the sequent interpretation (`interpDualC`, B18).

**Choice.** `SortOracle.classical`, through F1, and the theorems through it, `psh_of` and
`psh_iff`, use `Classical.choice`; the `_of_oracle` forms use none.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, given S0.sorts,
S0.pres, S0.universe, S0.interface, S0.duality and S0.psh as each rests on them
(`docs/case-typed-ledger.tsv`). Supplied here: nothing. Generated here: nothing; RIT is a
foundation lemma, with no item of its own in the synthesis's §4.

**Imports.** `CaseTyped.Grounding`, for F1 (`LinkDiagram.groundCorrect_of_correct`,
`LinkDiagram.correct_of_groundCorrect`, `LinkDiagram.SortedGroundAt`), the sort oracles and
`exists_fin_family`; through it the diagram layer, the shadows and the pole (`PairDiagram`,
`ShadowIso`, `ShadowClassCount`, `PairUniverseCore`, `PSh`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Terms under substitutions -/

/-- **Substituting terms of the right sorts keeps a term in its language** (support; ledger
S0.sorts): if `ζ` sends each variable allowed by `V` at sort `s` into `T_s` under `V'`, then `ζ`
sends `T_τ` under `V` into `T_τ` under `V'`. -/
theorem InTWith.subst {V V' : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V τ t) {ζ : Nat → Term signature}
    (hζ : ∀ x s, V x s → InTWith S V' s (ζ x)) : InTWith S V' τ (Term.subst ζ t) := by
  induction h with
  | var hv => exact hζ _ _ hv
  | unit => rw [subst_unitTerm]; exact .unit
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | pair _ _ ih₁ ih₂ => rw [subst_pairTerm]; exact .pair ih₁ ih₂
  | base _ ih => rw [subst_baseTerm]; exact .base ih

/-- **A plain term with plain images of its variables stays plain** (support; ledger S0.universe).
-/
theorem plainTerm_subst {t : Term signature} (h : PlainTerm t) {ζ : Nat → Term signature}
    (hζ : ∀ x, t.HasVar x → PlainTerm (ζ x)) : PlainTerm (Term.subst ζ t) := by
  induction h with
  | var x => exact hζ x rfl
  | app f args _ ih => exact .app f _ fun i => ih i fun x hx => hζ x ⟨i, hx⟩

/-- **No generated constructor appears under a substitution that brings none** (support; ledger
S0.universe). -/
theorem noGenCtor_subst : ∀ {t : Term signature}, NoGenCtor t → ∀ {ζ : Nat → Term signature},
    (∀ x, t.HasVar x → NoGenCtor (ζ x)) → NoGenCtor (Term.subst ζ t)
  | .var x, _, _, hζ => hζ x rfl
  | .app _ _, ⟨hh, hargs⟩, _, hζ => ⟨hh, fun i => noGenCtor_subst (hargs i) fun x hx => hζ x ⟨i, hx⟩⟩

/-- **A term with ground images of its variables is ground** (support; ledger S0.pres). -/
theorem ground_subst {t : Term signature} {ζ : Nat → Term signature}
    (hζ : ∀ x, t.HasVar x → Term.Ground (ζ x)) : Term.Ground (Term.subst ζ t) := by
  induction t with
  | var x => exact hζ x rfl
  | app _ args ih => exact fun i => ih i fun x hx => hζ x ⟨i, hx⟩

/-- **The variables of a substituted term** (support; ledger S0.sorts): those of the images of its
variables. -/
theorem exists_hasVar_of_hasVar_subst {t : Term signature} {ζ : Nat → Term signature} {y : Nat}
    (h : (Term.subst ζ t).HasVar y) : ∃ x, t.HasVar x ∧ (ζ x).HasVar y := by
  induction t with
  | var x => exact ⟨x, rfl, h⟩
  | app _ args ih =>
      obtain ⟨i, hi⟩ := h
      obtain ⟨x, hx, hy⟩ := ih i hi
      exact ⟨x, ⟨i, hx⟩, hy⟩

/-- **Two substitutions equal on a term agree on its variables** (support; ledger S0.sorts). -/
theorem eq_of_subst_eq_of_hasVar {t : Term signature} {ζ ζ' : Nat → Term signature}
    (h : Term.subst ζ t = Term.subst ζ' t) {x : Nat} (hx : t.HasVar x) : ζ x = ζ' x := by
  induction t with
  | var y => cases hx; exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hx
      injection h with _ h'
      exact ih i (congrFun h' i) hi

/-! ## Ground port relations -/

/-- **A sorted ground substitution for a star** (support; ledger S0.pres): a sort context `Γ` that
types the star at `L`, a closed value of sort `τ` for each variable of sort `τ`, and a closed R00
payload for each R00 variable. At a vertex of a diagram this is `LinkDiagram.SortedGroundAt`
(`LinkDiagram.sortedGroundAt_iff`). -/
def StarGround (L : Location S) (s : RawStar signature) (ζ : Nat → Term signature) : Prop :=
  ∃ Γ : SortCtx S, (∀ i, RayTyped S L Γ (s.2 i)) ∧ ClosedSorted S Γ ζ ∧
    ∀ x, Γ x = none → Term.Ground (ζ x) ∧ R00Payload S Γ (ζ x)

theorem LinkDiagram.sortedGroundAt_iff {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) {L : Location S} {v : Fin δ.graph.vertexCount}
    {ζ : Nat → Term signature} : δ.SortedGroundAt L v ζ ↔ StarGround L (δ.starAt v) ζ :=
  Iff.rfl

/-- **The ground port relation of star `k` of `X`** (support; ledger S0.pres): the tuples `g` of
ground rays, position by position, that a sorted ground substitution `ζ` of the star realises. Each
ray is taken uncoloured, as an edge's equation takes it (`LinkDiagram.EdgeHolds`): a site ray
`±ℓ(t)` contributes `ℓ(ζ t)`, which determines its ground payload `ζ t`. -/
def GroundPortRel (L : Location S) (X : RawConstellation signature) (k : Nat)
    (g : Nat → Term signature) : Prop :=
  ∃ s ζ, X k = some s ∧ StarGround L s ζ ∧
    ∀ p r, X.rayRef k p = some r → g p = Term.subst ζ (Term.underlying r)

/-- **The ground rays of star `k` of `X` under `ζ`** (support; ledger S0.pres), position by
position; a position with no ray gets a variable. -/
def groundRays (X : RawConstellation signature) (k : Nat) (ζ : Nat → Term signature) (p : Nat) :
    Term signature :=
  match X.rayRef k p with
  | some r => Term.subst ζ (Term.underlying r)
  | none => .var 0

theorem groundRays_of_rayRef {X : RawConstellation signature} {k p : Nat}
    {ζ : Nat → Term signature} {r : Term signature} (h : X.rayRef k p = some r) :
    groundRays X k ζ p = Term.subst ζ (Term.underlying r) := by
  unfold groundRays
  rw [h]

/-- **A ray of an edge is at its reference** (support; ledger S0.psh), at the source star. -/
theorem LinkDiagram.rayRef_left {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (e : Fin δ.graph.edgeCount) :
    X.rayRef (δ.map.vertex (δ.graph.source e)) (δ.map.edge e).left.index.val =
      some (δ.map.edge e).left.value := by
  rw [← δ.map.preservesSource e]
  exact IndexedRay.rayRef_eq _

/-- **A ray of an edge is at its reference** (support; ledger S0.psh), at the target star. -/
theorem LinkDiagram.rayRef_right {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (e : Fin δ.graph.edgeCount) :
    X.rayRef (δ.map.vertex (δ.graph.target e)) (δ.map.edge e).right.index.val =
      some (δ.map.edge e).right.value := by
  rw [← δ.map.preservesTarget e]
  exact IndexedRay.rayRef_eq _

/-- **Ground correctness depends on a star only through its ground port relation** (support;
ledger S0.psh): a diagram has a sorted ground solution iff each vertex can be given a tuple of its
star's ground port relation so that the two ends of every edge carry one ground ray. The graph and
the edges' ray positions (the skeleton the diagram covers) are fixed; the stars enter only through
`GroundPortRel`. -/
theorem LinkDiagram.groundCorrect_iff_groundPortRel {X : RawConstellation signature}
    {R : LinkRelation} (δ : LinkDiagram X R) {L : Location S} :
    δ.GroundCorrect L ↔ ∃ g : Fin δ.graph.vertexCount → Nat → Term signature,
      (∀ v, GroundPortRel L X (δ.map.vertex v) (g v)) ∧
        ∀ e, g (δ.graph.source e) (δ.map.edge e).left.index.val =
          g (δ.graph.target e) (δ.map.edge e).right.index.val := by
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨fun v => groundRays X (δ.map.vertex v) (ξ v), fun v => ⟨δ.starAt v, ξ v,
      (Option.some_get _).symm, hξ.sorted v, fun p r hr => groundRays_of_rayRef hr⟩, fun e => ?_⟩
    show groundRays X _ (ξ _) _ = groundRays X _ (ξ _) _
    rw [groundRays_of_rayRef (δ.rayRef_left e), groundRays_of_rayRef (δ.rayRef_right e)]
    exact hξ.solves e
  · rintro ⟨g, hg, he⟩
    have hζ : ∀ v, ∃ ζ : Nat → Term signature, StarGround L (δ.starAt v) ζ ∧
        ∀ p r, X.rayRef (δ.map.vertex v) p = some r → g v p = Term.subst ζ (Term.underlying r) := by
      intro v
      obtain ⟨s, ζ, hs, hz, hm⟩ := hg v
      have hst : δ.starAt v = s :=
        Option.some.inj ((Option.some_get (δ.map.vertexDefined v)).trans hs)
      exact ⟨ζ, hst ▸ hz, hm⟩
    obtain ⟨ξ, hξ⟩ := exists_fin_family hζ
    refine ⟨ξ, fun v => (hξ v).1, fun e => ?_⟩
    show Term.subst _ _ = Term.subst _ _
    rw [← (hξ _).2 _ _ (δ.rayRef_left e), ← (hξ _).2 _ _ (δ.rayRef_right e)]
    exact he e

/-- **The instance of a star under a substitution** (support; ledger S0.pres): every ray
substituted, positions kept. -/
abbrev instanceStar (s : RawStar signature) (ζ : Nat → Term signature) : RawStar signature :=
  s.mapRays (Term.subst ζ)

/-- **A sorted ground instance of an R00 payload is an R00 payload with no variable** (support;
ledger S0.universe). -/
theorem R00Payload.subst_ground {Γ : SortCtx S} {t : Term signature} (h : R00Payload S Γ t)
    {ζ : Nat → Term signature} (hζ : ∀ x, Γ x = none → R00Payload S Γ (ζ x)) :
    R00Payload S (fun _ => none) (Term.subst ζ t) :=
  ⟨plainTerm_subst h.1 fun x hx => (hζ x (h.2.1 x hx)).1, fun _ _ => rfl,
    noGenCtor_subst h.2.2 fun x hx => (hζ x (h.2.1 x hx)).2.2⟩

/-- **A typed star's sorted ground instance stays typed** (support; ledger S0.universe), under the
empty sort context: a payload of `T_τ` becomes a value of `V_τ`, and an R00 payload or pad a closed
R00 payload. -/
theorem StarGround.rayTyped_instance {L : Location S} {s : RawStar signature}
    {ζ : Nat → Term signature} (h : StarGround L s ζ) (i : Fin s.1) :
    RayTyped S L (fun _ => none) (Term.subst ζ (s.2 i)) := by
  obtain ⟨Γ, hΓ, hcl, hr⟩ := h
  have hR : ∀ x, Γ x = none → R00Payload S Γ (ζ x) := fun x hx => (hr x hx).2
  rcases hΓ i with ⟨b, ℓ, t, he, hℓ, ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩⟩ | hpad
  · rw [he]
    refine .inl ⟨b, ℓ, Term.subst ζ t, rfl, hℓ, .inl ⟨τ, hτ, ?_⟩⟩
    exact ht.subst fun x s' hx => InTWith.mono (fun _ _ h => h.elim) (hcl x s' hx.1)
  · rw [he]
    exact .inl ⟨b, ℓ, Term.subst ζ t, rfl, hℓ, .inr ⟨hτ, ht.subst_ground hR⟩⟩
  · exact .inr (hpad.subst_ground hR)

/-- **A typed star's sorted ground instance is typed** (support; ledger S0.universe). -/
theorem StarGround.starTyped_instance {L : Location S} {s : RawStar signature}
    {ζ : Nat → Term signature} (h : StarGround L s ζ) : StarTyped S L (instanceStar s ζ) :=
  ⟨fun _ => none, fun i => h.rayTyped_instance i⟩

/-- **A sorted ground instance of a star is ground** (support; ledger S0.pres), ray by ray. -/
theorem StarGround.ground_instance {L : Location S} {s : RawStar signature}
    {ζ : Nat → Term signature} (h : StarGround L s ζ) (i : Fin s.1) :
    Term.Ground (Term.subst ζ (s.2 i)) := by
  obtain ⟨Γ, hΓ, hcl, hr⟩ := h
  refine ground_subst fun x hx => ?_
  cases hx' : Γ x with
  | none => exact (hr x hx').1
  | some s' => exact ground_of_isValue (hcl x s' hx')

/-! ## Labelled isomorphisms of diagrams -/

/-- **A labelled isomorphism of two diagrams** (support; ledger S0.psh), possibly over two
constellations: a vertex and an edge bijection, the stars of corresponding vertices related by
`VR`, and each edge's ends carried to its image's, in one orientation, the rays related by `ER`.
`ShadowIso` is the instance with the shadow labels (`ShadowIso.toLabelledIso`); a transfer of a
diagram along a correspondence is another (`RelationalCorrespondence.transfer`). -/
structure LabelledIso {X Y : RawConstellation signature} {R R' : LinkRelation}
    (VR : Nat → Nat → Prop) (ER : Nat → Nat → Nat → Nat → Prop)
    (δ : LinkDiagram X R) (ε : LinkDiagram Y R') where
  /-- The vertex bijection. -/
  vertex : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount)
  /-- The edge bijection. -/
  edge : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount)
  /-- Corresponding vertices carry related stars. -/
  vertexRel : ∀ v, VR (δ.map.vertex v) (ε.map.vertex (vertex.forward v))
  /-- Each edge's ends go to its image's ends, in one orientation, with related rays. -/
  edgeEnds : ∀ e, ∃ c : Bool, ∀ b : Bool,
    vertex.forward (δ.map.endPort e b).vertex = (ε.map.endPort (edge.forward e) (b ^^ c)).vertex ∧
      ER (δ.map.vertex (δ.map.endPort e b).vertex) (δ.map.endPort e b).position
        (ε.map.vertex (ε.map.endPort (edge.forward e) (b ^^ c)).vertex)
        (ε.map.endPort (edge.forward e) (b ^^ c)).position

namespace LabelledIso

variable {X Y Z : RawConstellation signature} {R R' R'' : LinkRelation}
  {VR VR' VR₁ VR₂ : Nat → Nat → Prop} {ER ER' ER₁ ER₂ : Nat → Nat → Nat → Nat → Prop}
  {δ : LinkDiagram X R} {γ : LinkDiagram Y R'} {ε : LinkDiagram Z R''}

/-- **Weakening the relations** (support; ledger S0.psh). -/
def mono (h : LabelledIso VR ER δ γ) (hV : ∀ a b, VR a b → VR' a b)
    (hE : ∀ a p b q, ER a p b q → ER' a p b q) : LabelledIso VR' ER' δ γ where
  vertex := h.vertex
  edge := h.edge
  vertexRel v := hV _ _ (h.vertexRel v)
  edgeEnds e := let ⟨c, hc⟩ := h.edgeEnds e; ⟨c, fun b => ⟨(hc b).1, hE _ _ _ _ (hc b).2⟩⟩

/-- **The inverse isomorphism** (support; ledger S0.psh), with the relations reversed. -/
def symm (h : LabelledIso VR ER δ γ) :
    LabelledIso (fun a b => VR b a) (fun a p b q => ER b q a p) γ δ where
  vertex := h.vertex.symm
  edge := h.edge.symm
  vertexRel v := by
    have hv := h.vertexRel (h.vertex.backward v)
    rw [h.vertex.rightInv] at hv
    exact hv
  edgeEnds e := by
    obtain ⟨c, hc⟩ := h.edgeEnds (h.edge.backward e)
    refine ⟨c, fun b => ?_⟩
    obtain ⟨h1, h2⟩ := hc (b ^^ c)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, h.edge.rightInv] at h1 h2
    show h.vertex.backward (γ.map.endPort e b).vertex =
        (δ.map.endPort (h.edge.backward e) (b ^^ c)).vertex ∧
      ER (δ.map.vertex (δ.map.endPort (h.edge.backward e) (b ^^ c)).vertex)
        (δ.map.endPort (h.edge.backward e) (b ^^ c)).position
        (γ.map.vertex (γ.map.endPort e b).vertex) (γ.map.endPort e b).position
    exact ⟨by rw [← h1, h.vertex.leftInv], h2⟩

/-- **Composition** (support; ledger S0.psh), with the relations composed. -/
def trans (h₁ : LabelledIso VR₁ ER₁ δ γ) (h₂ : LabelledIso VR₂ ER₂ γ ε) :
    LabelledIso (fun a c => ∃ b, VR₁ a b ∧ VR₂ b c)
      (fun a p c r => ∃ b q, ER₁ a p b q ∧ ER₂ b q c r) δ ε where
  vertex := h₁.vertex.trans h₂.vertex
  edge := h₁.edge.trans h₂.edge
  vertexRel v := ⟨_, h₁.vertexRel v, h₂.vertexRel _⟩
  edgeEnds e := by
    obtain ⟨c₁, hc₁⟩ := h₁.edgeEnds e
    obtain ⟨c₂, hc₂⟩ := h₂.edgeEnds (h₁.edge.forward e)
    refine ⟨c₁ ^^ c₂, fun b => ?_⟩
    obtain ⟨v₁, e₁⟩ := hc₁ b
    obtain ⟨v₂, e₂⟩ := hc₂ (b ^^ c₁)
    rw [Bool.xor_assoc] at v₂ e₂
    refine ⟨?_, _, _, e₁, e₂⟩
    show h₂.vertex.forward (h₁.vertex.forward _) = _
    rw [v₁, v₂]
    rfl

end LabelledIso

/-! ## Shadows as labelled isomorphisms -/

/-- **Two stars of `M ⊎ T` carry one trace-shadow label** (support; ledger S0.psh): one skeleton
vertex, the same split or the same star. -/
def SameVertexLabel (L : Location S) (M T : RawConstellation signature) (k j : Nat) : Prop :=
  ∀ lab, VertexLabelOf L M T k lab ↔ VertexLabelOf L M T j lab

/-- **Two rays of `M ⊎ T` carry one edge-end label** (support; ledger S0.psh): one bundle
`(site, sign)`, or one position. -/
def SameEndLabel (L : Location S) (M T : RawConstellation signature) (k p j q : Nat) : Prop :=
  ∀ lab, EndLabelOf L M T k p lab ↔ EndLabelOf L M T j q lab

/-- **The edge-end relation of a shadow isomorphism** (support; ledger S0.psh): one skeleton vertex
and one end label. -/
def SameShadowEnd (L : Location S) (M T : RawConstellation signature) (k p j q : Nat) : Prop :=
  SameVertexLabel L M T k j ∧ SameEndLabel L M T k p j q

/-- **A shadow isomorphism is a labelled isomorphism** (support; ledger S0.psh). -/
def ShadowIso.toLabelledIso {L : Location S} {M T : RawConstellation signature}
    {δ ε : PairDiagram L M T} (h : ShadowIso L M T δ ε) :
    LabelledIso (SameVertexLabel L M T) (SameShadowEnd L M T) δ ε where
  vertex := h.vertex
  edge := h.edge
  vertexRel v := h.vertexLabel v
  edgeEnds e := by
    obtain ⟨c, hc⟩ := h.edgeEnds e
    refine ⟨c, fun b => ⟨(hc b).1, ?_, (hc b).2⟩⟩
    rw [← (hc b).1]
    exact h.vertexLabel _

/-- **A labelled isomorphism whose relations keep the labels is a shadow isomorphism** (support;
ledger S0.psh). -/
def LabelledIso.toShadowIso {L : Location S} {M T : RawConstellation signature}
    {VR : Nat → Nat → Prop} {ER : Nat → Nat → Nat → Nat → Prop} {δ ε : PairDiagram L M T}
    (h : LabelledIso VR ER δ ε) (hV : ∀ k j, VR k j → SameVertexLabel L M T k j)
    (hE : ∀ k p j q, ER k p j q → SameEndLabel L M T k p j q) : ShadowIso L M T δ ε where
  vertex := h.vertex
  edge := h.edge
  vertexLabel v := hV _ _ (h.vertexRel v)
  edgeEnds e := let ⟨c, hc⟩ := h.edgeEnds e; ⟨c, fun b => ⟨(hc b).1, hE _ _ _ _ (hc b).2⟩⟩

/-! ## Counting classes across a relation -/

/-- **Class counts transfer along a relation** (support; ledger S0.psh): if every `P` is related to
a `Q` and every `Q` to a `P`, and related elements are equivalent together, then the `P`s and the
`Q`s have the same number of classes. No choice: the representatives are a finite family
(`exists_fin_family`). -/
theorem ClassCount.transfer {α β : Type} {P : α → Prop} {Q : β → Prop} {r : α → α → Prop}
    {r' : β → β → Prop} (rel : α → β → Prop) (forth : ∀ a, P a → ∃ b, Q b ∧ rel a b)
    (back : ∀ b, Q b → ∃ a, P a ∧ rel a b)
    (compat : ∀ a b a' b', rel a b → rel a' b' → r a a' → r' b b')
    (compat' : ∀ a b a' b', rel a b → rel a' b' → r' b b' → r a a') {n : Nat}
    (h : ClassCount P r n) : ClassCount Q r' n := by
  obtain ⟨rep, hP, hdist, hcov⟩ := h
  obtain ⟨rep', hrep'⟩ := exists_fin_family fun i => forth (rep i) (hP i)
  refine ⟨rep', fun i => (hrep' i).1, fun i j hij =>
    hdist i j (compat' _ _ _ _ (hrep' i).2 (hrep' j).2 hij), fun b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := back b hb
  obtain ⟨i, hi⟩ := hcov a ha
  exact ⟨i, compat _ _ _ _ hab (hrep' i).2 hi⟩

/-! ## Partners -/

/-- **The ray at `(k, p)` of `X` has a partner under `D_c`** (support; ledger S0.H3c). -/
def HasPartner (L : Location S) (X : RawConstellation signature) (k p : Nat) : Prop :=
  ∃ j q, PartnerC L X k p j q

/-- **The typed duality is symmetric** (support; ledger S0.duality). -/
theorem DualC.symm {L : Location S} {x y : Term signature} (h : DualC L x y) : DualC L y x := by
  obtain ⟨b, ℓ, t, u, rfl, rfl, ht, hu, h⟩ := h
  exact ⟨!b, ℓ, u, t, rfl, by rw [Bool.not_not], hu, ht, h.imp id LocalisedStellar.Unifiable.symm⟩

/-- **A port is linkable iff its ray has a partner** (support; ledger S0.psh), under `D_c`. -/
theorem LinkDiagram.linkable_iff_hasPartner {L : Location S} {X : RawConstellation signature}
    (δ : LinkDiagram X (DualC L)) (p : RayPort δ.graph) :
    δ.Linkable p ↔ HasPartner L X (δ.map.vertex p.vertex) p.position := by
  constructor
  · rintro ⟨out, d, h1, h2⟩
    cases out
    · change d.target = _ at h1
      change d.right.index.val = _ at h2
      refine ⟨d.source, d.left.index.val, d.right.value, d.left.value, ?_, IndexedRay.rayRef_eq _,
        d.link.symm⟩
      rw [← h1, ← h2]
      exact IndexedRay.rayRef_eq _
    · change d.source = _ at h1
      change d.left.index.val = _ at h2
      refine ⟨d.target, d.right.index.val, d.left.value, d.right.value, ?_, IndexedRay.rayRef_eq _,
        d.link⟩
      rw [← h1, ← h2]
      exact IndexedRay.rayRef_eq _
  · rintro ⟨j, q, x, y, hx, hy, hxy⟩
    obtain ⟨r₁, hr₁, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
    obtain ⟨r₂, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
    exact ⟨true, ⟨_, _, r₁, r₂, hxy⟩, rfl, hr₁⟩

/-- **The payload of a site ray of a ground port relation's star is plain** (support; ledger
S0.universe): the star is typed. -/
theorem StarGround.plainTerm_of_rayRef {L : Location S} {X : RawConstellation signature}
    {k p : Nat} {s : RawStar signature} {ζ : Nat → Term signature} (hs : X k = some s)
    (h : StarGround L s ζ) {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) : PlainTerm t := by
  obtain ⟨r, -, hv⟩ := RawConstellation.exists_ray_of_rayRef hr
  obtain ⟨Γ, hΓ, -⟩ := h
  have hrs : (⟨r.count, r.star⟩ : RawStar signature) = s := Option.some.inj (r.found.symm.trans hs)
  subst hrs
  have ht := hΓ r.index
  change RayTyped S L Γ r.value at ht
  rw [hv] at ht
  rcases payload_of_rayTyped ht with ⟨_, _, hin⟩ | ⟨_, hR⟩
  · exact InTWith.plainTerm hin
  · exact hR.1

/-- **Equal uncoloured site rays at one site have equal payloads** (support; ledger S0.duality). -/
theorem subst_eq_of_underlying_siteRay {b b' : Bool} {ℓ : StableSite} {t u : Term signature}
    (ht : PlainTerm t) (hu : PlainTerm u) {ζ ζ' : Nat → Term signature}
    (h : Term.subst ζ (Term.underlying (LocalisedStellar.siteRay b ℓ t)) =
      Term.subst ζ' (Term.underlying (LocalisedStellar.siteRay b' ℓ u))) :
    Term.subst ζ t = Term.subst ζ' u := by
  rw [LocalisedStellar.subst_underlying_siteRay _ _ _ ht,
    LocalisedStellar.subst_underlying_siteRay _ _ _ hu] at h
  injection h with _ h'
  exact congrFun h' ⟨0, LocalisedStellar.arity_site ℓ⟩

/-! ## Relational correspondences -/

/-- **A relational correspondence between two pairs** at one location (support; ledger S0.psh):
the data of RIT, a bijection of the two skeletons given star by star and ray by ray, which keeps
the partner structure and the ground port relations (plan §0, Finding 3: "a bijection of bundles
[that] preserves sides, the skeleton and the ground port relations").
- `star k k'`: star `k'` of `M' ⊎ T'` stands for star `k` of `M ⊎ T`. A star may stand for several
  (a refined star for its refinements), and one skeleton vertex may hold several stars (a split).
- `port k k' p p'`: for two such stars, the ray at `p'` stands for the ray at `p`: a partial
  bijection of site rays, at one signed site, total on the rays with a partner.
- *The partner structure*: a ray has a partner iff the ray standing for it has one.
- *The ground port relations*: every tuple a star realises is realised, through `port`, by a star
  standing for it, and back.
- *The skeleton*: two stars share a vertex label (one split, or one star) iff the stars standing
  for them do; and, within one vertex, two rays share an end label (one bundle, or one position)
  iff the rays standing for them do. So keys correspond to keys bijectively: this is the bijection
  of bundles.

A choice, against the plan's wording: the bijection is given on rays, not only on keys. An
alternative may hold two rays of one bundle (`Fixtures.fixtureTwoRaysCountTwice`), where a
bijection of keys does not say which ray stands for which, and at an R00 site a ray's partners
depend on its payload, so the partner structure is asked ray by ray. Sides need not be kept: they
are part of the labels, which the skeleton clauses keep. -/
structure RelationalCorrespondence (L : Location S) (M T M' T' : RawConstellation signature) where
  /-- Star `k'` of `M' ⊎ T'` stands for star `k` of `M ⊎ T`. -/
  star : Nat → Nat → Prop
  /-- For two such stars, the ray at `p'` stands for the ray at `p`. -/
  port : Nat → Nat → Nat → Nat → Prop
  /-- Corresponding rays are site rays of one sign at one site. -/
  port_siteRay : ∀ {k k' p p'}, star k k' → port k k' p p' → ∃ b ℓ t t',
    (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧
      (pairUnion M' T').rayRef k' p' = some (LocalisedStellar.siteRay b ℓ t')
  /-- At most one ray stands for a ray. -/
  port_functional : ∀ {k k' p p₁ p₂}, star k k' → port k k' p p₁ → port k k' p p₂ → p₁ = p₂
  /-- A ray stands for at most one ray. -/
  port_injective : ∀ {k k' p₁ p₂ p'}, star k k' → port k k' p₁ p' → port k k' p₂ p' → p₁ = p₂
  /-- A ray with a partner has a ray standing for it. -/
  port_total : ∀ {k k' p}, star k k' → HasPartner L (pairUnion M T) k p → ∃ p', port k k' p p'
  /-- A ray with a partner stands for a ray. -/
  port_total' : ∀ {k k' p'}, star k k' → HasPartner L (pairUnion M' T') k' p' →
    ∃ p, port k k' p p'
  /-- The partner structure is kept. -/
  partners : ∀ {k k' p p'}, star k k' → port k k' p p' →
    (HasPartner L (pairUnion M T) k p ↔ HasPartner L (pairUnion M' T') k' p')
  /-- Ground port relations, forth. -/
  ground_forth : ∀ k g, GroundPortRel L (pairUnion M T) k g → ∃ k' g', star k k' ∧
    GroundPortRel L (pairUnion M' T') k' g' ∧ ∀ p p', port k k' p p' → g' p' = g p
  /-- Ground port relations, back. -/
  ground_back : ∀ k' g', GroundPortRel L (pairUnion M' T') k' g' → ∃ k g, star k k' ∧
    GroundPortRel L (pairUnion M T) k g ∧ ∀ p p', port k k' p p' → g' p' = g p
  /-- Skeleton vertices correspond. -/
  vertexLabel : ∀ {k k' j j'}, star k k' → star j j' →
    (SameVertexLabel L M T k j ↔ SameVertexLabel L M' T' k' j')
  /-- Within one skeleton vertex, keys correspond. -/
  endLabel : ∀ {k k' j j' p p' q q'}, star k k' → star j j' → SameVertexLabel L M T k j →
    port k k' p p' → port j j' q q' →
      (SameEndLabel L M T k p j q ↔ SameEndLabel L M' T' k' p' j' q')

namespace RelationalCorrespondence

variable {L : Location S} {M T M' T' : RawConstellation signature}

/-- **The reverse correspondence** (support; ledger S0.psh). -/
def symm (C : RelationalCorrespondence L M T M' T') : RelationalCorrespondence L M' T' M T where
  star k' k := C.star k k'
  port k' k p' p := C.port k k' p p'
  port_siteRay hs hp :=
    let ⟨b, ℓ, t, t', h₁, h₂⟩ := C.port_siteRay hs hp
    ⟨b, ℓ, t', t, h₂, h₁⟩
  port_functional hs h₁ h₂ := C.port_injective hs h₁ h₂
  port_injective hs h₁ h₂ := C.port_functional hs h₁ h₂
  port_total hs h := C.port_total' hs h
  port_total' hs h := C.port_total hs h
  partners hs hp := (C.partners hs hp).symm
  ground_forth k' g' h :=
    let ⟨k, g, hs, hg, hm⟩ := C.ground_back k' g' h
    ⟨k, g, hs, hg, fun p' p hp => (hm p p' hp).symm⟩
  ground_back k g h :=
    let ⟨k', g', hs, hg, hm⟩ := C.ground_forth k g h
    ⟨k', g', hs, hg, fun p' p hp => (hm p p' hp).symm⟩
  vertexLabel hs ht := (C.vertexLabel hs ht).symm
  endLabel hs ht hv hp hq := (C.endLabel hs ht ((C.vertexLabel hs ht).mpr hv) hp hq).symm

/-- **The relation of a transferred diagram's ray ends to the original's** (support; ledger
S0.psh): the stars correspond, and the rays. -/
def portRel (C : RelationalCorrespondence L M T M' T') (k p k' p' : Nat) : Prop :=
  C.star k k' ∧ C.port k k' p p'

/-- **The transfer of a correct saturated diagram** (support; ledger S0.psh; H report l. 351, step
2, generalised: "Diagrams of Φ′⊎T collapse onto diagrams of Φ⊎T, and saturation is preserved both
ways"): for `M` and `T` typed, a correct saturated diagram of `M ⊎ T` has, over the same graph, a
correct saturated diagram of `M' ⊎ T'` whose vertices carry stars standing for the original's and
whose edges link the rays standing for the original's. The proof grounds the diagram (F1), moves
each vertex's ground tuple along `ground_forth` (H's steps 3–4), links the corresponding rays (their
ground payloads agree, so they unify), and gets saturation from the partner structure. -/
theorem transfer (C : RelationalCorrespondence L M T M' T') (O : SortOracle S)
    (hM : Typed S L M) (hT : Typed S L T) (δ : PairDiagram L M T) (hδ : δ.CorrectSaturated) :
    ∃ δ' : PairDiagram L M' T', δ'.CorrectSaturated ∧
      Nonempty (LabelledIso C.star C.portRel δ δ') := by
  obtain ⟨g, hg, hge⟩ := δ.groundCorrect_iff_groundPortRel.mp
    (δ.groundCorrect_of_correct O (δ.starTyped_of_typed (typed_pairUnion hM hT))
      (LinkDiagram.siteEdges_of_dualC δ) hδ.1)
  obtain ⟨F, hF⟩ := exists_fin_family (P := fun v (a : Nat × (Nat → Term signature)) =>
      C.star (δ.map.vertex v) a.1 ∧ GroundPortRel L (pairUnion M' T') a.1 a.2 ∧
        ∀ p p', C.port (δ.map.vertex v) a.1 p p' → a.2 p' = g v p) fun v => by
    obtain ⟨k', g', h₁, h₂, h₃⟩ := C.ground_forth _ _ (hg v)
    exact ⟨(k', g'), h₁, h₂, h₃⟩
  have hocc : ∀ v, Occurs (pairUnion M' T') (F v).1 := fun v => by
    obtain ⟨s, -, hs, -⟩ := (hF v).2.1
    unfold Occurs
    rw [hs]
    rfl
  have hedge : ∀ e, ∃ d : LinkEdge (pairUnion M' T') (DualC L),
      d.source = (F (δ.graph.source e)).1 ∧ d.target = (F (δ.graph.target e)).1 ∧
        C.port (δ.map.vertex (δ.graph.source e)) (F (δ.graph.source e)).1
          (δ.map.edge e).left.index.val d.left.index.val ∧
        C.port (δ.map.vertex (δ.graph.target e)) (F (δ.graph.target e)).1
          (δ.map.edge e).right.index.val d.right.index.val := by
    intro e
    have hl := δ.rayRef_left e
    have hr := δ.rayRef_right e
    have hpl : HasPartner L (pairUnion M T) _ _ := ⟨_, _, _, _, hl, hr, (δ.map.edge e).link⟩
    have hpr : HasPartner L (pairUnion M T) _ _ := ⟨_, _, _, _, hr, hl, (δ.map.edge e).link.symm⟩
    obtain ⟨p', hp'⟩ := C.port_total (hF (δ.graph.source e)).1 hpl
    obtain ⟨q', hq'⟩ := C.port_total (hF (δ.graph.target e)).1 hpr
    obtain ⟨b, ℓ, t, t', ht, ht'⟩ := C.port_siteRay (hF (δ.graph.source e)).1 hp'
    obtain ⟨b₂, ℓ₂, u, u', hu, hu'⟩ := C.port_siteRay (hF (δ.graph.target e)).1 hq'
    have hxl : (δ.map.edge e).left.value = LocalisedStellar.siteRay b ℓ t :=
      Option.some.inj (hl.symm.trans ht)
    have hxr : (δ.map.edge e).right.value = LocalisedStellar.siteRay b₂ ℓ₂ u :=
      Option.some.inj (hr.symm.trans hu)
    obtain ⟨b₀, ℓ₀, t₀, u₀, e₁, e₂, -, -, -⟩ := (δ.map.edge e).link
    rw [hxl] at e₁
    rw [hxr] at e₂
    obtain ⟨hb₁, hℓ₁, -⟩ := LocalisedStellar.siteRay_inj e₁
    obtain ⟨hb₂, hℓ₂, -⟩ := LocalisedStellar.siteRay_inj e₂
    subst hb₁ hℓ₁ hb₂ hℓ₂
    obtain ⟨s₁, ζ₁, hs₁, hz₁, hm₁⟩ := (hF (δ.graph.source e)).2.1
    obtain ⟨s₂, ζ₂, hs₂, hz₂, hm₂⟩ := (hF (δ.graph.target e)).2.1
    have pt' := hz₁.plainTerm_of_rayRef hs₁ ht'
    have pu' := hz₂.plainTerm_of_rayRef hs₂ hu'
    have key : (F (δ.graph.source e)).2 p' = (F (δ.graph.target e)).2 q' := by
      rw [(hF _).2.2 _ _ hp', (hF _).2.2 _ _ hq']
      exact hge e
    rw [hm₁ _ _ ht', hm₂ _ _ hu'] at key
    have hun := subst_eq_of_underlying_siteRay pt' pu' key
    obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef ht'
    obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef hu'
    refine ⟨⟨_, _, r₁, r₂, ?_⟩, rfl, rfl, hr₁i ▸ hp', hr₂i ▸ hq'⟩
    rw [hr₁v, hr₂v]
    exact ⟨_, _, t', u', rfl, rfl, pt', pu', .inr ⟨ζ₁, ζ₂, hun⟩⟩
  obtain ⟨E, hE⟩ := exists_fin_family hedge
  let hom : LinkHom (pairUnion M' T') (DualC L) δ.graph :=
    { vertex := fun v => (F v).1
      vertexDefined := hocc
      edge := E
      preservesSource := fun e => (hE e).1
      preservesTarget := fun e => (hE e).2.1 }
  have hends : ∀ e b, (hom.endPort e b).vertex = (δ.map.endPort e b).vertex ∧
      C.port (δ.map.vertex (δ.map.endPort e b).vertex) (F (δ.map.endPort e b).vertex).1
        (δ.map.endPort e b).position (hom.endPort e b).position := by
    intro e b
    cases b
    · exact ⟨rfl, (hE e).2.2.1⟩
    · exact ⟨rfl, (hE e).2.2.2⟩
  have hport : ∀ {x y : RayPort δ.graph}, x.vertex = y.vertex → x.position = y.position →
      x = y := by
    intro x y h₁ h₂
    cases x
    cases y
    cases h₁
    cases h₂
    rfl
  let δ' : PairDiagram L M' T' :=
    { graph := δ.graph
      map := hom
      connected := δ.connected
      rayInjective := fun e f b c h => by
        obtain ⟨hv₁, hp₁⟩ := hends e b
        obtain ⟨hv₂, hp₂⟩ := hends f c
        have hv : (δ.map.endPort e b).vertex = (δ.map.endPort f c).vertex := by
          rw [← hv₁, ← hv₂, h]
        rw [hv, h] at hp₁
        exact δ.rayInjective e f b c
          (hport hv (C.port_injective (hF _).1 hp₁ hp₂)) }
  refine ⟨δ', ⟨?_, ?_⟩, ⟨⟨IndexBijection.identity _, IndexBijection.identity _,
    fun v => (hF v).1, fun e => ⟨false, fun b => ?_⟩⟩⟩⟩
  rotate_left 2
  · cases b
    · exact ⟨rfl, (hF _).1, (hE e).2.2.1⟩
    · exact ⟨rfl, (hF _).1, (hE e).2.2.2⟩
  · refine δ'.correct_of_groundCorrect
      (δ'.groundCorrect_iff_groundPortRel.mpr ⟨fun v => (F v).2, fun v => (hF v).2.1, fun e => ?_⟩)
    show (F (δ.graph.source e)).2 (E e).left.index.val = (F (δ.graph.target e)).2 (E e).right.index.val
    rw [(hF _).2.2 _ _ (hE e).2.2.1, (hF _).2.2 _ _ (hE e).2.2.2]
    exact hge e
  · intro p hp
    have hpart := (δ'.linkable_iff_hasPartner p).mp hp
    obtain ⟨p₀, hp₀⟩ := C.port_total' (hF p.vertex).1 hpart
    have hlink : δ.Linkable ⟨p.vertex, p₀⟩ :=
      (δ.linkable_iff_hasPartner _).mpr ((C.partners (hF p.vertex).1 hp₀).mpr hpart)
    obtain ⟨e, b, heb⟩ := hδ.2 _ hlink
    refine ⟨e, b, ?_⟩
    obtain ⟨hv, hpos⟩ := hends e b
    have h₁ : (δ.map.endPort e b).vertex = p.vertex := by rw [heb]
    have h₂ : (δ.map.endPort e b).position = p₀ := by rw [heb]
    rw [h₁, h₂] at hpos
    rw [h₁] at hv
    exact hport hv (C.port_functional (hF p.vertex).1 hpos hp₀)

/-- **Shadow classes correspond** (support; ledger S0.psh; H report l. 354, step 5: "Shadows
coincide, so classes up to alternatives correspond bijectively, and finiteness transfers"): for two
pairs typed at `L`, a relational correspondence gives them the same number of shadow classes of
correct saturated diagrams. -/
theorem shadowEquiv_transfer (C : RelationalCorrespondence L M T M' T')
    {δ γ : PairDiagram L M T} {δ' γ' : PairDiagram L M' T'}
    (h₁ : LabelledIso C.star C.portRel δ δ') (h₂ : LabelledIso C.star C.portRel γ γ')
    (h : ShadowEquiv L M T δ γ) : ShadowEquiv L M' T' δ' γ' :=
  let ⟨s⟩ := h
  ⟨(h₁.symm.trans (s.toLabelledIso.trans h₂)).toShadowIso
    (fun _ _ ⟨_, hk, _, hkj, hj⟩ => (C.vertexLabel hk hj).mp hkj)
    (fun _ _ _ _ ⟨_, _, ⟨hk, hp⟩, _, _, ⟨hkj, hpq⟩, ⟨hj, hq⟩⟩ =>
      (C.endLabel hk hj hkj hp hq).mp hpq)⟩

/-- **Diagrams correspond back** (support; ledger S0.psh): the transfer along the reverse
correspondence, read forwards. -/
theorem transfer_back (C : RelationalCorrespondence L M T M' T') (O : SortOracle S)
    (hM' : Typed S L M') (hT' : Typed S L T') (δ' : PairDiagram L M' T')
    (hδ' : δ'.CorrectSaturated) : ∃ δ : PairDiagram L M T, δ.CorrectSaturated ∧
      Nonempty (LabelledIso C.star C.portRel δ δ') := by
  obtain ⟨δ, hδ, ⟨i⟩⟩ := C.symm.transfer O hM' hT' δ' hδ'
  exact ⟨δ, hδ, ⟨i.symm⟩⟩

/-- **Shadow classes correspond** (support; ledger S0.psh; H report l. 354, step 5: "Shadows
coincide, so classes up to alternatives correspond bijectively, and finiteness transfers"): for two
pairs typed at `L`, a relational correspondence gives them the same number of shadow classes of
correct saturated diagrams. -/
theorem shadowClassCount_iff (C : RelationalCorrespondence L M T M' T') (O : SortOracle S)
    (hM : Typed S L M) (hT : Typed S L T) (hM' : Typed S L M') (hT' : Typed S L T') {n : Nat} :
    ShadowClassCount L M T n ↔ ShadowClassCount L M' T' n := by
  constructor
  · exact ClassCount.transfer (fun δ δ' => Nonempty (LabelledIso C.star C.portRel δ δ'))
      (C.transfer O hM hT) (C.transfer_back O hM' hT')
      (fun _ _ _ _ ⟨i₁⟩ ⟨i₂⟩ => C.shadowEquiv_transfer i₁ i₂)
      (fun _ _ _ _ ⟨i₁⟩ ⟨i₂⟩ => C.symm.shadowEquiv_transfer i₁.symm i₂.symm)
  · exact ClassCount.transfer (fun δ' δ => Nonempty (LabelledIso C.star C.portRel δ δ'))
      (C.transfer_back O hM' hT') (C.transfer O hM hT)
      (fun _ _ _ _ ⟨i₁⟩ ⟨i₂⟩ => C.symm.shadowEquiv_transfer i₁.symm i₂.symm)
      (fun _ _ _ _ ⟨i₁⟩ ⟨i₂⟩ => C.shadowEquiv_transfer i₁ i₂)

/-- **RIT, forwards, with a sort oracle** (support; ledger S0.psh): if `M ⊥_c T` and `(M', T')` is
in `𝒰_c` (typed, finitely supported, H3_c), a relational correspondence gives `M' ⊥_c T'`. The
source pair's typing comes from `P_sh`; the target pair's universe is a hypothesis, which VH's A1
shows is needed (VH report ll. 60–62; the module docstring). No choice. -/
theorem psh_of_oracle (C : RelationalCorrespondence L M T M' T') (O : SortOracle S)
    (hU' : PairUniverseCore L M' T') (h : PSh L M T) : PSh L M' T' := by
  obtain ⟨⟨hU, n, hn⟩, h₁⟩ := h
  have hiff : ∀ n, ShadowClassCount L M T n ↔ ShadowClassCount L M' T' n := fun _ =>
    C.shadowClassCount_iff O hU.member.1 hU.test.1 hU'.member.1 hU'.test.1
  exact ⟨⟨hU', n, (hiff n).mp hn⟩, (hiff 1).mp h₁⟩

/-- **RIT, with a sort oracle** (support; ledger S0.psh; plan §0, Finding 3): for two pairs in
`𝒰_c` at one location, a relational correspondence gives them the same verdict. Each direction uses
the universe of its target pair only (`psh_of_oracle`). No choice. -/
theorem psh_iff_of_oracle (C : RelationalCorrespondence L M T M' T') (O : SortOracle S)
    (hU : PairUniverseCore L M T) (hU' : PairUniverseCore L M' T') :
    PSh L M T ↔ PSh L M' T' :=
  ⟨C.psh_of_oracle O hU', C.symm.psh_of_oracle O hU⟩

/-- **RIT, forwards** (support; ledger S0.psh): `psh_of_oracle` through `SortOracle.classical`, so
with `Classical.choice`. -/
theorem psh_of (C : RelationalCorrespondence L M T M' T') (hU' : PairUniverseCore L M' T')
    (h : PSh L M T) : PSh L M' T' :=
  C.psh_of_oracle (SortOracle.classical S) hU' h

/-- **RIT** (support; ledger S0.psh; plan §0, Finding 3: "If a bijection of bundles preserves
sides, the skeleton and the ground port relations, then the verdicts agree"; H report ll. 349–355,
η-ref's steps 1–5, generalised): for two pairs in `𝒰_c` at one location, a relational
correspondence gives them the same verdict. Through `SortOracle.classical`, so with
`Classical.choice`; `psh_iff_of_oracle` is choice-free. -/
theorem psh_iff (C : RelationalCorrespondence L M T M' T') (hU : PairUniverseCore L M T)
    (hU' : PairUniverseCore L M' T') : PSh L M T ↔ PSh L M' T' :=
  C.psh_iff_of_oracle (SortOracle.classical S) hU hU'

end RelationalCorrespondence

/-! ## Keys and labels, and H3_c's skeleton clauses along a correspondence -/

/-- **The vertex label a key carries** (support; ledger S0.H3c): its split, or its star. -/
def SkelKey.vertexLabel : SkelKey → VertexLabel
  | .bundle s d _ _ => .alt s d
  | .ray k _ => .star k

/-- **The end label a key carries** (support; ledger S0.H3c): its bundle's `(site, sign)`, or its
position. -/
def SkelKey.endLabel : SkelKey → EndLabel
  | .bundle _ _ ℓ b => .bundle ℓ b
  | .ray _ p => .position p

/-- **A key is a vertex label and an end label** (support; ledger S0.H3c): the skeleton key of a
ray is the pair of the trace-shadow labels of its star and of its end (§1.2, steps 2–3). -/
theorem skelOf_iff_labels {L : Location S} {M T : RawConstellation signature} {k p : Nat}
    {K : SkelKey} :
    SkelOf L M T k p K ↔ VertexLabelOf L M T k K.vertexLabel ∧ EndLabelOf L M T k p K.endLabel := by
  cases K with
  | bundle s d ℓ b =>
      constructor
      · rintro (⟨d₀, hd, b₀, ℓ₀, t, hr, he⟩ | ⟨-, he⟩)
        · injection he with h₁ h₂ h₃ h₄
          subst h₁ h₂ h₃ h₄
          exact ⟨.inl ⟨d, hd, rfl⟩, .inl ⟨⟨d, hd⟩, b, ℓ, t, hr, rfl⟩⟩
        · cases he
      · rintro ⟨⟨d₁, hd₁, he₁⟩ | ⟨-, he₁⟩, ⟨-, b', ℓ', t, hr, he₂⟩ | ⟨-, he₂⟩⟩
        · injection he₁ with h₁ h₂
          injection he₂ with h₃ h₄
          subst h₁ h₂ h₃ h₄
          exact .inl ⟨d, hd₁, b, ℓ, t, hr, rfl⟩
        · cases he₂
        · cases he₁
        · cases he₁
  | ray k₀ p₀ =>
      constructor
      · rintro (⟨_, _, _, _, _, _, he⟩ | ⟨hn, he⟩)
        · cases he
        · injection he with h₁ h₂
          subst h₁ h₂
          exact ⟨.inr ⟨hn, rfl⟩, .inr ⟨hn, rfl⟩⟩
      · rintro ⟨⟨_, _, he₁⟩ | ⟨hn, he₁⟩, ⟨_, _, _, _, _, he₂⟩ | ⟨_, he₂⟩⟩
        · cases he₁
        · cases he₁
        · cases he₂
        · injection he₁ with h₁
          injection he₂ with h₂
          subst h₁ h₂
          exact .inr ⟨hn, rfl⟩

/-- **A star is an alternative of at most one split** (support; ledger S0.H3c), when both sides'
splits are well-shaped. -/
theorem AltIn.unique {L : Location S} {M T : RawConstellation signature}
    (hM : SplitsWellShaped L M) (hT : SplitsWellShaped L T) {k : Nat} {d d' : StableSite}
    (h : AltIn L M T k d) (h' : AltIn L M T k d') : d = d' := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
  · exact hM.oneSplit _ _ _ h₂ h₂'
  · omega
  · omega
  · exact hT.oneSplit _ _ _ h₂ h₂'

/-- **A star has at most one vertex label** (support; ledger S0.psh), when the splits are
well-shaped. -/
theorem VertexLabelOf.unique {L : Location S} {M T : RawConstellation signature}
    (hM : SplitsWellShaped L M) (hT : SplitsWellShaped L T) {k : Nat} {lab lab' : VertexLabel}
    (h : VertexLabelOf L M T k lab) (h' : VertexLabelOf L M T k lab') : lab = lab' := by
  rcases h with ⟨d, hd, rfl⟩ | ⟨hn, rfl⟩ <;> rcases h' with ⟨d', hd', rfl⟩ | ⟨hn', rfl⟩
  · rw [AltIn.unique hM hT hd hd']
  · exact absurd ⟨d, hd⟩ hn'
  · exact absurd ⟨d', hd'⟩ hn
  · rfl

/-- **A ray has at most one end label** (support; ledger S0.psh). -/
theorem EndLabelOf.unique {L : Location S} {M T : RawConstellation signature} {k p : Nat}
    {lab lab' : EndLabel} (h : EndLabelOf L M T k p lab) (h' : EndLabelOf L M T k p lab') :
    lab = lab' := by
  rcases h with ⟨hd, b, ℓ, t, hr, rfl⟩ | ⟨hn, rfl⟩ <;>
    rcases h' with ⟨hd', b', ℓ', t', hr', rfl⟩ | ⟨hn', rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj (hr.symm.trans hr'))
    rfl
  · exact absurd hd hn'
  · exact absurd hd' hn
  · rfl

/-- **Two rays with one key share their labels** (support; ledger S0.H3c), when the splits are
well-shaped. -/
theorem sameLabels_of_skelOf {L : Location S} {M T : RawConstellation signature}
    (hM : SplitsWellShaped L M) (hT : SplitsWellShaped L T) {k p j q : Nat} {K : SkelKey}
    (h₁ : SkelOf L M T k p K) (h₂ : SkelOf L M T j q K) :
    SameVertexLabel L M T k j ∧ SameEndLabel L M T k p j q := by
  obtain ⟨v₁, e₁⟩ := skelOf_iff_labels.mp h₁
  obtain ⟨v₂, e₂⟩ := skelOf_iff_labels.mp h₂
  refine ⟨fun lab => ⟨fun h => ?_, fun h => ?_⟩, fun lab => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [VertexLabelOf.unique hM hT h v₁]; exact v₂
  · rw [VertexLabelOf.unique hM hT h v₂]; exact v₁
  · rw [EndLabelOf.unique h e₁]; exact e₂
  · rw [EndLabelOf.unique h e₂]; exact e₁

/-- **Shared labels carry the key** (support; ledger S0.H3c). -/
theorem skelOf_of_sameLabels {L : Location S} {M T : RawConstellation signature} {k p j q : Nat}
    {K : SkelKey} (h : SkelOf L M T k p K) (hv : SameVertexLabel L M T k j)
    (he : SameEndLabel L M T k p j q) : SkelOf L M T j q K := by
  obtain ⟨v, e⟩ := skelOf_iff_labels.mp h
  exact skelOf_iff_labels.mpr ⟨(hv _).mp v, (he _).mp e⟩

/-- **Every site ray has a key** (support; ledger S0.H3c). Classical: whether its star is an
alternative is decided by excluded middle. -/
theorem exists_skelOf {L : Location S} {M T : RawConstellation signature} {k p : Nat} {b : Bool}
    {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ K, SkelOf L M T k p K := by
  rcases Classical.em (∃ d, AltIn L M T k d) with ⟨d, hd⟩ | hn
  · exact ⟨_, .inl ⟨d, hd, b, ℓ, t, hr, rfl⟩⟩
  · exact ⟨_, .inr ⟨hn, rfl⟩⟩

/-- **Partners, the other way round** (support; ledger S0.H3c). -/
theorem PartnerC.symm {L : Location S} {X : RawConstellation signature} {k p j q : Nat}
    (h : PartnerC L X k p j q) : PartnerC L X j q k p :=
  let ⟨x, y, hx, hy, hxy⟩ := h
  ⟨y, x, hy, hx, hxy.symm⟩

/-- **A partner's ray is a site ray** (support; ledger S0.duality). -/
theorem PartnerC.siteRay {L : Location S} {X : RawConstellation signature} {k p j q : Nat}
    (h : PartnerC L X k p j q) :
    ∃ b ℓ t, X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) := by
  obtain ⟨x, y, hx, -, b, ℓ, t, -, rfl, -⟩ := h
  exact ⟨b, ℓ, t, hx⟩

/-- **H3_c's skeleton clauses along a correspondence** (support; ledger S0.H3c; VH report l. 58,
step 6 as repaired: "H3_c and typing depend only on the skeleton", which holds when the skeleton is
kept): if every star of the target stands for one of the source, partners correspond ray by ray,
and the target's splits are well-shaped, then H3_c transfers. Clause (i), the splits' shape, is
the hypothesis; it is what VH's A1 and A1b break. Classical, through `exists_skelOf`. -/
theorem RelationalCorrespondence.h3c {L : Location S} {M T M' T' : RawConstellation signature}
    (C : RelationalCorrespondence L M T M' T')
    (hst : ∀ k', Occurs (pairUnion M' T') k' → ∃ k, C.star k k')
    (hpart : ∀ {k k' j j' p p' q q'}, C.star k k' → C.star j j' → C.port k k' p p' →
      C.port j j' q q' →
        (PartnerC L (pairUnion M T) k p j q ↔ PartnerC L (pairUnion M' T') k' p' j' q'))
    (h : H3c L M T) (hM' : SplitsWellShaped L M') (hT' : SplitsWellShaped L T') :
    H3c L M' T' := by
  have pull : ∀ {k' p' j' q'}, PartnerC L (pairUnion M' T') k' p' j' q' →
      ∃ k p j q, C.star k k' ∧ C.port k k' p p' ∧ C.star j j' ∧ C.port j j' q q' ∧
        PartnerC L (pairUnion M T) k p j q := by
    intro k' p' j' q' hkj
    have ⟨x, y, hx, hy, _⟩ := hkj
    obtain ⟨k, hk⟩ := hst k' (RawConstellation.isSome_of_rayRef hx)
    obtain ⟨j, hj⟩ := hst j' (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨p, hp⟩ := C.port_total' hk ⟨_, _, hkj⟩
    obtain ⟨q, hq⟩ := C.port_total' hj ⟨_, _, hkj.symm⟩
    exact ⟨k, p, j, q, hk, hp, hj, hq, (hpart hk hj hp hq).mpr hkj⟩
  refine ⟨hM', hT', ?_, ?_⟩
  · intro k' p' a' b' j' q' c' d' K K₁ K₂ hK hK' hp₁ hp₂ hK₁ hK₂
    obtain ⟨k, p, j, q, hk, hp, hj, hq, hkj⟩ := pull hp₁
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hac⟩ := pull hp₂
    obtain ⟨v', e'⟩ := sameLabels_of_skelOf hM' hT' hK hK'
    have hv : SameVertexLabel L M T k a := (C.vertexLabel hk ha).mpr v'
    have he : SameEndLabel L M T k p a b := (C.endLabel hk ha hv hp hb).mpr e'
    obtain ⟨b₀, ℓ₀, t₀, hr⟩ := hkj.siteRay
    obtain ⟨K₀, hK₀⟩ := exists_skelOf (L := L) hr
    obtain ⟨b₁, ℓ₁, t₁, hr₁⟩ := hkj.symm.siteRay
    obtain ⟨K₃, hK₃⟩ := exists_skelOf (L := L) hr₁
    obtain ⟨b₂, ℓ₂, t₂, hr₂⟩ := hac.symm.siteRay
    obtain ⟨K₄, hK₄⟩ := exists_skelOf (L := L) hr₂
    have h34 := h.skeleton _ _ _ _ _ _ _ _ _ _ _ hK₀ (skelOf_of_sameLabels hK₀ hv he) hkj hac hK₃ hK₄
    subst h34
    obtain ⟨vjc, ejc⟩ := sameLabels_of_skelOf h.splitsMember h.splitsTest hK₃ hK₄
    have vjc' : SameVertexLabel L M' T' j' c' := (C.vertexLabel hj hc).mp vjc
    have ejc' : SameEndLabel L M' T' j' q' c' d' := (C.endLabel hj hc vjc hq hd).mp ejc
    have := skelOf_of_sameLabels hK₁ vjc' ejc'
    obtain ⟨v₁, e₁⟩ := skelOf_iff_labels.mp this
    obtain ⟨v₂, e₂⟩ := skelOf_iff_labels.mp hK₂
    cases K₁ <;> cases K₂ <;> simp only [SkelKey.vertexLabel, SkelKey.endLabel] at v₁ e₁ v₂ e₂
    · have hv := VertexLabelOf.unique hM' hT' v₁ v₂
      have he := EndLabelOf.unique e₁ e₂
      injection hv with h₁ h₂
      injection he with h₃ h₄
      rw [h₁, h₂, h₃, h₄]
    · exact absurd (VertexLabelOf.unique hM' hT' v₁ v₂) (by intro h; cases h)
    · exact absurd (VertexLabelOf.unique hM' hT' v₁ v₂) (by intro h; cases h)
    · have hv := VertexLabelOf.unique hM' hT' v₁ v₂
      have he := EndLabelOf.unique e₁ e₂
      injection hv with h₁
      injection he with h₂
      rw [h₁, h₂]
  · intro k' p' j' q₁' q₂' h₁ h₂
    obtain ⟨k, p, j, q₁, hk, hp, hj, hq₁, hkj₁⟩ := pull h₁
    obtain ⟨q₂, hq₂⟩ := C.port_total' hj ⟨_, _, h₂.symm⟩
    have hkj₂ := (hpart hk hj hp hq₂).mpr h₂
    have := h.oneRayPerStar _ _ _ _ _ hkj₁ hkj₂
    subst this
    exact C.port_functional hj hq₁ hq₂

/-! ## Refining one star: the setting -/

/-- **The ray of a star at a position**, if any (support; ledger S0.psh). -/
def starRayAt (s : RawStar signature) (p : Nat) : Option (Term signature) :=
  if h : p < s.1 then some (s.2 ⟨p, h⟩) else none

theorem rayRef_eq_rayAt {X : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (h : X k = some s) (p : Nat) : X.rayRef k p = starRayAt s p :=
  LocalisedStellar.rayRef_of_some h p

theorem rayRef_congr {X Y : RawConstellation signature} {x y : Nat} (h : X x = Y y) (p : Nat) :
    X.rayRef x p = Y.rayRef y p := by
  unfold RawConstellation.rayRef
  rw [h]

theorem starRayAt_mapRays (s : RawStar signature) (f : Term signature → Term signature)
    (p : Nat) : (starRayAt (s.mapRays f)) p = (starRayAt s p).map f := by
  unfold starRayAt RawStar.mapRays
  by_cases hp : p < s.1
  · rw [dite_eq_left hp, dite_eq_left hp]
    rfl
  · rw [dite_eq_right hp, dite_eq_right hp]
    rfl

theorem exists_starRayAt {s s' : RawStar signature} (h : s'.1 = s.1) {p : Nat}
    {r : Term signature} (hr : starRayAt s p = some r) : ∃ r', starRayAt s' p = some r' := by
  unfold starRayAt at hr ⊢
  by_cases hp : p < s.1
  · exact ⟨_, dite_eq_left (h ▸ hp)⟩
  · rw [dite_eq_right hp] at hr
    cases hr

/-- **`Φ` without its star `i₀`** (support; ledger S0.psh). -/
def eraseStar (Φ : RawConstellation signature) (i₀ : Nat) : RawConstellation signature :=
  fun k => if k = i₀ then none else Φ k

/-- **`Φ` with its star `i₀` replaced by the stars `σs`** (support; ledger S0.psh; H report
l. 345, "Φ′ replaces σ by {σθ_k}"): the other stars at even indices, the `σs` at odd ones. Any
other placement of the stars is an equivalent presentation. -/
def replaceStar (Φ : RawConstellation signature) (i₀ : Nat) (σs : List (RawStar signature)) :
    RawConstellation signature :=
  (eraseStar Φ i₀).disjointUnion (RawConstellation.ofList σs)

theorem pairUnion_member (M T : RawConstellation signature) (k : Nat) :
    pairUnion M T (2 * k) = M k :=
  RawConstellation.disjointUnion_even M T k

theorem pairUnion_test (M T : RawConstellation signature) (j : Nat) :
    pairUnion M T (2 * j + 1) = T j :=
  RawConstellation.disjointUnion_odd M T j

theorem replaceStar_other (Φ : RawConstellation signature) {i₀ k : Nat}
    (σs : List (RawStar signature)) (hk : k ≠ i₀) : replaceStar Φ i₀ σs (2 * k) = Φ k := by
  unfold replaceStar
  rw [RawConstellation.disjointUnion_even]
  exact ite_eq_right hk

theorem replaceStar_self (Φ : RawConstellation signature) (i₀ : Nat)
    (σs : List (RawStar signature)) : replaceStar Φ i₀ σs (2 * i₀) = none := by
  unfold replaceStar
  rw [RawConstellation.disjointUnion_even]
  exact ite_eq_left rfl

theorem replaceStar_copy (Φ : RawConstellation signature) (i₀ : Nat)
    (σs : List (RawStar signature)) (j : Nat) : replaceStar Φ i₀ σs (2 * j + 1) = σs[j]? := by
  unfold replaceStar
  rw [RawConstellation.disjointUnion_odd]
  rfl

/-- **Two rays agree off the case-typed payloads** (support; ledger S0.duality): one ray, or two
site rays of one sign at one case-typed site with plain payloads. Typed duality cannot tell them
apart (`RayAgrees.dualC_iff`): at a case-typed site it reads only the site and the sign (H report
l. 349, step 1: "σθ_k has σ's partners ray for ray"). -/
def RayAgrees (L : Location S) (r r' : Term signature) : Prop :=
  r' = r ∨ ∃ b d t t', L.IsCaseTyped d ∧ PlainTerm t ∧ PlainTerm t' ∧
    r = LocalisedStellar.siteRay b d t ∧ r' = LocalisedStellar.siteRay b d t'

theorem RayAgrees.refl (L : Location S) (r : Term signature) : RayAgrees L r r := .inl rfl

theorem RayAgrees.symm {L : Location S} {r r' : Term signature} (h : RayAgrees L r r') :
    RayAgrees L r' r := by
  rcases h with rfl | ⟨b, d, t, t', hd, ht, ht', rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨b, d, t', t, hd, ht', ht, rfl, rfl⟩

/-- **A ray agreeing with a site ray is a site ray of its sign and site** (support; ledger
S0.duality), with a plain payload equal to the original's off case-typed sites. -/
theorem RayAgrees.siteRay {L : Location S} {r r' : Term signature} (h : RayAgrees L r r')
    {b : Bool} {ℓ : StableSite} {t : Term signature} (hr : r = LocalisedStellar.siteRay b ℓ t)
    (ht : PlainTerm t) :
    ∃ t', r' = LocalisedStellar.siteRay b ℓ t' ∧ PlainTerm t' ∧ (L.IsCaseTyped ℓ ∨ t' = t) := by
  rcases h with rfl | ⟨b₁, d, t₁, t₁', hd, -, ht₁', rfl, rfl⟩
  · exact ⟨t, hr, ht, .inr rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hr
    exact ⟨t₁', rfl, ht₁', .inl hd⟩

/-- **Agreeing rays have the same partners** (support; ledger S0.duality; VH report ll. 42–45,
step 1: "θ_k substitutes only τ-variables, and sortedness puts them only at τ-positions"). -/
theorem RayAgrees.dualC_iff {L : Location S} {r r' z z' : Term signature}
    (h₁ : RayAgrees L r r') (h₂ : RayAgrees L z z') : DualC L r z ↔ DualC L r' z' := by
  have key : ∀ {r r' z z' : Term signature}, RayAgrees L r r' → RayAgrees L z z' →
      DualC L r z → DualC L r' z' := by
    intro r r' z z' h₁ h₂ ⟨b, ℓ, t, u, hr, hz, ht, hu, hc⟩
    obtain ⟨t', rfl, ht', ht''⟩ := h₁.siteRay hr ht
    obtain ⟨u', rfl, hu', hu''⟩ := h₂.siteRay hz hu
    refine ⟨b, ℓ, t', u', rfl, rfl, ht', hu', ?_⟩
    rcases ht'' with hℓ | rfl
    · exact .inl hℓ
    rcases hu'' with hℓ | rfl
    · exact .inl hℓ
    exact hc
  exact ⟨key h₁ h₂, key h₁.symm h₂.symm⟩

/-- **A refinement of one star** (support; ledger S0.psh): the data of η-ref generalised. Each star
of `σs` has `σ`'s rays, position by position, up to the payloads at case-typed sites (H's step 1),
and is typed; and the ground port relation of `σ` is the union of theirs: every sorted ground
instance of `σ` is one of some star of `σs`, ray by ray (exhaustiveness, H's step 4), and back
(each refines `σ`). -/
structure StarRefinement (L : Location S) (σ : RawStar signature) (σs : List (RawStar signature)) :
    Prop where
  /-- Some star refines `σ`. -/
  nonempty : σs ≠ []
  /-- The rays of `σ`, positions kept, up to case-typed payloads. -/
  shape : ∀ σ' ∈ σs, σ'.1 = σ.1 ∧
    ∀ p r r', starRayAt σ p = some r → starRayAt σ' p = some r' → RayAgrees L r r'
  /-- Each refining star is typed. -/
  typed : ∀ σ' ∈ σs, StarTyped S L σ'
  /-- Exhaustive: each ground instance of `σ` is one of a refining star. -/
  forth : ∀ ζ, StarGround L σ ζ → ∃ σ' ∈ σs, ∃ ζ', StarGround L σ' ζ' ∧
    ∀ p r r', starRayAt σ p = some r → starRayAt σ' p = some r' →
      Term.subst ζ' (Term.underlying r') = Term.subst ζ (Term.underlying r)
  /-- Each ground instance of a refining star is one of `σ`. -/
  back : ∀ σ' ∈ σs, ∀ ζ', StarGround L σ' ζ' → ∃ ζ, StarGround L σ ζ ∧
    ∀ p r r', starRayAt σ p = some r → starRayAt σ' p = some r' →
      Term.subst ζ' (Term.underlying r') = Term.subst ζ (Term.underlying r)

/-- **When the refinement makes a split** (support; ledger S0.H3c; VH report ll. 276–280, repair
1): `σ` has exactly one `+` ray at a case-typed site, its guard at `p₀` and site `d`; either `σ` is
already an alternative there, or no two of its rays share a site and sign; and the refined guards
are pairwise non-unifiable (disjointness). VH's A1, A2 and A1b break these three clauses. -/
structure NewSplit (L : Location S) (Φ : RawConstellation signature) (i₀ : Nat)
    (σ : RawStar signature) (σs : List (RawStar signature)) (d : StableSite) (p₀ : Nat) : Prop where
  /-- `d` is case-typed. -/
  caseTyped : L.IsCaseTyped d
  /-- The guard of `σ` at `d`. -/
  guard : ∃ π, starRayAt σ p₀ = some (LocalisedStellar.siteRay true d π)
  /-- No other `+` ray of `σ` at a case-typed site. -/
  onlyGuard : ∀ p d' π, L.IsCaseTyped d' → starRayAt σ p = some (LocalisedStellar.siteRay true d' π) →
    p = p₀
  /-- `σ` is an alternative at `d`, or its rays are at distinct signed sites. -/
  keys : IsAlternative L Φ i₀ d ∨ ∀ p q b ℓ t u, starRayAt σ p = some (LocalisedStellar.siteRay b ℓ t) →
    starRayAt σ q = some (LocalisedStellar.siteRay b ℓ u) → p = q
  /-- The refined guards are pairwise non-unifiable. -/
  disjoint : ∀ (i j : Nat) σi σj πi πj, i ≠ j → σs[i]? = some σi → σs[j]? = some σj →
    starRayAt σi p₀ = some (LocalisedStellar.siteRay true d πi) →
    starRayAt σj p₀ = some (LocalisedStellar.siteRay true d πj) → ¬ LocalisedStellar.Unifiable πi πj

/-! ## Refining one star: the correspondence of stars and rays -/

section Refine

variable {L : Location S} {Φ T : RawConstellation signature} {i₀ : Nat} {σ : RawStar signature}
  {σs : List (RawStar signature)}

/-- **Which star of `Φ′ ⊎ T` stands for which of `Φ ⊎ T`** (support; ledger S0.psh): every other
star for itself, at its new index; every refining star for `σ`; the test's stars for themselves. -/
def refineStar (i₀ : Nat) (σs : List (RawStar signature)) (x x' : Nat) : Prop :=
  (∃ k, k ≠ i₀ ∧ x = 2 * k ∧ x' = 2 * (2 * k)) ∨ (x = 2 * i₀ ∧ ∃ j, j < σs.length ∧
    x' = 2 * (2 * j + 1)) ∨ (∃ j, x = 2 * j + 1 ∧ x' = 2 * j + 1)

/-- **The corresponding stars carry agreeing rays** (support; ledger S0.psh), position by position,
both ways. -/
theorem refine_rays (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs) {x x' : Nat}
    (h : refineStar i₀ σs x x') :
    (∀ p r, (pairUnion Φ T).rayRef x p = some r →
      ∃ r', (pairUnion (replaceStar Φ i₀ σs) T).rayRef x' p = some r' ∧ RayAgrees L r r') ∧
    (∀ p r', (pairUnion (replaceStar Φ i₀ σs) T).rayRef x' p = some r' →
      ∃ r, (pairUnion Φ T).rayRef x p = some r ∧ RayAgrees L r r') := by
  rcases h with ⟨k, hk, rfl, rfl⟩ | ⟨rfl, j, hj, rfl⟩ | ⟨j, rfl, rfl⟩
  · have e : pairUnion (replaceStar Φ i₀ σs) T (2 * (2 * k)) = pairUnion Φ T (2 * k) := by
      rw [pairUnion_member, pairUnion_member, replaceStar_other _ _ hk]
    exact ⟨fun p r hr => ⟨r, (rayRef_congr e p).trans hr, .refl L r⟩,
      fun p r' hr' => ⟨r', (rayRef_congr e p).symm.trans hr', .refl L r'⟩⟩
  · have hσ' : σs[j]? = some σs[j] := List.getElem?_eq_getElem hj
    have hmem : σs[j] ∈ σs := List.getElem_mem hj
    obtain ⟨hlen, hsh⟩ := hR.shape _ hmem
    have e₁ : pairUnion Φ T (2 * i₀) = some σ := by rw [pairUnion_member, hσ]
    have e₂ : pairUnion (replaceStar Φ i₀ σs) T (2 * (2 * j + 1)) = some σs[j] := by
      rw [pairUnion_member, replaceStar_copy, hσ']
    refine ⟨fun p r hr => ?_, fun p r' hr' => ?_⟩
    · rw [rayRef_eq_rayAt e₁] at hr
      obtain ⟨r', hr'⟩ := exists_starRayAt hlen hr
      exact ⟨r', (rayRef_eq_rayAt e₂ p).trans hr', hsh p r r' hr hr'⟩
    · rw [rayRef_eq_rayAt e₂] at hr'
      obtain ⟨r, hr⟩ := exists_starRayAt hlen.symm hr'
      exact ⟨r, (rayRef_eq_rayAt e₁ p).trans hr, hsh p r r' hr hr'⟩
  · have e : pairUnion (replaceStar Φ i₀ σs) T (2 * j + 1) = pairUnion Φ T (2 * j + 1) := by
      rw [pairUnion_test, pairUnion_test]
    exact ⟨fun p r hr => ⟨r, (rayRef_congr e p).trans hr, .refl L r⟩,
      fun p r' hr' => ⟨r', (rayRef_congr e p).symm.trans hr', .refl L r'⟩⟩

/-- **Every star has a star standing for it** (support; ledger S0.psh). -/
theorem refine_total (hR : StarRefinement L σ σs) (x : Nat) : ∃ x', refineStar i₀ σs x x' := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · by_cases hk : x / 2 = i₀
    · have hlen : 0 < σs.length := List.length_pos_iff.mpr hR.nonempty
      exact ⟨2 * (2 * 0 + 1), .inr (.inl ⟨by omega, 0, hlen, rfl⟩)⟩
    · exact ⟨2 * (2 * (x / 2)), .inl ⟨x / 2, hk, by omega, rfl⟩⟩
  · exact ⟨x, .inr (.inr ⟨x / 2, by omega, by omega⟩)⟩

/-- **Every star of `Φ′ ⊎ T` stands for a star** (support; ledger S0.psh). -/
theorem refine_total' {x' : Nat} (hx : Occurs (pairUnion (replaceStar Φ i₀ σs) T) x') :
    ∃ x, refineStar i₀ σs x x' := by
  rcases Nat.mod_two_eq_zero_or_one x' with h | h
  · rcases Nat.mod_two_eq_zero_or_one (x' / 2) with h' | h'
    · by_cases hk : x' / 2 / 2 = i₀
      · exfalso
        have e : x' = 2 * (2 * i₀) := by omega
        unfold Occurs at hx
        rw [e, pairUnion_member, replaceStar_self] at hx
        cases hx
      · exact ⟨2 * (x' / 2 / 2), .inl ⟨x' / 2 / 2, hk, rfl, by omega⟩⟩
    · have e : x' = 2 * (2 * (x' / 2 / 2) + 1) := by omega
      have hj : x' / 2 / 2 < σs.length := by
        unfold Occurs at hx
        rw [e, pairUnion_member, replaceStar_copy] at hx
        rcases Nat.lt_or_ge (x' / 2 / 2) σs.length with h₁ | h₁
        · exact h₁
        · rw [List.getElem?_eq_none h₁] at hx
          cases hx
      exact ⟨2 * i₀, .inr (.inl ⟨rfl, _, hj, e⟩)⟩
  · exact ⟨x', .inr (.inr ⟨x' / 2, by omega, by omega⟩)⟩

/-- **Partners correspond ray by ray** (support; ledger S0.duality; H report l. 349, step 1: "D_c[Φ′⊎T]
is D_c[Φ⊎T] with σ blown up into copies with the same adjacency"). -/
theorem refine_partnerC (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs) {x x' y y' p q : Nat}
    (hx : refineStar i₀ σs x x') (hy : refineStar i₀ σs y y') :
    PartnerC L (pairUnion Φ T) x p y q ↔
      PartnerC L (pairUnion (replaceStar Φ i₀ σs) T) x' p y' q := by
  constructor
  · rintro ⟨r, z, hr, hz, hrz⟩
    obtain ⟨r', hr', ar⟩ := (refine_rays hσ hR hx).1 p r hr
    obtain ⟨z', hz', az⟩ := (refine_rays hσ hR hy).1 q z hz
    exact ⟨r', z', hr', hz', (ar.dualC_iff az).mp hrz⟩
  · rintro ⟨r', z', hr', hz', hrz⟩
    obtain ⟨r, hr, ar⟩ := (refine_rays hσ hR hx).2 p r' hr'
    obtain ⟨z, hz, az⟩ := (refine_rays hσ hR hy).2 q z' hz'
    exact ⟨r, z, hr, hz, (ar.dualC_iff az).mpr hrz⟩

end Refine

/-! ## Refining one star: the alternatives and the splits' shape -/

/-- **A ray at a position is a ray of the star** (support; ledger S0.psh). -/
theorem exists_of_starRayAt {s : RawStar signature} {p : Nat} {r : Term signature}
    (h : starRayAt s p = some r) : ∃ i : Fin s.1, s.2 i = r ∧ i.val = p := by
  unfold starRayAt at h
  by_cases hp : p < s.1
  · rw [dite_eq_left hp] at h
    exact ⟨⟨p, hp⟩, Option.some.inj h, rfl⟩
  · rw [dite_eq_right hp] at h
    cases h

theorem starRayAt_val (s : RawStar signature) (i : Fin s.1) : starRayAt s i.val = some (s.2 i) := by
  unfold starRayAt
  rw [dite_eq_left i.isLt]

/-- **A ray agreeing with a site ray is a site ray of its sign and site** (support; ledger
S0.duality), whatever the payloads. -/
theorem RayAgrees.siteRay_sign {L : Location S} {r r' : Term signature} (h : RayAgrees L r r')
    {b : Bool} {ℓ : StableSite} {t : Term signature} (hr : r = LocalisedStellar.siteRay b ℓ t) :
    ∃ t', r' = LocalisedStellar.siteRay b ℓ t' := by
  rcases h with rfl | ⟨b₁, d, t₁, t₁', -, -, -, rfl, rfl⟩
  · exact ⟨t, hr⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hr
    exact ⟨t₁', rfl⟩

/-- **Unifiable payloads of typed stars meet in sorted ground instances** (support; ledger
S0.pres; VH report ll. 52–53, step 4, through F1's projection): if two typed stars have site rays
at one site with unifiable payloads, sorted ground instances of the two stars make the payloads
equal. -/
theorem exists_starGround_of_unifiable {L : Location S} (O : SortOracle S)
    {s₁ s₂ : RawStar signature} (h₁ : StarTyped S L s₁) (h₂ : StarTyped S L s₂) {p₁ p₂ : Nat}
    {b₁ b₂ : Bool} {ℓ : StableSite} {π₁ π₂ : Term signature}
    (hr₁ : starRayAt s₁ p₁ = some (LocalisedStellar.siteRay b₁ ℓ π₁))
    (hr₂ : starRayAt s₂ p₂ = some (LocalisedStellar.siteRay b₂ ℓ π₂))
    (hu : LocalisedStellar.Unifiable π₁ π₂) :
    ∃ ζ₁ ζ₂, StarGround L s₁ ζ₁ ∧ StarGround L s₂ ζ₂ ∧ Term.subst ζ₁ π₁ = Term.subst ζ₂ π₂ := by
  obtain ⟨Γ₁, hΓ₁⟩ := h₁
  obtain ⟨Γ₂, hΓ₂⟩ := h₂
  obtain ⟨α, β, he⟩ := hu
  have t₁ := RayTyped.restrictCtx hΓ₁
  have t₂ := RayTyped.restrictCtx hΓ₂
  obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt hr₁
  obtain ⟨i₂, hi₂, -⟩ := exists_of_starRayAt hr₂
  have k₁ := t₁ i₁
  have k₂ := t₂ i₂
  rw [hi₁] at k₁
  rw [hi₂] at k₂
  exact ⟨_, _, ⟨_, t₁, O.closedSorted_sortedGrounding
      (fun _ _ hx => sortInhabited_of_restrictCtx hΓ₁ hx) α, fun x hx => O.r00_sortedGrounding α hx⟩,
    ⟨_, t₂, O.closedSorted_sortedGrounding
      (fun _ _ hx => sortInhabited_of_restrictCtx hΓ₂ hx) β, fun x hx => O.r00_sortedGrounding β hx⟩,
    O.sortedGrounding_link k₁ k₂ he⟩

/-- **A site ray's payload in a sorted ground instance of a typed star** (support; ledger
S0.duality): equal uncoloured ground rays at one site have equal ground payloads. -/
theorem subst_payload_of_starGround {L : Location S} {s s' : RawStar signature}
    {ζ ζ' : Nat → Term signature} (h : StarGround L s ζ) (h' : StarGround L s' ζ') {p p' : Nat}
    {b b' : Bool} {ℓ : StableSite} {π π' : Term signature}
    (hr : starRayAt s p = some (LocalisedStellar.siteRay b ℓ π))
    (hr' : starRayAt s' p' = some (LocalisedStellar.siteRay b' ℓ π'))
    (he : Term.subst ζ' (Term.underlying (LocalisedStellar.siteRay b' ℓ π')) =
      Term.subst ζ (Term.underlying (LocalisedStellar.siteRay b ℓ π))) :
    Term.subst ζ' π' = Term.subst ζ π := by
  have plain : ∀ {s : RawStar signature} {ζ : Nat → Term signature} {p : Nat} {b : Bool}
      {π : Term signature}, StarGround L s ζ →
        starRayAt s p = some (LocalisedStellar.siteRay b ℓ π) → PlainTerm π := by
    intro s ζ p b π h hr
    obtain ⟨Γ, hΓ, -⟩ := h
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt hr
    have hi' := hΓ i
    rw [hi] at hi'
    rcases payload_of_rayTyped hi' with ⟨_, _, hin⟩ | ⟨_, hR⟩
    · exact InTWith.plainTerm hin
    · exact hR.1
  exact subst_eq_of_underlying_siteRay (plain h' hr') (plain h hr) he

section RefineAlternatives

variable {L : Location S} {Φ : RawConstellation signature} {i₀ : Nat} {σ : RawStar signature}
  {σs : List (RawStar signature)}

theorem holdsPlusAt_replace_other {k : Nat} (hk : k ≠ i₀) {d : StableSite} :
    HoldsPlusAt (replaceStar Φ i₀ σs) (2 * k) d ↔ HoldsPlusAt Φ k d := by
  unfold HoldsPlusAt
  rw [show (fun p => ∃ t, (replaceStar Φ i₀ σs).rayRef (2 * k) p = _) =
    fun p => ∃ t, Φ.rayRef k p = some (LocalisedStellar.siteRay true d t) from
      funext fun p => by rw [rayRef_congr (replaceStar_other Φ σs hk) p]]

theorem not_holdsPlusAt_replace_self {d : StableSite} :
    ¬ HoldsPlusAt (replaceStar Φ i₀ σs) (2 * i₀) d := by
  rintro ⟨p, t, h⟩
  unfold RawConstellation.rayRef at h
  rw [replaceStar_self] at h
  cases h

theorem holdsPlusAt_replace_copy (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs) {j : Nat}
    {d : StableSite} :
    HoldsPlusAt (replaceStar Φ i₀ σs) (2 * j + 1) d ↔ j < σs.length ∧ HoldsPlusAt Φ i₀ d := by
  constructor
  · rintro ⟨p, t, h⟩
    rw [rayRef_congr (replaceStar_copy Φ i₀ σs j)] at h
    rcases Nat.lt_or_ge j σs.length with hj | hj
    · have e : σs[j]? = some σs[j] := List.getElem?_eq_getElem hj
      rw [rayRef_eq_rayAt e] at h
      obtain ⟨hlen, hsh⟩ := hR.shape _ (List.getElem_mem hj)
      obtain ⟨r, hr⟩ := exists_starRayAt hlen.symm h
      obtain ⟨t₀, rfl⟩ := (hsh p r _ hr h).symm.siteRay_sign rfl
      exact ⟨hj, p, t₀, (rayRef_eq_rayAt hσ p).trans hr⟩
    · unfold RawConstellation.rayRef at h
      rw [List.getElem?_eq_none hj] at h
      cases h
  · rintro ⟨hj, p, t, h⟩
    rw [rayRef_eq_rayAt hσ] at h
    have e : σs[j]? = some σs[j] := List.getElem?_eq_getElem hj
    obtain ⟨hlen, hsh⟩ := hR.shape _ (List.getElem_mem hj)
    obtain ⟨r', hr'⟩ := exists_starRayAt hlen h
    obtain ⟨t', rfl⟩ := (hsh p _ r' h hr').siteRay_sign rfl
    exact ⟨p, t', (rayRef_congr (replaceStar_copy Φ i₀ σs j) p).trans
      ((rayRef_eq_rayAt e p).trans hr')⟩

/-- **Another holder of a `+` ray in the refined constellation** (support; ledger S0.H3c). -/
theorem exists_holder_replace_iff (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs)
    {x : Nat} {d : StableSite} :
    (∃ k', k' ≠ x ∧ HoldsPlusAt (replaceStar Φ i₀ σs) k' d) ↔
      (∃ k, k ≠ i₀ ∧ 2 * k ≠ x ∧ HoldsPlusAt Φ k d) ∨
        (HoldsPlusAt Φ i₀ d ∧ ∃ j, j < σs.length ∧ 2 * j + 1 ≠ x) := by
  constructor
  · rintro ⟨k', hk', hh⟩
    obtain ⟨k, rfl | rfl⟩ : ∃ k, k' = 2 * k ∨ k' = 2 * k + 1 := ⟨k' / 2, by omega⟩
    · by_cases hki : k = i₀
      · subst hki
        exact absurd hh not_holdsPlusAt_replace_self
      · exact .inl ⟨k, hki, hk', (holdsPlusAt_replace_other hki).mp hh⟩
    · obtain ⟨hj, hh'⟩ := (holdsPlusAt_replace_copy hσ hR).mp hh
      exact .inr ⟨hh', k, hj, hk'⟩
  · rintro (⟨k, hk, hkx, hh⟩ | ⟨hh, j, hj, hjx⟩)
    · exact ⟨2 * k, hkx, (holdsPlusAt_replace_other hk).mpr hh⟩
    · exact ⟨2 * j + 1, hjx, (holdsPlusAt_replace_copy hσ hR).mpr ⟨hj, hh⟩⟩

/-- **The other stars keep their splits** (support; ledger S0.H3c). -/
theorem isAlternative_replace_other (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs) {k : Nat}
    (hk : k ≠ i₀) {d : StableSite} :
    IsAlternative L (replaceStar Φ i₀ σs) (2 * k) d ↔ IsAlternative L Φ k d := by
  have hlen : 0 < σs.length := List.length_pos_iff.mpr hR.nonempty
  unfold IsAlternative
  rw [holdsPlusAt_replace_other hk, exists_holder_replace_iff hσ hR]
  constructor
  · rintro ⟨hd, hh, ⟨k₀, -, hk₀, hh₀⟩ | ⟨hh₀, -⟩⟩
    · exact ⟨hd, hh, k₀, fun h => hk₀ (by rw [h]), hh₀⟩
    · exact ⟨hd, hh, i₀, fun h => hk h.symm, hh₀⟩
  · rintro ⟨hd, hh, k₀, hk₀, hh₀⟩
    by_cases hki : k₀ = i₀
    · subst hki
      exact ⟨hd, hh, .inr ⟨hh₀, 0, hlen, by omega⟩⟩
    · exact ⟨hd, hh, .inl ⟨k₀, hki, by omega, hh₀⟩⟩

/-- **The refining stars' splits** (support; ledger S0.H3c): a refining star is an alternative at
`d` iff `σ` holds a `+` ray at the case-typed `d` and there is another holder, a star of `Φ` or a
second refining star. -/
theorem isAlternative_replace_copy (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs) {j : Nat}
    {d : StableSite} :
    IsAlternative L (replaceStar Φ i₀ σs) (2 * j + 1) d ↔ L.IsCaseTyped d ∧ j < σs.length ∧
      HoldsPlusAt Φ i₀ d ∧ ((∃ k, k ≠ i₀ ∧ HoldsPlusAt Φ k d) ∨ 2 ≤ σs.length) := by
  unfold IsAlternative
  rw [holdsPlusAt_replace_copy hσ hR, exists_holder_replace_iff hσ hR]
  constructor
  · rintro ⟨hd, ⟨hj, hh⟩, ⟨k, hk, -, hk'⟩ | ⟨-, j', hj', hjj⟩⟩
    · exact ⟨hd, hj, hh, .inl ⟨k, hk, hk'⟩⟩
    · exact ⟨hd, hj, hh, .inr (by omega)⟩
  · rintro ⟨hd, hj, hh, ⟨k, hk, hk'⟩ | hm⟩
    · exact ⟨hd, ⟨hj, hh⟩, .inl ⟨k, hk, by omega, hk'⟩⟩
    · refine ⟨hd, ⟨hj, hh⟩, .inr ⟨hh, if j = 0 then 1 else 0, ?_, ?_⟩⟩
      · split <;> omega
      · split <;> omega

/-- **With one refining star the splits are unchanged** (support; ledger S0.H3c). -/
theorem isAlternative_replace_single (hσ : Φ i₀ = some σ) (hR : StarRefinement L σ σs)
    (hm : σs.length = 1) {d : StableSite} :
    IsAlternative L (replaceStar Φ i₀ σs) (2 * 0 + 1) d ↔ IsAlternative L Φ i₀ d := by
  rw [isAlternative_replace_copy hσ hR]
  unfold IsAlternative
  constructor
  · rintro ⟨hd, -, hh, ⟨k, hk, hk'⟩ | hm'⟩
    · exact ⟨hd, hh, k, hk, hk'⟩
    · omega
  · rintro ⟨hd, hh, k, hk, hk'⟩
    exact ⟨hd, by omega, hh, .inl ⟨k, hk, hk'⟩⟩

end RefineAlternatives

end TranscendentalSyntax.MLL.CaseTyped
