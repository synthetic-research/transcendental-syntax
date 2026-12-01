import Experiments.CaseTyped.JointRelations
import Experiments.CaseTyped.CopyLawExecutions

/-!
# R_c⁺: the copy and discard laws (D-4)

(Header to be completed.)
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

/-- **A closed sorted substitution sends a term of `T_τ` to a value of `τ`** (support; ledger
S0.pres). -/
theorem isValue_subst_of_closedSorted {Γ : SortCtx S} {σ : Nat → Term signature}
    (hσ : ClosedSorted S Γ σ) {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t) :
    IsValue S τ (Term.subst σ t) :=
  InTWith.subst ht fun z s' hz => hσ z s' hz.1

/-! ## The executions of the one-cut composites, star by star -/

section OneCutStars

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A : CaseSort S.Base}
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
  have hplain₀ : ∀ {r : Term signature}, PlainTerm r → PlainTerm (Term.subst (δ.solutionAt u v₀) r) :=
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

end OneCutStars

end TranscendentalSyntax.MLL.CaseTyped
