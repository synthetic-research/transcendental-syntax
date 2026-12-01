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

/-- **The joint tuples of a one-cut output star** (support; ledger S0.sequent; DT report §1.8,
l. 270: "R_{δ∘f}(c) = Δ(R_f(c))"): the tuples of the star `k` of `f` that the diagram passes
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
      arrow_payload_inT (hi₀ ▸ RayTyped.restrictCtx hΓs i₀) (arrowLocation_sortAt_input.trans hA)
    have htk : InT S (restrictCtx Γf s) B t₀ :=
      arrow_payload_inT (hi₁ ▸ RayTyped.restrictCtx hΓs i₁) (arrowLocation_sortAt_output.trans hB)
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
        (arrow_payload_inT (hi₀ ▸ hΓ' i₀) (arrowLocation_sortAt_input.trans hA))
    have hyB : IsValue S B y := by
      rw [← hθt]
      exact isValue_subst_of_closedSorted hθ'
        (arrow_payload_inT (hi₁ ▸ hΓ' i₁) (arrowLocation_sortAt_output.trans hB))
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
§1.8, l. 270): for every representative and every principal solution that `IsExecution` admits,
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

/-- **Every execution of a one-cut composite** (support; ledger S0.exec; DT report §1.8, l. 270:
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
report §1.8, l. 275 and §1.10; DT/GC record 7236434619 §1; the review of #488: "the discard branch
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

end TranscendentalSyntax.MLL.CaseTyped
