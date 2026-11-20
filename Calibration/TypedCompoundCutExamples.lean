import Calibration.LocatedDenotationalCutExamples
import TranscendentalSyntax.LinearCutTransport
import TranscendentalSyntax.LocatedSoundness
import TranscendentalSyntax.MultiLeafTransport

/-!
# A typed compound cut over the flip-closed `oneRayBasis`, through the contextual-test argument

A calibration of `LinearCutTransport` and `MultiLeafTransport` (#58, C3, #320's review, sections
2 and 3). A reconstruction (#58's evidence label 6), on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base
(counting classes). `(k, π)` is the address site of the leaf `π` of the conclusion at index `k`;
`l`, `r` the two branches.

**The cut** (`typedCompoundCut`), with `Δ` empty and a compound cut formula `A = X₀^⊥ ⊗ X₀` at
`0`, so `A^⊥ = X₀ ⅋ X₀^⊥`:
- `P = ξ_A = [+(1,l), +(0,l)] + [+(0,r), +(1,r)]`, the η-expanded vehicle of `⊢ A, A^⊥` (#305;
  #311's stable vehicle of `etaStructure A`, up to presentation), in `⟦A⟧ ⅋ ⟦A^⊥⟧` at `0` and `1`
  over `oneRayBasis` (#306, `P_mem`); `Γ = A^⊥` at `1`;
- `Q = [+(2,l), +(2,r)]`, the located vehicle of #321's derivation of `⊢ X₀ ⅋ X₀^⊥` placed at
  `(2, [])` (`Q_eq_vehicle`), the one-star premise at `A^⊥`'s leaves;
- `K_A = cutWiring A 0 2`. The composite `P ⊎ K_A ⊎ Q` is a path of five binary stars
  (`composite_equiv`), with at most one partner for each ray, consuming the interface
  (`composite_consumes`); every ray has one variable (`composite_oneVariable`);
- the transport: `Ex(K_A ⊎ Q) ≃ φ = [−(0,l), −(0,r)]` (`transport_R`, by
  `transport_leafPremise`), and `φ ∈ ⟦A⟧^⊥ = ⟦A^⊥⟧` at `(0, [])` as the flip of the member
  `[+(0,l), +(0,r)]` (`φ_mem`, by #317's `interp_flipClosed` over the flip-closed `oneRayBasis`);
- **membership by the theorem**: `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦A^⊥⟧` at `(1, [])` (`composite_mem`), from
  `cut_mem_of_transport`, whose freezing step applies to the composed input `P ⊎ K_A ⊎ Q`;
- **compared with the normal form**: `Ex(P ⊎ K_A ⊎ Q)` is the axiom `[+(1,l), +(1,r)]`
  (`composite_execution`, by #292's invariance for `(K_A ⊎ Q, P)`, the transport and #312's
  `stableTriple_execution`), itself a member (`normalForm_mem`). The two routes agree.

**What is not claimed.** One instance: no general cut over `oneRayBasis` or over flip-closed
bases; the transported condition is checked here by computing `φ` at `A`'s address, not by a
relocation of `⟦A^⊥⟧` from `Q`'s address. The residual conclusion is `⟦A^⊥⟧` at `(1, [])`, not
`⟦⊢ A^⊥⟧` at `(0, [])`; no reindexing to the sequent is proved. `Δ` is empty, which needs `A^⊥`
derivable alone. Not ES2022 Thm 6.12.
-/

namespace TranscendentalSyntax.MLL.TypedCompoundCutExamples

open SourceStellar LocatedStructuralCompletenessExamples LocatedDenotationalCutExamples

/-! ## The cut formula, the premises and the wiring -/

/-- **The cut formula `A = X₀^⊥ ⊗ X₀`**, at the index `0`. -/
abbrev A : Formula := .tensor (.negAtom 0) (.atom 0)

/-- **`A^⊥ = X₀ ⅋ X₀^⊥`**: the residual formula at the index `1`, and `Q`'s at `2`. -/
theorem A_dual : A.dual = .par (.atom 0) (.negAtom 0) := rfl

/-- **`P = ξ_A`**, the η-expanded vehicle of `⊢ A, A^⊥` at `0` and `1` (#305), which is #311's
stable vehicle of `etaStructure A` up to presentation: `[+(1,l)(X), +(0,l)(X)] +
[+(0,r)(X), +(1,r)(X)]`. -/
def P : RawConstellation signature := etaVehicle A (0, []) (1, [])

/-- **`Q`**, the one-star premise at `A^⊥`'s leaves at `2`: `[+(2,l)(X), +(2,r)(X)]`, the vehicle of
`⊢ X₀ ⅋ X₀^⊥` (an axiom under a par) placed at `(2, [])` (`Q_eq_vehicle`). -/
abbrev Q : RawConstellation signature := leafPremise A 2

/-- **`K_A`** between `0` and `2`: `[−(0,l)(X), −(2,l)(X)] + [−(0,r)(X), −(2,r)(X)]`. -/
abbrev K : RawConstellation signature := cutWiring A 0 2

/-- **The right premise of the cut, `K_A ⊎ Q`.** -/
abbrev R : RawConstellation signature := K.disjointUnion Q

theorem P_eq : P = (ofEnds [((true, site 1 .left), (true, site 0 .left))]).disjointUnion
    (ofEnds [((true, site 0 .right), (true, site 1 .right))]) := rfl

theorem K_eq : K = ofEnds [((false, site 0 .left), (false, site 2 .left)),
    ((false, site 0 .right), (false, site 2 .right))] := rfl

private theorem fin_two (i : Fin 2) : i.val = 0 ∨ i.val = 1 := by
  have := i.isLt
  omega

theorem premiseStar_eq : premiseStar A.leafRoutes.length (leafSite A 2) =
    binaryStar (stableRay true (site 2 .left)) (stableRay true (site 2 .right)) := by
  show (⟨2, fun i => stableRay true (leafSite A 2 i.val)⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext i
  rcases fin_two i with hi | hi <;> simp [hi, leafSite, Formula.leafRoutes, site]

theorem Q_eq : Q = ofEnds [((true, site 2 .left), (true, site 2 .right))] := by
  show RawConstellation.ofList [premiseStar A.leafRoutes.length (leafSite A 2)] = _
  rw [premiseStar_eq]
  rfl

theorem R_eq : R = (ofEnds [((false, site 0 .left), (false, site 2 .left)),
    ((false, site 0 .right), (false, site 2 .right))]).disjointUnion
    (ofEnds [((true, site 2 .left), (true, site 2 .right))]) := by
  show K.disjointUnion Q = _
  rw [Q_eq]
  rfl

/-- **`Q` is the located vehicle of the cut-free derivation of `⊢ X₀ ⅋ X₀^⊥`** (#321's
`Derivation.par (Derivation.ax 0)`), placed at `(2, [])`. -/
theorem Q_eq_vehicle :
    linkingVehicle ((Derivation.par (Derivation.ax 0)).links [(A.dual, (2, []))]) = Q := by
  rw [Q_eq]
  rfl

/-- **`Q` is accepted at its placed address**: by #321's placement soundness
(`LocatedBasis.links_mem`) for the derivation of `⊢ X₀ ⅋ X₀^⊥` at `(2, ε)`, over `oneRayBasis`. So
both premises are accepted, well-typed vehicles. Not used by `cut_mem_of_transport`. -/
theorem Q_mem : (oneRayBasis.interp A.dual (2, [])).carrier Q := by
  have h : PlacedApart [(A.dual, ((2 : Nat), ([] : List Branch)))] :=
    List.pairwise_singleton _ _
  have hm := oneRayBasis.links_mem oneRayBasis_adequate (Derivation.par (Derivation.ax 0))
    [(A.dual, (2, []))] rfl h
  rw [Q_eq_vehicle] at hm
  simpa [LocatedBasis.placed, LocatedBasis.placedBelow, IndexedBehaviour.par_one] using hm

/-! ## The composite as a path of binary stars -/

/-- **`P ⊎ K_A ⊎ Q`'s five stars**: `P`'s two, `K_A`'s two, `Q`. -/
def l₅ : List (End × End) :=
  [((true, site 1 .left), (true, site 0 .left)), ((true, site 0 .right), (true, site 1 .right)),
    ((false, site 0 .left), (false, site 2 .left)), ((false, site 0 .right), (false, site 2 .right)),
    ((true, site 2 .left), (true, site 2 .right))]

/-- **`P ⊎ (K_A ⊎ Q)` is the path of `l₅`.** -/
noncomputable def composite_equiv : (P.disjointUnion R).PresentationEquiv (ofEnds l₅) := by
  rw [P_eq, R_eq]
  exact ((RawConstellation.ofListAppend _ _).symm.disjointUnion
    (RawConstellation.ofListAppend _ _).symm).trans (RawConstellation.ofListAppend _ _).symm

theorem ends_l₅_nodup : (ends l₅).Nodup := by decide

theorem mem_ends_l₅ {e : End} (h : e ∈ ends l₅) :
    e = (true, site 1 .left) ∨ e = (true, site 0 .left) ∨ e = (true, site 0 .right) ∨
      e = (true, site 1 .right) ∨ e = (false, site 0 .left) ∨ e = (false, site 2 .left) ∨
      e = (false, site 0 .right) ∨ e = (false, site 2 .right) ∨ e = (true, site 2 .left) ∨
      e = (true, site 2 .right) := by
  simpa [ends, l₅] using h

/-- **The path is acyclic**: its links point from `P` to `K_A` and from `K_A` to `Q`. -/
theorem l₅_acyclic : DependencyAcyclic (ofEnds l₅) selectStable :=
  dependencyAcyclic_ofEnds [site 0 .left, site 0 .right, site 2 .left, site 2 .right]
    [(true, site 0 .left), (true, site 0 .right), (false, site 2 .left), (false, site 2 .right)]
    (fun i => if i < 2 then 0 else if i < 4 then 1 else 2) ends_l₅_nodup
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The hypotheses of the contextual-test argument -/

/-- The sites of `K_A ⊎ Q`: the leaves at `0` and `2`. -/
abbrev M : StableSite → Prop := fun ℓ => ℓ = site 0 .left ∨ ℓ = site 0 .right ∨
  ℓ = site 2 .left ∨ ℓ = site 2 .right

abbrev Am : IndexedBehaviour linearBase := oneRayBasis.interp A (0, [])
abbrev Gm : IndexedBehaviour linearBase := oneRayBasis.interp A.dual (1, [])

theorem hAG : Apart Am.sites Gm.sites := oneRayBasis.interp_apart_of_index (by decide) A A.dual

/-- **`P ∈ ⟦A⟧ ⅋ ⟦A^⊥⟧`** at `0` and `1`: #306's η-expansion over `oneRayBasis`. -/
theorem P_mem : (Am.par Gm hAG).carrier P := by
  have h := oneRayBasis_eta A
  rw [oneRayBasis.sequent_pair] at h
  exact h

private theorem objective_left' {X Y : RawConstellation signature}
    (h : (X.disjointUnion Y).Objective) : X.Objective :=
  fun r => h (r.relabel (RawConstellation.disjointUnion_even X Y _))

private theorem objective_right' {X Y : RawConstellation signature}
    (h : (X.disjointUnion Y).Objective) : Y.Objective :=
  fun r => h (r.relabel (RawConstellation.disjointUnion_odd X Y _))

theorem composite_objective : (P.disjointUnion R).Objective :=
  RawConstellation.Objective.of_presentationEquiv composite_equiv.symm (objective_ofEnds _)

private theorem stableRay_oneVariable (p : Bool) (ℓ : StableSite) :
    (stableRay p ℓ).HasVar 0 ∧ ∀ z, (stableRay p ℓ).HasVar z → z = 0 := by
  have hpos : 0 < (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity := by
    rw [show (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity =
      signature.arity ℓ.colour from rfl, arity_of_colourable ℓ.colour_colourable]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- **Every ray of a list of binary stars has the one variable `X`.** -/
theorem oneVariable_ofEnds (l : List (End × End)) : (ofEnds l).OneVariable := by
  intro i r
  obtain ⟨e, -, -, hv⟩ := ray_ofEnds r
  rw [hv]
  exact stableRay_oneVariable _ _

private theorem oneVariable_disjointUnion {X Y : RawConstellation signature} (hX : X.OneVariable)
    (hY : Y.OneVariable) : (X.disjointUnion Y).OneVariable := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hX (r.relabel (RawConstellation.disjointUnion_of_even X Y hk).symm)
  · exact hY (r.relabel (RawConstellation.disjointUnion_of_odd X Y hk).symm)

/-- **Every ray of `P ⊎ K_A ⊎ Q` has the one variable `X`** (vehicles and cut stars do). -/
theorem composite_oneVariable : (P.disjointUnion R).OneVariable := by
  have hR : R.OneVariable := by
    rw [R_eq]
    exact oneVariable_disjointUnion (oneVariable_ofEnds _) (oneVariable_ofEnds _)
  have hP : P.OneVariable := by
    rw [P_eq]
    exact oneVariable_disjointUnion (oneVariable_ofEnds _) (oneVariable_ofEnds _)
  intro i r
  exact oneVariable_disjointUnion hP hR r

theorem R_located : stableLocations.LocatedAt M selectStable R := by
  rw [R_eq]
  refine Locations.LocatedAt.disjointUnion (locatedAt_ofEnds fun e he => by
    simp [ends] at he
    rcases he with he | he | he | he <;> simp [he, M]) (locatedAt_ofEnds fun e he => by
    simp [ends] at he
    rcases he with he | he <;> simp [he, M])

theorem hGM : Apart Gm.sites M := by
  intro ℓ hG hM
  have h₁ := index_of_below (oneRayBasis.interp_below A.dual (1, []) hG)
  rcases hM with rfl | rfl | rfl | rfl <;> simp [StableSite.index] at h₁

theorem composite_support : ∃ N, (P.disjointUnion R).SupportBelow N :=
  RawConstellation.SupportBelow.exists_of_presentationEquiv composite_equiv.symm
    (supportBelow_ofEnds _)

theorem composite_atMostOnePartner : (P.disjointUnion R).AtMostOnePartner selectStable :=
  RawConstellation.AtMostOnePartner.of_presentationEquiv composite_equiv.symm
    (atMostOnePartner_ofEnds ends_l₅_nodup)

/-- **The composite consumes the interface**, `A`'s leaves at `0` and `K_A ⊎ Q`'s sites. -/
theorem composite_consumes : Consumes (P.disjointUnion R) (sitesUnion Am.sites M) := by
  refine Consumes.of_presentationEquiv composite_equiv.symm (consumes_ofEnds fun e he hC => ?_)
  have hidx : e.2.index ≠ 1 := by
    rcases hC with hC | hC
    · rw [index_of_below (oneRayBasis.interp_below A (0, []) hC)]
      decide
    · rcases hC with h | h | h | h <;> rw [h] <;> decide
  rcases mem_ends_l₅ he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hidx | decide

/-! ## The transported-membership condition -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The link `[+s_w(X), +s_{w'}(X)]` lies in `Ω₀(w) ⅋ Ω₀(w')^⊥`** over `oneRayBasis`, for
`w ≠ w'`: connector adequacy transferred from the root (#306). -/
theorem link_mem {w w' : SequentVertex} (hne : w ≠ w') :
    ((oneRayBasis.behaviour 0 w).par (oneRayBasis.behaviour 0 w').neg
      (oneRayBasis.apart hne 0 0)).carrier (linkVehicle w w') := by
  have hB := (oneRayBasis.behaviour 0 w').isBehaviour
  rw [oneRayBasis.sites_eq] at hB
  show parAt linearBase (oneRayBasis.behaviour 0 w).sites (oneRayBasis.behaviour 0 w').sites _
    (negAt linearBase (oneRayBasis.behaviour 0 w').sites _) (linkVehicle w w')
  rw [oneRayBasis.sites_eq, oneRayBasis.sites_eq]
  exact (mem_parAt_link_iff hne hB).mpr
    (oneRayBasis.linkAdequate_of_root (oneRayBasis_adequate 0) hne)

/-- **`[+(k,l)(X), +(k,r)(X)] ∈ ⟦A^⊥⟧ = ⟦X₀ ⅋ X₀^⊥⟧`** at `(k, [])`. -/
theorem link_mem_dual (k : Nat) :
    (oneRayBasis.interp A.dual (k, [])).carrier (linkVehicle (k, [.left]) (k, [.right])) :=
  link_mem (by intro e; simp [child] at e)

/-- **The transport `[−(0,l)(X), −(0,r)(X)]`.** -/
abbrev φ : RawConstellation signature := RawConstellation.ofList [transportStar 2 (leafSite A 0)]

theorem transportStar_eq : transportStar A.leafRoutes.length (leafSite A 0) =
    RawStar.mapRays (flipRay fun _ => True) (linkStar (0, [.left]) (0, [.right])) := by
  show (⟨2, fun i => stableRay false (leafSite A 0 i.val)⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext i
  rcases fin_two i with hi | hi <;>
    simp [hi, leafSite, Formula.leafRoutes, linkStar, binaryStar,
      flipRay_stableRay_of_mem (M := fun _ => True) trivial]

theorem φ_eq_flip : φ = flipAt (fun _ => True) (linkVehicle (0, [.left]) (0, [.right])) := by
  unfold flipAt linkVehicle
  rw [RawConstellation.mapRays_ofList]
  simp only [List.map_cons, List.map_nil]
  rw [← transportStar_eq]
  rfl

/-- **The transport condition holds**: `φ ∈ ⟦A⟧^⊥ = ⟦A^⊥⟧` at `(0, [])`, the flip of a member, as
`oneRayBasis` is flip-closed (#317's `interp_flipClosed`). -/
theorem φ_mem : Am.neg.carrier φ := by
  rw [← oneRayBasis.interp_dual baseUniverse_linearBase A (0, []), φ_eq_flip]
  exact LocatedBasis.interp_flipClosed oneRayBasis_flipClosed A.dual (0, []) _ (link_mem_dual 0)

/-- **`Ex(K_A ⊎ Q) ≃ φ`**, by the multi-leaf transport (`transport_leafPremise`). -/
theorem transport_R :
    (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent φ :=
  transport_leafPremise hMGU A (by decide)

theorem transport_mem : Am.neg.carrier (rayInjectiveExecutionRaw hMGU R selectStable) := by
  obtain ⟨e⟩ := transport_R hMGU
  exact IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ e.symm φ_mem

/-! ## The cut -/

/-- **Membership by the contextual-test argument**: `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦A^⊥⟧` at `(1, [])`, from
`cut_mem_of_transport`, not from the normal form. -/
theorem composite_mem :
    Gm.carrier (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable) :=
  cut_mem_of_transport hMGU hAG P_mem (objective_left' composite_objective)
    (objective_right' composite_objective) composite_oneVariable R_located hGM composite_support
    composite_atMostOnePartner composite_consumes (transport_mem hMGU)

/-! ## The normal form, for comparison -/

/-- The sites of the axiom–cut–axiom triple `φ ⊎ P`. -/
theorem triple_sites : StableTripleSites (site 1 .left) (site 0 .left) (site 0 .right) (site 1 .right) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem φ_eq_triple :
    φ = RawConstellation.ofList
      [stableTripleStar (site 1 .left) (site 0 .left) (site 0 .right) (site 1 .right) 1] := by
  show RawConstellation.ofList [transportStar A.leafRoutes.length (leafSite A 0)] = _
  congr 2
  show (⟨2, fun i => stableRay false (leafSite A 0 i.val)⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext i
  rcases fin_two i with hi | hi <;>
    simp [hi, leafSite, Formula.leafRoutes, stableTripleRay, site]

/-- **`φ ⊎ P` is #312's axiom–cut–axiom triple** `[+(1,l), +(0,l)] + [−(0,l), −(0,r)] +
[+(0,r), +(1,r)]`, up to equivalence of presentations. -/
noncomputable def triple_equiv :
    (φ.disjointUnion P).PresentationEquiv
      (stableTriple (site 1 .left) (site 0 .left) (site 0 .right) (site 1 .right)) := by
  rw [φ_eq_triple]
  exact (RawConstellation.disjointUnion_assoc _ _ _).symm.trans
    ((((RawConstellation.disjointUnion_comm _ _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _)).trans
      ((RawConstellation.ofListAppend _ _).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _))).trans
      (RawConstellation.ofListAppend _ _).symm)

theorem RP_finiteClasses : (R.disjointUnion P).FiniteClasses selectStable := by
  have hloc : stableLocations.LocatedAt (fun _ => True) selectStable (ofEnds l₅) :=
    locatedAt_ofEnds fun _ _ => trivial
  exact RawConstellation.FiniteClasses.of_presentationEquiv
    (composite_equiv.symm.trans (RawConstellation.disjointUnion_comm P R))
    ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (supportBelow_ofEnds _)
      (atMostOnePartner_ofEnds ends_l₅_nodup) hloc.renamingLinked).mpr l₅_acyclic)

/-- **`(K_A ⊎ Q, P)` is a colour-separated linear pair** (#292). -/
theorem RP_linearPair : stableLocations.LinearPair selectStable (fun _ => True) R P where
  opClosed := selectStable_opClosed
  separated := stableLocations_colourSeparated
  objective_left := objective_right' composite_objective
  objective_right := objective_left' composite_objective
  support := let ⟨_, hN⟩ := composite_support
    RawConstellation.SupportBelow.exists_of_presentationEquiv
      (RawConstellation.disjointUnion_comm P R) hN
  linear := RawConstellation.AtMostOnePartner.of_presentationEquiv
    (RawConstellation.disjointUnion_comm P R) composite_atMostOnePartner
  located := Locations.LocatedAt.of_presentationEquiv
    (composite_equiv.symm.trans (RawConstellation.disjointUnion_comm P R))
    (locatedAt_ofEnds fun _ _ => trivial)

/-- **The normal form**: `Ex(P ⊎ K_A ⊎ Q)` is the axiom `[+(1,l)(X), +(1,r)(X)]` at `A^⊥`'s leaves at
`1`, up to equivalence of presentations. By #292's execution invariance for `(K_A ⊎ Q, P)`, the
multi-leaf transport `Ex(K_A ⊎ Q) ≃ φ`, and #312's `stableTriple_execution`. -/
theorem composite_execution :
    (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable).PresentationEquivalent
      (linkVehicle (1, [.left]) (1, [.right])) := by
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (RawConstellation.disjointUnion_comm P R)
  obtain ⟨e₂⟩ := RP_linearPair.execution_presentationEquivalent hMGU RP_finiteClasses
  obtain ⟨eφ⟩ := transport_R hMGU
  obtain ⟨e₃⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (eφ.disjointUnion (RawConstellation.PresentationEquiv.refl P))
  obtain ⟨e₄⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) triple_equiv
  obtain ⟨e₅⟩ := stableTriple_execution triple_sites hMGU
  exact ⟨e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans e₅)))⟩

/-- **The two routes agree**: the normal form lies in `⟦A^⊥⟧` at `(1, [])` directly (`link_mem`),
as the contextual-test argument puts the execution there (`composite_mem`). -/
theorem normalForm_mem : Gm.carrier (linkVehicle (1, [.left]) (1, [.right])) := link_mem_dual 1

/-- **A typed compound cut over the flip-closed `oneRayBasis`, through the contextual-test
argument.** `A = X₀^⊥ ⊗ X₀`: `P = ξ_A ∈ ⟦A⟧ ⅋ ⟦A^⊥⟧` (η-expansion), `Q` the located vehicle of
`⊢ X₀ ⅋ X₀^⊥` at `2`; the multi-leaf transport `Ex(K_A ⊎ Q)` is `φ = [−(0,l), −(0,r)] ∈ ⟦A⟧^⊥`;
`Ex(P ⊎ K_A ⊎ Q) ∈ ⟦A^⊥⟧` at `(1, [])` by `cut_mem_of_transport`; and the execution is the axiom
at `A^⊥`'s leaves, itself a member. -/
theorem typedCompoundCut :
    oneRayBasis.FlipClosed ∧ (Am.par Gm hAG).carrier P ∧
      linkingVehicle ((Derivation.par (Derivation.ax 0)).links [(A.dual, (2, []))]) = Q ∧
      (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent φ ∧ Am.neg.carrier φ ∧
      Gm.carrier (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable) ∧
      (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable).PresentationEquivalent
        (linkVehicle (1, [.left]) (1, [.right])) ∧
      Gm.carrier (linkVehicle (1, [.left]) (1, [.right])) :=
  ⟨oneRayBasis_flipClosed, P_mem, Q_eq_vehicle, transport_R hMGU, φ_mem, composite_mem hMGU,
    composite_execution hMGU, normalForm_mem⟩

end TranscendentalSyntax.MLL.TypedCompoundCutExamples
