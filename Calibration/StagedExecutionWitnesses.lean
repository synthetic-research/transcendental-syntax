import Calibration.AssociativityWithoutSharingCounterexample
import Calibration.LocatedBehavioursExamples
import Calibration.StuckStarCounterexample
import TranscendentalSyntax.StagedExecutionClasses

/-!
# The conditions of staged execution are irredundant: rows 2, 5, 6 and 7

The paper's Proposition `prop:irredundance` says that none of the conditions of staged execution
can be dropped, and its Table `tab:irredundance` gives, for each, a pair `Ψ`, `Ψ′` where that
condition fails, the others hold, and the conclusion fails. `StagedExecution` states the
conditions: (Sep) (`RawConstellation.SeparatedFrom`), (L1) (`RawConstellation.ExposedLinkable`)
and (L2) (`RawConstellation.PartnersSurvive`); `StagedExecutionClasses` states (Rig)
(`RawConstellation.Rigid`) and proves the conclusions: equal sets of entries under (Sep), (L1)
and (L2) (`stagedEntriesAgree_holds`), and an injective expansion on classes under (L1), (L2) and
(Rig) (`stagedExpansionInjective_holds`). This module states the table's rows 2, 5, 6 and 7 as
targets, each with every hypothesis of the general theorem except the one condition, that
condition's failure, and the failure of the conclusion:

- **Row 2, "(Sep), sets"** (`SeparationIrredundant`), over #291's signature with plain constants
  `d` and `e`: `Ψ = [+c, d] + [−c]` and `Ψ′ = [−c, e] + [+c]`. `[]` is an entry of `Ex(Ψ′ ⊎ Ψ)`
  and not of `Ex(Ψ′ ⊎ Ex(Ψ))`.
- **Row 5, "(L1) only"** (`ExposedLinkableIrredundant`), over #290's signature:
  `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]` and `Ψ′ = [−e(b)] + [d]`. `[+e(a)]` is an entry of
  `Ex(Ψ′ ⊎ Ex(Ψ))` and not of `Ex(Ψ′ ⊎ Ψ)`.
- **Row 6, "(L2) only, by instantiation"** (`PartnersSurviveIrredundant`), over #290's
  signature: `Ψ = [−c(X), +e(X)] + [+c(a)]` and `Ψ′ = [−e(b)] + [−e(a)] + [d]`. `[−e(b)]` is an
  entry of `Ex(Ψ′ ⊎ Ex(Ψ))` and not of `Ex(Ψ′ ⊎ Ψ)`.
- **Row 7, "(Rig), counts"** (`RigidIrredundant`), over #291's signature with plain constants `a`
  and `d`: `Ψ = [+b, −b, +e]` and `Ψ′ = [−e, a] + [−e, d]`. The expansion on classes
  (`stagedExpansionClass`) is not injective.

The proofs follow the statements.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under any `hMGU`, on sets of entries (rows 2, 5 and 6)
and on classes up to isomorphism (row 7). Every colour of each signature is selected. The results
are original, not a source's claim (#58 record 7523996610, with the conditions as #58 records
7524947836 and 7525354140 set them).
-/

namespace TranscendentalSyntax.SourceStellar.StagedExecutionWitnesses

/-! ## The fixtures -/

/-! ### Row 2: without (Sep) -/

namespace SepFails

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- The plain constant `d`. -/
def plainD : Term σ := .app (.plain 4) Fin.elim0

/-- The plain constant `e`, not the colour `e`. -/
def plainE : Term σ := .app (.plain 5) Fin.elim0

/-- The rays of `[+c, d]`, by position. -/
def rayCD : Nat → Term σ
  | 0 => ray c true
  | _ => plainD

/-- `[+c, d]`. -/
def starCD : RawStar σ := ⟨2, fun j => rayCD j.val⟩

/-- The rays of `[−c, e]`, by position. -/
def rayCE : Nat → Term σ
  | 0 => ray c false
  | _ => plainE

/-- `[−c, e]`. -/
def starCE : RawStar σ := ⟨2, fun j => rayCE j.val⟩

/-- `Ψ = [+c, d] + [−c]`: its `−c` is dual to a ray of `Ψ` and to a ray of `Ψ′`. -/
def Ψ : RawConstellation σ := RawConstellation.ofList [starCD, starC false]

/-- `Ψ′ = [−c, e] + [+c]`. -/
def Ψ' : RawConstellation σ := RawConstellation.ofList [starCE, starC true]

end SepFails

/-! ### Row 5: without (L1) -/

namespace L1Fails

open LocatedBehavioursExamples

/-- `[+e(b)]`. -/
def starPlusEB : RawStar σ := ⟨1, fun _ => col true 1 .b⟩

/-- `[+e(a)]`, the star of `Ex(Ψ)` whose ray is no longer dual to a ray of `Ψ′`. -/
def starPlusEA : RawStar σ := ⟨1, fun _ => col true 1 .a⟩

/-- `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]`. -/
def Ψ : RawConstellation σ := RawConstellation.ofList [starCE, starCA, starPlusEB]

/-- `Ψ′ = [−e(b)] + [d]`, #290's `R`. -/
abbrev Ψ' : RawConstellation σ := R

end L1Fails

/-! ### Row 6: without (L2) -/

namespace L2Fails

open LocatedBehavioursExamples

/-- `[−e(a)]`. -/
def starMinusEA : RawStar σ := ⟨1, fun _ => col false 1 .a⟩

/-- `Ψ = [−c(X), +e(X)] + [+c(a)]`, #290's `P`. -/
abbrev Ψ : RawConstellation σ := P

/-- `Ψ′ = [−e(b)] + [−e(a)] + [d]`. -/
def Ψ' : RawConstellation σ := RawConstellation.ofList [starEB, starMinusEA, starD]

end L2Fails

/-! ### Row 7: without (Rig) -/

namespace RigFails

open StuckStarCounterexample

/-- The tags of `[+b, −b, +e]`. -/
def listBBE : List Tag := [(b, true), (b, false), (e, true)]

/-- `[+b, −b, +e]`: its `b`-rays link its copies into cycles. -/
abbrev starBBE : RawStar σ := starOf listBBE

/-- The plain constant `a`. -/
def plainA : Term σ := .app (.plain 4) Fin.elim0

/-- The plain constant `d`. -/
def plainD : Term σ := .app (.plain 5) Fin.elim0

/-- The rays of `[−e, a]`, by position. -/
def rayEA : Nat → Term σ
  | 0 => ray e false
  | _ => plainA

/-- `[−e, a]`. -/
def starEA : RawStar σ := ⟨2, fun j => rayEA j.val⟩

/-- The rays of `[−e, d]`, by position. -/
def rayED : Nat → Term σ
  | 0 => ray e false
  | _ => plainD

/-- `[−e, d]`. -/
def starED : RawStar σ := ⟨2, fun j => rayED j.val⟩

/-- `Ψ = [+b, −b, +e]`. -/
def Ψ : RawConstellation σ := RawConstellation.ofList [starBBE]

/-- `Ψ′ = [−e, a] + [−e, d]`. -/
def Ψ' : RawConstellation σ := RawConstellation.ofList [starEA, starED]

end RigFails

/-! ## The targets -/

open StuckStarCounterexample SepFails in
/-- **Row 2 of Table `tab:irredundance`, "(Sep), sets"** (target): for every `hMGU`, with
`Ψ = [+c, d] + [−c]` and `Ψ′ = [−c, e] + [+c]` over #291's signature (`d` and `e` plain), `Ψ` and
`Ψ′` are objective, `S` is closed under `op`, (L1) and (L2) hold and (Sep) fails, and the
conclusion of `stagedEntriesAgree_holds` fails: `[]` is an entry of `Ex(Ψ′ ⊎ Ψ)` and not of
`Ex(Ψ′ ⊎ Ex(Ψ))`. -/
def SeparationIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ ¬ Ψ.SeparatedFrom Ψ' S ∧
      Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S ∧
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S UnorderedAlphaStar.empty ∧
      ¬ rayInjectiveExecutionEntries hMGU
        (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S UnorderedAlphaStar.empty

open LocatedBehavioursExamples L1Fails in
/-- **Row 5 of Table `tab:irredundance`, "(L1) only"** (target): for every `hMGU`, with
`Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]` and `Ψ′ = [−e(b)] + [d]` over #290's signature, `Ψ` and
`Ψ′` are objective, `S` is closed under `op`, (Sep) and (L2) hold and (L1) fails, and the
conclusion of `stagedEntriesAgree_holds` fails: `[+e(a)]` is an entry of `Ex(Ψ′ ⊎ Ex(Ψ))` and not
of `Ex(Ψ′ ⊎ Ψ)`. -/
def ExposedLinkableIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ Ψ.SeparatedFrom Ψ' S ∧
      ¬ Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S ∧
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
        (Quotient.mk _ starPlusEA) ∧
      ¬ rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S (Quotient.mk _ starPlusEA)

open LocatedBehavioursExamples L2Fails in
/-- **Row 6 of Table `tab:irredundance`, "(L2) only, by instantiation"** (target): for every
`hMGU`, with `Ψ = [−c(X), +e(X)] + [+c(a)]` and `Ψ′ = [−e(b)] + [−e(a)] + [d]` over #290's
signature, `Ψ` and `Ψ′` are objective, `S` is closed under `op`, (Sep) and (L1) hold and (L2)
fails, and the conclusion of `stagedEntriesAgree_holds` fails: `[−e(b)]` is an entry of
`Ex(Ψ′ ⊎ Ex(Ψ))` and not of `Ex(Ψ′ ⊎ Ψ)`. -/
def PartnersSurviveIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ Ψ.SeparatedFrom Ψ' S ∧
      Ψ.ExposedLinkable Ψ' S ∧ ¬ Ψ.PartnersSurvive hMGU Ψ' S ∧
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
        (Quotient.mk _ starEB) ∧
      ¬ rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S (Quotient.mk _ starEB)

open StuckStarCounterexample RigFails in
/-- **Row 7 of Table `tab:irredundance`, "(Rig), counts"** (target): for every `hMGU`, with
`Ψ = [+b, −b, +e]` and `Ψ′ = [−e, a] + [−e, d]` over #291's signature (`a` and `d` plain), `Ψ`
and `Ψ′` are objective, `S` is closed under `op`, (Sep), (L1) and (L2) hold and (Rig) fails, and
the conclusion of `stagedExpansionInjective_holds` fails: the expansion on classes is not
injective. -/
def RigidIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ Ψ.SeparatedFrom Ψ' S ∧
      Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S ∧ ¬ Ψ.Rigid hMGU Ψ' S ∧
      ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
        ¬ Function.Injective (stagedExpansionClass hMGU hL1 hL2)

/-! ## General lemmas -/

section General

variable {σ : Signature}

/-- The head of a term, if any. -/
def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual terms have opposite heads.** -/
theorem head_eq_of_dual {A : Bool → Nat → Prop} {h h' : Head σ} {args : Fin h.arity → Term σ}
    {args' : Fin h'.arity → Term σ} (hd : Dual A (.app h args) (.app h' args')) :
    h = h'.opposite := by
  obtain ⟨-, -, θ, hθ⟩ := hd
  have hh := congrArg headOf hθ
  change some h = some h'.opposite at hh
  exact Option.some.inj hh

/-- **Renaming the left side keeps duality** (`dual_rename_iff`). -/
theorem dual_left_of_rename {A : Bool → Nat → Prop} {x x' : Term σ} (ρ : VariablePermutation)
    (h : Term.rename ρ.forward x = x') (y : Term σ) : Dual A x y ↔ Dual A x' y := by
  have e := dual_rename_iff A x y ρ VariablePermutation.identity
  rw [h, show VariablePermutation.identity.forward = id from rfl, Term.rename_id] at e
  exact e.symm

/-- **Renaming the right side keeps duality** (`dual_rename_iff`). -/
theorem dual_right_of_rename {A : Bool → Nat → Prop} {x x' : Term σ} (ρ : VariablePermutation)
    (h : Term.rename ρ.forward x = x') (y : Term σ) : Dual A y x ↔ Dual A y x' := by
  have e := dual_rename_iff A y x VariablePermutation.identity ρ
  rw [h, show VariablePermutation.identity.forward = id from rfl, Term.rename_id] at e
  exact e.symm

/-- An element of `Fin 2` is `0` or `1`. -/
theorem fin_two (w : Fin 2) : w = 0 ∨ w = 1 := by
  obtain ⟨k, hk⟩ := w
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **A ray at a known star is one of its rays, at its position.** -/
theorem ray_of_found {Φ : RawConstellation σ} {i : Nat} {s : RawStar σ} (hs : Φ i = some s)
    (r : IndexedRay Φ i) : ∃ h : r.index.val < s.1, r.value = s.2 ⟨r.index.val, h⟩ := by
  have hc : r.count = s.1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have h : r.index.val < s.1 := hc ▸ r.index.isLt
  exact ⟨h, IndexedRay.value_eq_of_position r ⟨s.1, s.2, hs, ⟨r.index.val, h⟩⟩ rfl⟩

/-- The ray of the star at an occurrence, at a position. -/
def rayAtOccurrence {Φ : RawConstellation σ} (o : Φ.Occurrence) (k : Fin (Φ.starAt o).1) :
    IndexedRay Φ o.val :=
  ⟨(Φ.starAt o).1, (Φ.starAt o).2, (Option.some_get o.property).symm, k⟩

/-- **A ray of a union is a ray of one of its two sides**, at half its index: of the first at an
even index, of the second at an odd one. -/
theorem ray_disjointUnion {Φ₁ Φ₂ : RawConstellation σ} {k : Nat}
    (r : IndexedRay (Φ₁.disjointUnion Φ₂) k) :
    (k % 2 = 0 ∧ ∃ r₁ : IndexedRay Φ₁ (k / 2), r₁.index.val = r.index.val ∧ r₁.value = r.value) ∨
      (k % 2 = 1 ∧
        ∃ r₂ : IndexedRay Φ₂ (k / 2), r₂.index.val = r.index.val ∧ r₂.value = r.value) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact .inl ⟨h, r.relabel (RawConstellation.disjointUnion_of_even Φ₁ Φ₂ h).symm, rfl, rfl⟩
  · exact .inr ⟨h, r.relabel (RawConstellation.disjointUnion_of_odd Φ₁ Φ₂ h).symm, rfl, rfl⟩

section Diagrams

variable {Φ : RawConstellation σ} {A : Bool → Nat → Prop} (δ : PresentedDiagram Φ A)

/-- **The other end of an edge at a port is a ray dual to the port's**, in either order
(`StuckStarCounterexample.other_end`, for any selection). The two ends may be at one vertex. -/
theorem other_end_of_used {v : Fin δ.presentation.graph.vertexCount}
    (r : IndexedRay Φ (δ.presentation.map.vertex v)) {f : Fin δ.presentation.graph.edgeCount}
    (hf : PortUsedBy (presentedDiagramOver δ) ⟨v, r.index.val⟩ f) :
    ∃ (w : Fin δ.presentation.graph.vertexCount) (s : IndexedRay Φ (δ.presentation.map.vertex w)),
      PortUsedBy (presentedDiagramOver δ) ⟨w, s.index.val⟩ f ∧
        (Dual A r.value s.value ∨ Dual A s.value r.value) := by
  rcases hf with he | he
  · have hv : δ.presentation.graph.source f = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge f).left.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge f).left.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge f).left.castOcc (δ.presentation.map.preservesSource f)) hk.symm
    refine ⟨δ.presentation.graph.target f,
      (δ.presentation.map.edge f).right.castOcc (δ.presentation.map.preservesTarget f),
      .inr rfl, ?_⟩
    rw [hval]
    exact .inl (δ.presentation.map.edge f).dual
  · have hv : δ.presentation.graph.target f = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge f).right.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge f).right.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge f).right.castOcc (δ.presentation.map.preservesTarget f)) hk.symm
    refine ⟨δ.presentation.graph.source f,
      (δ.presentation.map.edge f).left.castOcc (δ.presentation.map.preservesSource f),
      .inl rfl, ?_⟩
    rw [hval]
    exact .inr (δ.presentation.map.edge f).dual

/-- **A port whose ray is dual to no ray, in either order, is used by no edge.** -/
theorem not_incident_of_unlinkable {v : Fin δ.presentation.graph.vertexCount}
    (r : IndexedRay Φ (δ.presentation.map.vertex v))
    (hr : ∀ {j : Nat} (s : IndexedRay Φ j), ¬ Dual A r.value s.value ∧ ¬ Dual A s.value r.value) :
    ¬ PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩ := fun ⟨_, hf⟩ => by
  obtain ⟨_, s, -, hd⟩ := other_end_of_used δ r hf
  exact hd.elim (hr s).1 (hr s).2

/-- **A diagram has a free port** when each star either is *good*, with a ray dual to no ray, or
has a ray all of whose partners are at good stars: a vertex at a good star has a free port, and
otherwise the ray of the vertex is free or linked to a good star. -/
theorem exists_freePort (Good : Nat → Prop)
    (hgood : ∀ i, (Φ i).isSome → Good i → ∃ r : IndexedRay Φ i,
      ∀ {j : Nat} (s : IndexedRay Φ j), ¬ Dual A r.value s.value ∧ ¬ Dual A s.value r.value)
    (hbad : ∀ i, (Φ i).isSome → ¬ Good i → ∃ r : IndexedRay Φ i,
      ∀ {j : Nat} (s : IndexedRay Φ j), (Dual A r.value s.value ∨ Dual A s.value r.value) → Good j) :
    ∃ p, FreePort (presentedDiagramOver δ) p := by
  classical
  have free_of_good : ∀ w : Fin δ.presentation.graph.vertexCount,
      Good (δ.presentation.map.vertex w) → ∃ p, FreePort (presentedDiagramOver δ) p := by
    intro w hw
    obtain ⟨r, hr⟩ := hgood _ (δ.presentation.map.vertexDefined w) hw
    exact ⟨⟨w, r.index.val⟩, portAvailable_of_ray (presentedDiagramOver δ) _ r rfl,
      not_incident_of_unlinkable δ r hr⟩
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  by_cases hg : Good (δ.presentation.map.vertex v₀)
  · exact free_of_good v₀ hg
  · obtain ⟨r, hr⟩ := hbad _ (δ.presentation.map.vertexDefined v₀) hg
    by_cases hinc : PortIncident (presentedDiagramOver δ) ⟨v₀, r.index.val⟩
    · obtain ⟨f, hf⟩ := hinc
      obtain ⟨w, s, -, hd⟩ := other_end_of_used δ r hf
      exact free_of_good w (hr s hd)
    · exact ⟨⟨v₀, r.index.val⟩, portAvailable_of_ray (presentedDiagramOver δ) _ r rfl, hinc⟩

/-- **A port whose rays are dual to no ray, in either order, cannot be linked.** -/
theorem not_linkable_of_unlinkable (p : RayPort δ.presentation.graph)
    (h : ∀ r : IndexedRay Φ (δ.presentation.map.vertex p.vertex), r.index.val = p.position →
      ∀ {j : Nat} (s : IndexedRay Φ j), ¬ Dual A r.value s.value ∧ ¬ Dual A s.value r.value) :
    ¬ (presentedDiagramOver δ).Linkable p := by
  rintro ⟨out, e, hv, hk⟩
  cases out
  · exact (h (e.right.castOcc hv) hk e.left).2 e.dual
  · exact (h (e.left.castOcc hv) hk e.right).1 e.dual

end Diagrams

section Edge

variable {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **The diagram of one link**: the link's two stars, at the vertices `0` and `1`, joined by the
link. -/
def edgePresented (e : DependencyEdge Φ A) : PresentedDiagram Φ A where
  presentation :=
    { graph := ⟨2, 1, fun _ => 0, fun _ => 1⟩
      map :=
        { vertex := fun v => if v.val = 0 then e.source else e.target
          vertexDefined := fun v => by
            rcases fin_two v with rfl | rfl
            · show (Φ e.source).isSome
              rw [e.left.found]
              rfl
            · show (Φ e.target).isSome
              rw [e.right.found]
              rfl
          edge := fun _ => e
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨Nat.zero_lt_two, fun u v => by
    rcases fin_two u with rfl | rfl <;> rcases fin_two v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayLinksSimple := by
    refine ⟨fun f h => ?_, fun f g hne => ?_⟩
    · have hv := congrArg (fun p => p.vertex.val) h
      change (0 : Nat) = 1 at hv
      exact absurd hv (by decide)
    · have hf := f.isLt
      have hg := g.isLt
      change f.val < 1 at hf
      change g.val < 1 at hg
      exact absurd (Fin.ext (by omega)) hne

/-- **It is ray-injective**: it has one edge. -/
theorem edgePresented_rayInjective (e : DependencyEdge Φ A) :
    DiagramRayInjective (presentedDiagramOver (edgePresented e)) :=
  fun _ f g _ _ => Fin.ext (by
    have hf := f.isLt
    have hg := g.isLt
    change f.val < 1 at hf
    change g.val < 1 at hg
    omega)

end Edge

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **A presentation of a class on its representative on the raw constellation**
(`RayInjectiveCorrectSaturatedDiagram.onRaw`), with a chosen principal solution. -/
noncomputable def onRawPresentation (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :
    d.Presentation where
  diagram := presentedDiagramOver d.onRaw
  represents := d.onRaw_class
  solution := Classical.choice ((presentedDiagramOver d.onRaw).principalProblemSolution_exists_of_singleMGU
    d.onRaw_correct (hMGU _))

/-- **A class with a free port has an entry with a ray**: the entry's rays are the outputs at
the free ports. -/
theorem size_pos_of_freePort {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A}
    (P : d.Presentation) {p : RayPort P.diagram.graph} (hp : FreePort P.diagram p) :
    0 < (rayInjectiveExecution hMGU d).size := by
  rw [rayInjectiveExecution_eq hMGU P]
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (P.diagram.freePortOrder.backward ⟨p, hp⟩).isLt

/-- **When every diagram has a free port, every entry has a ray.** -/
theorem size_pos_of_exists_freePort
    (h : ∀ δ : PresentedDiagram Φ A, ∃ p, FreePort (presentedDiagramOver δ) p)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :
    0 < (rayInjectiveExecution hMGU d).size :=
  let ⟨_, hp⟩ := h d.onRaw
  size_pos_of_freePort hMGU (onRawPresentation hMGU d) hp

/-- **A ray of an entry is, renamed, a plain instance of a ray of `Φ` dual to no ray of `Φ`**
(t1l's note: an output is an instance of its free template, and a template that a link of `Φ`
could use is never free): the output at a free port of a presentation on `Φ`, whose ray there
cannot be linked, by saturation. -/
theorem template_of_entry (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
    {a : RawStar σ} (ha : rayInjectiveExecution hMGU d = Quotient.mk _ a) (k : Fin a.1) :
    ∃ (i : Nat) (t : IndexedRay Φ i) (ρ : VariablePermutation) (μ : Nat → Term σ),
      (∀ x, PlainTerm (μ x)) ∧ Term.rename ρ.forward (a.2 k) = Term.subst μ t.value ∧
        ∀ {j : Nat} (s : IndexedRay Φ j), ¬ Dual A t.value s.value := by
  let P := onRawPresentation hMGU d
  have hq : (Quotient.mk _ a : UnorderedAlphaStar σ) = P.outputStar :=
    ha.symm.trans (rayInjectiveExecution_eq hMGU P)
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  let p := P.diagram.freePortOrder.forward (π.forward k)
  obtain ⟨r, hr, μ, hμ, hout⟩ := P.output_toSource p
  refine ⟨_, r, ρ, μ, hμ, (hρ k).trans hout, fun s hd => ?_⟩
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated
  refine hsat ⟨p.val.vertex, r.index.val⟩ ?_ ⟨true, ⟨_, _, r, s, hd⟩, rfl, rfl⟩
  rw [hr]
  exact p.property.2

/-- **A ray of `Ex(Φ)` is, renamed, a plain instance of a ray of `Φ` dual to no ray of `Φ`**
(`template_of_entry`). -/
theorem execution_ray_template {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Φ A) j) :
    ∃ (i : Nat) (t : IndexedRay Φ i) (ρ : VariablePermutation) (μ : Nat → Term σ),
      (∀ x, PlainTerm (μ x)) ∧ Term.rename ρ.forward r.value = Term.subst μ t.value ∧
        ∀ {k : Nat} (s : IndexedRay Φ k), ¬ Dual A t.value s.value := by
  let o : (rayInjectiveExecutionRaw hMGU Φ A).Occurrence := ⟨j, by rw [r.found]; rfl⟩
  have hstar : (rayInjectiveExecutionRaw hMGU Φ A).starAt o = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  have ha : rayInjectiveExecution hMGU ((rayInjectiveExecutionRaw_occurrences hMGU).forward o) =
      Quotient.mk _ ⟨r.count, r.star⟩ := by
    rw [← hstar]
    exact (rayInjectiveExecutionRaw_starAt hMGU o).symm
  exact template_of_entry hMGU _ ha r.index

/-- **The star of `Ex(Φ)` at a class is its entry**: each ray of the entry is, up to renaming, a
ray of `Ex(Φ)` at the class's occurrence. -/
theorem execution_ray_of_entry (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
    {a : RawStar σ} (ha : rayInjectiveExecution hMGU d = Quotient.mk _ a) (k : Fin a.1) :
    ∃ (r : IndexedRay (rayInjectiveExecutionRaw hMGU Φ A)
        ((rayInjectiveExecutionRaw_occurrences hMGU).backward d).val) (ρ : VariablePermutation),
      Term.rename ρ.forward r.value = a.2 k := by
  let o := (rayInjectiveExecutionRaw_occurrences hMGU).backward d
  have hq : (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φ A).starAt o) : UnorderedAlphaStar σ) =
      Quotient.mk _ a := by
    rw [rayInjectiveExecutionRaw_starAt, (rayInjectiveExecutionRaw_occurrences hMGU).rightInv]
    exact ha
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  exact ⟨rayAtOccurrence o (π.backward k), ρ, (hρ _).trans (congrArg a.2 (π.rightInv k))⟩

/-- **Each ray of `Ex(Φ)` at a class's occurrence is, renamed, a ray of the class's entry.** -/
theorem execution_ray_of_class (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
    {a : RawStar σ} (ha : rayInjectiveExecution hMGU d = Quotient.mk _ a)
    (r : IndexedRay (rayInjectiveExecutionRaw hMGU Φ A)
      ((rayInjectiveExecutionRaw_occurrences hMGU).backward d).val) :
    ∃ (ρ : VariablePermutation) (k : Fin a.1), Term.rename ρ.forward r.value = a.2 k := by
  let o := (rayInjectiveExecutionRaw_occurrences hMGU).backward d
  have hq : (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φ A).starAt o) : UnorderedAlphaStar σ) =
      Quotient.mk _ a := by
    rw [rayInjectiveExecutionRaw_starAt, (rayInjectiveExecutionRaw_occurrences hMGU).rightInv]
    exact ha
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  obtain ⟨h, hv⟩ := ray_of_found (Option.some_get o.property).symm r
  exact ⟨ρ, π.forward ⟨r.index.val, h⟩, by rw [hv]; exact hρ _⟩

/-- **(L1) holds when every ray of `Ex(Ψ)` is dual to a ray of `Ψ′`**: the output at a free port
of a presentation of a class is, renamed, a ray of `Ex(Ψ)` at the class's occurrence, and `Dual`
is invariant under renaming (`dual_rename_iff`). -/
theorem exposedLinkable_of_execution {Ψ Ψ' : RawConstellation σ}
    (h : ∀ {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Ψ A) j),
      ∃ (k : Nat) (t : IndexedRay Ψ' k), Dual A r.value t.value) :
    Ψ.ExposedLinkable Ψ' A := by
  intro d P p _ _ _
  let o := (rayInjectiveExecutionRaw_occurrences hMGU).backward d
  have hq : (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Ψ A).starAt o) : UnorderedAlphaStar σ) =
      P.outputStar := by
    rw [rayInjectiveExecutionRaw_starAt, (rayInjectiveExecutionRaw_occurrences hMGU).rightInv]
    exact rayInjectiveExecution_eq hMGU P
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  let i := π.backward (P.diagram.freePortOrder.backward p)
  obtain ⟨k, t, ht⟩ := h (rayAtOccurrence o i)
  refine ⟨k, t, ?_⟩
  have hp : P.diagram.freePortOrder.forward (π.forward i) = p :=
    (congrArg (fun x => P.diagram.freePortOrder.forward x) (π.rightInv _)).trans
      (P.diagram.freePortOrder.rightInv p)
  have hv : Term.rename ρ.forward (rayAtOccurrence o i).value =
      (P.output p).toSource (ScopeCode.forFin _) :=
    (hρ i).trans (congrArg (fun q => (P.output q).toSource (ScopeCode.forFin _)) hp)
  have h' := (dual_rename_iff A _ t.value ρ VariablePermutation.identity).mpr ht
  rwa [show VariablePermutation.identity.forward = id from rfl, Term.rename_id, hv] at h'

/-- **The one-vertex class on a star none of whose rays is dual to a ray**, in either order: with
nothing to link to, the one-vertex diagram is saturated (`rayInjectiveSaturated_of_not_linkable`),
whatever links the constellation has elsewhere. -/
noncomputable def singleClass {R : RawConstellation σ} (o : R.Occurrence)
    (h : ∀ (r : IndexedRay R o.val) {j : Nat} (s : IndexedRay R j),
      ¬ Dual A r.value s.value ∧ ¬ Dual A s.value r.value) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A :=
  ⟨⟨sourceDiagramOf (DiagramOver.single A o), DiagramOver.single_rayInjective o⟩,
    rayInjectiveSaturated_of_not_linkable _ _ fun _ _ ⟨out, e, he, _⟩ => by
      cases out
      · exact (h (e.right.castOcc he) e.left).2 e.dual
      · exact (h (e.left.castOcc he) e.right).1 e.dual,
    DiagramOver.single_correct o⟩

/-- **Its entry is the star.** -/
theorem singleClass_entry {R : RawConstellation σ} (o : R.Occurrence)
    (h : ∀ (r : IndexedRay R o.val) {j : Nat} (s : IndexedRay R j),
      ¬ Dual A r.value s.value ∧ ¬ Dual A s.value r.value) :
    rayInjectiveExecution hMGU (singleClass o h) = Quotient.mk _ (R.starAt o) :=
  rayInjectiveExecution_of_single hMGU rfl

end Classes

end General

/-! ## Row 2: without (Sep) -/

namespace SepFails

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- A plain constant is dual to nothing: it has no colour. -/
theorem plain_not_dual (n : Nat) (t : Term σ) :
    ¬ Dual S (.app (.plain n) Fin.elim0) t ∧ ¬ Dual S t (.app (.plain n) Fin.elim0) :=
  ⟨fun h => by obtain ⟨i, -⟩ := h.1; exact Fin.elim0 i,
    fun h => by obtain ⟨i, -⟩ := h.2.1; exact Fin.elim0 i⟩

/-- The rays of `[+c]` and `[−c]`. -/
theorem starC_ray (q : Bool) (i : Fin (starC q).1) : (starC q).2 i = ray c q := by
  obtain ⟨k, hk⟩ := i
  have hk' : k = 0 := by
    change k < 1 at hk
    omega
  subst hk'
  rfl

/-- **The rays of `Ψ`**: `+c` and `d` at `[+c, d]`, `−c` at `[−c]`. -/
theorem Ψ_ray_cases {i : Nat} (r : IndexedRay Ψ i) :
    (i = 0 ∧ r.value = ray c true) ∨ (i = 0 ∧ r.value = plainD) ∨
      (i = 1 ∧ r.value = ray c false) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ 0 = some starCD) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h0 | h1
    · exact .inl ⟨rfl, hv.trans (by show rayCD r.index.val = _; rw [h0]; rfl)⟩
    · exact .inr (.inl ⟨rfl, hv.trans (by show rayCD r.index.val = _; rw [h1]; rfl)⟩)
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ 1 = some (starC false)) r
    exact .inr (.inr ⟨rfl, hv.trans (starC_ray false _)⟩)
  · have hf := r.found
    rw [show Ψ i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- **The rays of `Ψ′`**: `−c` and `e` at `[−c, e]`, `+c` at `[+c]`. -/
theorem Ψ'_ray_cases {i : Nat} (r : IndexedRay Ψ' i) :
    (i = 0 ∧ r.value = ray c false) ∨ (i = 0 ∧ r.value = plainE) ∨
      (i = 1 ∧ r.value = ray c true) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ' 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h0 | h1
    · exact .inl ⟨rfl, hv.trans (by show rayCE r.index.val = _; rw [h0]; rfl)⟩
    · exact .inr (.inl ⟨rfl, hv.trans (by show rayCE r.index.val = _; rw [h1]; rfl)⟩)
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ' 1 = some (starC true)) r
    exact .inr (.inr ⟨rfl, hv.trans (starC_ray true _)⟩)
  · have hf := r.found
    rw [show Ψ' i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- `−c` in `Ψ`. -/
def minusC : IndexedRay Ψ 1 := rayAt (rfl : Ψ 1 = some (starOf [(c, false)])) ⟨0, by decide⟩

/-- `+c` in `Ψ`. -/
def plusC : IndexedRay Ψ 0 := ⟨2, starCD.2, rfl, ⟨0, by decide⟩⟩

/-- `+c` in `Ψ′`. -/
def plusC' : IndexedRay Ψ' 1 := rayAt (rfl : Ψ' 1 = some (starOf [(c, true)])) ⟨0, by decide⟩

/-- `−c` in `Ψ′`. -/
def minusC' : IndexedRay Ψ' 0 := ⟨2, starCE.2, rfl, ⟨0, by decide⟩⟩

/-- **(Sep) fails**: `Ψ`'s `−c` is dual to `Ψ`'s `+c` and to `Ψ′`'s. -/
theorem not_separatedFrom : ¬ Ψ.SeparatedFrom Ψ' S := fun h =>
  h minusC plusC plusC' (dual_ray_iff.mpr ⟨rfl, rfl⟩) (dual_ray_iff.mpr ⟨rfl, rfl⟩)

/-- **(L1) holds**: no ray of `Ψ` has a variable, so each exposed value is its template
(`RawConstellation.instancesKeepLinks_of_ground`). -/
theorem exposedLinkable : Ψ.ExposedLinkable Ψ' S :=
  RawConstellation.InstancesKeepLinks.exposedLinkable
    (RawConstellation.instancesKeepLinks_of_ground fun r => by
      rcases Ψ_ray_cases r with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] <;>
        exact fun i => Fin.elim0 i)

/-- **(L2) holds**, vacuously: `Ψ′`'s `±c` have partners in `Ψ′`, and its `e` has none in `Ψ`. -/
theorem partnersSurvive (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    Ψ.PartnersSurvive hMGU Ψ' S := by
  intro _ s hs₁ hs₂
  exfalso
  rcases Ψ'_ray_cases s with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
  · exact hs₁ plusC' (by rw [hv]; exact dual_ray_iff.mpr ⟨rfl, rfl⟩)
  · obtain ⟨_, r, hd⟩ := hs₂
    rw [hv] at hd
    exact (plain_not_dual 5 r.value).1 hd
  · exact hs₁ minusC' (by rw [hv]; exact dual_ray_iff.mpr ⟨rfl, rfl⟩)

/-- **`[]` is an entry of `Ex(Ψ′ ⊎ Ψ)`**: `Ψ′`'s `[+c]` linked to `Ψ`'s `[−c]` is a class with no
free port (`AssociativityWithoutSharingCounterexample.pairClass`). -/
theorem union_entry_empty (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S UnorderedAlphaStar.empty :=
  ⟨pairClass (Ψ := Ψ'.disjointUnion Ψ) (a := 2) (b := 3) rfl rfl, pairClass_entry rfl rfl hMGU⟩

/-- **A ray of `Ψ` dual to no ray of `Ψ` is `d`.** -/
theorem Ψ_unlinkable {i : Nat} (t : IndexedRay Ψ i)
    (ht : ∀ {k : Nat} (s : IndexedRay Ψ k), ¬ Dual S t.value s.value) : t.value = plainD := by
  rcases Ψ_ray_cases t with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
  · exact absurd (by rw [hv]; exact dual_ray_iff.mpr ⟨rfl, rfl⟩) (ht minusC)
  · exact hv
  · exact absurd (by rw [hv]; exact dual_ray_iff.mpr ⟨rfl, rfl⟩) (ht plusC)

/-- **Every diagram over `Ψ` has a free port**: `[+c, d]`'s `d` is dual to nothing, and `[−c]`'s
`−c` is dual only to `[+c, d]`'s `+c`. -/
theorem Ψ_freePort (δ : PresentedDiagram Ψ S) : ∃ p, FreePort (presentedDiagramOver δ) p := by
  refine exists_freePort δ (fun i => i = 0) (fun i _ hi => ?_) (fun i hi hne => ?_)
  · subst hi
    exact ⟨⟨2, starCD.2, rfl, ⟨1, by decide⟩⟩, fun s => plain_not_dual 4 s.value⟩
  · have hi1 : i = 1 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h | h | h
      · exact absurd h hne
      · exact h
      · rw [show Ψ i = none from List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
    subst hi1
    refine ⟨minusC, fun s hd => ?_⟩
    have hs : s.value = ray c true := eq_of_dual (k := c) (p := false) hd
    rcases Ψ_ray_cases s with ⟨h, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
    · exact h
    · rw [hs] at hv
      cases hv
    · exact absurd (ray_injective (hs.symm.trans hv)).2 (by decide)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **No ray of `Ex(Ψ)` has a colour**: each is an instance of a ray of `Ψ` dual to no ray of
`Ψ` (`execution_ray_template`), that is of `d`. By hand, `Ex(Ψ) = [d]`. -/
theorem execution_ray_uncoloured {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Ψ S) j) :
    ¬ HasSelectedColour S r.value := by
  intro h
  obtain ⟨_, t, ρ, μ, -, heq, ht⟩ := execution_ray_template hMGU r
  have h' := HasSelectedColour.rename ρ.forward h
  rw [heq, Ψ_unlinkable t ht, Term.subst_of_ground (t := plainD) (fun i => Fin.elim0 i)] at h'
  obtain ⟨i, -⟩ := h'
  exact Fin.elim0 i

/-- **Every star of `Ex(Ψ)` has a ray**, as every class of `Ψ` has a free port. -/
theorem execution_size_pos (o : (rayInjectiveExecutionRaw hMGU Ψ S).Occurrence) :
    0 < ((rayInjectiveExecutionRaw hMGU Ψ S).starAt o).1 := by
  have h := size_pos_of_exists_freePort hMGU Ψ_freePort
    ((rayInjectiveExecutionRaw_occurrences hMGU).forward o)
  rw [← rayInjectiveExecutionRaw_starAt hMGU o] at h
  exact h

/-- **Every diagram over `Ψ′ ⊎ Ex(Ψ)` has a free port**: `[−c, e]`'s `e` and every ray of `Ex(Ψ)`
are dual to nothing, and `[+c]`'s `+c` is dual only to `[−c, e]`'s `−c`. -/
theorem staged_freePort
    (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S) :
    ∃ p, FreePort (presentedDiagramOver δ) p := by
  refine exists_freePort δ (fun i => i ≠ 2) (fun i hi hne => ?_) (fun i hi hg => ?_)
  · rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · have hi0 : i = 0 := by
        rcases (by omega : i = 0 ∨ i = 2 ∨ 4 ≤ i) with h | h | h
        · exact h
        · exact absurd h hne
        · rw [RawConstellation.disjointUnion_of_even _ _ he,
            show Ψ' (i / 2) = none from List.getElem?_eq_none (by simp; omega)] at hi
          cases hi
      subst hi0
      exact ⟨⟨2, starCE.2, rfl, ⟨1, by decide⟩⟩, fun s => plain_not_dual 5 s.value⟩
    · rw [RawConstellation.disjointUnion_of_odd _ _ ho] at hi
      let o : (rayInjectiveExecutionRaw hMGU Ψ S).Occurrence := ⟨i / 2, hi⟩
      refine ⟨(rayAtOccurrence o ⟨0, execution_size_pos hMGU o⟩).relabel
        (RawConstellation.disjointUnion_of_odd _ _ ho), fun s => ⟨fun hd => ?_, fun hd => ?_⟩⟩
      · exact execution_ray_uncoloured hMGU (rayAtOccurrence o ⟨0, execution_size_pos hMGU o⟩) hd.1
      · exact execution_ray_uncoloured hMGU (rayAtOccurrence o ⟨0, execution_size_pos hMGU o⟩)
          hd.2.1
  · have hi2 : i = 2 := Classical.byContradiction hg
    subst hi2
    refine ⟨rayAt (rfl : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) 2 =
      some (starOf [(c, true)])) ⟨0, by decide⟩, fun {j} s hd => fun hj => ?_⟩
    subst hj
    obtain ⟨_, hv⟩ := ray_of_found (rfl : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) 2 =
      some (starC true)) s
    rw [hv, starC_ray] at hd
    rcases hd with hd | hd <;>
      exact absurd (dual_ray_iff.mp (show Dual S (ray c true) (ray c true) from hd)).2 (by decide)

/-- **`[]` is not an entry of `Ex(Ψ′ ⊎ Ex(Ψ))`**: every class over `Ψ′ ⊎ Ex(Ψ)` has a free port,
so its entry has a ray. By hand, the entries are `[d]` and `[e]`. -/
theorem not_staged_entry_empty :
    ¬ rayInjectiveExecutionEntries hMGU
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S UnorderedAlphaStar.empty := by
  rintro ⟨d, hd⟩
  have h := size_pos_of_exists_freePort hMGU (staged_freePort hMGU) d
  rw [hd] at h
  exact Nat.lt_irrefl 0 h

end SepFails

open StuckStarCounterexample SepFails in
/-- **Row 2 of Table `tab:irredundance` holds**: without (Sep), `[]` is an entry of the union and
not of the staged side. -/
theorem separationIrredundant_holds : SeparationIrredundant := fun hMGU =>
  ⟨AssociativityWithoutSharingCounterexample.objective Ψ,
    AssociativityWithoutSharingCounterexample.objective Ψ', fun _ _ _ => trivial,
    not_separatedFrom, exposedLinkable, partnersSurvive hMGU, union_entry_empty hMGU,
    not_staged_entry_empty hMGU⟩

/-! ## Rays over the signature of PR 290 -/

namespace LocatedRays

open LocatedBehavioursExamples

/-- The arguments of coloured rays are plain. -/
theorem plainTerm_arg (t : Arg) : PlainTerm t.term := by
  cases t
  · exact .var 0
  · exact PlainTerm.app (σ := σ) 2 Fin.elim0 fun i => Fin.elim0 i
  · exact PlainTerm.app (σ := σ) 3 Fin.elim0 fun i => Fin.elim0 i

/-- `±k(t)` is objective: a colour applied to a plain argument. -/
theorem objectiveRay_col (p : Bool) (f : Fin 2) (t : Arg) : ObjectiveRay (col p f t) :=
  .inr ⟨p, f.val, f.isLt, fun _ => t.term, rfl, fun _ => plainTerm_arg t⟩

/-- `d` is objective: it is plain. -/
theorem objectiveRay_dRay : ObjectiveRay dRay :=
  .inl (PlainTerm.app (σ := σ) 4 Fin.elim0 fun i => Fin.elim0 i)

/-- The argument of a coloured ray (PR 290's private `argOf`). -/
def argOf : Term σ → Term σ
  | .app (.colour _ f hf) args =>
      args ⟨0, by
        have hf' : f < 2 := hf
        show 0 < (if f < 2 then 1 else 0)
        split <;> omega⟩
  | t => t

/-- **A renamed `±k(t)`, for a constant `t`, that is an instance of `±k′(u)` has its polarity and
colour, and `u` is `X` or `t`.** -/
theorem eq_of_rename_eq_subst {ρ : Nat → Nat} {p q : Bool} {f g : Fin 2} {t u : Arg}
    {μ : Nat → Term σ} (h : Term.rename ρ (col p f t) = Term.subst μ (col q g u))
    (ht : t ≠ .var) : p = q ∧ f = g ∧ (u = .var ∨ u = t) := by
  have hh := congrArg headOf h
  change some (Head.colour p f.val f.isLt) = some (Head.colour q g.val g.isLt) at hh
  injection hh with hh
  injection hh with hp hf
  refine ⟨hp, Fin.ext hf, ?_⟩
  have ha := congrArg headOf (congrArg argOf h)
  cases t <;> cases u
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | exact absurd rfl ht
    | (exfalso
       change some (Head.plain _) = some (Head.plain _) at ha
       injection ha with ha
       injection ha with ha
       omega)

/-- **A coloured ray is not an instance of `d`.** -/
theorem rename_col_ne_subst_dRay {ρ : Nat → Nat} {p : Bool} {f : Fin 2} {t : Arg}
    {μ : Nat → Term σ} : Term.rename ρ (col p f t) ≠ Term.subst μ dRay := fun h => by
  have hh := congrArg headOf h
  change some (Head.colour p f.val f.isLt) = some (Head.plain 4) at hh
  injection hh with hh
  cases hh

/-- **Two rays positive in one colour are not dual.** -/
theorem not_dual_pos_pos {f : Fin 2} {args args' : Fin (σ.arity f.val) → Term σ} :
    ¬ Dual S (.app (.colour true f.val f.isLt) args) (.app (.colour true f.val f.isLt) args') :=
  fun hd => by
    have h := head_eq_of_dual hd
    injection h with hp
    exact absurd hp (by decide)

end LocatedRays

/-! ## Row 5: without (L1) -/

namespace L1Fails

open LocatedBehavioursExamples LocatedRays

/-- **The rays of `Ψ`**: `−c(X)` and `+e(X)` at `[−c(X), +e(X)]`, `+c(a)` and `+e(b)`. -/
theorem Ψ_ray_cases {i : Nat} (r : IndexedRay Ψ i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = col false 0 .var) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = col true 1 .var) ∨
      (i = 1 ∧ r.value = col true 0 .a) ∨ (i = 2 ∧ r.value = col true 1 .b) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h0 | h1
    · exact .inl ⟨rfl, h0, hv.trans (by show rayCE r.index.val = _; rw [h0]; rfl)⟩
    · exact .inr (.inl ⟨rfl, h1, hv.trans (by show rayCE r.index.val = _; rw [h1]; rfl)⟩)
  · exact .inr (.inr (.inl ⟨rfl, (ray_of_found (rfl : Ψ 1 = some starCA) r).2⟩))
  · exact .inr (.inr (.inr ⟨rfl, (ray_of_found (rfl : Ψ 2 = some starPlusEB) r).2⟩))
  · have hf := r.found
    rw [show Ψ i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

theorem Ψ_objective : Ψ.Objective := fun r => by
  rcases Ψ_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
    exact objectiveRay_col _ _ _

theorem Ψ'_objective : Ψ'.Objective := fun r => by
  rcases R_ray_cases r with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact objectiveRay_col _ _ _
  · exact objectiveRay_dRay

/-- **(Sep) holds**: `−c(X)` and `+c(a)` have no partner in `Ψ′`, and `+e(X)` and `+e(b)` none
in `Ψ`. -/
theorem separatedFrom : Ψ.SeparatedFrom Ψ' S := by
  intro i j k r s t hrs hrt
  rcases Ψ_ray_cases r with ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ <;>
    rcases Ψ_ray_cases s with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, hs⟩ | ⟨-, hs⟩ <;>
    rcases R_ray_cases t with ⟨-, ht⟩ | ⟨-, ht⟩ <;> rw [hr, hs] at hrs <;> rw [hr, ht] at hrt <;>
    first
      | exact absurd (dual_col_iff.mp hrs) (by decide)
      | exact absurd (dual_col_iff.mp hrt) (by decide)
      | exact (not_dual_dRay _).2 hrt

/-- `+e(X)` is dual to no ray of `Ψ`, in either order. -/
theorem plusEX_unlinkable {j : Nat} (s : IndexedRay Ψ j) :
    ¬ Dual S (col true 1 .var) s.value ∧ ¬ Dual S s.value (col true 1 .var) := by
  rcases Ψ_ray_cases s with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;>
    exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
      fun h => absurd (dual_col_iff.mp h) (by decide)⟩

/-- `+e(b)` is dual to no ray of `Ψ`, in either order. -/
theorem plusEB_unlinkable (r : IndexedRay Ψ 2) {j : Nat} (s : IndexedRay Ψ j) :
    ¬ Dual S r.value s.value ∧ ¬ Dual S s.value r.value := by
  have hr : r.value = col true 1 .b := (ray_of_found (rfl : Ψ 2 = some starPlusEB) r).2
  rw [hr]
  rcases Ψ_ray_cases s with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;>
    exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
      fun h => absurd (dual_col_iff.mp h) (by decide)⟩

/-- `−c(X)` in `Ψ`. -/
def minusCX : IndexedRay Ψ 0 := ⟨2, starCE.2, rfl, 0⟩

/-- `+c(a)` in `Ψ`. -/
def plusCA : IndexedRay Ψ 1 := ⟨1, starCA.2, rfl, 0⟩

/-- The link from `[−c(X), +e(X)]`'s `−c(X)` to `[+c(a)]`. -/
def linkKA : DependencyEdge Ψ S :=
  ⟨0, 1, minusCX, plusCA, dual_col_iff.mpr ⟨rfl, rfl, rfl⟩⟩

/-- **The diagram `[−c(X), +e(X)]` linked to `[+c(a)]`.** -/
def diagramKA : PresentedDiagram Ψ S := edgePresented linkKA

/-- **It is saturated**: its one free ray `+e(X)` is dual to no ray of `Ψ`. -/
theorem diagramKA_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver diagramKA),
      edgePresented_rayInjective linkKA⟩ : RayInjectiveDiagram (quotientOfRaw Ψ) S) := by
  refine rayInjectiveSaturated_of_not_linkable _ _ fun q hq =>
    not_linkable_of_unlinkable diagramKA q fun r hr {j} s => ?_
  obtain ⟨v, k⟩ := q
  change r.index.val = k at hr
  rcases fin_two v with rfl | rfl
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h0 | h1
    · have hk : k = 0 := hr ▸ h0
      subst hk
      exact absurd ⟨⟨0, Nat.zero_lt_one⟩, .inl rfl⟩ hq
    · have hrv : r.value = col true 1 .var :=
        hv.trans (by show rayCE r.index.val = _; rw [h1]; rfl)
      rw [hrv]
      exact plusEX_unlinkable s
  · obtain ⟨h, -⟩ := ray_of_found (rfl : Ψ 1 = some starCA) r
    have h1 : r.index.val < 1 := h
    have hk : k = 0 := by omega
    subst hk
    exact absurd ⟨⟨0, Nat.zero_lt_one⟩, .inr rfl⟩ hq

/-- **It is correct**: `a` for `X` solves its equation. -/
theorem diagramKA_correct : (presentedDiagramOver diagramKA).correct2022 :=
  ⟨fun _ _ => scopedA, fun _ => congrArg (ScopedTerm.app _) (funext fun _ =>
    congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i))⟩

/-- **Its class.** -/
def classKA : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S :=
  RayInjectiveCorrectSaturatedDiagram.ofPresented diagramKA (edgePresented_rayInjective linkKA)
    diagramKA_saturated diagramKA_correct

/-- The argument of a unary term, in any scope (PR 290's private `scopedArg`). -/
def scopedArg {V : Type} : ScopedTerm σ V → ScopedTerm σ V
  | .app h args => if hh : 0 < h.arity then args ⟨0, hh⟩ else .app h args
  | t => t

/-- **A solution of its equation puts `a` for `X`.** -/
theorem solution_value {θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver diagramKA).underlyingEquation e)) :
    θ 0 0 = scopedA :=
  (congrArg scopedArg (hθ ⟨0, Nat.zero_lt_one⟩)).trans
    (congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **A presentation of the class on `diagramKA`**, with a chosen principal solution. -/
noncomputable def presentationKA : classKA.Presentation where
  diagram := presentedDiagramOver diagramKA
  represents := rfl
  solution := Classical.choice
    ((presentedDiagramOver diagramKA).principalProblemSolution_exists_of_singleMGU
      diagramKA_correct (hMGU _))

/-- The port of `+e(X)`. -/
def portEX : RayPort (presentedDiagramOver diagramKA).graph := ⟨⟨0, Nat.zero_lt_two⟩, 1⟩

/-- `+e(X)` at `[−c(X), +e(X)]`. -/
def rayEX : IndexedRay Ψ ((presentedDiagramOver diagramKA).diagram.presentation.map.vertex
    portEX.vertex) := ⟨2, starCE.2, rfl, 1⟩

/-- **The port of `+e(X)` is free.** -/
theorem portEX_free : FreePort (presentedDiagramOver diagramKA) portEX :=
  ⟨portAvailable_of_ray _ _ rayEX rfl, fun ⟨_, he⟩ => by
    rcases he with he | he
    · have h := congrArg RayPort.position he
      change (0 : Nat) = 1 at h
      exact absurd h (by decide)
    · have h := congrArg (fun p => p.vertex.val) he
      change (1 : Nat) = 0 at h
      exact absurd h (by decide)⟩

/-- **It is the only free port.** -/
theorem eq_portEX {q : RayPort (presentedDiagramOver diagramKA).graph}
    (hq : FreePort (presentedDiagramOver diagramKA) q) : q = portEX := by
  obtain ⟨hav, hinc⟩ := hq
  obtain ⟨r, hr⟩ := (presentedDiagramOver diagramKA).rawRayAtAvailablePort q hav
  obtain ⟨v, k⟩ := q
  change r.index.val = k at hr
  rcases fin_two v with rfl | rfl
  · obtain ⟨h, -⟩ := ray_of_found (rfl : Ψ 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact absurd ⟨⟨0, Nat.zero_lt_one⟩, .inl rfl⟩ hinc
    · rfl
  · obtain ⟨h, -⟩ := ray_of_found (rfl : Ψ 1 = some starCA) r
    have h1 : r.index.val < 1 := h
    have hk : k = 0 := by omega
    subst hk
    exact absurd ⟨⟨0, Nat.zero_lt_one⟩, .inr rfl⟩ hinc

/-- **The output at `+e(X)` is `+e(a)`.** -/
theorem output_portEX :
    ((presentationKA hMGU).output ⟨portEX, portEX_free⟩).toSource (ScopeCode.forFin _) =
      col true 1 .a := by
  have ho : (presentationKA hMGU).output ⟨portEX, portEX_free⟩ = scopedEA := by
    refine ((presentationKA hMGU).solution.actualisation_witness ⟨portEX, rayEX, rfl,
      portEX_free⟩).trans ?_
    exact congrArg (ScopedTerm.app (.colour true (1 : Fin 2).val (1 : Fin 2).isLt))
      (funext fun _ => solution_value (presentationKA hMGU).solution.solves)
  rw [ho]
  exact congrArg (Term.app (.colour true (1 : Fin 2).val (1 : Fin 2).isLt)) (funext fun _ =>
    congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i))

/-- **The entry of the class is `[+e(a)]`**: its one free port has the output `+e(a)`. -/
theorem classKA_entry : rayInjectiveExecution hMGU classKA = Quotient.mk _ starPlusEA := by
  let P := presentationKA hMGU
  rw [rayInjectiveExecution_eq hMGU P]
  have hfwd : ∀ i, P.diagram.freePortOrder.forward i = ⟨portEX, portEX_free⟩ :=
    fun i => Subtype.ext (eq_portEX (P.diagram.freePortOrder.forward i).property)
  refine Quotient.sound ⟨⟨fun _ => ⟨0, Nat.zero_lt_one⟩,
    fun _ => P.diagram.freePortOrder.backward ⟨portEX, portEX_free⟩, fun i => ?_, fun j => ?_⟩,
    VariablePermutation.identity, fun i => ?_⟩
  · show P.diagram.freePortOrder.backward ⟨portEX, portEX_free⟩ = i
    rw [← hfwd i]
    exact P.diagram.freePortOrder.leftInv i
  · exact Fin.ext (by have := j.isLt; change j.val < 1 at this; change 0 = j.val; omega)
  · change Term.rename id ((P.output (P.diagram.freePortOrder.forward i)).toSource
      (ScopeCode.forFin _)) = col true 1 .a
    rw [Term.rename_id, hfwd i]
    exact output_portEX hMGU

include hMGU in
/-- **(L1) fails**: at `+e(X)`, the template is dual to `Ψ′`'s `−e(b)`, and the exposed value
`+e(a)` to no ray of `Ψ′`. -/
theorem not_exposedLinkable : ¬ Ψ.ExposedLinkable Ψ' S := fun h => by
  obtain ⟨_, t, hd⟩ := h (presentationKA hMGU) ⟨portEX, portEX_free⟩ rayEX rfl
    ⟨0, (⟨1, starEB.2, rfl, 0⟩ : IndexedRay R 0), dual_col_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  rw [output_portEX hMGU] at hd
  rcases R_ray_cases t with ⟨-, ht⟩ | ⟨-, ht⟩ <;> rw [ht] at hd
  · exact absurd (dual_col_iff.mp hd) (by decide)
  · exact (not_dual_dRay _).2 hd

/-- The one-vertex class on `[+e(b)]`. -/
noncomputable def classB : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S :=
  singleClass ⟨2, rfl⟩ fun r _ s => plusEB_unlinkable r s

/-- **(L2) holds**: `−e(b)`'s partner `+e(b)` survives, as the entry of the one-vertex class on
`[+e(b)]`, and `d` has no partner. -/
theorem partnersSurvive : Ψ.PartnersSurvive hMGU Ψ' S := by
  rintro k s - ⟨_, r, hd⟩
  rcases R_ray_cases s with ⟨-, hs⟩ | ⟨-, hs⟩
  · obtain ⟨r', ρ, hr'⟩ :=
      execution_ray_of_entry hMGU classB (singleClass_entry hMGU _ _) ⟨0, Nat.zero_lt_one⟩
    refine ⟨_, r', ?_⟩
    rw [hs, dual_right_of_rename ρ hr']
    exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩
  · rw [hs] at hd
    exact absurd hd (not_dual_dRay _).1

/-- **Each ray of `Ex(Ψ)` is, renamed, an instance of `+e(X)` or of `+e(b)`**, the rays of `Ψ`
dual to no ray of `Ψ` (`execution_ray_template`). -/
theorem execution_ray_positive {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Ψ S) j) :
    ∃ (ρ : VariablePermutation) (μ : Nat → Term σ) (u : Arg),
      Term.rename ρ.forward r.value = Term.subst μ (col true 1 u) := by
  obtain ⟨_, t, ρ, μ, -, heq, ht⟩ := execution_ray_template hMGU r
  rcases Ψ_ray_cases t with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd (by rw [h]; exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩) (ht plusCA)
  · exact ⟨ρ, μ, .var, heq.trans (by rw [h])⟩
  · exact absurd (by rw [h]; exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩) (ht minusCX)
  · exact ⟨ρ, μ, .b, heq.trans (by rw [h])⟩

/-- **`[+e(a)]` is an entry of `Ex(Ψ′ ⊎ Ex(Ψ))`**: it is the star of `Ex(Ψ)` at the class of
`diagramKA`, and `+e(a)` is dual to no ray of `Ψ′ ⊎ Ex(Ψ)`, whose other rays are `−e(b)`, `d`
and rays positive in `e`, so it is a one-vertex class there. -/
theorem staged_entry :
    rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
      (Quotient.mk _ starPlusEA) := by
  let E := rayInjectiveExecutionRaw hMGU Ψ S
  let o := (rayInjectiveExecutionRaw_occurrences hMGU).backward classKA
  have hO : (Ψ'.disjointUnion E) (2 * o.val + 1) = some (E.starAt o) :=
    (RawConstellation.disjointUnion_odd Ψ' E o.val).trans (Option.some_get o.property).symm
  let O : (Ψ'.disjointUnion E).Occurrence := ⟨2 * o.val + 1, by rw [hO]; rfl⟩
  have hfree : ∀ (r : IndexedRay (Ψ'.disjointUnion E) O.val) {j : Nat}
      (s : IndexedRay (Ψ'.disjointUnion E) j),
      ¬ Dual S r.value s.value ∧ ¬ Dual S s.value r.value := by
    intro r j s
    obtain ⟨ρ, k, hρ⟩ := execution_ray_of_class hMGU classKA (classKA_entry hMGU)
      (r.relabel (RawConstellation.disjointUnion_odd Ψ' E o.val).symm)
    change Term.rename ρ.forward r.value = col true 1 .a at hρ
    rw [dual_left_of_rename ρ hρ, dual_right_of_rename ρ hρ]
    rcases ray_disjointUnion s with ⟨-, s₁, -, hs⟩ | ⟨-, s₂, -, hs⟩ <;> rw [← hs]
    · rcases R_ray_cases s₁ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
          fun h => absurd (dual_col_iff.mp h) (by decide)⟩
      · exact ⟨(not_dual_dRay _).2, (not_dual_dRay _).1⟩
    · obtain ⟨τ, μ, u, hτ⟩ := execution_ray_positive hMGU s₂
      rw [dual_right_of_rename τ hτ, dual_left_of_rename τ hτ]
      exact ⟨not_dual_pos_pos (f := 1), not_dual_pos_pos (f := 1)⟩
  refine ⟨singleClass O hfree, ?_⟩
  rw [singleClass_entry, show (Ψ'.disjointUnion E).starAt O = E.starAt o from
    Option.get_of_eq_some _ hO, rayInjectiveExecutionRaw_starAt,
    (rayInjectiveExecutionRaw_occurrences hMGU).rightInv]
  exact classKA_entry hMGU

/-- **`[+e(a)]` is not an entry of `Ex(Ψ′ ⊎ Ψ)`**: its ray would be an instance of a ray of
`Ψ′ ⊎ Ψ` dual to no ray there (`template_of_entry`); the only ray of which `+e(a)` is an instance
is `+e(X)`, which is dual to `Ψ′`'s `−e(b)`. -/
theorem not_union_entry :
    ¬ rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S (Quotient.mk _ starPlusEA) := by
  rintro ⟨d, hd⟩
  obtain ⟨_, t, ρ, μ, -, heq, ht⟩ := template_of_entry hMGU d hd ⟨0, Nat.zero_lt_one⟩
  change Term.rename ρ.forward (col true 1 .a) = Term.subst μ t.value at heq
  have hne : Arg.a ≠ .var := fun h => by cases h
  rcases ray_disjointUnion t with ⟨-, t₁, -, hv⟩ | ⟨-, t₂, -, hv⟩ <;> rw [← hv] at heq
  · rcases R_ray_cases t₁ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at heq
    · exact absurd (eq_of_rename_eq_subst heq hne).1 (by decide)
    · exact rename_col_ne_subst_dRay heq
  · rcases Ψ_ray_cases t₂ with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at heq
    · exact absurd (eq_of_rename_eq_subst heq hne).1 (by decide)
    · refine ht (⟨1, starEB.2, rfl, 0⟩ : IndexedRay (Ψ'.disjointUnion Ψ) 0) ?_
      rw [← hv, h]
      exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩
    · exact absurd (eq_of_rename_eq_subst heq hne).2.1 (by decide)
    · obtain ⟨-, -, hu⟩ := eq_of_rename_eq_subst heq hne
      exact hu.elim (fun h => by cases h) (fun h => by cases h)

end L1Fails

open LocatedBehavioursExamples L1Fails in
/-- **Row 5 of Table `tab:irredundance` holds**: without (L1), `[+e(a)]` is an entry of the staged
side and not of the union. -/
theorem exposedLinkableIrredundant_holds : ExposedLinkableIrredundant := fun hMGU =>
  ⟨Ψ_objective, Ψ'_objective, fun _ _ _ => trivial, separatedFrom, not_exposedLinkable hMGU,
    partnersSurvive hMGU, staged_entry hMGU, not_union_entry hMGU⟩

/-! ## Row 6: without (L2) -/

namespace L2Fails

open LocatedBehavioursExamples LocatedRays

/-- **The rays of `Ψ = P`**: `−c(X)` and `+e(X)` at `[−c(X), +e(X)]`, and `+c(a)`. -/
theorem Ψ_ray_cases {i : Nat} (r : IndexedRay Ψ i) :
    (i = 0 ∧ r.value = col false 0 .var) ∨ (i = 0 ∧ r.value = col true 1 .var) ∨
      (i = 1 ∧ r.value = col true 0 .a) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · obtain ⟨h, hv⟩ := ray_of_found (rfl : Ψ 0 = some starCE) r
    have h2 : r.index.val < 2 := h
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h0 | h1
    · exact .inl ⟨rfl, hv.trans (by show rayCE r.index.val = _; rw [h0]; rfl)⟩
    · exact .inr (.inl ⟨rfl, hv.trans (by show rayCE r.index.val = _; rw [h1]; rfl)⟩)
  · exact .inr (.inr ⟨rfl, (ray_of_found (rfl : Ψ 1 = some starCA) r).2⟩)
  · have hf := r.found
    rw [show Ψ i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- **The rays of `Ψ′`**: `−e(b)`, `−e(a)` and `d`. -/
theorem Ψ'_ray_cases {k : Nat} (t : IndexedRay Ψ' k) :
    (k = 0 ∧ t.value = col false 1 .b) ∨ (k = 1 ∧ t.value = col false 1 .a) ∨
      (k = 2 ∧ t.value = dRay) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk
  · exact .inl ⟨rfl, (ray_of_found (rfl : Ψ' 0 = some starEB) t).2⟩
  · exact .inr (.inl ⟨rfl, (ray_of_found (rfl : Ψ' 1 = some starMinusEA) t).2⟩)
  · exact .inr (.inr ⟨rfl, (ray_of_found (rfl : Ψ' 2 = some starD) t).2⟩)
  · have hf := t.found
    rw [show Ψ' k = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

theorem Ψ_objective : Ψ.Objective := fun r => by
  rcases Ψ_ray_cases r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact objectiveRay_col _ _ _

theorem Ψ'_objective : Ψ'.Objective := fun r => by
  rcases Ψ'_ray_cases r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact objectiveRay_col _ _ _
  · exact objectiveRay_col _ _ _
  · exact objectiveRay_dRay

/-- **(Sep) holds**: `−c(X)` and `+c(a)` have no partner in `Ψ′`, and `+e(X)` none in `Ψ`. -/
theorem separatedFrom : Ψ.SeparatedFrom Ψ' S := by
  intro i j k r s t hrs hrt
  rcases Ψ_ray_cases r with ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ <;>
    rcases Ψ_ray_cases s with ⟨-, hs⟩ | ⟨-, hs⟩ | ⟨-, hs⟩ <;>
    rcases Ψ'_ray_cases t with ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ <;> rw [hr, hs] at hrs <;>
    rw [hr, ht] at hrt <;>
    first
      | exact absurd (dual_col_iff.mp hrs) (by decide)
      | exact absurd (dual_col_iff.mp hrt) (by decide)
      | exact (not_dual_dRay _).2 hrt

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

include hMGU in
/-- **(L1) holds**: each ray of `Ex(P)` is `+e(a)` up to renaming (`executionP_ray`), dual to
`Ψ′`'s `−e(a)`. -/
theorem exposedLinkable : Ψ.ExposedLinkable Ψ' S :=
  exposedLinkable_of_execution hMGU fun r => by
    obtain ⟨ρ, hρ⟩ := executionP_ray hMGU r
    exact ⟨1, (⟨1, starMinusEA.2, rfl, 0⟩ : IndexedRay Ψ' 1),
      (dual_left_of_rename ρ hρ _).mpr (dual_col_iff.mpr ⟨rfl, rfl, rfl⟩)⟩

/-- **(L2) fails**: `Ψ′`'s `−e(b)` has no partner in `Ψ′`, has the partner `+e(X)` in `P`, and
has none in `Ex(P)`, whose rays are `+e(a)` up to renaming. -/
theorem not_partnersSurvive : ¬ Ψ.PartnersSurvive hMGU Ψ' S := fun h => by
  obtain ⟨_, r, hd⟩ := h (⟨1, starEB.2, rfl, 0⟩ : IndexedRay Ψ' 0)
    (fun t => by
      rcases Ψ'_ray_cases t with ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ <;> rw [ht]
      · exact fun h => absurd (dual_col_iff.mp h) (by decide)
      · exact fun h => absurd (dual_col_iff.mp h) (by decide)
      · exact (not_dual_dRay _).2)
    ⟨0, (⟨2, starCE.2, rfl, 1⟩ : IndexedRay P 0), dual_col_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨ρ, hρ⟩ := executionP_ray hMGU r
  rw [dual_right_of_rename ρ hρ] at hd
  exact absurd (dual_col_iff.mp hd) (by decide)

/-- **`[−e(b)]` is an entry of `Ex(Ψ′ ⊎ Ex(P))`**: `−e(b)` is dual to no ray of `Ψ′ ⊎ Ex(P)`,
whose other rays are `−e(a)`, `d` and `+e(a)` up to renaming, so `[−e(b)]` is a one-vertex class
there. -/
theorem staged_entry :
    rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
      (Quotient.mk _ starEB) := by
  have hfree : ∀ (r : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) 0)
      {j : Nat} (s : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) j),
      ¬ Dual S r.value s.value ∧ ¬ Dual S s.value r.value := by
    intro r j s
    have hr : r.value = col false 1 .b := (ray_of_found
      (rfl : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) 0 = some starEB) r).2
    rw [hr]
    rcases ray_disjointUnion s with ⟨-, s₁, -, hs⟩ | ⟨-, s₂, -, hs⟩ <;> rw [← hs]
    · rcases Ψ'_ray_cases s₁ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
          fun h => absurd (dual_col_iff.mp h) (by decide)⟩
      · exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
          fun h => absurd (dual_col_iff.mp h) (by decide)⟩
      · exact ⟨(not_dual_dRay _).2, (not_dual_dRay _).1⟩
    · obtain ⟨ρ, hρ⟩ := executionP_ray hMGU s₂
      rw [dual_right_of_rename ρ hρ, dual_left_of_rename ρ hρ]
      exact ⟨fun h => absurd (dual_col_iff.mp h) (by decide),
        fun h => absurd (dual_col_iff.mp h) (by decide)⟩
  exact ⟨singleClass ⟨0, rfl⟩ hfree, (singleClass_entry hMGU _ hfree).trans
    (congrArg (Quotient.mk _) (Option.get_of_eq_some _
      (rfl : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) 0 = some starEB)))⟩

/-- **`[−e(b)]` is not an entry of `Ex(Ψ′ ⊎ P)`**: its ray would be an instance of a ray of
`Ψ′ ⊎ P` dual to no ray there (`template_of_entry`); the only ray of which `−e(b)` is an instance
is `−e(b)` itself, which is dual to `P`'s `+e(X)`. -/
theorem not_union_entry :
    ¬ rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S (Quotient.mk _ starEB) := by
  rintro ⟨d, hd⟩
  obtain ⟨_, t, ρ, μ, -, heq, ht⟩ := template_of_entry hMGU d hd ⟨0, Nat.zero_lt_one⟩
  change Term.rename ρ.forward (col false 1 .b) = Term.subst μ t.value at heq
  have hne : Arg.b ≠ .var := fun h => by cases h
  rcases ray_disjointUnion t with ⟨-, t₁, -, hv⟩ | ⟨-, t₂, -, hv⟩ <;> rw [← hv] at heq
  · rcases Ψ'_ray_cases t₁ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at heq
    · refine ht (⟨2, starCE.2, rfl, 1⟩ : IndexedRay (Ψ'.disjointUnion Ψ) 1) ?_
      rw [← hv, h]
      exact dual_col_iff.mpr ⟨rfl, rfl, rfl⟩
    · obtain ⟨-, -, hu⟩ := eq_of_rename_eq_subst heq hne
      exact hu.elim (fun h => by cases h) (fun h => by cases h)
    · exact rename_col_ne_subst_dRay heq
  · rcases Ψ_ray_cases t₂ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at heq
    · exact absurd (eq_of_rename_eq_subst heq hne).2.1 (by decide)
    · exact absurd (eq_of_rename_eq_subst heq hne).1 (by decide)
    · exact absurd (eq_of_rename_eq_subst heq hne).1 (by decide)

end L2Fails

open LocatedBehavioursExamples L2Fails in
/-- **Row 6 of Table `tab:irredundance` holds**: without (L2), `[−e(b)]` is an entry of the staged
side and not of the union. -/
theorem partnersSurviveIrredundant_holds : PartnersSurviveIrredundant := fun hMGU =>
  ⟨Ψ_objective, Ψ'_objective, fun _ _ _ => trivial, separatedFrom, exposedLinkable hMGU,
    not_partnersSurvive hMGU, staged_entry hMGU, not_union_entry hMGU⟩

end TranscendentalSyntax.SourceStellar.StagedExecutionWitnesses
