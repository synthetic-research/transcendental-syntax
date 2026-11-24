import Probe.ExternalCoverage
import Probe.FrozenCutCoherenceExamples

/-!
# Probe (research only, #58 C3): external coverage needs joint solvability

**The counterexample** (`survival_needs_solvable`) to the invariance of X1
(`Probe/ExternalCoverage.lean`) without a solvable forest. At three distinct sites `m`, `n`, `d`,
cut at `m` and `n` the constellations
- `Φ = [+m(l)] ⊎ [−m(X), −n(X), +d(X)]` (`lostLeft`), and
- `Ψ = [+n(r)]` (`lostRight`),

where `l` and `r` are two different constants (`branchTerm .left`, `branchTerm .right`).

Both are located, and `Φ ⊎ Ψ` has bounded support, at most one partner per ray and no cycle of
links, for every selection of stable colours. But its two links ask `X = l` and `X = r`, which have
no joint solution. So its one component has no class (`lost_no_class`), and the ray `+d(X)` of `Φ`,
at a site that is not cut, is lost: the frozen cut has no active ray at all. So
`hasSiteRay_frozenCut` is false with the first three parts of its hypothesis (`SolvableForest`)
alone, and the invariance is not a property of the frozen cut of all located constellations.

Two members at a cut are a solvable forest (`cut_solvableForest`), so `Φ` and `Ψ` are not members of
a cut at the sites `m` and `n`.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (siteColours siteColours_le contracted_rayRef_iff
  isSome_union_of_even isSome_union_of_odd rayRef_union_even rayRef_union_odd rayRef_union_of_even
  rayRef_union_of_odd exists_vertex_of_reach vertexSubst_solves linked_of_refs)
open LocalisedStellar.FrozenCutCoherence (frozenCut freeze_ray branchTerm_left_ne_right dual_site)
open LocalisedStellar.FrozenCutStages (siteOr)

/-! ## The survival needs joint solvability -/

section Lost

variable {m n d : StableSite}

/-- `[+m(l)]`, beside `[−m(X), −n(X), +d(X)]`. -/
abbrev lostLeft (m n d : StableSite) : RawConstellation signature :=
  (oneRay true m (branchTerm .left)).disjointUnion
    (RawConstellation.ofList [listStar [siteRay false m X, siteRay false n X, siteRay true d X]])

/-- `[+n(r)]`. -/
abbrev lostRight (n : StableSite) : RawConstellation signature := oneRay true n (branchTerm .right)

theorem lost_rays {k p : Nat} {x : Term signature}
    (h : ((lostLeft m n d).disjointUnion (lostRight n)).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = siteRay true m (branchTerm .left)) ∨
      (k = 2 ∧ p = 0 ∧ x = siteRay false m X) ∨ (k = 2 ∧ p = 1 ∧ x = siteRay false n X) ∨
      (k = 2 ∧ p = 2 ∧ x = siteRay true d X) ∨
      (k = 1 ∧ p = 0 ∧ x = siteRay true n (branchTerm .right)) := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_union_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [rayRef_union_of_even e'] at h
      obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
      exact .inl ⟨by omega, rfl, rfl⟩
    · rw [rayRef_union_of_odd e', rayRef_ofList_listStar] at h
      split at h
      · rename_i h0
        have hk : k = 2 := by omega
        rcases p with _ | _ | _ | p
        · exact .inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)
        · exact .inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩))
        · exact .inr (.inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)))
        · simp at h
      · cases h
  · rw [rayRef_union_of_odd e] at h
    obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inr (.inr (.inr (.inr ⟨by omega, rfl, rfl⟩)))

theorem lost_rayRef :
    ((lostLeft m n d).disjointUnion (lostRight n)).rayRef 0 0 =
        some (siteRay true m (branchTerm .left)) ∧
      ((lostLeft m n d).disjointUnion (lostRight n)).rayRef 2 0 = some (siteRay false m X) ∧
      ((lostLeft m n d).disjointUnion (lostRight n)).rayRef 2 1 = some (siteRay false n X) ∧
      ((lostLeft m n d).disjointUnion (lostRight n)).rayRef 2 2 = some (siteRay true d X) ∧
      ((lostLeft m n d).disjointUnion (lostRight n)).rayRef 1 0 =
        some (siteRay true n (branchTerm .right)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem lost_star {i : Nat} (hi : (((lostLeft m n d).disjointUnion (lostRight n)) i).isSome) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [isSome_union_of_even e] at hi
    rcases Nat.mod_two_eq_zero_or_one (i / 2) with e' | e'
    · rw [isSome_union_of_even e'] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
    · rw [isSome_union_of_odd e'] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
  · rw [isSome_union_of_odd e] at hi
    have := RawConstellation.ofList_isSome_iff.mp hi
    simp at this
    omega

/-- **The two links**, at `m` and at `n`. -/
theorem lost_links (hmn : m ≠ n) (hdm : d ≠ m) (hdn : d ≠ n) {u v : Nat × Nat}
    (hl : ((lostLeft m n d).disjointUnion (lostRight n)).LinkedRefs selectStable u v) :
    (u = (0, 0) ∧ v = (2, 0)) ∨ (u = (2, 0) ∧ v = (0, 0)) ∨ (u = (2, 1) ∧ v = (1, 0)) ∨
      (u = (1, 0) ∧ v = (2, 1)) := by
  obtain ⟨x, y, hu, hv, hd⟩ := hl
  obtain ⟨i, p⟩ := u
  obtain ⟨j, q⟩ := v
  have hl : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  have hr : PlainTerm (branchTerm .right) := plainTerm_branchTerm _
  rcases lost_rays hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases lost_rays hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    obtain ⟨hs, hℓ, -⟩ := (dual_siteRay_iff
      (by first | exact plainTerm_X | exact hl | exact hr)
      (by first | exact plainTerm_X | exact hl | exact hr)).mp hd <;>
    first
    | exact absurd hs (by decide)
    | exact absurd hℓ hmn
    | exact absurd hℓ.symm hmn
    | exact absurd hℓ hdm
    | exact absurd hℓ.symm hdm
    | exact absurd hℓ hdn
    | exact absurd hℓ.symm hdn
    | simp

theorem lost_partner (hmn : m ≠ n) (hdm : d ≠ m) (hdn : d ≠ n) {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) :
    ((lostLeft m n d).disjointUnion (lostRight n)).AtMostOnePartner S := by
  have links : ∀ {u v : Nat × Nat},
      ((lostLeft m n d).disjointUnion (lostRight n)).LinkedRefs S u v →
      (u = (0, 0) ∧ v = (2, 0)) ∨ (u = (2, 0) ∧ v = (0, 0)) ∨ (u = (2, 1) ∧ v = (1, 0)) ∨
        (u = (1, 0) ∧ v = (2, 1)) := fun ⟨_, _, hu, hv, hd⟩ =>
    lost_links hmn hdm hdn ⟨_, _, hu, hv, Dual.mono hS hd⟩
  rw [RawConstellation.atMostOnePartner_iff_linked]
  intro u v v' hv hv'
  rcases links hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases links hv' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

theorem lost_acyclic (hmn : m ≠ n) (hdm : d ≠ m) (hdn : d ≠ n) {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) :
    DependencyAcyclic ((lostLeft m n d).disjointUnion (lostRight n)) S := by
  have links : ∀ {u v : Nat × Nat},
      ((lostLeft m n d).disjointUnion (lostRight n)).LinkedRefs S u v →
      (u = (0, 0) ∧ v = (2, 0)) ∨ (u = (2, 0) ∧ v = (0, 0)) ∨ (u = (2, 1) ∧ v = (1, 0)) ∨
        (u = (1, 0) ∧ v = (2, 1)) := fun ⟨_, _, hu, hv, hd⟩ =>
    lost_links hmn hdm hdn ⟨_, _, hu, hv, Dual.mono hS hd⟩
  refine DependencyAcyclic.of_rank (lost_partner hmn hdm hdn hS) (fun k => if k = 2 then 0 else 1)
    ?_ ?_
  · intro i p j q hl
    rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      · simp only [Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        simp
  · intro i p q j p' k q' hl hl' hj hk
    rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases links hl' with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
      · simp only [Prod.mk.injEq] at h h' g g'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨g₁, rfl⟩ := g
        obtain ⟨rfl, rfl⟩ := g'
        first
        | rfl
        | exact absurd g₁ (by decide)
        | simp at hj hk

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The joined links have no correct saturated class**: the variable `X` of the middle star would
be `l` and `r`. -/
theorem lost_no_class (hmn : m ≠ n) (hdm : d ≠ m) (hdn : d ≠ n)
    (D : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((lostLeft m n d).disjointUnion (lostRight n)))
      (siteColours (siteOr (· = m) (· = n)))) : False := by
  have hl : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  have hr : PlainTerm (branchTerm .right) := plainTerm_branchTerm _
  have hone : ((lostLeft m n d).disjointUnion (lostRight n)).AtMostOnePartner
      (siteColours (siteOr (· = m) (· = n))) := lost_partner hmn hdm hdn (siteColours_le _)
  obtain ⟨r₁, r₂, r₃, -, r₄⟩ := lost_rayRef (m := m) (n := n) (d := d)
  have d₁ : Dual (siteColours (siteOr (· = m) (· = n))) (siteRay true m (branchTerm .left))
      (siteRay false m X) := dual_site (b := true) (.inl rfl) hl plainTerm_X (unifiable_X _).symm
  have d₂ : Dual (siteColours (siteOr (· = m) (· = n))) (siteRay true n (branchTerm .right))
      (siteRay false n X) := dual_site (b := true) (.inr rfl) hr plainTerm_X (unifiable_X _).symm
  let v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
  have hreach : ((lostLeft m n d).disjointUnion (lostRight n)).LinkReach
      (siteColours (siteOr (· = m) (· = n))) (D.onRaw.presentation.map.vertex v₀) 2 := by
    rcases lost_star (D.onRaw.presentation.map.vertexDefined v₀) with h | h | h <;> rw [h]
    · exact RawConstellation.LinkReach.single (linked_of_refs (a := (0, 0)) (b := (2, 0)) r₁ r₂ d₁)
    · exact RawConstellation.LinkReach.single (linked_of_refs (a := (1, 0)) (b := (2, 1)) r₄ r₃ d₂)
    · exact .refl
  obtain ⟨v, hv⟩ := exists_vertex_of_reach hone D hreach
  have hx₁ : ((lostLeft m n d).disjointUnion (lostRight n)).rayRef
      (D.onRaw.presentation.map.vertex v) 0 = some (siteRay false m X) := by rw [hv]; exact r₂
  have hx₂ : ((lostLeft m n d).disjointUnion (lostRight n)).rayRef
      (D.onRaw.presentation.map.vertex v) 1 = some (siteRay false n X) := by rw [hv]; exact r₃
  obtain ⟨w₁, -, e₁⟩ := vertexSubst_solves hMGU hone D hx₁ r₁ d₁.symm
  obtain ⟨w₂, -, e₂⟩ := vertexSubst_solves hMGU hone D hx₂ r₄ d₂.symm
  rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hl,
    subst_branchTerm] at e₁
  rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hr,
    subst_branchTerm] at e₂
  injection e₁ with _ h₁
  injection e₂ with _ h₂
  exact branchTerm_left_ne_right
    ((congrFun h₁ ⟨0, arity_site m⟩).symm.trans (congrFun h₂ ⟨0, arity_site n⟩))

/-- **The survival needs joint solvability.** `[+m(l)] ⊎ [−m(X), −n(X), +d(X)]` and `[+n(r)]`, at
three distinct sites: located, of bounded support, with at most one partner per ray and acyclic for
every selection of stable colours, the site colours of the cut among them (`siteColours_le`), but
with no joint solution for the links at `m` and `n`. The first has the ray `+d(X)`, at a site `d`
that is not cut, and the frozen cut at `m` and `n` has no active ray at all. So the hypothesis of
`hasSiteRay_frozenCut`, a solvable forest, cannot be weakened to its first three parts. -/
theorem survival_needs_solvable (hmn : m ≠ n) (hdm : d ≠ m) (hdn : d ≠ n) :
    (Located (fun _ => True) (lostLeft m n d) ∧ Located (fun _ => True) (lostRight n)) ∧
      (((lostLeft m n d).disjointUnion (lostRight n)).SupportBelow 3 ∧
        ∀ S : Bool → Nat → Prop, (∀ p f, S p f → selectStable p f) →
          ((lostLeft m n d).disjointUnion (lostRight n)).AtMostOnePartner S ∧
            DependencyAcyclic ((lostLeft m n d).disjointUnion (lostRight n)) S) ∧
      (HasSiteRay (lostLeft m n d) true d ∧ ¬ siteOr (· = m) (· = n) d) ∧
      ∀ s ℓ, ¬ HasSiteRay (frozenCut hMGU (siteOr (· = m) (· = n)) (lostLeft m n d) (lostRight n))
        s ℓ := by
  have hloc : Located (fun _ => True) ((lostLeft m n d).disjointUnion (lostRight n)) := by
    intro k p x hx
    rcases lost_rays hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_branchTerm _, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_branchTerm _, rfl⟩
  refine ⟨⟨fun k p x hx => hloc (2 * k) p x (by rw [rayRef_union_even]; exact hx),
    fun k p x hx => hloc (2 * k + 1) p x (by rw [rayRef_union_odd]; exact hx)⟩,
    ⟨fun i hi => ?_, fun S hS => ⟨lost_partner hmn hdm hdn hS, lost_acyclic hmn hdm hdn hS⟩⟩,
    ⟨⟨1, 2, X, rfl⟩, fun h => h.elim hdm hdn⟩, ?_⟩
  · rcases lost_star hi with h | h | h <;> omega
  · rintro s ℓ ⟨k, p, t, h⟩
    obtain ⟨x, hx, -⟩ := freeze_ray h
    obtain ⟨D, -, -, -, -⟩ := (contracted_rayRef_iff hMGU).mp hx
    exact lost_no_class hMGU hmn hdm hdn D

end Lost

end TranscendentalSyntax.MLL.ProbeFrozenCut
