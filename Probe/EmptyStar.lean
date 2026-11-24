import Experiments.LocalisedStellar.Core
import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.ExecutionConstellation

/-!
# Probe (research only, #58 C3): an empty star against the empty constellation

Stage 0 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). It
checks, on the library's own definitions, how a closed component is counted once it is executed:
a star with no rays is one class, the empty constellation is none, and a closed component at one
stable site executes to one star with no rays.

- (a) `emptyStar_singleClass`: the constellation with one star and no ray has exactly one class,
  for every selection, `selectStable` among them.
- (b) `empty_noClass`: the empty constellation (no star) has no class, for every selection.
- (c) `closedPair_execution`: for plain payloads `s` and `t` that unify,
  `Ex([±ℓ(s)] ⊎ [∓ℓ(t)])`, the library's `rayInjectiveExecutionRaw` for the site colours, is
  presented by the constellation with one star and no ray. In general
  (`execution_of_singleClass_of_linkable`), a constellation with exactly one class whose every ray
  can be linked executes so: each class is closed, so its entry is the empty star
  (`entry_eq_empty_of_linkable`, through `rayInjectiveExecution_ofClosed`), and the execution has
  one star per class. The instance of the brief, `[+ℓ(X)] ⊎ [−ℓ(Y)]` with `Y` the variable `1`, is
  `closedPair_execution_XY`.
- (d) `emptyStar_union_singleClass_iff` and `closedPair_execution_union_singleClass_iff`: beside
  any `Ψ`, the empty star still counts as one class, so `Ex([±ℓ(s)] ⊎ [∓ℓ(t)]) ⊎ Ψ` has exactly one
  class exactly when `Ψ` has none. The empty constellation adds no class instead
  (`empty_union_singleClass_iff`).

Scope: the library's ray-injective execution under `hMGU`, counting correct saturated classes.
Nothing here changes the model; these are lemmas about its definitions.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-! ## (a) and (b): one star with no rays, and no star -/

section EmptyStar

variable {σ : Signature}

/-- **The star with no rays.** -/
abbrev noRays : RawStar σ := ⟨0, Fin.elim0⟩

/-- **The constellation with one star and no ray.** -/
abbrev emptyStar : RawConstellation σ := RawConstellation.ofList [noRays]

theorem emptyStar_rayRef {k p : Nat} : (emptyStar : RawConstellation σ).rayRef k p = none := by
  unfold RawConstellation.rayRef
  rcases k with _ | k
  · rfl
  · rfl

theorem emptyStar_supportBelow : (emptyStar : RawConstellation σ).SupportBelow 1 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simp at this
  omega

/-- **(a) One star with no rays has exactly one class**, for every selection. -/
theorem emptyStar_singleClass (B : Bool → Nat → Prop) :
    (emptyStar : RawConstellation σ).SingleClass B := by
  refine (RawConstellation.singleClass_iff_of_noLink (fun a b x y hx _ => ?_)
    emptyStar_supportBelow).mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' => ?_⟩
  · rw [emptyStar_rayRef] at hx; cases hx
  · have h := RawConstellation.ofList_isSome_iff.mp o.property
    have h' := RawConstellation.ofList_isSome_iff.mp o'.property
    simp only [List.length_singleton, Nat.lt_one_iff] at h h'
    rw [h, h']

/-- **The star with no rays is not a constellation with no class.** -/
theorem emptyStar_not_noClass (B : Bool → Nat → Prop) :
    ¬ (emptyStar : RawConstellation σ).NoClass B :=
  fun h => h (emptyStar_singleClass B).choose

/-- **(b) The empty constellation has no class**, for every selection. -/
theorem empty_noClass (B : Bool → Nat → Prop) : (emptyConstellation σ).NoClass B :=
  not_class_empty B

/-- **So (a) and (b) differ**: one star with no rays is not the empty constellation, even up to
presentation. -/
theorem not_emptyStar_presentationEquivalent_empty :
    ¬ (emptyStar : RawConstellation σ).PresentationEquivalent (emptyConstellation σ) := by
  rintro ⟨e⟩
  exact empty_noClass (σ := σ) (fun _ _ => True)
    (((emptyStar_singleClass (fun _ _ => True)).of_presentationEquiv e).choose)

/-- **No class does not see the presentation.** -/
theorem noClass_of_presentationEquiv {Φ Φ' : RawConstellation σ} {B : Bool → Nat → Prop}
    (e : Φ.PresentationEquiv Φ') (h : Φ.NoClass B) : Φ'.NoClass B :=
  fun d => h ((RayInjectiveCorrectSaturatedDiagram.transportBijection (A := B) e).backward d)

/-- **The empty star has no link with anything.** -/
theorem emptyStar_noLinkAcross (Ψ : RawConstellation σ) (B : Bool → Nat → Prop) :
    (emptyStar : RawConstellation σ).NoLinkAcross Ψ B := fun r _ => by
  have := r.rayRef_eq
  rw [emptyStar_rayRef] at this
  cases this

/-- **(d) Beside any `Ψ`, the empty star counts as one class**: `[] ⊎ Ψ` has exactly one class
exactly when `Ψ` has none. -/
theorem emptyStar_union_singleClass_iff (Ψ : RawConstellation σ) (B : Bool → Nat → Prop) :
    ((emptyStar : RawConstellation σ).disjointUnion Ψ).SingleClass B ↔ Ψ.NoClass B := by
  rw [singleClass_disjointUnion_iff (emptyStar_noLinkAcross Ψ B)]
  exact ⟨fun h => h.elim (fun h => h.2) (fun h => (emptyStar_not_noClass B h.1).elim),
    fun h => .inl ⟨emptyStar_singleClass B, h⟩⟩

/-- **The empty constellation adds no class**: `∅ ⊎ Ψ` has exactly one class exactly when `Ψ` has
one. -/
theorem empty_union_singleClass_iff (Ψ : RawConstellation σ) (B : Bool → Nat → Prop) :
    ((emptyConstellation σ).disjointUnion Ψ).SingleClass B ↔ Ψ.SingleClass B :=
  ⟨fun h => h.of_presentationEquiv (RawConstellation.disjointUnion_empty_left Ψ),
    fun h => h.of_presentationEquiv (RawConstellation.disjointUnion_empty_left Ψ).symm⟩

end EmptyStar

/-! ## (c) A closed component at one stable site executes to one star with no rays -/

section ClosedPair

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The closed pair `[±ℓ(s)] ⊎ [∓ℓ(t)]`.** -/
abbrev closedPair (c : Bool) (ℓ : StableSite) (s t : Term signature) : RawConstellation signature :=
  (oneRay c ℓ s).disjointUnion (oneRay (!c) ℓ t)

variable {c : Bool} {ℓ : StableSite} {s t : Term signature}

/-- **Every ray of the closed pair can be linked**, when the payloads unify. -/
theorem closedPair_linkable (hs : PlainTerm s) (ht : PlainTerm t) (hu : Unifiable s t) {i : Nat}
    (r : IndexedRay (closedPair c ℓ s t) i) :
    ∃ d : DependencyEdge (closedPair c ℓ s t) selectStable,
      d.source = i ∧ d.left.index.val = r.index.val := by
  have v0 : (closedPair c ℓ s t).rayRef 0 0 = some (siteRay c ℓ s) := rayRef_oneRay_union_zero
  have v1 : (closedPair c ℓ s t).rayRef 1 0 = some (siteRay (!c) ℓ t) :=
    (rayRef_oneRay_union_odd (c := c) (ℓ := ℓ) (s := s) (Φ := oneRay (!c) ℓ t) 0 0).trans rfl
  have hd : Dual selectStable (siteRay c ℓ s) (siteRay (!c) ℓ t) :=
    (dual_siteRay_iff hs ht).mpr ⟨by simp, rfl, hu⟩
  rcases rayRef_oneRay_pair r.rayRef_eq with ⟨h0, -, hv⟩ | ⟨h1, -, hv⟩
  · subst h0
    obtain ⟨r', -, hv'⟩ := RawConstellation.exists_ray_of_rayRef v1
    exact ⟨⟨0, 1, r, r', by rw [hv, hv']; exact hd⟩, rfl, rfl⟩
  · subst h1
    obtain ⟨r', -, hv'⟩ := RawConstellation.exists_ray_of_rayRef v0
    exact ⟨⟨1, 0, r, r', by rw [hv, hv']; exact hd.symm⟩, rfl, rfl⟩

/-- **When every ray can be linked, every class is closed, with the entry `[]`**, for any
constellation and selection. -/
theorem entry_eq_empty_of_linkable {Φ : RawConstellation signature} {B : Bool → Nat → Prop}
    (hlink : ∀ {i : Nat} (r : IndexedRay Φ i),
      ∃ d : DependencyEdge Φ B, d.source = i ∧ d.left.index.val = r.index.val)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) :
    rayInjectiveExecution hMGU D = UnorderedAlphaStar.empty := by
  have hclosed : DiagramClosed (presentedDiagramOver D.onRaw) := by
    rintro ⟨p, havail, hfree⟩
    apply (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp D.onRaw_saturated
      p hfree
    obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p havail
    obtain ⟨d, hd, hk⟩ := hlink r
    exact ⟨true, d, hd, hk.trans hr⟩
  have hD' : D = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver D.onRaw)
      D.onRaw_rayInjective hclosed D.onRaw_correct :=
    Subtype.ext (Subtype.ext D.onRaw_class.symm)
  rw [hD', rayInjectiveExecution_ofClosed]

/-- **A family of one index, placed at `0`, is the one-star list.** -/
theorem ofFamily_const_zero {ι : Type} (i : ι) (a : RawStar signature) :
    RawConstellation.ofFamily (fun _ : ι => 0) (fun _ => a) = RawConstellation.ofList [a] := by
  funext k
  unfold RawConstellation.ofFamily RawConstellation.ofList
  by_cases hk : k = 0
  · subst hk
    rw [dite_eq_left ⟨i, rfl⟩]
    rfl
  · rw [dite_eq_right (fun ⟨_, h⟩ => hk h.symm)]
    rcases k with _ | k
    · exact (hk rfl).elim
    · rfl

/-- **A closed constellation with one class executes to one star with no rays**: if it has exactly
one class and every ray can be linked, its execution is presented by `[[]]`. -/
theorem execution_of_singleClass_of_linkable {Φ : RawConstellation signature}
    {B : Bool → Nat → Prop} (hsc : Φ.SingleClass B)
    (hlink : ∀ {i : Nat} (r : IndexedRay Φ i),
      ∃ d : DependencyEdge Φ B, d.source = i ∧ d.left.index.val = r.index.val) :
    (rayInjectiveExecutionRaw hMGU Φ B).PresentationEquivalent emptyStar := by
  obtain ⟨d₀, hd₀⟩ := hsc
  have h := rayInjectiveExecutionRaw_presentationEquivalent_of hMGU
    (code := fun _ => 0) (fun d d' _ => (hd₀ d).trans (hd₀ d').symm)
    (star := fun _ => noRays) (fun d => (entry_eq_empty_of_linkable hMGU hlink d).symm)
  rwa [ofFamily_const_zero d₀] at h

/-- **(c) A closed component at one stable site executes to one star with no rays**:
`Ex([±ℓ(s)] ⊎ [∓ℓ(t)])`, for the site colours, is presented by `[[]]`, for plain unifiable `s`
and `t`. -/
theorem closedPair_execution (hs : PlainTerm s) (ht : PlainTerm t) (hu : Unifiable s t) :
    (rayInjectiveExecutionRaw hMGU (closedPair c ℓ s t) selectStable).PresentationEquivalent
      emptyStar :=
  execution_of_singleClass_of_linkable hMGU (orthogonal_pair (c := c) (ℓ := ℓ) hs ht hu).2
    (closedPair_linkable hs ht hu)

/-- **The brief's instance**: `Ex([+ℓ(X)] ⊎ [−ℓ(Y)])` is presented by `[[]]`. -/
theorem closedPair_execution_XY :
    (rayInjectiveExecutionRaw hMGU
        ((oneRay true ℓ X).disjointUnion (oneRay false ℓ (.var 1))) selectStable).PresentationEquivalent
      emptyStar :=
  closedPair_execution hMGU (c := true) plainTerm_X (.var 1) (unifiable_X _)

/-- **(d) The executed closed component still counts as one class beside any `Ψ`**:
`Ex([±ℓ(s)] ⊎ [∓ℓ(t)]) ⊎ Ψ` has exactly one class exactly when `Ψ` has none. -/
theorem closedPair_execution_union_singleClass_iff (hs : PlainTerm s) (ht : PlainTerm t)
    (hu : Unifiable s t) (Ψ : RawConstellation signature) (B : Bool → Nat → Prop) :
    ((rayInjectiveExecutionRaw hMGU (closedPair c ℓ s t) selectStable).disjointUnion Ψ).SingleClass
      B ↔ Ψ.NoClass B := by
  obtain ⟨e⟩ := closedPair_execution hMGU (c := c) (ℓ := ℓ) hs ht hu
  rw [← emptyStar_union_singleClass_iff Ψ B]
  exact ⟨fun h => h.of_presentationEquiv (e.disjointUnion (.refl Ψ)),
    fun h => h.of_presentationEquiv (e.disjointUnion (.refl Ψ)).symm⟩

end ClosedPair

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
