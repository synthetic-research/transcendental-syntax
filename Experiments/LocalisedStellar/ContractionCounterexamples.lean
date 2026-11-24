import Experiments.LocalisedStellar.FrozenWires

/-!
# The localised stellar model: the hypotheses of the contraction theorems

Counterexamples that bound the contraction theorems of the frozen-cut package, in the localised
stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`): none of the
hypotheses below can be dropped. Like the rest of the model, this is an experimental alternative in
the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in
the main library.

**What it proves.**
- *A selection with other links* (`selection_not_equivalent`). That every link is at a selected site
  is needed in `execution_selectStable_equiv_contracted` (`LocalisedStellar.SelectionIndependence`):
  for the pair `[+ℓ(X)] ⊎ [−ℓ(X)]`, the execution with every stable site selected has no ray, every
  ray being linked, and the execution for no site is the pair.
  ```lean
  theorem selection_not_equivalent
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (ℓ : StableSite) :
      ¬ (rayInjectiveExecutionRaw hMGU (linkedPair ℓ) selectStable).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (linkedPair ℓ) (siteColours (fun _ => False)))
  ```
- *A side with a ray at the other interface* (`left_needs_noSelectedRay`). That `Ω` has no ray at
  `L_A` is needed in `frozenCut_left` (`LocalisedStellar.CutCoherence`), and no link across is not
  enough: for `Φ = Ψ = ∅` and `Ω = [+ℓ(X)]`, with `ℓ` at `L_A` and not at `L_B`, cutting at `A` and
  then at `B` keeps the ray of `Ω`, and the frozen contraction at both freezes it.
- *Joint solvability* (`solvability_needed`). For `Φ = [+a(l)]`, `Ψ = [−a(X), −b(X)]` and
  `Ω = [+b(r)]`, with `L_A = a` and `L_B = b`, every hypothesis of `two_cuts_of_forest`
  (`LocalisedStellar.CutCoherence`) holds but joint solvability, and the links at each interface
  alone are a solvable forest. The frozen contraction at both has no ray; the two cuts in turn, in
  each order, have one, since the first cut sends `X` to its constant and loses the second link; and
  the two orders differ, the frozen rays of one being at `b` and those of the other at `a`.
- *The survival of a ray with no partner* (`survival_needs_solvable`). In a solvable forest every
  ray with no partner survives in the contraction (`contracted_rayRef_of_free`,
  `LocalisedStellar.ForestContraction`); not without the solution. For
  `[+m(l)] ⊎ [−m(X), −n(X), +d(X)]` and `[+n(r)]`, located, of bounded support, with at most one
  partner per ray and no cycle for every selection of stable colours, the ray `+d(X)` has no partner
  and is not at the cut, and the frozen cut at `m` and `n` has no site ray at all.
- *Two links with no joint solution* (`twoLinkPath`). The configuration of the last two: a star
  linked at `a` to `[+a(c)]` and at `b` to `[+b(c')]`. It is located, of bounded support, with at
  most one partner per ray and no cycle for every selection of stable colours
  (`twoLinkPath_partner`, `twoLinkPath_acyclic`), a solvable forest at each interface alone
  (`twoLinkPath_forest_left`, `twoLinkPath_forest_right`), and with no class for both when `c` and
  `c'` are closed and different (`twoLinkPath_no_class`).

**The proof** (#58 issuecomment-7129047558, its C5, and issuecomment-7130001595, its C7). Every ray
of a contraction is the instance of a ray with no partner at a free port of its class
(`exists_free_of_contracted_rayRef`, `LocalisedStellar.FrozenWires`). So where every ray has a
partner there is none, and where no class exists there is none either: a class at the middle star of
`twoLinkPath` would solve `X = c` and `X = c'` at its vertex (`vertexSubst_eq_of_link`). A
constellation with no two dual rays is only frozen (`frozenContraction_of_noDual`,
`LocalisedStellar.FrozenWires`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction, and its
  correct saturated classes.
- Item 2 [H4]: located rays and their links.
- Item 3: the selection, of every stable site or of the colours of some sites.
No universe, orthogonality, behaviour or test enters.

**Changes from the research proofs.** The statements are those of the probes, with the probe's
`siteOr` the main library's `sitesUnion`, its `unΨ` named `negPair`, and the assumption on
unification first in `solvability_needed` and `survival_needs_solvable`, where the probes put it
after the sites. Their configurations share one set of facts (`twoLinkPath`, with the other rays of
the middle star as a list), which the probes prove twice. The probe's `dual_site` is
`dual_siteColours`. The first cuts are read off the classes' solutions (`negPair_cut_left`,
`negPair_cut_right`), where the probe exchanges the two sides of the second.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** The probe's examples of a frozen ray that the next cut instantiates
(`plain_ray_carried`, `ex_instantiated` and the configuration beside them) are not promoted. The
other results that bound the model stay where they bound: the unrestricted cut rule
(`naive_cut_fails`, `LocalisedStellar.Cut`), completeness on an unbalanced sequent
(`negLeavesLinking_mem_sequent`, `LocalisedStellar.BalancedCompleteness`) and associativity on
arbitrary behaviours (`par_not_assoc`, `tensor_not_assoc`, `LocalisedStellar.Associativity`).
Statements of the research probes `Probe/FrozenCutSelection.lean` (its `selection_not_equivalent`),
`Probe/FrozenCutCoherenceExamples.lean` (its hypotheses) and `Probe/ExternalCoverageExamples.lean`,
of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Rays at sites -/

section Sites

/-- **A one-ray constellation has no ray with a colour of `K`** when its site is not in `K`. -/
theorem noSelectedRay_oneRay {K : StableSite → Prop} {b : Bool} {m : StableSite}
    {t : Term signature} (ht : PlainTerm t) (h : ¬ K m) :
    (oneRay b m t).NoSelectedRay (siteColours K) := fun r hr => by
  rw [(oneRay_rayRef r.rayRef_eq).2.2] at hr
  exact h ((hasSelectedColour_siteRay_iff ht).mp hr)

/-- **Two site rays at one site of `L`, of opposite signs, with unifiable payloads, are linked** for
the colours of `L`. -/
theorem dual_siteColours {L : StableSite → Prop} {s : Bool} {ℓ : StableSite} {t u : Term signature}
    (hℓ : L ℓ) (ht : PlainTerm t) (hu : PlainTerm u) (htu : Unifiable t u) :
    Dual (siteColours L) (siteRay s ℓ t) (siteRay (!s) ℓ u) :=
  ⟨(hasSelectedColour_siteRay_iff ht).mpr hℓ, (hasSelectedColour_siteRay_iff hu).mpr hℓ,
    ((dual_siteRay_iff ht hu).mpr ⟨by simp, rfl, htu⟩).2.2⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A link to a closed payload fixes the variable of a star**: if the star at a vertex of a class
has the ray `−ℓ(X)`, linked to a ray `+ℓ(c)` with `c` closed, the solution at the vertex sends `X`
to `c`. -/
theorem vertexSubst_eq_of_link {R : RawConstellation signature} {B : Bool → Nat → Prop}
    (hone : R.AtMostOnePartner B) (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount} {p j q : Nat} {ℓ : StableSite}
    {c : Term signature} (hc : PlainTerm c) (hcl : ∀ θ, Term.subst θ c = c)
    (hx : R.rayRef (d.onRaw.presentation.map.vertex v) p = some (siteRay false ℓ X))
    (hy : R.rayRef j q = some (siteRay true ℓ c))
    (hd : Dual B (siteRay false ℓ X) (siteRay true ℓ c)) :
    vertexSubst hMGU d v 0 = c := by
  obtain ⟨w, -, e⟩ := vertexSubst_solves hMGU hone d hx hy hd
  rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc, hcl] at e
  injection e with _ h
  exact congrFun h ⟨0, arity_site ℓ⟩

end Sites

/-! ## Selections with other links -/

section Selection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The pair `[+ℓ(X)] ⊎ [−ℓ(X)]`, linked at the site `ℓ` for every stable colour. -/
abbrev linkedPair (ℓ : StableSite) : RawConstellation signature :=
  (oneRay true ℓ X).disjointUnion (oneRay false ℓ X)

/-- **The hypothesis on the links of `execution_selectStable_equiv_contracted` is needed**: for the
pair `[+ℓ(X)] ⊎ [−ℓ(X)]`, linked at `ℓ`, the execution with every stable site selected has no ray,
every ray being linked, while the execution for no site (`siteColours (fun _ => False)`, so with no
link selected) is the pair itself; no equivalence of presentations relates them. -/
theorem selection_not_equivalent (ℓ : StableSite) :
    ¬ (rayInjectiveExecutionRaw hMGU (linkedPair ℓ) selectStable).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (linkedPair ℓ) (siteColours (fun _ => False))) := by
  rintro ⟨e⟩
  have u := rayInjectiveExecutionRaw_unlinked hMGU (R := linkedPair ℓ)
    (S := siteColours (fun _ => False)) fun d =>
      not_hasSelectedColour_none (HasSelectedColour.mono (fun _ _ ⟨_, h, _⟩ => h) d.dual.1)
  obtain ⟨c⟩ := execution_equiv_contracted hMGU (R := linkedPair ℓ) (B := selectStable)
  obtain ⟨k, p, π, hr⟩ := exists_ray_of_equivalent ⟨u.symm.trans (e.symm.trans c)⟩
    (rayRef_oneRay_union_zero (c := true) (ℓ := ℓ) (s := X) (Φ := oneRay false ℓ X))
  rw [contracted_rayRef_eq_none hMGU (fun a x hx => ?_)] at hr
  · cases hr
  have hd : Dual selectStable (siteRay true ℓ X) (siteRay false ℓ X) :=
    (dual_siteRay_iff plainTerm_X plainTerm_X).mpr ⟨rfl, rfl, unifiable_X X⟩
  rcases rayRef_oneRay_pair (c := true) hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨(1, 0), _, rayRef_oneRay_union_odd (k := 0) (p := 0), hd⟩
  · exact ⟨(0, 0), _, rayRef_oneRay_union_zero, hd.symm⟩

end Selection

/-! ## A side with a ray at the other interface -/

section Left

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The hypothesis on `Ω` in `frozenCut_left` is needed**, and no link across is not enough: for
`Φ = Ψ = ∅` and `Ω = [+ℓ(X)]`, with `ℓ` in `L_A` and not in `L_B`, the configuration is located and
a solvable forest, with no link across (none at all), but cutting `A` first and then `B` keeps `Ω`'s
ray live, while the simultaneous frozen contraction freezes it. -/
theorem left_needs_noSelectedRay {ℓ : StableSite} {LA LB : StableSite → Prop} (hA : LA ℓ)
    (hB : ¬ LB ℓ) :
    let O := emptyConstellation signature
    let Ω := oneRay true ℓ X
    Located (fun _ => True) ((O.disjointUnion O).disjointUnion Ω) ∧
      (O.disjointUnion O).NoLinkAcross Ω (siteColours LA) ∧
      (∃ N, SolvableForest ((O.disjointUnion O).disjointUnion Ω)
        (siteColours (sitesUnion LA LB)) N) ∧
      ¬ (frozenCut hMGU LB (frozenCut hMGU LA O O) Ω).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion LA LB) ((O.disjointUnion O).disjointUnion Ω)) := by
  intro O Ω
  have hO : ∀ {k p : Nat}, (O.disjointUnion O).rayRef k p = none := fun {k p} => by
    rw [RawConstellation.rayRef_disjointUnion]
    split <;> rfl
  have hrays : ∀ {k p : Nat} {x : Term signature},
      ((O.disjointUnion O).disjointUnion Ω).rayRef k p = some x → x = siteRay true ℓ X := by
    intro k p x hx
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_disjointUnion_of_even e, hO] at hx
      cases hx
    · rw [rayRef_disjointUnion_of_odd e] at hx
      exact (oneRay_rayRef hx).2.2
  have hno : ∀ {B : Bool → Nat → Prop}, (∀ p f, B p f → selectStable p f) →
      ∀ {k p k' p' : Nat} {x y : Term signature},
        ((O.disjointUnion O).disjointUnion Ω).rayRef k p = some x →
        ((O.disjointUnion O).disjointUnion Ω).rayRef k' p' = some y → ¬ Dual B x y := by
    intro B hB k p k' p' x y hx hy hd
    rw [hrays hx, hrays hy] at hd
    exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp (Dual.mono hB hd)).1 (by decide)
  have hle := siteColours_le_selectStable (sitesUnion LA LB)
  refine ⟨fun k p x hx => .inl ⟨true, ℓ, X, trivial, plainTerm_X, hrays hx⟩,
    fun r _ => ?_, ⟨2, ⟨fun i hi => ?_, fun r s _ hd _ => (hno hle r.rayRef_eq s.rayRef_eq hd).elim,
      fun t _ _ _ => ?_, fun _ => Term.var,
      fun r s hd => (hno hle r.rayRef_eq s.rayRef_eq hd).elim⟩⟩, fun ⟨h⟩ => ?_⟩
  · have hr := r.rayRef_eq
    rw [hO] at hr
    cases hr
  · rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [isSome_disjointUnion_of_even e] at hi
      unfold RawConstellation.disjointUnion at hi
      split at hi <;> simp [O, emptyConstellation] at hi
    · rw [isSome_disjointUnion_of_odd e] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
  · obtain ⟨v, v', ha, hb, hd⟩ := t.linkedRefs
    exact hno hle ha hb hd
  · -- the first side keeps the ray of `Ω`: the first cut has no ray
    have hZ : ∀ {k p : Nat}, (frozenCut hMGU LA O O).rayRef k p = none := fun {k p} => by
      cases h' : (frozenCut hMGU LA O O).rayRef k p with
      | none => rfl
      | some y =>
          obtain ⟨z, hz, -⟩ := exists_rayRef_of_freeze h'
          rw [contracted_rayRef_eq_none hMGU (fun a x hx => by rw [hO] at hx; cases hx)] at hz
          cases hz
    have hsel : ((frozenCut hMGU LA O O).disjointUnion Ω).NoSelectedRay (siteColours LB) :=
      RawConstellation.NoSelectedRay.disjointUnion (fun r => by
        have hr := r.rayRef_eq
        rw [hZ] at hr
        cases hr) (noSelectedRay_oneRay plainTerm_X hB)
    obtain ⟨e₁⟩ := (frozenContraction_equiv_self_iff hMGU (L := LB)
      (Y := (frozenCut hMGU LA O O).disjointUnion Ω)).mpr hsel
    have hno' : ((frozenCut hMGU LA O O).disjointUnion Ω).NoSelectedRay
        (siteColours (sitesUnion LA LB)) :=
      noSelectedRay_congr ⟨(e₁.symm.trans h).symm⟩ (noSelectedRay_freeze _ _)
    have h1 : ((frozenCut hMGU LA O O).disjointUnion Ω).rayRef 1 0 = some (siteRay true ℓ X) := by
      rw [rayRef_disjointUnion_of_odd (by decide)]
      rfl
    obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef h1
    exact hno' r (hr ▸ (hasSelectedColour_siteRay_iff plainTerm_X).mpr (.inl hA))

end Left

/-! ## Two links with no joint solution -/

section Path

variable {a b : StableSite} {c c' : Term signature} {xs : List (Term signature)}

/-- **`[+a(c)]`, `[−a(X), −b(X), …]` and `[+b(c')]`, side by side**: the middle star is linked to
the first at `a` and to the last at `b`, and its other rays are those of `xs`. -/
abbrev twoLinkPath (a b : StableSite) (c c' : Term signature) (xs : List (Term signature)) :
    RawConstellation signature :=
  ((oneRay true a c).disjointUnion (RawConstellation.ofList
    [listStar (siteRay false a X :: siteRay false b X :: xs)])).disjointUnion (oneRay true b c')

theorem twoLinkPath_rays {k p : Nat} {x : Term signature}
    (h : (twoLinkPath a b c c' xs).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = siteRay true a c) ∨ (k = 1 ∧ p = 0 ∧ x = siteRay true b c') ∨
      (k = 2 ∧ p = 0 ∧ x = siteRay false a X) ∨ (k = 2 ∧ p = 1 ∧ x = siteRay false b X) ∨
      (k = 2 ∧ 2 ≤ p ∧ x ∈ xs) := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_disjointUnion_of_even e] at h
    rcases rayRef_oneRay_union h with ⟨h0, rfl, rfl⟩ | ⟨h1, h⟩
    · exact .inl ⟨by omega, rfl, rfl⟩
    · rw [rayRef_ofList_listStar] at h
      split at h
      · rename_i h2
        have hk : k = 2 := by omega
        rcases p with _ | _ | p
        · exact .inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩))
        · exact .inr (.inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)))
        · exact .inr (.inr (.inr (.inr ⟨hk, by omega, List.mem_of_getElem? (by simpa using h)⟩)))
      · cases h
  · rw [rayRef_disjointUnion_of_odd e] at h
    obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inr (.inl ⟨by omega, rfl, rfl⟩)

theorem twoLinkPath_star {i : Nat} (hi : ((twoLinkPath a b c c' xs) i).isSome) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [isSome_disjointUnion_of_even e] at hi
    rcases isSome_oneRay_union hi with h | ⟨h1, h2⟩
    · omega
    · have := RawConstellation.ofList_isSome_iff.mp h2
      simp at this
      omega
  · rw [isSome_disjointUnion_of_odd e] at hi
    have := RawConstellation.ofList_isSome_iff.mp hi
    simp at this
    omega

theorem twoLinkPath_supportBelow : (twoLinkPath a b c c' xs).SupportBelow 3 := fun i hi => by
  rcases twoLinkPath_star hi with rfl | rfl | rfl <;> omega

variable (hc : PlainTerm c) (hc' : PlainTerm c')
  (hxs : ∀ x ∈ xs, ∃ d t, x = siteRay true d t ∧ PlainTerm t ∧ d ≠ a ∧ d ≠ b)
include hc hc' hxs

/-- **Its rays are site rays**, with their signs and sites. -/
theorem twoLinkPath_siteRays {k p : Nat} {x : Term signature}
    (h : (twoLinkPath a b c c' xs).rayRef k p = some x) :
    ∃ s ℓ t, x = siteRay s ℓ t ∧ PlainTerm t ∧ ((k = 0 ∧ p = 0 ∧ s = true ∧ ℓ = a) ∨
      (k = 1 ∧ p = 0 ∧ s = true ∧ ℓ = b) ∨ (k = 2 ∧ p = 0 ∧ s = false ∧ ℓ = a) ∨
      (k = 2 ∧ p = 1 ∧ s = false ∧ ℓ = b) ∨ (s = true ∧ ℓ ≠ a ∧ ℓ ≠ b)) := by
  rcases twoLinkPath_rays h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨-, -, hx⟩
  · exact ⟨true, a, c, rfl, hc, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨true, b, c', rfl, hc', .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨false, a, X, rfl, plainTerm_X, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
  · exact ⟨false, b, X, rfl, plainTerm_X, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
  · obtain ⟨d, t, rfl, ht, hda, hdb⟩ := hxs x hx
    exact ⟨true, d, t, rfl, ht, .inr (.inr (.inr (.inr ⟨rfl, hda, hdb⟩)))⟩

/-- **Its two links**: at `a`, between the first star and the middle one, and at `b`, between the
middle star and the last. -/
theorem twoLinkPath_links (hab : a ≠ b) {m n : Nat × Nat} {x y : Term signature}
    (hm : (twoLinkPath a b c c' xs).rayRef m.1 m.2 = some x)
    (hn : (twoLinkPath a b c c' xs).rayRef n.1 n.2 = some y) (hd : Dual selectStable x y) :
    (m = (0, 0) ∧ n = (2, 0)) ∨ (m = (2, 0) ∧ n = (0, 0)) ∨ (m = (1, 0) ∧ n = (2, 1)) ∨
      (m = (2, 1) ∧ n = (1, 0)) := by
  obtain ⟨i, p⟩ := m
  obtain ⟨j, q⟩ := n
  obtain ⟨s, ℓ, t, rfl, ht, h₁⟩ := twoLinkPath_siteRays hc hc' hxs hm
  obtain ⟨s', ℓ', t', rfl, ht', h₂⟩ := twoLinkPath_siteRays hc hc' hxs hn
  obtain ⟨hs, rfl, -⟩ := (dual_siteRay_iff ht ht').mp hd
  rcases h₁ with ⟨rfl, rfl, rfl, e₁⟩ | ⟨rfl, rfl, rfl, e₁⟩ | ⟨rfl, rfl, rfl, e₁⟩ |
      ⟨rfl, rfl, rfl, e₁⟩ | ⟨rfl, n₁, n₁'⟩ <;>
    rcases h₂ with ⟨rfl, rfl, rfl, e₂⟩ | ⟨rfl, rfl, rfl, e₂⟩ | ⟨rfl, rfl, rfl, e₂⟩ |
      ⟨rfl, rfl, rfl, e₂⟩ | ⟨rfl, n₂, n₂'⟩ <;>
    first
    | decide
    | exact absurd hs (by decide)
    | exact absurd (e₁.symm.trans e₂) hab
    | exact absurd (e₂.symm.trans e₁) hab
    | exact absurd e₂ n₁
    | exact absurd e₂ n₁'
    | exact absurd e₁ n₂
    | exact absurd e₁ n₂'

/-- **At most one partner per ray**, for every selection of stable colours. -/
theorem twoLinkPath_partner (hab : a ≠ b) {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) : (twoLinkPath a b c c' xs).AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_linked]
  rintro m n n' ⟨_, _, hm, hn, hd⟩ ⟨_, _, hm', hn', hd'⟩
  rcases twoLinkPath_links hc hc' hxs hab hm hn (Dual.mono hS hd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases twoLinkPath_links hc hc' hxs hab hm' hn' (Dual.mono hS hd') with
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    simp_all

/-- **No cycle**, for every selection of stable colours: the middle star at rank `0`, the two others
at rank `1`. -/
theorem twoLinkPath_acyclic (hab : a ≠ b) {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) : DependencyAcyclic (twoLinkPath a b c c' xs) S := by
  have links : ∀ {m n : Nat × Nat}, (twoLinkPath a b c c' xs).LinkedRefs S m n →
      (m = (0, 0) ∧ n = (2, 0)) ∨ (m = (2, 0) ∧ n = (0, 0)) ∨ (m = (1, 0) ∧ n = (2, 1)) ∨
        (m = (2, 1) ∧ n = (1, 0)) := fun ⟨_, _, hm, hn, hd⟩ =>
    twoLinkPath_links hc hc' hxs hab hm hn (Dual.mono hS hd)
  refine DependencyAcyclic.of_rank (twoLinkPath_partner hc hc' hxs hab hS)
    (fun k => if k = 2 then 0 else 1) ?_ ?_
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

/-- **Located**, at its sites. -/
theorem twoLinkPath_located : Located (fun _ => True) (twoLinkPath a b c c' xs) :=
    fun _ _ _ hx => by
  obtain ⟨s, ℓ, t, rfl, ht, -⟩ := twoLinkPath_siteRays hc hc' hxs hx
  exact .inl ⟨s, ℓ, t, trivial, ht, rfl⟩

omit hxs in
/-- **The links at one interface alone are a solvable forest**, at `a` with `X` sent to `c`. -/
theorem twoLinkPath_forest_left (hxs : ∀ x ∈ xs, ∃ d t, x = siteRay true d t ∧ PlainTerm t ∧
    d ≠ a ∧ d ≠ b) (hab : a ≠ b) (hcl : ∀ θ, Term.subst θ c = c) :
    SolvableForest (twoLinkPath a b c c' xs) (siteColours (· = a)) 3 := by
  refine ⟨twoLinkPath_supportBelow,
    twoLinkPath_partner hc hc' hxs hab (siteColours_le_selectStable _),
    twoLinkPath_acyclic hc hc' hxs hab (siteColours_le_selectStable _), fun _ _ => c,
    linksSolvedBySubstitutions_of_refs (Φ := twoLinkPath a b c c' xs) (S := siteColours (· = a))
      (κ := fun _ _ => c) fun m n x y hm hn hd => ?_⟩
  have hX : Term.subst (fun _ => c) X = c := rfl
  have r₁ : (twoLinkPath a b c c' xs).rayRef 0 0 = some (siteRay true a c) := rfl
  have r₂ : (twoLinkPath a b c c' xs).rayRef 2 0 = some (siteRay false a X) := rfl
  have r₃ : (twoLinkPath a b c c' xs).rayRef 2 1 = some (siteRay false b X) := rfl
  have r₄ : (twoLinkPath a b c c' xs).rayRef 1 0 = some (siteRay true b c') := rfl
  rcases twoLinkPath_links hc hc' hxs hab hm hn (Dual.mono (siteColours_le_selectStable _) hd) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases r₁.symm.trans hm
    cases r₂.symm.trans hn
    rw [subst_underlying_siteRay _ _ _ hc, subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]
  · cases r₂.symm.trans hm
    cases r₁.symm.trans hn
    rw [subst_underlying_siteRay _ _ _ hc, subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]
  · cases r₄.symm.trans hm
    exact absurd ((hasSelectedColour_siteRay_iff hc').mp hd.1) (Ne.symm hab)
  · cases r₃.symm.trans hm
    exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1) (Ne.symm hab)

omit hxs in
/-- **And at `b`**, with `X` sent to `c'`. -/
theorem twoLinkPath_forest_right (hxs : ∀ x ∈ xs, ∃ d t, x = siteRay true d t ∧ PlainTerm t ∧
    d ≠ a ∧ d ≠ b) (hab : a ≠ b) (hcl : ∀ θ, Term.subst θ c' = c') :
    SolvableForest (twoLinkPath a b c c' xs) (siteColours (· = b)) 3 := by
  refine ⟨twoLinkPath_supportBelow,
    twoLinkPath_partner hc hc' hxs hab (siteColours_le_selectStable _),
    twoLinkPath_acyclic hc hc' hxs hab (siteColours_le_selectStable _), fun _ _ => c',
    linksSolvedBySubstitutions_of_refs (Φ := twoLinkPath a b c c' xs) (S := siteColours (· = b))
      (κ := fun _ _ => c') fun m n x y hm hn hd => ?_⟩
  have hX : Term.subst (fun _ => c') X = c' := rfl
  have r₁ : (twoLinkPath a b c c' xs).rayRef 0 0 = some (siteRay true a c) := rfl
  have r₂ : (twoLinkPath a b c c' xs).rayRef 2 0 = some (siteRay false a X) := rfl
  have r₃ : (twoLinkPath a b c c' xs).rayRef 2 1 = some (siteRay false b X) := rfl
  have r₄ : (twoLinkPath a b c c' xs).rayRef 1 0 = some (siteRay true b c') := rfl
  rcases twoLinkPath_links hc hc' hxs hab hm hn (Dual.mono (siteColours_le_selectStable _) hd) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases r₁.symm.trans hm
    exact absurd ((hasSelectedColour_siteRay_iff hc).mp hd.1) hab
  · cases r₂.symm.trans hm
    exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1) hab
  · cases r₄.symm.trans hm
    cases r₃.symm.trans hn
    rw [subst_underlying_siteRay _ _ _ hc', subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]
  · cases r₃.symm.trans hm
    cases r₄.symm.trans hn
    rw [subst_underlying_siteRay _ _ _ hc', subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The joined links have no correct saturated class**, when `c` and `c'` are closed and
different: every star reaches the middle one, whose variable `X` would be `c` and `c'`. -/
theorem twoLinkPath_no_class (hab : a ≠ b) (hcl : ∀ θ, Term.subst θ c = c)
    (hcl' : ∀ θ, Term.subst θ c' = c') (hne : c ≠ c')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (twoLinkPath a b c c' xs))
      (siteColours (sitesUnion (· = a) (· = b)))) : False := by
  have hone : (twoLinkPath a b c c' xs).AtMostOnePartner
      (siteColours (sitesUnion (· = a) (· = b))) :=
    twoLinkPath_partner hc hc' hxs hab (siteColours_le_selectStable (sitesUnion (· = a) (· = b)))
  have d₁ : Dual (siteColours (sitesUnion (· = a) (· = b))) (siteRay true a c)
      (siteRay false a X) :=
    dual_siteColours (s := true) (.inl rfl) hc plainTerm_X (unifiable_X c).symm
  have d₂ : Dual (siteColours (sitesUnion (· = a) (· = b))) (siteRay true b c')
      (siteRay false b X) :=
    dual_siteColours (s := true) (.inr rfl) hc' plainTerm_X (unifiable_X c').symm
  have r₁ : (twoLinkPath a b c c' xs).rayRef 0 0 = some (siteRay true a c) := rfl
  have r₂ : (twoLinkPath a b c c' xs).rayRef 2 0 = some (siteRay false a X) := rfl
  have r₃ : (twoLinkPath a b c c' xs).rayRef 2 1 = some (siteRay false b X) := rfl
  have r₄ : (twoLinkPath a b c c' xs).rayRef 1 0 = some (siteRay true b c') := rfl
  let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  have hreach : (twoLinkPath a b c c' xs).LinkReach (siteColours (sitesUnion (· = a) (· = b)))
      (d.onRaw.presentation.map.vertex v₀) 2 := by
    rcases twoLinkPath_star (d.onRaw.presentation.map.vertexDefined v₀) with h | h | h <;> rw [h]
    · exact .tail .refl (RawConstellation.linked_of_rayRef (a := (0, 0)) (b := (2, 0)) r₁ r₂ d₁)
    · exact .tail .refl (RawConstellation.linked_of_rayRef (a := (1, 0)) (b := (2, 1)) r₄ r₃ d₂)
    · exact .refl
  obtain ⟨v, hv⟩ := exists_onRaw_vertex_of_linkReach hone d hreach
  have e₁ := vertexSubst_eq_of_link hMGU hone d hc hcl (v := v) (by rw [hv]; exact r₂) r₁ d₁.symm
  have e₂ := vertexSubst_eq_of_link hMGU hone d hc' hcl' (v := v) (by rw [hv]; exact r₃) r₄ d₂.symm
  exact hne (e₁.symm.trans e₂)

end Path

/-! ## The survival of a ray with no partner needs a solution -/

section Lost

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {m n d : StableSite}

/-- `[+m(l)]`, beside `[−m(X), −n(X), +d(X)]`. -/
abbrev lostLeft (m n d : StableSite) : RawConstellation signature :=
  (oneRay true m (branchTerm .left)).disjointUnion
    (RawConstellation.ofList [listStar [siteRay false m X, siteRay false n X, siteRay true d X]])

/-- `[+n(r)]`. -/
abbrev lostRight (n : StableSite) : RawConstellation signature := oneRay true n (branchTerm .right)

/-- **The survival of a ray with no partner needs a solvable forest.**
`[+m(l)] ⊎ [−m(X), −n(X), +d(X)]` and `[+n(r)]`, at three distinct sites: located, of bounded
support, with at most one partner per ray and no cycle for every selection of stable colours, the
site colours of the cut among them, but with no joint solution for the links at `m` and `n`, since
`l ≠ r`. The first has the ray `+d(X)`, at a site `d` that is not cut, and the frozen cut at `m` and
`n` has no site ray at all. So `contracted_rayRef_of_free` needs the solvability of its forest. -/
theorem survival_needs_solvable (hmn : m ≠ n) (hdm : d ≠ m) (hdn : d ≠ n) :
    (Located (fun _ => True) (lostLeft m n d) ∧ Located (fun _ => True) (lostRight n)) ∧
      (((lostLeft m n d).disjointUnion (lostRight n)).SupportBelow 3 ∧
        ∀ S : Bool → Nat → Prop, (∀ p f, S p f → selectStable p f) →
          ((lostLeft m n d).disjointUnion (lostRight n)).AtMostOnePartner S ∧
            DependencyAcyclic ((lostLeft m n d).disjointUnion (lostRight n)) S) ∧
      (HasSiteRay (lostLeft m n d) true d ∧ ¬ sitesUnion (· = m) (· = n) d) ∧
      ∀ s ℓ, ¬ HasSiteRay (frozenCut hMGU (sitesUnion (· = m) (· = n)) (lostLeft m n d)
        (lostRight n)) s ℓ := by
  have hl := plainTerm_branchTerm .left
  have hr := plainTerm_branchTerm .right
  have hxs : ∀ x ∈ [siteRay true d X], ∃ d' t, x = siteRay true d' t ∧ PlainTerm t ∧ d' ≠ m ∧
      d' ≠ n := by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨d, X, rfl, plainTerm_X, hdm, hdn⟩
  have hloc := twoLinkPath_located hl hr hxs
  refine ⟨⟨fun k p x hx => hloc (2 * k) p x (by rw [rayRef_disjointUnion_even]; exact hx),
    fun k p x hx => hloc (2 * k + 1) p x (by
      rw [rayRef_disjointUnion_of_odd (by omega), show (2 * k + 1) / 2 = k by omega]; exact hx)⟩,
    ⟨twoLinkPath_supportBelow, fun S hS => ⟨twoLinkPath_partner hl hr hxs hmn hS,
      twoLinkPath_acyclic hl hr hxs hmn hS⟩⟩, ⟨⟨1, 2, X, rfl⟩, fun h => h.elim hdm hdn⟩, ?_⟩
  rintro s ℓ ⟨k, p, t, h⟩
  obtain ⟨y, hy, -⟩ := exists_rayRef_of_freeze h
  obtain ⟨D, -⟩ := (contracted_rayRef_iff hMGU).mp hy
  exact twoLinkPath_no_class hl hr hxs hMGU hmn (fun θ => subst_branchTerm θ _)
    (fun θ => subst_branchTerm θ _) (fun h => absurd (branchTerm_injective h) (by decide)) D

end Lost

/-! ## Joint solvability is needed -/

section Unsolvable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {a b : StableSite}

/-- `[−a(X), −b(X)]`. -/
abbrev negPair (a b : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [siteRay false a X, siteRay false b X]]

/-- **`[−a(X), −b(X)]` and `[−b(X), −a(X)]` present one constellation.** -/
theorem negPair_swap (a b : StableSite) :
    (negPair a b).PresentationEquivalent (negPair b a) := by
  show (RawConstellation.ofList [listStar [_, _]]).PresentationEquivalent
    (RawConstellation.ofList [listStar [_, _]])
  rw [listStar_pair, listStar_pair]
  exact ⟨ofList_moveToEnd [] [] (binaryStar_swap _ _)⟩

/-- **A cut at `a` that fixes the variable**: cutting `[+a(c)]` against `[−a(X), −b(X)]` at `a`,
with `c` closed, sends `X` to `c`, and every ray of the frozen cut is `−b(c)`. -/
theorem negPair_cut_left (hab : a ≠ b) {c : Term signature} (hc : PlainTerm c)
    (hcl : ∀ θ, Term.subst θ c = c) {k p : Nat} {y : Term signature}
    (h : (frozenCut hMGU (· = a) (oneRay true a c) (negPair a b)).rayRef k p = some y) :
    y = siteRay false b c := by
  obtain ⟨z, hz, rfl⟩ := exists_rayRef_of_freeze h
  obtain ⟨d, q, x, hx, rfl, hno⟩ := exists_free_of_contracted_rayRef hMGU hz
  have hone : ((oneRay true a c).disjointUnion (negPair a b)).AtMostOnePartner
      (siteColours (· = a)) :=
    (RawConstellation.RayEmbedding.inl _ (oneRay true b c)).atMostOnePartner
      (twoLinkPath_partner (xs := []) hc hc (by simp) hab (siteColours_le_selectStable _))
  have r₀ : ((oneRay true a c).disjointUnion (negPair a b)).rayRef 0 0 =
      some (siteRay true a c) := rfl
  have r₁ : ((oneRay true a c).disjointUnion (negPair a b)).rayRef 1 0 =
      some (siteRay false a X) := rfl
  have d₀ : Dual (siteColours (· = a)) (siteRay true a c) (siteRay false a X) :=
    dual_siteColours (s := true) rfl hc plainTerm_X (unifiable_X c).symm
  rcases rayRef_oneRay_union hx with ⟨-, -, rfl⟩ | ⟨h1, hx'⟩
  · exact (hno (1, 0) _ r₁ d₀).elim
  rw [rayRef_ofList_listStar] at hx'
  split at hx'
  · rename_i h2
    have hk : (freeRayRef d q).1 = 1 := by omega
    rcases hp : (freeRayRef d q).2 with _ | _ | p'
    · rw [hp] at hx'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx'
      subst hx'
      exact (hno (0, 0) _ r₀ d₀.symm).elim
    · rw [hp] at hx'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx'
      subst hx'
      have hθ := vertexSubst_eq_of_link hMGU hone d hc hcl (v := (freePortAt d q).val.vertex)
        (p := 0) (by
          show ((oneRay true a c).disjointUnion (negPair a b)).rayRef (freeRayRef d q).1 0 = _
          rw [hk]
          rfl) r₀ d₀.symm
      show freezeRay (· = a) (siteRay false b (vertexSubst hMGU d _ 0)) = _
      rw [hθ]
      exact freezeRay_of_not_selected fun h => hab ((hasSelectedColour_siteRay_iff hc).mp h).symm
    · rw [hp] at hx'
      simp at hx'
  · cases hx'

/-- **And at `b`**: cutting `[−a(X), −b(X)]` against `[+b(c')]` at `b`, with `c'` closed, sends `X`
to `c'`, and every ray of the frozen cut is `−a(c')`. -/
theorem negPair_cut_right (hab : a ≠ b) {c' : Term signature} (hc' : PlainTerm c')
    (hcl' : ∀ θ, Term.subst θ c' = c') {k p : Nat} {y : Term signature}
    (h : (frozenCut hMGU (· = b) (negPair a b) (oneRay true b c')).rayRef k p = some y) :
    y = siteRay false a c' := by
  obtain ⟨z, hz, rfl⟩ := exists_rayRef_of_freeze h
  obtain ⟨d, q, x, hx, rfl, hno⟩ := exists_free_of_contracted_rayRef hMGU hz
  obtain ⟨e⟩ := negPair_swap a b
  have hone : ((negPair a b).disjointUnion (oneRay true b c')).AtMostOnePartner
      (siteColours (· = b)) :=
    RawConstellation.AtMostOnePartner.of_presentationEquiv
      ((RawConstellation.disjointUnion_comm _ _).trans
        (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl _)))
      ((RawConstellation.RayEmbedding.inl _ (oneRay true a c')).atMostOnePartner
        (twoLinkPath_partner (xs := []) hc' hc' (by simp) (Ne.symm hab)
          (siteColours_le_selectStable _)))
  have r₁ : ((negPair a b).disjointUnion (oneRay true b c')).rayRef 0 1 =
      some (siteRay false b X) := rfl
  have r₂ : ((negPair a b).disjointUnion (oneRay true b c')).rayRef 1 0 =
      some (siteRay true b c') := rfl
  have d₀ : Dual (siteColours (· = b)) (siteRay true b c') (siteRay false b X) :=
    dual_siteColours (s := true) rfl hc' plainTerm_X (unifiable_X c').symm
  rcases Nat.mod_two_eq_zero_or_one (freeRayRef d q).1 with e₀ | e₀
  · rw [rayRef_disjointUnion_of_even e₀, rayRef_ofList_listStar] at hx
    split at hx
    · rename_i h2
      have hk : (freeRayRef d q).1 = 0 := by omega
      rcases hp : (freeRayRef d q).2 with _ | _ | p'
      · rw [hp] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        have hθ := vertexSubst_eq_of_link hMGU hone d hc' hcl' (v := (freePortAt d q).val.vertex)
          (p := 1) (by
            show ((negPair a b).disjointUnion (oneRay true b c')).rayRef (freeRayRef d q).1 1 = _
            rw [hk]
            rfl) r₂ d₀.symm
        show freezeRay (· = b) (siteRay false a (vertexSubst hMGU d _ 0)) = _
        rw [hθ]
        exact freezeRay_of_not_selected fun h =>
          hab ((hasSelectedColour_siteRay_iff (L₁ := (· = b)) hc').mp h)
      · rw [hp] at hx
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact (hno (1, 0) _ r₂ d₀.symm).elim
      · rw [hp] at hx
        simp at hx
    · cases hx
  · rw [rayRef_disjointUnion_of_odd e₀] at hx
    obtain ⟨-, -, rfl⟩ := oneRay_rayRef hx
    exact (hno (0, 1) _ r₁ d₀).elim

/-- **Joint solvability is needed in the coherence of two cuts.** Let `Φ = [+a(l)]`,
`Ψ = [−a(X), −b(X)]`, `Ω = [+b(r)]`, `L_A = {a}` and `L_B = {b}`, with `a ≠ b`. All the hypotheses
of `two_cuts_of_forest` hold but joint solvability, and the links of each interface on their own are
a solvable forest. The simultaneous frozen contraction has no ray, while the two cuts in turn, in
each order, have one: the first cut sends the variable to its own constant, which loses the second
cut's link. And the two orders differ: the frozen rays of one are at `b`, and those of the other at
`a`. -/
theorem solvability_needed (hab : a ≠ b) :
    let Φ := oneRay true a (branchTerm .left)
    let Ψ := negPair a b
    let Ω := oneRay true b (branchTerm .right)
    let R := (Φ.disjointUnion Ψ).disjointUnion Ω
    (Located (fun _ => True) R ∧ Φ.NoSelectedRay (siteColours (· = b)) ∧
        Ω.NoSelectedRay (siteColours (· = a)) ∧ R.AtMostOnePartner selectStable ∧
        DependencyAcyclic R selectStable ∧ (∃ N, SolvableForest R (siteColours (· = a)) N) ∧
        ∃ N, SolvableForest R (siteColours (· = b)) N) ∧
      ¬ (frozenCut hMGU (· = b) (frozenCut hMGU (· = a) Φ Ψ) Ω).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion (· = a) (· = b)) R) ∧
      ¬ (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion (· = a) (· = b)) R) ∧
      ¬ (frozenCut hMGU (· = b) (frozenCut hMGU (· = a) Φ Ψ) Ω).PresentationEquivalent
        (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)) := by
  intro Φ Ψ Ω R
  have hl := plainTerm_branchTerm .left
  have hr := plainTerm_branchTerm .right
  have hcl : ∀ θ, Term.subst θ (branchTerm .left) = branchTerm .left :=
    fun θ => subst_branchTerm θ _
  have hcr : ∀ θ, Term.subst θ (branchTerm .right) = branchTerm .right :=
    fun θ => subst_branchTerm θ _
  have hxs : ∀ x ∈ ([] : List (Term signature)), ∃ d t, x = siteRay true d t ∧ PlainTerm t ∧
      d ≠ a ∧ d ≠ b := by simp
  have hlr : ¬ Unifiable (branchTerm .left) (branchTerm .right) := by
    rintro ⟨α, β, e⟩
    rw [subst_branchTerm, subst_branchTerm] at e
    exact absurd (branchTerm_injective e) (by decide)
  -- the simultaneous frozen contraction has no ray: every ray of `R` has a partner
  have hnone : ∀ {k p : Nat} {y : Term signature},
      (frozenContraction hMGU (sitesUnion (· = a) (· = b)) R).rayRef k p = some y → False := by
    intro k p y h
    obtain ⟨z, hz, -⟩ := exists_rayRef_of_freeze h
    rw [contracted_rayRef_eq_none hMGU (fun m x hx => ?_)] at hz
    · cases hz
    have d₁ := dual_siteColours (L := sitesUnion (· = a) (· = b)) (s := true) (.inl rfl) hl
      plainTerm_X (unifiable_X _).symm
    have d₂ := dual_siteColours (L := sitesUnion (· = a) (· = b)) (s := true) (.inr rfl) hr
      plainTerm_X (unifiable_X _).symm
    rcases twoLinkPath_rays (xs := []) hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, hx'⟩
    · exact ⟨(2, 0), _, rfl, d₁⟩
    · exact ⟨(2, 1), _, rfl, d₂⟩
    · exact ⟨(0, 0), _, rfl, d₁.symm⟩
    · exact ⟨(1, 0), _, rfl, d₂.symm⟩
    · cases hx'
  -- `A` first: the first cut has the rays `−b(l)`, not linked to `+b(r)`, which is frozen
  have hAB : HasPlainSiteRay (frozenCut hMGU (· = b) (frozenCut hMGU (· = a) Φ Ψ) Ω) b := by
    have key : ∀ {k p : Nat} {x : Term signature},
        ((frozenCut hMGU (· = a) Φ Ψ).disjointUnion Ω).rayRef k p = some x →
          x = siteRay false b (branchTerm .left) ∨ x = siteRay true b (branchTerm .right) := by
      intro k p x hx
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · rw [rayRef_disjointUnion_of_even e] at hx
        exact .inl (negPair_cut_left hMGU hab hl hcl hx)
      · rw [rayRef_disjointUnion_of_odd e] at hx
        exact .inr (oneRay_rayRef hx).2.2
    obtain ⟨e⟩ := frozenContraction_of_noDual hMGU (· = b)
      (R := (frozenCut hMGU (· = a) Φ Ψ).disjointUnion Ω) fun hx hy hd => by
        rcases key hx with rfl | rfl <;> rcases key hy with rfl | rfl <;>
          first
          | exact absurd ((dual_siteRay_iff hl hl).mp hd).1 (by decide)
          | exact hlr ((dual_siteRay_iff hl hr).mp hd).2.2
          | exact hlr ((dual_siteRay_iff hr hl).mp hd).2.2.symm
          | exact absurd ((dual_siteRay_iff hr hr).mp hd).1 (by decide)
    refine HasPlainSiteRay.of_equivalent ⟨e.symm⟩ ⟨1, 0, branchTerm .right, hr, ?_⟩
    rw [freeze, RawConstellation.rayRef_mapRays, rayRef_disjointUnion_of_odd (by decide)]
    show some (freezeRay (· = b) (siteRay true b (branchTerm .right))) = _
    rw [freezeRay_siteRay (L := (· = b)) hr rfl]
  -- `B` first: the first cut has the rays `−a(r)`, not linked to `+a(l)`; both are frozen
  have keyBA : ∀ {k p : Nat} {x : Term signature},
      (Φ.disjointUnion (frozenCut hMGU (· = b) Ψ Ω)).rayRef k p = some x →
        x = siteRay true a (branchTerm .left) ∨ x = siteRay false a (branchTerm .right) := by
    intro k p x hx
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_disjointUnion_of_even e] at hx
      exact .inl (oneRay_rayRef hx).2.2
    · rw [rayRef_disjointUnion_of_odd e] at hx
      exact .inr (negPair_cut_right hMGU hab hr hcr hx)
  obtain ⟨eBA⟩ := frozenContraction_of_noDual hMGU (· = a)
    (R := Φ.disjointUnion (frozenCut hMGU (· = b) Ψ Ω)) fun hx hy hd => by
      rcases keyBA hx with rfl | rfl <;> rcases keyBA hy with rfl | rfl <;>
        first
        | exact absurd ((dual_siteRay_iff hl hl).mp hd).1 (by decide)
        | exact hlr ((dual_siteRay_iff hl hr).mp hd).2.2
        | exact hlr ((dual_siteRay_iff hr hl).mp hd).2.2.symm
        | exact absurd ((dual_siteRay_iff hr hr).mp hd).1 (by decide)
  have hBA₁ : ∃ k p y, (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)).rayRef k p =
      some y := by
    have h0 : (freeze (· = a) (Φ.disjointUnion (frozenCut hMGU (· = b) Ψ Ω))).rayRef 0 0 =
        some (freezeRay (· = a) (siteRay true a (branchTerm .left))) := by
      rw [freeze, RawConstellation.rayRef_mapRays, rayRef_disjointUnion_of_even (by decide)]
      rfl
    obtain ⟨k, p, π, h⟩ := exists_ray_of_equivalent ⟨eBA.symm⟩ h0
    exact ⟨k, p, _, h⟩
  have hBA₂ : ¬ HasPlainSiteRay (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)) b :=
    fun h => by
      obtain ⟨k, p, u, -, hy⟩ := h.of_equivalent ⟨eBA⟩
      rw [freeze, RawConstellation.rayRef_mapRays] at hy
      obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hy
      rcases keyBA hx with rfl | rfl
      · rw [freezeRay_siteRay (L := (· = a)) hl rfl] at he
        exact hab (unaryApp_site_inj he).1
      · rw [freezeRay_siteRay (L := (· = a)) hr rfl] at he
        exact hab (unaryApp_site_inj he).1
  refine ⟨⟨twoLinkPath_located hl hr hxs, noSelectedRay_oneRay (K := (· = b)) hl hab,
    noSelectedRay_oneRay (K := (· = a)) hr (Ne.symm hab),
    twoLinkPath_partner hl hr hxs hab fun _ _ h => h,
    twoLinkPath_acyclic hl hr hxs hab fun _ _ h => h,
    ⟨3, twoLinkPath_forest_left hl hr hxs hab hcl⟩,
    ⟨3, twoLinkPath_forest_right hl hr hxs hab hcr⟩⟩,
    fun ⟨h⟩ => ?_, fun ⟨h⟩ => ?_, fun ⟨h⟩ => ?_⟩
  · obtain ⟨k, p, u, -, hu⟩ := hAB
    obtain ⟨_, _, _, hy⟩ := exists_ray_of_equivalent ⟨h⟩ hu
    exact hnone hy
  · obtain ⟨k, p, y, hy⟩ := hBA₁
    obtain ⟨_, _, _, hy'⟩ := exists_ray_of_equivalent ⟨h⟩ hy
    exact hnone hy'
  · exact hBA₂ (hAB.of_equivalent ⟨h⟩)

end Unsolvable

end TranscendentalSyntax.MLL.LocalisedStellar
