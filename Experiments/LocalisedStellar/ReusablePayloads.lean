import Experiments.LocalisedStellar.ReusableShape

/-!
# The localised stellar model: D4's converse, the payloads and the signs

**D4, (i) ⇒ (iii): agent D's steps 6 and 7** (`copy_payloads`, `copy_signs`). Let `δ`, `ε` satisfy
D4 (i), `CounitCocomm hMGU A δ ε`: admissible arrows over `⊢ A^⊥, A, A` and `⊢ A^⊥` at the roots,
with the counit law at the second output and cocommutativity up to `~E`. By
`LocalisedStellar.ReusableShape`, the stars of `δ` holding the input leaves are the triples
`π@0, π@1, π@2`, one for each leaf route `π` of `A`, and `A` has no tensor. Here the payloads of
these triples are one variable each, the payloads of `ε` are variables, and every literal of `A` is
negative, so `A` is a `⅋` of negative literals: D4 (iii), `IsNegPar A`. The uniqueness of the
structure and D4 itself are in `LocalisedStellar.ReusableUniqueness`.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with their exact
hypotheses. Both are stated as `∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists
signature (Fin n)) (A : Formula) (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → …`:
`hMGU`, the library's assumption on unification, which every composite needs (the first explicit
argument of each of the module's 7 declarations that take it; it is never discharged), and D4 (i).
- Step 6, the payloads (`copy_payloads`): for every leaf route `π` of `A`, some variable `x` is
  `leafPayload δ (placedSign (copyPlacement A)) (.address (i, π))` for each `i < 3`, and some
  variable `w` is `leafPayload ε (placedSign (discardPlacement A)) (.address (0, π))`: one variable
  in each triple of `δ`, and a variable at each leaf of `ε` (D's generic point).
- Step 7, the signs (`copy_signs`): `IsNegPar A`, with the one inductive `IsNegPar` of
  `LocalisedStellar.NegParArrows` (PR E1).
- Two general tools, with their exact hypotheses.
  - `principalSubst_ne_of_free`, with the binders `(hMGU) {R} {N} {B}
    (H : SolvableForest R B N) {i} (hi : (R i).isSome) {z₀ x₀} (hzx : z₀ ≠ x₀) (hfree : …)`, where
    `hfree` says that `z₀` occurs in no ray of the star `i` that has a partner for `B`: then the
    principal substitution of that star sends `z₀` and `x₀` to different terms.
  - `not_two_positive_var`, with the binders `{Θ} {Ψ} (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (ha : IsAdmissibleArrow Θ Ψ) {k p p' z} {ℓ ℓ'} (hℓ : ℓ' ≠ ℓ)`, and the two rays
    `Ψ.rayRef k p = some (siteRay true ℓ (.var z))` and `Ψ.rayRef k p' = some (siteRay true ℓ'
    (.var z))`: no star of an admissible arrow has two positive rays, at distinct sites, with the
    same variable payload.

**The payloads, exactly.** `leafPayload Φ s ℓ` (`LocalisedStellar.AdmissibleShape`) is the payload
of a site ray of sign `s ℓ` at `ℓ` in `Φ`, chosen by Hilbert's `ε` with the witness `X`; with at
most one such ray it is that ray's payload (`leafPayload_eq`, `leafPayload_spec`). Admissible
arrows over a nonempty placement have exactly one site ray of the members' sign at each leaf (D's
note), so step 6 is about the actual payloads of `δ` and `ε`. `leafPayload_ofPairs` is a statement
about `leafPayload` too: its name keeps the probes' `payloadAt`, and does not refer to the model's
`payloadAt`.

**The proofs.**
- *Step 6*, D's argument, in the frozen contraction of the counit law's cut (`counit_cut_facts`):
  - the composite's block `{π@0, π@1}` carries one variable at both leaves (Fact 0 against the
    identity, whose payloads are all `X`: `counit_composite_payload`), so the principal
    substitution `θ` of the triple's star sends `δ`'s payloads `z` at `π@0` and `x` at `π@1` to
    one variable (`exists_origin_payload_frozen`, through the model's
    `frozenContraction_ray_origin`, and the renaming of each star by the presentation,
    `presentationEquiv_refMap`); so `z` and `x` are variables;
  - cocommutativity, through Fact 0 on `σ·δ` and `δ`, gives a permutation `ν` with `ν z = z`,
    `y = ν x` and `x = ν y`, `y` the payload at `π@2` (`counit_cocomm_payloads`);
  - `θ` separates two variables of a star when one is in no linked ray
    (`principalSubst_ne_of_free`: a family solving every link sends them apart, and it factors
    through `θ`, by the model's `exists_factor_principalSubst`); the only linked ray of the
    triple's star is at `π@2`, so `z = x`, and then `y = z`;
  - along the cut's wire of `π` (`counit_chain`), the principal solution sends `ε`'s payload to
    `θ y`, a variable, so `ε`'s payload is a variable.
- *Step 7*: at a positive literal the triple would hold two positive rays with one variable, which
  D's patterned test refutes (`not_two_positive_var`): the model's `exists_patternedTest`, with
  `l·r` at one of the two leaves and `r` elsewhere, makes a one-class tree with the member (the
  model's `placed_test_oneClassTree`), where the variable would take both values
  (`value_of_patterned_adm`, the model's `value_of_patterned` for an admissible member). With no
  tensor (step 5), `A` is a `⅋` of negative literals (`isNegPar_of`).

**Theorem D2 is not used.** Fact 0, one direction (`blocks_of_erasedEquivalent`,
`LocalisedStellar.AdmissibleShape`), is applied only to admissible arrows, whose shape D's note
(`admissibleShaped_of_isAdmissibleArrow`) proves: `δ`; `σ·δ`, admissible since the admissible
arrows are closed under the exchange (the model's `ClosedClass.act_mem` for
`isAdmissibleArrow_closed`); the counit law's composite, admissible since they are closed under
`repComp` (`counit_composite_isAdmissibleArrow`, the model's `repComp_mem`); and the identity
(`rootIdent_isAdmissibleArrow`). No congruence of `~E` under composition is used: the counit law and
cocommutativity are hypotheses. The module also uses `located_frame`, which
`LocalisedStellar.AdmissibleSeparation` hosts (see `LocalisedStellar.ReusableShape`).

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. D4's contract, as agent PP's package (§5) states it: `hMGU` is taken wherever a
composite occurs, and never discharged; composites are `repComp`; formulas are MLL formulas
without units; (i) is up to `~E` and (ii) up to `~ps`.

**What is not claimed.**
- Here: the uniqueness of the structure and D4 itself (`LocalisedStellar.ReusableUniqueness`).
- Closure under isomorphism (agent D's consequence), and uniqueness up to `~ps` under (i) alone.
- Anything about formulas with units, about composites other than `repComp`, or about a category of
  comonoids, comonoid morphisms or the naturality of copying.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: D4 is agent D's theorem in #58's research; no priority is claimed for it.

**The public surface.** All 25 declarations are public, and none is private, as the promotion's map
keeps them:
- the headlines: `copy_payloads` and `copy_signs`;
- the wiring of the counit law's cut: `mem_cutWirePairs_iff`, `counit_wire`, `discardRel`,
  `discardRel_moves`, `discardRel_map`, `leafSign_discard` and `counit_chain`;
- payloads in a frozen contraction: `exists_origin_payload_frozen` and `principalSubst_ne_of_free`;
- the payloads of the counit law and of cocommutativity: `leafPayload_ofPairs`, `rename_eq_var`,
  `eq_var_of_subst_eq_var`, `rootIdent_isAdmissibleArrow`, `counit_composite_isAdmissibleArrow`,
  `leaf_ident`, `leaf_copy`, `counit_composite_payload`, `relocate_holds_payload`,
  `counit_cocomm_payloads` and `cutSites_high`;
- the signs: `value_of_patterned_adm`, `not_two_positive_var` and `isNegPar_of`.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
`LocalisedStellar.ReusableUniqueness` builds on it.

**The records** (#58). Theorem D4 is agent D's, by hand (issuecomment-7224838632, §1). Agent L1
proved steps 6 and 7 in Lean in its phase 2 (issuecomment-7228101774), after steps 1–5 in its
phase 1 (issuecomment-7227598704). Review 32 (issuecomment-7235747978) decided to promote the R00
results; agent PP's package (issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's
addendum (issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The declarations come from the probe
`Probe/ReusablePayloads.lean` of branch `research/c3-r00-products` at 408998d (blob 0979b4f, last
changed in 86f8b23), with their statements and proofs unchanged but for the names: the probe's
namespace `MLL.ProbeR00` is the model's, `MLL.LocalisedStellar`, and the payload at a leaf is
`leafPayload` (PR E2's name for the probes' `payloadAt`, with `leafPayload_eq` and
`leafPayload_spec` for `payloadAt_eq` and `payloadAt_spec`). E4's own `payloadAt_ofPairs` follows
the same rule, as `leafPayload_ofPairs`. The statement propositions `D4PayloadStatement` and
`D4SignStatement` of `Probe/ReusableShape.lean` are not ported: they are written out as the types
of `copy_payloads` and `copy_signs`.

The module header is new. Docstrings are made exact, with no change to any statement: the two
steps carry their statements' docstrings, `leafPayload_ofPairs` says which payload it is about, and
"main's" model lemmas are the model's. Lines longer than 100 characters are broken, with no other
change.

**Imports.** The module imports `LocalisedStellar.ReusableShape`, which owns steps 1–5, and in whose
closure is every other module that owns a declaration the proofs use: in the model,
`ReusableObjects` (`CounitCocomm`), `NegParArrows` (`IsNegPar`), `AdmissibleShape` (`leafPayload`,
Fact 0, D's note), `AdmissibleSeparation` (`located_frame`), `VariableMembers`
(`exists_patternedTest`), `PlacementTrees` (`placed_test_oneClassTree`, `placedTests_universe`),
`ForestContraction` (the principal substitutions), `BlockFusion`, `ArrowOperad`
(`isAdmissibleArrow_closed`), `ArrowStarPolycategory`, `CutWirings`, `GNetConditions`,
`TestFrames` and `Core`, among others; in the main library, the constellations, placements, sites
and terms below them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

open Classical

/-! ## The wiring of the counit law's cut -/

section Wiring

theorem mem_cutWirePairs_iff : ∀ (A : Formula) (w w' : SequentVertex)
    {e : SignedSite × SignedSite}, e ∈ cutWirePairs A w w' ↔ ∃ π ∈ A.leafRoutes,
      e = ((isNegativeRoute A π, .address (w.1, w.2 ++ π)),
        (!isNegativeRoute A π, .address (w'.1, w'.2 ++ π)))
  | .atom _, w, w', e => by simp [cutWirePairs, Formula.leafRoutes, isNegativeRoute]
  | .negAtom _, w, w', e => by simp [cutWirePairs, Formula.leafRoutes, isNegativeRoute]
  | .tensor a b, w, w', e => by
      simp only [cutWirePairs, List.mem_append, mem_cutWirePairs_iff a, mem_cutWirePairs_iff b,
        Formula.leafRoutes, List.mem_map]
      constructor
      · rintro (⟨π, hπ, he⟩ | ⟨π, hπ, he⟩) <;>
          simp only [child, List.append_assoc, List.cons_append, List.nil_append] at he
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, he⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, he⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, he⟩
        · refine .inl ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
        · refine .inr ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
  | .par a b, w, w', e => by
      simp only [cutWirePairs, List.mem_append, mem_cutWirePairs_iff a, mem_cutWirePairs_iff b,
        Formula.leafRoutes, List.mem_map]
      constructor
      · rintro (⟨π, hπ, he⟩ | ⟨π, hπ, he⟩) <;>
          simp only [child, List.append_assoc, List.cons_append, List.nil_append] at he
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, he⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, he⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, he⟩
        · refine .inl ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
        · refine .inr ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he

/-- **The wire of a leaf in the counit law's cut**: one star with `π@2` and `π@3`, payloads `X`. -/
theorem counit_wire {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ j, (wiring A (2, []) (3, [])).rayRef j 0 =
        some (siteRay (isNegativeRoute A π) (.address (2, π)) X) ∧
      (wiring A (2, []) (3, [])).rayRef j 1 =
        some (siteRay (!isNegativeRoute A π) (.address (3, π)) X) := by
  have hm := (mem_cutWirePairs_iff A (2, []) (3, [])).mpr ⟨π, hπ, rfl⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  refine ⟨j, ?_, ?_⟩
  · have hy : (pairEnds (cutWirePairs A (2, []) (3, [])))[2 * j]? =
        some (isNegativeRoute A π, StableSite.address ((2 : Nat), [] ++ π)) := by
      rw [pairEnds_getElem?_even, hj]
      rfl
    have hr := rayRef_ofPairs_of_getElem? hy
    rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at hr
    exact hr
  · have hy : (pairEnds (cutWirePairs A (2, []) (3, [])))[2 * j + 1]? =
        some (!isNegativeRoute A π, StableSite.address ((3 : Nat), [] ++ π)) := by
      rw [pairEnds_getElem?_odd, hj]
      rfl
    have hr := rayRef_ofPairs_of_getElem? hy
    rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at hr
    exact hr

/-- **The relocation of the counit to the root `3`.** -/
noncomputable abbrev discardRel (A : Formula) : SiteRelocation :=
  moveRel (rootsAt (([(A.dual, 3)] : List (Formula × Nat)).map Prod.fst).zipIdx)
    (rootsAt [(A.dual, 3)])

theorem discardRel_moves (A : Formula) : (discardRel A).MovesBelow (0, []) (3, []) := by
  have hm : MovesPlacement (discardRel A) [(A.dual, (0, []))] [(A.dual, (3, []))] :=
    named_moves (Q := [(A.dual, 3)]) (show ([3] : List Nat).Nodup by decide)
  cases hm with
  | cons _ h₀ _ => exact h₀

theorem discardRel_map (A : Formula) (π : List Branch) :
    (discardRel A).map (.address (0, π)) = .address (3, π) := by
  have := discardRel_moves A π
  simpa using this

/-- **The counit's sign at its leaves.** -/
theorem leafSign_discard {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSign (discardPlacement A) (.address (0, π)) = isNegativeRoute A π := by
  have hap : PlacedApart (discardPlacement A) := by
    show PlacedApart (rootPlacement [A.dual] 0)
    rw [rootPlacement_eq_rootsAt]
    exact rootsAt_apart (zipIdx_nodup _ 0)
  have hπ' : π ∈ A.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
  have h₀ : formulaSites A.dual (0, []) (.address (0, π)) := by
    simpa using (formulaSites_of_route A.dual (0, []) hπ')
  rw [placedSign_eq_leafSign hap (c := (A.dual, (0, []))) (by simp [rootPlacement]) h₀]
  have := leafSign_route A.dual (0, []) hπ'
  simp only [List.nil_append] at this
  rw [this, isNegativeRoute_dual A hπ, Bool.not_not]

/-- **The cut's chain at a leaf**: the wire, and the counit's ray at the root `3`. -/
theorem counit_chain {A : Formula} {δ ε : RawConstellation signature}
    (hε : IsAdmissibleArrow (discardPlacement A) ε) {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ j m p t, (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * (2 * j + 1)) 0 =
        some (siteRay (isNegativeRoute A π) (.address (2, π)) X) ∧
      (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * (2 * j + 1)) 1 =
        some (siteRay (!isNegativeRoute A π) (.address (3, π)) X) ∧
      ε.rayRef m p = some (siteRay (isNegativeRoute A π) (.address (0, π)) t) ∧
      (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * m + 1) p =
        some (siteRay (isNegativeRoute A π) (.address (3, π)) t) := by
  obtain ⟨j, h₀, h₁⟩ := counit_wire hπ
  have hsh := admissibleShaped_of_isAdmissibleArrow (by simp [rootPlacement]) hε
  have hl : placedSites (discardPlacement A) (.address (0, π)) :=
    ⟨(A.dual, (0, [])), by simp [rootPlacement],
      by simpa using (formulaSites_of_route A.dual (0, [])
        (show π ∈ A.dual.leafRoutes by rwa [Formula.leafRoutes_dual]))⟩
  obtain ⟨m, p, t, hm⟩ := hsh.cover _ hl
  rw [leafSign_discard hπ] at hm
  have hm' := rayRef_relocate_of_rayRef (ρ := discardRel A) hm
  rw [discardRel_map] at hm'
  exact ⟨j, m, p, t, ProofStructure.rayRef_even (rayRef_odd h₀),
    ProofStructure.rayRef_even (rayRef_odd h₁), hm, rayRef_odd hm'⟩

end Wiring

/-! ## Payloads in a frozen contraction, and the separation of variables -/

section Principal

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L S : StableSite → Prop} {N : Nat}

include hMGU in
/-- **A site ray of a frozen contraction comes from a ray of its component**, with its sign and
site, and its payload under the principal substitution of its star. -/
theorem exists_origin_payload_frozen (H : SolvableForest R (siteColours L) N)
    (hloc : Located S R) {k p : Nat} {b : Bool} {ℓ : StableSite} {u : Term signature}
    (h : (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ u)) :
    ∃ (o : R.Occurrence) (a : Nat × Nat) (t : Term signature),
      (forestClass H o).val.val.natCode = k ∧ R.LinkReach (siteColours L) o.val a.1 ∧
        R.rayRef a.1 a.2 = some (siteRay b ℓ t) ∧
          u = Term.subst (principalSubst hMGU H a.1) t := by
  obtain ⟨o, a, x, hk, hr, hx, -, hy⟩ := frozenContraction_ray_origin hMGU H h
  rcases hloc _ _ _ hx with ⟨b', ℓ', t, -, ht, rfl⟩ | hpl
  · rw [subst_siteRay] at hy
    have hpt : PlainTerm (Term.subst (principalSubst hMGU H a.1) t) :=
      ht.subst_closed _ (plainTerm_principalSubst hMGU H a.1)
    by_cases hsel : L ℓ'
    · have hs : HasSelectedColour (siteColours L)
          (siteRay b' ℓ' (Term.subst (principalSubst hMGU H a.1) t)) :=
        (hasSelectedColour_siteRay_iff hpt).mpr hsel
      unfold freezeRay at hy
      rw [ite_eq_left hs] at hy
      exact absurd (hy ▸ plainTerm_underlying _) siteRay_not_plain
    · have hs : ¬ HasSelectedColour (siteColours L)
          (siteRay b' ℓ' (Term.subst (principalSubst hMGU H a.1) t)) :=
        fun h' => hsel ((hasSelectedColour_siteRay_iff hpt).mp h')
      rw [freezeRay_of_not_selected hs] at hy
      obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj hy
      exact ⟨o, a, t, hk, hr, hx, rfl⟩
  · have hpl' : PlainTerm (Term.subst (principalSubst hMGU H a.1) x) :=
      hpl.subst_closed _ (plainTerm_principalSubst hMGU H a.1)
    rw [freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hpl')] at hy
    exact absurd (hy ▸ hpl') siteRay_not_plain

include hMGU in
/-- **The principal substitution separates two variables of a star when one of them is in no linked
ray**: a family solving every link sends them apart, and it factors through the principal one. -/
theorem principalSubst_ne_of_free {B : Bool → Nat → Prop} (H : SolvableForest R B N) {i : Nat}
    (hi : (R i).isSome) {z₀ x₀ : Nat} (hzx : z₀ ≠ x₀)
    (hfree : ∀ (p : Nat) (x : Term signature) (c : Nat × Nat) (y : Term signature),
      R.rayRef i p = some x → R.rayRef c.1 c.2 = some y → (Dual B x y ∨ Dual B y x) →
        ¬ x.HasVar z₀) :
    principalSubst hMGU H i z₀ ≠ principalSubst hMGU H i x₀ := by
  intro he
  let c : Term signature := if principalSubst hMGU H i x₀ = .var 0 then .var 1 else .var 0
  have hc : c ≠ principalSubst hMGU H i x₀ := by
    show (if principalSubst hMGU H i x₀ = .var 0 then Term.var 1 else Term.var 0) ≠ _
    by_cases h0 : principalSubst hMGU H i x₀ = .var 0
    · rw [ite_eq_left h0, h0]
      intro e
      exact absurd (Term.var.inj e) (by decide)
    · rw [ite_eq_right h0]
      exact fun e => h0 e.symm
  let κ : Nat → Nat → Term signature := fun j =>
    if j = i then (fun v => if v = z₀ then c else principalSubst hMGU H i v)
    else principalSubst hMGU H j
  have hκi : ∀ v, v ≠ z₀ → κ i v = principalSubst hMGU H i v := fun v hv => by
    show (if i = i then (fun v => if v = z₀ then c else principalSubst hMGU H i v)
      else principalSubst hMGU H i) v = _
    rw [ite_eq_left rfl]
    exact ite_eq_right hv
  have hκz : κ i z₀ = c := by
    show (if i = i then (fun v => if v = z₀ then c else principalSubst hMGU H i v)
      else principalSubst hMGU H i) z₀ = _
    rw [ite_eq_left rfl]
    exact ite_eq_left rfl
  have hκj : ∀ j, j ≠ i → κ j = principalSubst hMGU H j := fun j hj => by
    show (if j = i then _ else principalSubst hMGU H j) = _
    rw [ite_eq_right hj]
  -- the family agrees with the principal one on every linked ray
  have agree : ∀ {j : Nat} (s : IndexedRay R j), (∃ (c' : Nat × Nat) (y : Term signature),
      R.rayRef c'.1 c'.2 = some y ∧ (Dual B s.value y ∨ Dual B y s.value)) →
      Term.subst (κ j) (Term.underlying s.value) =
        Term.subst (principalSubst hMGU H j) (Term.underlying s.value) := by
    intro j s ⟨c', y, hy, hd⟩
    by_cases hj : j = i
    · subst hj
      refine Term.subst_congr_hasVar _ _ fun v hv => hκi v fun e => ?_
      exact hfree _ _ c' y s.rayRef_eq hy hd (e ▸ Term.HasVar.of_underlying hv)
    · rw [hκj j hj]
  have hsol : R.LinksSolvedBySubstitutions B κ := by
    intro j j' s s' hd
    rw [agree s ⟨(j', s'.index.val), s'.value, s'.rayRef_eq, .inl hd⟩,
      agree s' ⟨(j, s.index.val), s.value, s.rayRef_eq, .inr hd⟩]
    exact principalSubst_solves hMGU H (a := (j, s.index.val)) (b := (j', s'.index.val))
      s.rayRef_eq s'.rayRef_eq hd
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H hsol ⟨i, hi⟩
  have h₁ := hτ ⟨i, hi⟩ rfl z₀
  have h₂ := hτ ⟨i, hi⟩ rfl x₀
  rw [he, h₂, hκz, hκi x₀ (Ne.symm hzx)] at h₁
  exact hc h₁.symm

end Principal

/-! ## The payloads of the counit law, and of cocommutativity -/

section CounitPayloads

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every payload of a list of binary stars is `X`**, with at most one ray at each site. The
payload is `leafPayload`: the name keeps the probes' `payloadAt`, and is not about the model's
`payloadAt`. -/
theorem leafPayload_ofPairs {l : List (SignedSite × SignedSite)} {s : StableSite → Bool}
    (hu : AtMostOneRayPerSite (ofPairs l) s) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite (ofPairs l) s k ℓ) : leafPayload (ofPairs l) s ℓ = X := by
  obtain ⟨p, t, hp⟩ := h
  obtain ⟨-, y, -, ey⟩ := rayRef_ofPairs_lt hp
  rw [leafPayload_eq hu hp]
  exact (siteRay_inj (ey : siteRay (s ℓ) ℓ t = siteRay y.1 y.2 X)).2.2

theorem rename_eq_var {ν : VariablePermutation} {t : Term signature} {v : Nat}
    (h : Term.rename ν.forward t = .var v) : t = .var (ν.backward v) := by
  rw [← Term.rename_backward_forward ν t, h]
  rfl

/-- **A substitution gives a variable only from a variable.** -/
theorem eq_var_of_subst_eq_var {θ : Nat → Term signature} {t : Term signature} {w : Nat}
    (h : Term.subst θ t = .var w) : ∃ z, t = .var z ∧ θ z = .var w := by
  cases t with
  | var z => exact ⟨z, rfl, h⟩
  | app head args => cases h

/-- **The identity is an admissible arrow at the roots.** -/
theorem rootIdent_isAdmissibleArrow (A : Formula) :
    IsAdmissibleArrow (rootPlacement [A.dual, A] 0) (rootIdent A) := by
  have hap : PlacedApart (rootPlacement [A.dual, A] 0) := by
    rw [rootPlacement_eq_rootsAt]
    exact rootsAt_apart (zipIdx_nodup _ 0)
  exact etaWires_isAdmissibleArrow A
    (PlacedApart.head (c := (A.dual, (0, []))) (Θ := [(A, (1, []))]) hap (A, (1, [])) (by simp))

/-- **The counit law's composite is an admissible arrow at the roots.** -/
theorem counit_composite_isAdmissibleArrow {A : Formula} {δ ε : RawConstellation signature}
    (hδ : IsAdmissibleArrow (copyPlacement A) δ) (hε : IsAdmissibleArrow (discardPlacement A) ε) :
    IsAdmissibleArrow (rootPlacement [A.dual, A] 0) (repComp hMGU A [] [] [A.dual, A] [] ε δ) :=
  repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [A.dual, A])
    (Δ₂ := []) hε hδ

theorem leaf_ident {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) {i : Nat}
    (hi : i = 0 ∨ i = 1) : placedSites (rootPlacement [A.dual, A] 0) (.address (i, π)) := by
  rcases hi with rfl | rfl
  · exact ⟨(A.dual, (0, [])), by simp [rootPlacement], by simpa using (formulaSites_of_route
      A.dual (0, []) (show π ∈ A.dual.leafRoutes by rwa [Formula.leafRoutes_dual]))⟩
  · exact ⟨(A, (1, [])), by simp [rootPlacement], by simpa using (formulaSites_of_route
      A (1, []) hπ)⟩

theorem leaf_copy {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) {i : Nat}
    (hi : i = 0 ∨ i = 1 ∨ i = 2) : placedSites (copyPlacement A) (.address (i, π)) := by
  rcases hi with rfl | rfl | rfl
  · exact ⟨(A.dual, (0, [])), by simp [rootPlacement], by simpa using (formulaSites_of_route
      A.dual (0, []) (show π ∈ A.dual.leafRoutes by rwa [Formula.leafRoutes_dual]))⟩
  · exact ⟨(A, (1, [])), by simp [rootPlacement], by simpa using (formulaSites_of_route
      A (1, []) hπ)⟩
  · exact ⟨(A, (2, [])), by simp [rootPlacement], by simpa using (formulaSites_of_route
      A (2, []) hπ)⟩

/-- **The composite's block of `π@0` carries one variable at both its leaves**: Fact 0 against the
identity, every payload of which is `X`. -/
theorem counit_composite_payload {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ (kC v : Nat),
      HoldsSite (repComp hMGU A [] [] [A.dual, A] [] ε δ)
        (placedSign (rootPlacement [A.dual, A] 0)) kC (.address (0, π)) ∧
      HoldsSite (repComp hMGU A [] [] [A.dual, A] [] ε δ)
        (placedSign (rootPlacement [A.dual, A] 0)) kC (.address (1, π)) ∧
      leafPayload (repComp hMGU A [] [] [A.dual, A] [] ε δ)
        (placedSign (rootPlacement [A.dual, A] 0)) (.address (0, π)) = .var v ∧
      leafPayload (repComp hMGU A [] [] [A.dual, A] [] ε δ)
        (placedSign (rootPlacement [A.dual, A] 0)) (.address (1, π)) = .var v := by
  have hpart := counit_partition hMGU A δ ε h π hπ
  obtain ⟨hδ, hε, hc, -⟩ := h
  have hC := counit_composite_isAdmissibleArrow hMGU hδ hε
  have hI := rootIdent_isAdmissibleArrow A
  have hne : rootPlacement [A.dual, A] 0 ≠ [] := by simp [rootPlacement]
  have sC := admissibleShaped_of_isAdmissibleArrow hne hC
  have sI := admissibleShaped_of_isAdmissibleArrow hne hI
  obtain ⟨-, hB⟩ := blocks_of_erasedEquivalent sC sI hc
  obtain ⟨kC, hk0⟩ := sC.cover _ (leaf_ident hπ (.inl rfl))
  obtain ⟨k', h0', h1'⟩ := (hpart _).mpr (.inr rfl)
  obtain rfl : k' = kC := AtMostOneRayPerSite.star_eq sC.uniq h0' hk0
  obtain ⟨ν, hν⟩ := hB k' (holds_isSome hk0)
  have hX : ∀ {i : Nat}, (i = 0 ∨ i = 1) →
      leafPayload (rootIdent A) (placedSign (rootPlacement [A.dual, A] 0)) (.address (i, π)) =
        X := by
    intro i hi
    obtain ⟨kI, hkI⟩ := sI.cover _ (leaf_ident hπ hi)
    have huI := sI.uniq
    unfold rootIdent at huI hkI ⊢
    rw [etaWires_eq_ofPairs] at huI hkI ⊢
    exact leafPayload_ofPairs huI hkI
  have e₀ := hν _ hk0
  have e₁ := hν _ h1'
  rw [hX (.inl rfl)] at e₀
  rw [hX (.inr rfl)] at e₁
  exact ⟨k', ν.backward 0, hk0, h1', rename_eq_var e₀.symm, rename_eq_var e₁.symm⟩

/-- **A relocation keeps the payload of a held site**, at its image. -/
theorem relocate_holds_payload {ρ : SiteRelocation} {Φ : RawConstellation signature}
    {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s)
    (hu' : AtMostOneRayPerSite (ρ.relocate Φ) s) {k : Nat} {ℓ : StableSite}
    (hk : HoldsSite Φ s k ℓ) (hs : s (ρ.map ℓ) = s ℓ) :
    HoldsSite (ρ.relocate Φ) s k (ρ.map ℓ) ∧
      leafPayload (ρ.relocate Φ) s (ρ.map ℓ) = leafPayload Φ s ℓ := by
  obtain ⟨p, hp⟩ := leafPayload_spec hu hk
  have hr := rayRef_relocate_of_rayRef (ρ := ρ) hp
  rw [← hs] at hr
  exact ⟨⟨p, _, hr⟩, leafPayload_eq hu' hr⟩

/-- **Cocommutativity on the payloads of a triple**: one permutation fixes the input's payload and
exchanges those of the two outputs (Fact 0 on `σ·δ` and `δ`). -/
theorem counit_cocomm_payloads {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {π : List Branch} (hπ : π ∈ A.leafRoutes) {k : Nat}
    (hk0 : HoldsSite δ (placedSign (copyPlacement A)) k (.address (0, π)))
    (hk1 : HoldsSite δ (placedSign (copyPlacement A)) k (.address (1, π)))
    (hk2 : HoldsSite δ (placedSign (copyPlacement A)) k (.address (2, π))) :
    ∃ ν : VariablePermutation,
      leafPayload δ (placedSign (copyPlacement A)) (.address (0, π)) =
        Term.rename ν.forward (leafPayload δ (placedSign (copyPlacement A)) (.address (0, π))) ∧
      leafPayload δ (placedSign (copyPlacement A)) (.address (2, π)) =
        Term.rename ν.forward (leafPayload δ (placedSign (copyPlacement A)) (.address (1, π))) ∧
      leafPayload δ (placedSign (copyPlacement A)) (.address (1, π)) =
        Term.rename ν.forward (leafPayload δ (placedSign (copyPlacement A)) (.address (2, π))) := by
  obtain ⟨hδ, -, -, hs⟩ := h
  have hσ : IsAdmissibleArrow (copyPlacement A) ((swapRel A).relocate δ) :=
    ClosedClass.act_mem hMGU (isAdmissibleArrow_closed hMGU) (ListIso.swap [A.dual] [A] [A] []) hδ
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₁ := admissibleShaped_of_isAdmissibleArrow hne hσ
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne hδ
  obtain ⟨-, hB⟩ := blocks_of_erasedEquivalent s₁ s₀ hs
  have hΘ := hδ.arrow.apart
  obtain ⟨h₀, h₁, h₂⟩ := swapRel_moves A
  have e₀ : (swapRel A).map (.address (0, π)) = .address (0, π) := by
    have := h₀ π
    simpa using this
  have e₁ : (swapRel A).map (.address (1, π)) = .address (2, π) := by
    have := h₁ π
    simpa using this
  have e₂ : (swapRel A).map (.address (2, π)) = .address (1, π) := by
    have := h₂ π
    simpa using this
  have sg₁₂ : placedSign (copyPlacement A) (.address (1, π)) =
      placedSign (copyPlacement A) (.address (2, π)) := by
    rw [leafSign_copy hΘ hπ (.inl rfl), leafSign_copy hΘ hπ (.inr rfl)]
  obtain ⟨H₀, P₀⟩ := relocate_holds_payload s₀.uniq s₁.uniq hk0 (by rw [e₀])
  obtain ⟨H₁, P₁⟩ := relocate_holds_payload s₀.uniq s₁.uniq hk1 (by rw [e₁, sg₁₂])
  obtain ⟨H₂, P₂⟩ := relocate_holds_payload s₀.uniq s₁.uniq hk2 (by rw [e₂, sg₁₂])
  rw [e₀] at H₀ P₀
  rw [e₁] at H₁ P₁
  rw [e₂] at H₂ P₂
  obtain ⟨ν, hν⟩ := hB k (holds_isSome H₀)
  have c₀ := hν _ H₀
  have c₁ := hν _ H₁
  have c₂ := hν _ H₂
  rw [P₀] at c₀
  rw [P₁] at c₁
  rw [P₂] at c₂
  exact ⟨ν, c₀, c₁, c₂⟩

theorem cutSites_high {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) {i : Nat}
    (hi : i = 2 ∨ i = 3) : cutSites A (2, []) (3, []) (.address (i, π)) := by
  rcases hi with rfl | rfl
  · exact .inl (by simpa using formulaSites_of_route A (2, []) hπ)
  · exact .inr (by simpa using formulaSites_of_route A (3, []) hπ)

end CounitPayloads

/-! ## Step 6: the payloads -/

section Payloads

/-- **Step 6, the payloads**: one variable in each triple of `δ`, and a variable at each leaf of
`ε` (the generic point). -/
theorem copy_payloads :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
      (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
      ∀ π, π ∈ A.leafRoutes →
        (∃ x, ∀ i, i < 3 →
            leafPayload δ (placedSign (copyPlacement A)) (.address (i, π)) = .var x) ∧
          ∃ w, leafPayload ε (placedSign (discardPlacement A)) (.address (0, π)) = .var w := by
  intro hMGU A δ ε h π hπ
  have htr := copy_triples hMGU A δ ε h
  obtain ⟨kC, v, hkC0, hkC1, hpC0, hpC1⟩ := counit_composite_payload hMGU h hπ
  obtain ⟨hδ, hε, -, -⟩ := id h
  obtain ⟨hK, hY, N, H, he⟩ := counit_cut_facts hMGU hδ hε
  have hΘ := hδ.arrow.apart
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne hδ
  have hu := s₀.uniq
  have hlocδ : Located (placedSites (copyPlacement A)) δ := hδ.arrow.mem.1.2
  have hloc : Located (fun _ => True) (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) :=
    located_frame (located_frame (hlocδ.mono fun _ _ => trivial) (hK.1.2.mono fun _ _ => trivial))
      (hY.1.2.mono fun _ _ => trivial)
  -- the triple of `π`
  obtain ⟨k, hk0⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
  have htk := htr π hπ k hk0
  have hk1 := (htk _).mpr (.inr (.inl rfl))
  have hk2 := (htk _).mpr (.inr (.inr rfl))
  obtain ⟨ν, hν0, hν2, hν1⟩ := counit_cocomm_payloads hMGU h hπ hk0 hk1 hk2
  -- the composite and the frozen contraction: the star `kC`, renamed by one permutation
  have hC := counit_composite_isAdmissibleArrow hMGU hδ hε
  have huC := placed_atMostOneRayPerSite hC.arrow.apart hC.arrow.mem
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, ρ, hf, -, -, -⟩ := presentationEquiv_refMap e
  obtain ⟨p₀, hp₀⟩ := leafPayload_spec huC hkC0
  obtain ⟨p₁, hp₁⟩ := leafPayload_spec huC hkC1
  have hF₀ := hf hp₀
  have hF₁ := hf hp₁
  rw [rename_siteRay, hpC0] at hF₀
  rw [rename_siteRay, hpC1] at hF₁
  -- their origins: `δ`'s star `k`, under the principal substitution of the star `4k`
  obtain ⟨-, a, t, -, -, ha, hua⟩ := exists_origin_payload_frozen hMGU H hloc hF₀
  obtain ⟨-, a', t', -, -, ha', hua'⟩ := exists_origin_payload_frozen hMGU H hloc hF₁
  obtain ⟨ea, ha₀⟩ := cutUnion_offCut hK hY ha (not_cutSites_low (.inl rfl) π)
  obtain ⟨ea', ha₁⟩ := cutUnion_offCut hK hY ha' (not_cutSites_low (.inr rfl) π)
  rw [← placedSign_copy_low hΘ hπ (.inl rfl)] at ha₀
  rw [← placedSign_copy_low hΘ hπ (.inr rfl)] at ha₁
  have hka : a.1 / 4 = k := AtMostOneRayPerSite.star_eq hu ⟨_, _, ha₀⟩ hk0
  have hka' : a'.1 / 4 = k := AtMostOneRayPerSite.star_eq hu ⟨_, _, ha₁⟩ hk1
  have hia : a.1 = 4 * k := by omega
  have hia' : a'.1 = 4 * k := by omega
  have hR : ((cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) (4 * k)).isSome :=
    hia ▸ RawConstellation.isSome_of_rayRef ha
  rw [hia, ← leafPayload_eq hu ha₀] at hua
  rw [hia', ← leafPayload_eq hu ha₁] at hua'
  obtain ⟨z₀, hz, hθz⟩ := eq_var_of_subst_eq_var hua.symm
  obtain ⟨x₀, hx, hθx⟩ := eq_var_of_subst_eq_var hua'.symm
  -- by cocommutativity, the payload at `π@2` is a variable, and `ν` fixes `z₀`
  rw [hx] at hν2
  have hy : leafPayload δ (placedSign (copyPlacement A)) (.address (2, π)) =
      .var (ν.forward x₀) := hν2
  rw [hz] at hν0
  have hνz : ν.forward z₀ = z₀ := (Term.var.inj hν0).symm
  -- `z₀ = x₀`: the principal substitution would separate them
  have hzx : z₀ = x₀ := by
    refine Classical.byContradiction fun hne' => ?_
    have hyz : ν.forward x₀ ≠ z₀ := fun e' => by
      apply hne'
      have h₁ := congrArg ν.backward e'
      have h₂ := congrArg ν.backward hνz
      rw [ν.leftInv] at h₁ h₂
      exact h₂.trans h₁.symm
    refine principalSubst_ne_of_free hMGU H hR hne' ?_ (hθz.trans hθx.symm)
    intro p x' c y' hx' _ hd hv
    have hx'' : δ.rayRef k p = some x' := by
      rw [show 4 * k = 2 * (2 * k) by omega, RawConstellation.rayRef_disjointUnion,
        ite_eq_left (by omega), RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega),
        show 2 * (2 * k) / 2 / 2 = k by omega] at hx'
      exact hx'
    have hsel : HasSelectedColour (siteColours (cutSites A (2, []) (3, []))) x' :=
      hd.elim (fun d => d.1) (fun d => d.2.1)
    rcases hlocδ _ _ _ hx'' with ⟨b, ℓ, t'', -, ht'', rfl⟩ | hpl
    · have hL := (hasSelectedColour_siteRay_iff ht'').mp hsel
      obtain rfl := s₀.sign hx''
      rcases (htk ℓ).mp ⟨p, t'', hx''⟩ with rfl | rfl | rfl
      · exact not_cutSites_low (.inl rfl) π hL
      · exact not_cutSites_low (.inr rfl) π hL
      · have et : t'' = .var (ν.forward x₀) := (leafPayload_eq hu hx'').symm.trans hy
        subst et
        obtain ⟨_, hv'⟩ := hv
        exact hyz hv'
    · exact PlainTerm.not_hasSelectedColour hpl hsel
  subst hzx
  rw [hνz] at hy
  refine ⟨⟨z₀, fun i hi => ?_⟩, ?_⟩
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact hz
    · exact hx
    · exact hy
  -- `ε`'s payload: along the wire, the principal solution sends it to a variable
  obtain ⟨j, m, pe, te, hw₀, hw₁, hem, hem'⟩ := counit_chain (δ := δ) hε hπ
  obtain ⟨p₂, hp₂⟩ := leafPayload_spec hu hk2
  rw [hy, leafSign_copy hΘ hπ (.inr rfl)] at hp₂
  have hR₂ : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (4 * k) p₂ =
      some (siteRay (!isNegativeRoute A π) (.address (2, π)) (.var z₀)) := by
    rw [show 4 * k = 2 * (2 * k) by omega]
    exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp₂)
  have hte : PlainTerm te := (hY.1.2.rayRef_siteRay (rayRef_relocate_of_rayRef (ρ := discardRel A)
    hem |>.trans (by rw [discardRel_map]))).1
  have d₁ : Dual (siteColours (cutSites A (2, []) (3, [])))
      (siteRay (!isNegativeRoute A π) (.address (2, π)) (.var z₀))
      (siteRay (isNegativeRoute A π) (.address (2, π)) X) :=
    (dual_siteColours_iff (PlainTerm.var z₀) (PlainTerm.var 0)).mpr
      ⟨cutSites_high hπ (.inl rfl), rfl, rfl, unifiable_var z₀ X⟩
  have d₂ : Dual (siteColours (cutSites A (2, []) (3, [])))
      (siteRay (!isNegativeRoute A π) (.address (3, π)) X)
      (siteRay (isNegativeRoute A π) (.address (3, π)) te) :=
    (dual_siteColours_iff (PlainTerm.var 0) hte).mpr
      ⟨cutSites_high hπ (.inr rfl), rfl, rfl, unifiable_var 0 te⟩
  have l₁ := principalSubst_solves hMGU H (a := (4 * k, p₂)) (b := (2 * (2 * j + 1), 0)) hR₂ hw₀ d₁
  have l₂ := principalSubst_solves hMGU H (a := (2 * (2 * j + 1), 1)) (b := (2 * m + 1, pe)) hw₁
    hem' d₂
  have e₁ := subst_underlying_siteRay_inj (PlainTerm.var z₀) (PlainTerm.var 0) l₁
  have e₂ := subst_underlying_siteRay_inj (PlainTerm.var 0) hte l₂
  have e₃ : Term.subst (principalSubst hMGU H (2 * m + 1)) te =
      .var ((ρ kC).forward v) := by
    rw [← e₂, ← e₁]
    exact hθz
  obtain ⟨w₀, hw, -⟩ := eq_var_of_subst_eq_var e₃
  refine ⟨w₀, ?_⟩
  have hsh := admissibleShaped_of_isAdmissibleArrow (by simp [rootPlacement]) hε
  rw [← leafSign_discard hπ] at hem
  rw [leafPayload_eq hsh.uniq hem, hw]

end Payloads

/-! ## Step 7: the signs -/

section Signs

/-- **The value of a member's variable against the patterned test**, for an admissible member:
the model's `value_of_patterned`, whose sign-tested hypothesis is used only for admissibility. -/
theorem value_of_patterned_adm {Θ : Placement} {Ψ : RawConstellation signature}
    {g : StableSite → Term signature} (hg : ∀ ℓ, Term.Ground (g ℓ)) (hΘ : PlacedApart Θ)
    (ha : IsAdmissibleArrow Θ Ψ) {T : RawConstellation signature} (hT : placedTests Θ T)
    (hcov : ∀ ℓ, placedSites Θ ℓ → ∃ k p x, T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ x))
    (hpat : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
      T.rayRef k p = some (siteRay b ℓ x) →
        ∃ C w L v, (C, w) ∈ Θ ∧ LiteralAt C.dual w ℓ L v ∧ PayloadPattern g ℓ L x)
    {κ : Nat → Nat → Term signature}
    (hκ : (Ψ.disjointUnion T).LinksSolvedBySubstitutions selectStable κ)
    {k q z : Nat} {c : Bool} {x : StableSite} (hq : Ψ.rayRef k q = some (siteRay c x (.var z))) :
    ∃ i u, PlacedAtom Θ x i ∧ κ (2 * k) z = dot (indexTerm i) u ∧ (c = true → u = g x) := by
  obtain ⟨hc, hx⟩ := sign_of_admissible hΘ ha hq
  obtain ⟨j, q', t, ht⟩ := hcov x hx
  obtain ⟨C, w, L, v, hC, hl, hpp⟩ := hpat ht
  have pt : PlainTerm t := ((placedTests_located Θ hT).rayRef_siteRay ht).1
  rw [← hc] at ht
  have hd : Dual selectStable (siteRay c x (.var z)) (siteRay (!c) x t) :=
    dual_siteRay_not_right (.var z) pt (unifiable_var z t)
  have hq₂ : (Ψ.disjointUnion T).rayRef (2 * k) q = some (siteRay c x (.var z)) :=
    ProofStructure.rayRef_even hq
  have ht₂ : (Ψ.disjointUnion T).rayRef (2 * j + 1) q' = some (siteRay (!c) x t) :=
    rayRef_odd ht
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hq₂
  obtain ⟨s, -, hsv⟩ := RawConstellation.exists_ray_of_rayRef ht₂
  have e := hκ r s (by rw [hrv, hsv]; exact hd)
  rw [hrv, hsv] at e
  have e' : κ (2 * k) z = Term.subst (κ (2 * j + 1)) t :=
    subst_underlying_siteRay_inj (.var z) pt e
  have hl' : LiteralAt C w x L.dual v := by
    have := literalAt_dual hl
    rwa [Formula.dual_dual] at this
  cases L with
  | atom i =>
      obtain ⟨y, rfl⟩ := hpp
      refine ⟨i, κ (2 * j + 1) y, .inr ⟨(C, w), hC, v, hl'⟩, ?_, fun hct => ?_⟩
      · rw [e', subst_dot, subst_indexTerm]
        rfl
      · have hs := placedSign_eq_literalSign hΘ ⟨(C, w), hC, v, hl'⟩
        rw [← hc, hct] at hs
        cases hs
  | negAtom i =>
      refine ⟨i, g x, .inl ⟨(C, w), hC, v, hl'⟩, ?_, fun _ => rfl⟩
      rw [e', hpp, subst_eq_self_of_ground (ground_dot_indexTerm i (hg x))]
  | tensor _ _ => exact hpp.elim
  | par _ _ => exact hpp.elim

/-- **Two positive rays of one star of an admissible member never share a variable payload**:
against the model's patterned test, `l·r` at one of them and `r` elsewhere, the variable would take
both values. -/
theorem not_two_positive_var {Θ : Placement} {Ψ : RawConstellation signature}
    (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (ha : IsAdmissibleArrow Θ Ψ) {k p p' z : Nat}
    {ℓ ℓ' : StableSite} (hℓ : ℓ' ≠ ℓ) (hr : Ψ.rayRef k p = some (siteRay true ℓ (.var z)))
    (hr' : Ψ.rayRef k p' = some (siteRay true ℓ' (.var z))) : False := by
  let g : StableSite → Term signature := fun x => if x = ℓ then indexTerm 1 else indexTerm 0
  have hg : ∀ x, Term.Ground (g x) := fun x => by
    show Term.Ground (if x = ℓ then _ else _)
    split <;> exact ground_indexTerm _
  have hgp : ∀ x, PlainTerm (g x) := fun x => by
    show PlainTerm (if x = ℓ then _ else _)
    split <;> exact plainTerm_indexTerm _
  obtain ⟨T, hT, hcov, hpat⟩ := exists_patternedTest hg hgp Θ hΘ
  have O := placed_test_oneClassTree hΘ hne ha.arrow.mem hT
  obtain ⟨M, hM⟩ := ha.arrow.mem.1.1.1
  obtain ⟨MT, hMT⟩ := (placedTests_universe hΘ hT).1.1
  obtain ⟨κ, hκ⟩ :=
    RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass
      (ProofStructure.supportBelow_disjointUnion hM hMT) O.partner O.acyclic O.single O.connected
  obtain ⟨i, u, -, e, hu⟩ := value_of_patterned_adm hg hΘ ha hT hcov hpat hκ hr
  obtain ⟨i', u', -, e', hu'⟩ := value_of_patterned_adm hg hΘ ha hT hcov hpat hκ hr'
  obtain ⟨-, e₂⟩ := dot_inj (e.symm.trans e')
  have hgg : g ℓ = g ℓ' := (hu rfl).symm.trans (e₂.trans (hu' rfl))
  have h₁ : g ℓ = indexTerm 1 := by
    show (if ℓ = ℓ then _ else _) = _
    rw [ite_eq_left rfl]
  have h₂ : g ℓ' = indexTerm 0 := by
    show (if ℓ' = ℓ then _ else _) = _
    rw [ite_eq_right hℓ]
  rw [h₁, h₂] at hgg
  exact absurd (indexTerm_injective hgg) (by decide)

/-- **A formula with no tensor whose literals are all negative is a `⅋` of negative literals.** -/
theorem isNegPar_of : ∀ (A : Formula), tensorCount A = 0 →
    (∀ π ∈ A.leafRoutes, isNegativeRoute A π = true) → IsNegPar A
  | .atom _, _, h => absurd (h [] (by simp [Formula.leafRoutes])) (by simp [isNegativeRoute])
  | .negAtom i, _, _ => .negAtom i
  | .tensor _ _, ht, _ => by simp [tensorCount] at ht
  | .par a b, ht, h => by
      simp only [tensorCount] at ht
      refine .par (isNegPar_of a (by omega) fun π hπ => ?_)
        (isNegPar_of b (by omega) fun π hπ => ?_)
      · have := h (.left :: π) (by simp [Formula.leafRoutes, hπ])
        simpa [isNegativeRoute] using this
      · have := h (.right :: π) (by simp [Formula.leafRoutes, hπ])
        simpa [isNegativeRoute] using this

/-- **Step 7, the signs**: every literal of `A` is negative, so `A` is a `⅋` of negative literals.
At a positive literal the triple would hold two positive rays with one variable (step 6), which
the patterned test refutes; with no tensor (step 5), `A` is a `⅋` of negative literals. -/
theorem copy_signs :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
      (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → IsNegPar A := by
  intro hMGU A δ ε h
  refine isNegPar_of A (copy_noTensor hMGU A δ ε h) fun π hπ => ?_
  refine Classical.byContradiction fun hneg => ?_
  have hpos : isNegativeRoute A π = false := by simpa using hneg
  obtain ⟨⟨x, hx⟩, -⟩ := copy_payloads hMGU A δ ε h π hπ
  have htr := copy_triples hMGU A δ ε h
  obtain ⟨hδ, -, -, -⟩ := h
  have hΘ := hδ.arrow.apart
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne hδ
  obtain ⟨k, hk0⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
  have hk1 := (htr π hπ k hk0 _).mpr (.inr (.inl rfl))
  have hk2 := (htr π hπ k hk0 _).mpr (.inr (.inr rfl))
  obtain ⟨p₁, hp₁⟩ := leafPayload_spec s₀.uniq hk1
  obtain ⟨p₂, hp₂⟩ := leafPayload_spec s₀.uniq hk2
  rw [hx 1 (by omega), leafSign_copy hΘ hπ (.inl rfl), hpos] at hp₁
  rw [hx 2 (by omega), leafSign_copy hΘ hπ (.inr rfl), hpos] at hp₂
  exact not_two_positive_var hΘ hne hδ (ℓ := .address (1, π)) (ℓ' := .address (2, π))
    (by simp) hp₁ hp₂

end Signs

end TranscendentalSyntax.MLL.LocalisedStellar
