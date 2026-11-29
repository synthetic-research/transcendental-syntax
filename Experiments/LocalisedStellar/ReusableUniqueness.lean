import Experiments.LocalisedStellar.ReusablePayloads

/-!
# The localised stellar model: D4's uniqueness, and Theorem D4 on the reusable objects

**Theorem D4** (`comonoid_classification`, agent D's). For an MLL formula `A` without units, the
following are equivalent: (i) some `δ`, `ε` satisfy one counit law and cocommutativity up to `~E`
(`CounitCocomm`); (ii) some `δ`, `ε` make `A` a commutative `⅋`-comonoid in 𝐀, every law up to
`~ps` (`CommParComonoid`); (iii) `A` is a negative `⅋`-product, a `⅋` of negative literals
(`IsNegPar A`). And the structure is then unique: every `δ`, `ε` satisfying (i) are the canonical
copy and discard `δ_A`, `ε_A` (`copyArrow A`, `discardArrow A`) up to `~E`, and every `δ`, `ε`
satisfying (ii) are `δ_A`, `ε_A` up to `~ps`. The forward direction, (iii) ⇒ (ii) with the
canonical structure, is `LocalisedStellar.ReusableObjects`' `commParComonoid_copyArrow` (PR E3),
an existence theorem; (i) ⇒ (iii) is `LocalisedStellar.ReusableShape` (steps 1–5) and
`LocalisedStellar.ReusablePayloads` (steps 6 and 7); this module proves the uniqueness (step 8)
and assembles D4. "Classification" means exactly this: which formulas carry the structure, and
that on them it is the canonical one up to the equality stated; nothing is said about comonoid
morphisms or a category of comonoids.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with their exact
hypotheses. `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)` is the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
which every composite needs: the first explicit argument of each of the module's 11 declarations
that take it, and never discharged.
- `comonoid_classification`, stated as `∀ (hMGU) (A : Formula), ((∃ δ ε, CounitCocomm hMGU A δ ε)
  ↔ IsNegPar A) ∧ ((∃ δ ε, CommParComonoid hMGU A δ ε) ↔ IsNegPar A) ∧ (∀ δ ε, CounitCocomm hMGU A
  δ ε → ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A)) ∧ (∀ δ ε,
  CommParComonoid hMGU A δ ε → PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε
  (discardArrow A))`.
- `counitCocomm_unique`, with the binders `(hMGU) {A} {δ ε} (h : CounitCocomm hMGU A δ ε)`:
  `ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A)`. Uniqueness up to `~E`.
- `commParComonoid_unique`, with `(h : CommParComonoid hMGU A δ ε)`:
  `PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A)`. Uniqueness up to
  `~ps`.
- `copyArrow_comonoid_and_noTensor`, with the binders `(hMGU) (A)`: (iii) gives the canonical
  structure in both forms, `IsNegPar A → CommParComonoid hMGU A (copyArrow A) (discardArrow A)` and
  the same with `CounitCocomm`; and (i), or (ii), gives `tensorCount A = 0`.
- `commParComonoid_noPlain`, with `(h : CommParComonoid hMGU A δ ε)`: neither `δ` nor `ε` has a
  plain ray.

**The two equalities, kept apart.** `~ps`, `PlainSiteEquivalent`, is the equality of 𝐀;
`~E`, `ErasedEquivalent`, is `~ps` after the plain rays of both sides are erased. `~ps` implies
`~E` (the model's `ErasedEquivalent.of_plainSite`), through which (ii) gives (i)
(`counitCocomm_of_commParComonoid`, `LocalisedStellar.ReusableShape`). Under (i) the structure is
proved unique up to `~E` only: `~E` compares the erasures, so it ignores plain rays, and uniqueness
up to `~ps` under (i) alone is not claimed (L1's record leaves it open). Under (ii) it is unique up
to `~ps`: (ii)'s counit law at the second output,
up to `~ps`, leaves no plain ray in `δ`, `ε`, `δ_A` or `ε_A` (`commParComonoid_noPlain`), and on
constellations with no plain ray `~E` is `~ps`, since erasing nothing changes nothing (the model's
`erasePlain_eq_self_of_not_plain`). Both `CommParComonoid` and `CounitCocomm` are predicates on
the given representatives, not a category of comonoids.

**The proofs.**
- *Up to `~E`* (`counitCocomm_unique`), by Fact 0 (`erasedEquivalent_iff_blocks`,
  `LocalisedStellar.AdmissibleShape`), on admissible arrows, whose shape D's note proves:
  - the star partitions agree: `δ`'s blocks are the triples (step 4, `starPartition_copy_iff`), and
    so are `δ_A`'s, since `A` is a `⅋` of negative literals (step 7) and then the canonical
    structure satisfies (i) too (`copyArrow_comonoid_and_noTensor`); `ε`'s blocks are single leaves
    (`counit_discrete`: a star of `ε` holding two leaves would join their triples in the counit
    law's cut, through the wires (`counit_reach`), against the counit law's partition), and so are
    `ε_A`'s;
  - the payloads are one variable per triple and per leaf (step 6), for the pair and for the
    canonical structure alike, so the blocks are variants (`exists_perm_var`).
- *Up to `~ps`* (`commParComonoid_unique`): a plain ray of `δ` or `ε` is a free ray of its
  component of the counit law's cut, so it gives a plain ray of the composite
  (`counit_plain_composite`), which is `~ps` the identity and so has none
  (`counit_composite_noPlain`); then the uniqueness up to `~E` is uniqueness up to `~ps`, as above.
- *D4*: (iii) ⇒ (ii) ⇒ (i) is `copyArrow_comonoid_and_noTensor`, with E3's
  `commParComonoid_copyArrow`; (i) ⇒ (iii) is step 7 (`copy_signs`), and (ii) ⇒ (iii) is step 7
  through `counitCocomm_of_commParComonoid`.

**Theorem D2 is not used.** Fact 0 is applied only to admissible arrows over nonempty placements,
whose shape D's note (`admissibleShaped_of_isAdmissibleArrow`) proves: `δ`, `ε`, `δ_A` and `ε_A`.
No congruence of `~E` under composition is used. The module also uses two generic lemmas of
`LocalisedStellar.TestFrames`, `located_frame` and `unifiable_var_right`.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. D4's contract, as agent PP's package (§5) states it: `hMGU` is taken wherever a
composite occurs, and never discharged; composites are `repComp`; formulas are MLL formulas
without units; (i) is up to `~E` and (ii) up to `~ps`.

**What is not claimed.**
- Closure under isomorphism: agent D's consequence that the class of formulas carrying the
  structure is closed under isomorphism is not formalised.
- Uniqueness up to `~ps` under (i) alone: under (i) only uniqueness up to `~E` is proved.
- Anything about formulas with units, or about composites other than `repComp`.
- A category of comonoids, comonoid morphisms, or the naturality of copying for arbitrary arrows:
  D4 is about the structures on one formula. R00's comonoid objects are in
  `LocalisedStellar.ReusableComonoids` (E6).
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: D4 is agent D's theorem in #58's research, not a statement of ES2022 or
  the thesis; no priority is claimed for it.

**The public surface.** All 16 declarations are public, and none is private, as the promotion's map
keeps them:
- the headlines above: `comonoid_classification`, `counitCocomm_unique`, `commParComonoid_unique`,
  `copyArrow_comonoid_and_noTensor` and `commParComonoid_noPlain`;
- the partitions: `InTriple`, `inTriple_address`, `starPartition_copy_iff`, `copy_star_triple`,
  `discard_leaf`, `counit_reach`, `counit_discrete` and `starPartition_discard_iff`;
- the uniqueness: `exists_perm_var`, `counit_composite_noPlain` and `counit_plain_composite`.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
`LocalisedStellar.ReusableComonoids` (E6) builds on it: R00's comonoid objects.

**The records** (#58). Theorem D4 is agent D's, by hand (issuecomment-7224838632, §1); its forward
half is the comonoid N9 (the same record, §4). Agent L1 proved D4 up to "no tensor" in Lean in its
phase 1 (issuecomment-7227598704), and D4 in full, with the uniqueness, in its phase 2
(issuecomment-7228101774). Review 32 (issuecomment-7235747978) decided to promote the R00 results;
agent PP's package (issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The declarations come from three probes of branch
`research/c3-r00-products` at 408998d, with their statements and proofs unchanged but for the
names, and for the three declarations below: the probes' namespace `MLL.ProbeR00` is the model's,
`MLL.LocalisedStellar`; `d4` is `comonoid_classification`, `d4_proved` is
`copyArrow_comonoid_and_noTensor`, and `d4_forward` is E3's `commParComonoid_copyArrow`.
- From `Probe/ReusableUniqueness.lean` (blob 96a9bd1, unchanged since its one commit, 7d5beff),
  every declaration but two. `erasePlain_eq_self` is not ported: the model states it, with the same
  type and binders, as `erasePlain_eq_self_of_not_plain` (`LocalisedStellar.Recognition`), which
  `commParComonoid_unique` uses instead. Its helper `decide_true_of`, used by nothing else, is not
  ported either; Lean's `decide_eq_true` states it, with the instance instance-implicit.
- From `Probe/ReusableAssembly.lean` (blob d8810f7; its declarations unchanged since ff46274, and
  its header changed in 7d5beff), `d4_proved`. Its `IsNegPar.tensorCount_eq_zero` is not ported:
  E1 states it, with the same type and binders, as `tensorCount_negPar`
  (`LocalisedStellar.NegParArrows`), the easy direction of D4's no-tensor step.
- From `Probe/R00Statements.lean` (blob 867daef, unchanged since its one commit, e289021), the
  statement proposition `D4Statement`: not ported, it is written out as the type of
  `comonoid_classification`.

The module header is new. Docstrings are made exact, with no change to any statement:
`comonoid_classification` carries `D4Statement`'s docstring, with the two equalities named;
`copyArrow_comonoid_and_noTensor` no longer says "D4, as far as it is formalised", which it was
when written; `counitCocomm_unique` and `commParComonoid_unique` name their equality;
`counit_discrete` says "at most one leaf", which is what it proves; `counit_composite_noPlain` is
stated for any constellation `~ps` the identity, as it is; and `counit_plain_composite` says that
it gives a plain ray of the composite, not the same ray. Lines longer than 100 characters are
broken, with no other change.

**Imports.** The module imports `LocalisedStellar.ReusablePayloads`, which owns steps 6 and 7, and
in whose closure is every other module that owns a declaration the proofs use: in the model,
`ReusableShape` (steps 1–5), `ReusableObjects` (`copyArrow`, `discardArrow`,
`commParComonoid_copyArrow`), `NegParArrows` (`IsNegPar`), `AdmissibleShape` (Fact 0, D's note),
`TestFrames` (`located_frame`, `unifiable_var_right`), `Recognition`
(`erasePlain_eq_self_of_not_plain`), `PlainSiteEquivalence`, `PlainRayErasure`, `GNetConditions`,
`BlockFusion`, `ForestContraction` and `Core`, among others; in the main library, the
constellations, placements, sites and terms below them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The forward half and the no-tensor step, together -/

section Assembly

/-- **D4's forward half with its no-tensor step**: (iii) gives (ii) with the canonical structure
(`commParComonoid_copyArrow`), hence (i) (`counitCocomm_of_commParComonoid`); and (i), or (ii),
gives a formula with no tensor (steps 1–5, `copy_noTensor`). -/
theorem copyArrow_comonoid_and_noTensor
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula) :
    (IsNegPar A → CommParComonoid hMGU A (copyArrow A) (discardArrow A)) ∧
    (IsNegPar A → CounitCocomm hMGU A (copyArrow A) (discardArrow A)) ∧
    ((∃ δ ε, CounitCocomm hMGU A δ ε) → tensorCount A = 0) ∧
    ((∃ δ ε, CommParComonoid hMGU A δ ε) → tensorCount A = 0) :=
  ⟨fun h => commParComonoid_copyArrow hMGU A h,
    fun h => counitCocomm_of_commParComonoid hMGU (commParComonoid_copyArrow hMGU A h),
    fun ⟨_, _, h⟩ => copy_noTensor hMGU A _ _ h,
    fun ⟨_, _, h⟩ => tensorCount_eq_zero_of_commParComonoid hMGU h⟩

end Assembly

open Classical

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The partitions -/

section Partitions

/-- **The triple of a leaf route.** -/
def InTriple (π : List Branch) (x : StableSite) : Prop :=
  x = .address (0, π) ∨ x = .address (1, π) ∨ x = .address (2, π)

theorem inTriple_address {π : List Branch} {i : Nat} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    InTriple π (.address (i, π)) := by
  rcases hi with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- **Under (i), the copy's blocks are the triples.** -/
theorem starPartition_copy_iff {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) (x y : StableSite) :
    starPartition δ (placedSign (copyPlacement A)) x y ↔
      ∃ π ∈ A.leafRoutes, InTriple π x ∧ InTriple π y := by
  have htr := copy_triples hMGU A δ ε h
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  constructor
  · rintro ⟨k, hx, hy⟩
    obtain ⟨i, π, hi, hπ, rfl⟩ := copy_leaf (s₀.holds_site hx)
    obtain ⟨k₀, hk₀⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
    have hk₀x := (htr π hπ k₀ hk₀ (.address (i, π))).mpr (inTriple_address hi)
    obtain rfl := AtMostOneRayPerSite.star_eq s₀.uniq hx hk₀x
    exact ⟨π, hπ, (htr π hπ k hk₀ _).mp hx, (htr π hπ k hk₀ _).mp hy⟩
  · rintro ⟨π, hπ, hx, hy⟩
    obtain ⟨k₀, hk₀⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
    exact ⟨k₀, (htr π hπ k₀ hk₀ _).mpr hx, (htr π hπ k₀ hk₀ _).mpr hy⟩

/-- **Under (i), every star of the copy is the triple of a leaf route.** -/
theorem copy_star_triple {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {k : Nat} (hk : (δ k).isSome) :
    ∃ π ∈ A.leafRoutes, ∀ ℓ, HoldsSite δ (placedSign (copyPlacement A)) k ℓ ↔ InTriple π ℓ := by
  have htr := copy_triples hMGU A δ ε h
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  obtain ⟨ℓ₀, hℓ₀⟩ := s₀.holds k hk
  obtain ⟨i, π, hi, hπ, rfl⟩ := copy_leaf (s₀.holds_site hℓ₀)
  obtain ⟨k₀, hk₀⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
  have hk₀x := (htr π hπ k₀ hk₀ (.address (i, π))).mpr (inTriple_address hi)
  obtain rfl := AtMostOneRayPerSite.star_eq s₀.uniq hℓ₀ hk₀x
  exact ⟨π, hπ, htr π hπ k hk₀⟩

/-- **The leaves of the counit placement.** -/
theorem discard_leaf {A : Formula} {ℓ : StableSite} (h : placedSites (discardPlacement A) ℓ) :
    ∃ π, π ∈ A.leafRoutes ∧ ℓ = .address (0, π) := by
  obtain ⟨c, hc, hcℓ⟩ := h
  simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route _ _).mp hcℓ
  exact ⟨π, by rwa [Formula.leafRoutes_dual] at hπ, by simp⟩

/-- **In the counit law's cut, the triple of `π` reaches every star of the counit holding `π`**:
through the wire of `π`. -/
theorem counit_reach {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {π : List Branch} (hπ : π ∈ A.leafRoutes) {k₀ : Nat}
    (hk₀ : HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (0, π))) {m : Nat}
    (hm : HoldsSite ε (placedSign (discardPlacement A)) m (.address (0, π))) :
    (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).LinkReach
      (siteColours (cutSites A (2, []) (3, []))) (4 * k₀) (2 * m + 1) := by
  have htr := copy_triples hMGU A δ ε h
  have hΘ := h.1.arrow.apart
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  obtain ⟨hK, hY, -⟩ := counit_cut_facts hMGU h.1 h.2.1
  have hk₂ := (htr π hπ k₀ hk₀ (.address (2, π))).mpr (.inr (.inr rfl))
  obtain ⟨p₂, y, hp₂⟩ := hk₂
  rw [leafSign_copy hΘ hπ (.inr rfl)] at hp₂
  have hy : PlainTerm y := (h.1.arrow.mem.1.2.rayRef_siteRay hp₂).1
  have hR₂ : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (4 * k₀) p₂ =
      some (siteRay (!isNegativeRoute A π) (.address (2, π)) y) := by
    rw [show 4 * k₀ = 2 * (2 * k₀) by omega]
    exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp₂)
  obtain ⟨j, hw₀, hw₁⟩ := counit_wire hπ
  obtain ⟨p, t, hp⟩ := hm
  rw [leafSign_discard hπ] at hp
  have hp' := rayRef_relocate_of_rayRef (ρ := discardRel A) hp
  rw [discardRel_map] at hp'
  have hR₃ : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * m + 1) p =
      some (siteRay (isNegativeRoute A π) (.address (3, π)) t) := rayRef_odd hp'
  have ht : PlainTerm t := (hY.1.2.rayRef_siteRay hp').1
  have d₁ : Dual (siteColours (cutSites A (2, []) (3, [])))
      (siteRay (!isNegativeRoute A π) (.address (2, π)) y)
      (siteRay (isNegativeRoute A π) (.address (2, π)) X) :=
    (dual_siteColours_iff hy (PlainTerm.var 0)).mpr
      ⟨cutSites_high hπ (.inl rfl), rfl, rfl, unifiable_var_right y 0⟩
  have d₂ : Dual (siteColours (cutSites A (2, []) (3, [])))
      (siteRay (!isNegativeRoute A π) (.address (3, π)) X)
      (siteRay (isNegativeRoute A π) (.address (3, π)) t) :=
    (dual_siteColours_iff (PlainTerm.var 0) ht).mpr
      ⟨cutSites_high hπ (.inr rfl), rfl, rfl, unifiable_var 0 t⟩
  have l₁ := RawConstellation.linked_of_rayRef (a := (4 * k₀, p₂)) (b := (2 * (2 * j + 1), 0))
    hR₂ (ProofStructure.rayRef_even (rayRef_odd hw₀)) d₁
  have l₂ := RawConstellation.linked_of_rayRef (a := (2 * (2 * j + 1), 1)) (b := (2 * m + 1, p))
    (ProofStructure.rayRef_even (rayRef_odd hw₁)) hR₃ d₂
  exact .tail (.tail .refl l₁) l₂

/-- **Under (i), every star of the counit holds at most one leaf**: a star holding two would join
their triples in the counit law's cut, against the counit law's partition. -/
theorem counit_discrete {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {m : Nat} {x y : StableSite}
    (hx : HoldsSite ε (placedSign (discardPlacement A)) m x)
    (hy : HoldsSite ε (placedSign (discardPlacement A)) m y) : x = y := by
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  have sε := admissibleShaped_of_isAdmissibleArrow (by simp [rootPlacement]) h.2.1
  have hΘ := h.1.arrow.apart
  obtain ⟨π, hπ, rfl⟩ := discard_leaf (sε.holds_site hx)
  obtain ⟨π', hπ', rfl⟩ := discard_leaf (sε.holds_site hy)
  obtain ⟨k, hk⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
  obtain ⟨k', hk'⟩ := s₀.cover _ (leaf_copy hπ' (.inl rfl))
  have hr := (counit_reach hMGU h hπ hk hx).trans (counit_reach hMGU h hπ' hk' hy).symm
  obtain ⟨hK, hY, N, H, he⟩ := counit_cut_facts hMGU h.1 h.2.1
  have hlocδ : Located (placedSites (copyPlacement A)) δ := h.1.arrow.mem.1.2
  have hloc : Located (fun _ => True) (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) :=
    located_frame (located_frame (hlocδ.mono fun _ _ => trivial) (hK.1.2.mono fun _ _ => trivial))
      (hY.1.2.mono fun _ _ => trivial)
  obtain ⟨p, t, hp⟩ := hk
  obtain ⟨p', t', hp'⟩ := hk'
  rw [placedSign_copy_low hΘ hπ (.inl rfl)] at hp
  rw [placedSign_copy_low hΘ hπ' (.inl rfl)] at hp'
  have hF := (starPartition_frozen_iff hMGU H hloc (not_cutSites_low (.inl rfl) π)
    (not_cutSites_low (.inl rfl) π')).mpr ⟨(4 * k, p), (4 * k', p'), t, t',
      by rw [show 4 * k = 2 * (2 * k) by omega]
         exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp),
      by rw [show 4 * k' = 2 * (2 * k') by omega]
         exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp'), hr⟩
  rw [starPartition_presentationEquivalent he] at hF
  rcases (counit_partition hMGU A δ ε h π hπ _).mp hF with e | e <;>
    simp only [StableSite.address.injEq, Prod.mk.injEq] at e
  · rw [e.2]
  · omega

/-- **Under (i), the counit's blocks are single leaves.** -/
theorem starPartition_discard_iff {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) (x y : StableSite) :
    starPartition ε (placedSign (discardPlacement A)) x y ↔
      x = y ∧ placedSites (discardPlacement A) x := by
  have sε := admissibleShaped_of_isAdmissibleArrow (by simp [rootPlacement]) h.2.1
  constructor
  · rintro ⟨m, hx, hy⟩
    exact ⟨counit_discrete hMGU h hx hy, sε.holds_site hx⟩
  · rintro ⟨rfl, hl⟩
    obtain ⟨m, hm⟩ := sε.cover _ hl
    exact ⟨m, hm, hm⟩

end Partitions

/-! ## Step 8: uniqueness up to `~E` -/

section UniqueE

/-- **A permutation sending one variable to another.** -/
theorem exists_perm_var (x x' : Nat) : ∃ ν : VariablePermutation, ν.forward x = x' := by
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending [(x, x')] (by
    intro p hp q hq
    simp only [List.mem_singleton] at hp hq
    subst hp hq
    exact ⟨fun _ => rfl, fun _ => rfl⟩)
  exact ⟨ν, hν (x, x') (List.mem_singleton.mpr rfl)⟩

/-- **Step 8, uniqueness up to `~E`**: under (i), `δ ~E δ_A` and `ε ~E ε_A`, for `~E` the erased
equivalence `ErasedEquivalent` (equality in 𝐀 after the plain rays are erased), not `~ps`. -/
theorem counitCocomm_unique {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) :
    ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A) := by
  have hA := copy_signs hMGU A δ ε h
  have hcan := (copyArrow_comonoid_and_noTensor hMGU A).2.1 hA
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have hne' : discardPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  have sc := admissibleShaped_of_isAdmissibleArrow hne hcan.1
  have sε := admissibleShaped_of_isAdmissibleArrow hne' h.2.1
  have sd := admissibleShaped_of_isAdmissibleArrow hne' hcan.2.1
  refine ⟨(erasedEquivalent_iff_blocks s₀ sc).mpr ⟨?_, ?_⟩,
    (erasedEquivalent_iff_blocks sε sd).mpr ⟨?_, ?_⟩⟩
  · funext x y
    exact propext ((starPartition_copy_iff hMGU h x y).trans
      (starPartition_copy_iff hMGU hcan x y).symm)
  · intro k hk
    obtain ⟨π, hπ, hkπ⟩ := copy_star_triple hMGU h hk
    obtain ⟨⟨x, hx⟩, -⟩ := copy_payloads hMGU A δ ε h π hπ
    obtain ⟨⟨x', hx'⟩, -⟩ := copy_payloads hMGU A _ _ hcan π hπ
    obtain ⟨ν, hν⟩ := exists_perm_var x x'
    refine ⟨ν, fun ℓ hℓ => ?_⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 3 ∧ ℓ = .address (i, π) := by
      rcases (hkπ ℓ).mp hℓ with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    rw [hx i hi, hx' i hi]
    show Term.var x' = Term.var (ν.forward x)
    rw [hν]
  · funext x y
    exact propext ((starPartition_discard_iff hMGU h x y).trans
      (starPartition_discard_iff hMGU hcan x y).symm)
  · intro m hm
    obtain ⟨ℓ₀, hℓ₀⟩ := sε.holds m hm
    obtain ⟨π, hπ, rfl⟩ := discard_leaf (sε.holds_site hℓ₀)
    obtain ⟨-, w, hw⟩ := copy_payloads hMGU A δ ε h π hπ
    obtain ⟨-, w', hw'⟩ := copy_payloads hMGU A _ _ hcan π hπ
    obtain ⟨ν, hν⟩ := exists_perm_var w w'
    refine ⟨ν, fun ℓ hℓ => ?_⟩
    obtain rfl := counit_discrete hMGU h hℓ hℓ₀
    rw [hw, hw']
    show Term.var w' = Term.var (ν.forward w)
    rw [hν]

end UniqueE

/-! ## Step 8: uniqueness up to `~ps` -/

section UniquePs

/-- **A constellation `~ps` to the identity has no plain ray**, such as the counit law's composite
under (ii): the identity has none, and forgetting the sites of plain rays keeps plain rays
plain. -/
theorem counit_composite_noPlain {A : Formula} {C : RawConstellation signature}
    (hps : PlainSiteEquivalent C (rootIdent A)) :
    ∀ k p y, C.rayRef k p = some y → ¬ PlainTerm y := by
  intro k p y hy hpl
  obtain ⟨e⟩ := hps
  obtain ⟨κ, β, π, hf, -, -, -⟩ := presentationEquiv_refMap e
  have h₁ : (C.mapRays forgetSite).rayRef k p = some (forgetSite y) := by
    rw [RawConstellation.rayRef_mapRays, hy]
    rfl
  have h₂ := hf h₁
  rw [RawConstellation.rayRef_mapRays] at h₂
  obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.mp h₂
  have hpl' : PlainTerm (forgetSite y') := by
    rw [e']
    exact PlainTerm.rename _ (plainTerm_forgetSite_iff.mpr hpl)
  have hpy' := plainTerm_forgetSite_iff.mp hpl'
  unfold rootIdent at hy'
  rw [etaWires_eq_ofPairs] at hy'
  obtain ⟨-, z, -, ez⟩ := rayRef_ofPairs_lt hy'
  rw [ez] at hpy'
  exact siteRay_not_plain hpy'

/-- **A plain ray reached in the counit law's cut gives a plain ray of the composite**: it is a free
ray of its component, so, substituted and renamed, a ray of the frozen contraction, which presents
the composite. -/
theorem counit_plain_composite {A : Formula} {δ ε : RawConstellation signature}
    (hδ : IsAdmissibleArrow (copyPlacement A) δ) (hε : IsAdmissibleArrow (discardPlacement A) ε)
    {o : Nat} (ho : ((cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) o).isSome) {a : Nat × Nat}
    {x : Term signature}
    (hx : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef a.1 a.2 = some x)
    (hpl : PlainTerm x)
    (hr : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).LinkReach
      (siteColours (cutSites A (2, []) (3, []))) o a.1) :
    ∃ k p y, (repComp hMGU A [] [] [A.dual, A] [] ε δ).rayRef k p = some y ∧ PlainTerm y := by
  obtain ⟨-, -, N, H, he⟩ := counit_cut_facts hMGU hδ hε
  obtain ⟨q, hq, -⟩ := (contracted_star_rays hMGU H ⟨o, ho⟩).2.2.2 a x hx hr
    (fun _ y _ hd => not_dual_plain_left hpl hd)
  have h₁ := (contracted_star_rays hMGU H ⟨o, ho⟩).1 q
  rw [hq, hx] at h₁
  have hps : PlainTerm (Term.subst (vertexSubst hMGU (forestClass H ⟨o, ho⟩)
      (freePortAt (forestClass H ⟨o, ho⟩) q).val.vertex) x) :=
    hpl.subst_closed _ (plainTerm_vertexSubst hMGU _ _)
  have hF : (frozenContraction hMGU (cutSites A (2, []) (3, []))
      (cutUnion A (2, []) (3, []) δ (counitAt3 A ε))).rayRef
        (forestClass H ⟨o, ho⟩).val.val.natCode q.val =
      some (Term.subst (vertexSubst hMGU (forestClass H ⟨o, ho⟩)
        (freePortAt (forestClass H ⟨o, ho⟩) q).val.vertex) x) := by
    rw [frozenContraction_rayRef, h₁]
    exact congrArg some (freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hps))
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  obtain ⟨k, p, -, -, hkp⟩ := hb hF
  exact ⟨k, p, _, hkp, PlainTerm.rename _ hps⟩

/-- **Under (ii), neither `δ` nor `ε` has a plain ray**: one would be a free ray of a component of
the counit law's cut, so a ray of the composite, which is `~ps` the identity. -/
theorem commParComonoid_noPlain {A : Formula} {δ ε : RawConstellation signature}
    (h : CommParComonoid hMGU A δ ε) :
    (∀ k p x, δ.rayRef k p = some x → ¬ PlainTerm x) ∧
      (∀ k p x, ε.rayRef k p = some x → ¬ PlainTerm x) := by
  have hnp := counit_composite_noPlain (h.2.2.2.1)
  refine ⟨fun k p x hx hpl => ?_, fun m p x hx hpl => ?_⟩
  · have hR : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (4 * k) p = some x := by
      rw [show 4 * k = 2 * (2 * k) by omega]
      exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hx)
    obtain ⟨k', p', y, hy, hpy⟩ := counit_plain_composite hMGU h.1 h.2.1
      (RawConstellation.isSome_of_rayRef hR) (a := (4 * k, p)) hR hpl .refl
    exact hnp _ _ _ hy hpy
  · have hx' : (counitAt3 A ε).rayRef m p = some x := by
      show ((discardRel A).relocate ε).rayRef m p = some x
      show (ε.mapRays (discardRel A).ray).rayRef m p = some x
      rw [RawConstellation.rayRef_mapRays, hx]
      exact congrArg some ((discardRel A).ray_plain hpl)
    have hR : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * m + 1) p = some x :=
      rayRef_odd hx'
    obtain ⟨k', p', y, hy, hpy⟩ := counit_plain_composite hMGU h.1 h.2.1
      (RawConstellation.isSome_of_rayRef hR) (a := (2 * m + 1, p)) hR hpl .refl
    exact hnp _ _ _ hy hpy

/-- **Step 8, uniqueness up to `~ps`**: under (ii), `δ ~ps δ_A` and `ε ~ps ε_A`, for `~ps` the
equality of 𝐀, `PlainSiteEquivalent`. (ii)'s counit law at the second output, up to `~ps`, leaves
no plain ray in `δ` and `ε`, nor in `δ_A` and `ε_A`, which satisfy (ii) too
(`commParComonoid_noPlain`); a constellation with no plain ray is its own erasure (the model's
`erasePlain_eq_self_of_not_plain`), so the uniqueness up to `~E` that (i) gives, through
`counitCocomm_of_commParComonoid`, is uniqueness up to `~ps` here. -/
theorem commParComonoid_unique {A : Formula} {δ ε : RawConstellation signature}
    (h : CommParComonoid hMGU A δ ε) :
    PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A) := by
  have hi := counitCocomm_of_commParComonoid hMGU h
  obtain ⟨hδE, hεE⟩ := counitCocomm_unique hMGU hi
  have hA := copy_signs hMGU A δ ε hi
  obtain ⟨n₁, n₂⟩ := commParComonoid_noPlain hMGU h
  obtain ⟨c₁, c₂⟩ := commParComonoid_noPlain hMGU (commParComonoid_copyArrow hMGU A hA)
  have e₁ : PlainSiteEquivalent (erasePlain δ) (erasePlain (copyArrow A)) := hδE
  have e₂ : PlainSiteEquivalent (erasePlain ε) (erasePlain (discardArrow A)) := hεE
  rw [erasePlain_eq_self_of_not_plain n₁, erasePlain_eq_self_of_not_plain c₁] at e₁
  rw [erasePlain_eq_self_of_not_plain n₂, erasePlain_eq_self_of_not_plain c₂] at e₂
  exact ⟨e₁, e₂⟩

end UniquePs

/-! ## Theorem D4 -/

section D4

/-- **Theorem D4** (agent D): for a formula `A` (MLL without units), one counit law and
cocommutativity up to `~E` (i), or a commutative `⅋`-comonoid in 𝐀 (ii), are carried by some `δ`,
`ε` exactly when `A` is a `⅋` of negative literals (iii); every such structure is then the
canonical one, up to `ErasedEquivalent` (`~E`) under (i) and up to `PlainSiteEquivalent` (`~ps`)
under (ii). `hMGU` is the library's assumption on unification, which every composite needs. -/
theorem comonoid_classification :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula),
      ((∃ δ ε, CounitCocomm hMGU A δ ε) ↔ IsNegPar A) ∧
      ((∃ δ ε, CommParComonoid hMGU A δ ε) ↔ IsNegPar A) ∧
      (∀ δ ε, CounitCocomm hMGU A δ ε →
        ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A)) ∧
      (∀ δ ε, CommParComonoid hMGU A δ ε →
        PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A)) := by
  intro hMGU A
  refine ⟨⟨fun ⟨δ, ε, h⟩ => copy_signs hMGU A δ ε h,
      fun hA => ⟨_, _, (copyArrow_comonoid_and_noTensor hMGU A).2.1 hA⟩⟩,
    ⟨fun ⟨δ, ε, h⟩ => copy_signs hMGU A δ ε (counitCocomm_of_commParComonoid hMGU h),
      fun hA => ⟨_, _, commParComonoid_copyArrow hMGU A hA⟩⟩,
    fun δ ε h => counitCocomm_unique hMGU h,
    fun δ ε h => commParComonoid_unique hMGU h⟩

end D4

end TranscendentalSyntax.MLL.LocalisedStellar
