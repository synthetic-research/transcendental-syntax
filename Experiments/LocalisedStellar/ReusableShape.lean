import Experiments.LocalisedStellar.AdmissibleShape
import Experiments.LocalisedStellar.ReusableObjects

/-!
# The localised stellar model: D4's converse, the shape of a structure satisfying (i)

**D4, (i) ⇒ "no tensor", agent D's steps 1–5** (`copy_noTensor`), and **(ii) ⇒ (i)**
(`counitCocomm_of_commParComonoid`). Let `A` be an MLL formula without units, and `δ`, `ε`
constellations satisfying D4 (i), `CounitCocomm hMGU A δ ε` (from
`LocalisedStellar.ReusableObjects`): admissible arrows over `⊢ A^⊥, A, A` at the roots `0, 1, 2`
and over `⊢ A^⊥` at the root `0` (`copyPlacement A`, `discardPlacement A`), with the counit law at
the second output, `ε ∘_b δ ~E id_A`, and cocommutativity, `σ·δ ~E δ`. Then each star of `δ` that
holds an input leaf `π@0` holds exactly the triple `π@0`, `π@1`, `π@2`, and `A` has no tensor. This
is the first half of the converse of agent D's Theorem D4 on the reusable objects, whose forward
direction is `LocalisedStellar.ReusableObjects`: the payloads and the signs (steps 6 and 7) are in
`LocalisedStellar.ReusablePayloads`, and the uniqueness of the structure (step 8) and D4 itself in
`LocalisedStellar.ReusableUniqueness`.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with their exact
hypotheses. Steps 2–5 are each stated as `∀ (hMGU : ∀ n : Nat,
ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
(δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → …`. Two hypotheses: `hMGU`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
which every composite needs (the first explicit argument of each of the module's 11 declarations
that take it; it is never discharged); and D4 (i) for `δ`, `ε`.
- Step 1, the counts. `starCount_copy`, with the binders `{A} {δ}
  (h : IsAdmissibleArrow (copyPlacement A) δ) {M} (hM : δ.SupportBelow M)`:
  `starCount M δ = parCount A + 2 * tensorCount A + 1`. `starCount_discard`, with
  `(h : IsAdmissibleArrow (discardPlacement A) ε)` and `(hM : ε.SupportBelow M)`:
  `starCount M ε = parCount A + 1`. Both are the model's `admissible_starCount` (`k⊗ + 1` stars)
  at these placements; they need admissibility only, not (i).
- Step 2, symmetry (`copy_symmetry`): for leaf routes `π`, `π'` of `A`, the star partition of `δ`,
  under the members' signs `placedSign (copyPlacement A)`, relates `π@0` to `π'@1` exactly when it
  relates `π@0` to `π'@2`.
- Step 3, the counit law's partition (`counit_partition`): in the composite
  `repComp hMGU A [] [] [A.dual, A] [] ε δ`, the block of `π@0` is `{π@0, π@1}`.
- Step 4, triples (`copy_triples`): a star `k` of `δ` holding `π@0` holds a site `ℓ` exactly when
  `ℓ` is `π@0`, `π@1` or `π@2`.
- Step 5, no tensor (`copy_noTensor`): `tensorCount A = 0`, so `A` is a `⅋` of literals.
- (ii) ⇒ (i) (`counitCocomm_of_commParComonoid`, with the binders `(hMGU) {A} {δ ε}
  (h : CommParComonoid hMGU A δ ε)`): `CounitCocomm hMGU A δ ε`. Hence a commutative
  `⅋`-comonoid in 𝐀 sits on a formula with no tensor (`tensorCount_eq_zero_of_commParComonoid`,
  the same binders, `tensorCount A = 0`).
- Behind steps 4, 6 and 8, a general fact (`starPartition_frozen_iff`, with the binders `(hMGU) {R}
  {L S} {N} (H : SolvableForest R (siteColours L) N) (hloc : Located S R) {s} {ℓ ℓ'}
  (hℓ : ¬ L ℓ) (hℓ' : ¬ L ℓ')`): off the interface `L`, two sites are in one star of the frozen
  contraction `frozenContraction hMGU L R` exactly when the stars of `R` holding them, with their
  signs, reach each other by links of the colours of `L`.

**`CommParComonoid` and `CounitCocomm`, exactly.** Both are predicates on given representatives `δ`
and `ε` (`LocalisedStellar.ReusableObjects`), not a category of comonoids: no comonoid morphism, no
composition of comonoids and no canonical choice of representative is defined, here or there.
- `CommParComonoid hMGU A δ ε`, D4 (ii): `δ` and `ε` admissible as above, with both counit laws,
  coassociativity and cocommutativity up to `PlainSiteEquivalent` (`~ps`, the equality of 𝐀).
- `CounitCocomm hMGU A δ ε`, D4 (i): `δ` and `ε` admissible, with the counit law at the second
  output and cocommutativity up to `ErasedEquivalent` (`~E`): `~ps` after the plain rays of both
  sides are erased (`erasePlain`). `~ps` implies `~E` (the model's `ErasedEquivalent.of_plainSite`);
  the converse is not claimed.
- **The weakening** `counitCocomm_of_commParComonoid` keeps the two admissibility conjuncts and
  takes the counit law at the second output and cocommutativity from `~ps` to `~E` by
  `ErasedEquivalent.of_plainSite` (`LocalisedStellar.ErasureCongruence`); it drops the counit law
  at the first output and coassociativity. D4's converse uses (ii) as (i) only through it.

**The proofs.**
- *The counts*: the model's `admissible_starCount`, with the tensors of the two placements
  (`placedTensors_copy`, `ReusableShape.placedTensors_discard`, through the model's
  `tensorCount_dual`).
- *Symmetry*: `~E` keeps the star partition (`starPartition_of_erasedEquivalent`, through the
  erasure: `starPartition_erasePlain` and `erasedEquivalent_iff_presentationEquivalent` of
  `LocalisedStellar.AdmissibleShape`, and the model's `starPartition_presentationEquivalent`); the
  exchange names `δ` by a relocation fixing the root `0` and exchanging `1` and `2`
  (`swapRel_moves`), which transports what each star holds (`holdsSite_relocate_iff`); and the
  signs at `π'@1` and `π'@2` agree (`leafSign_copy`).
- *The counit law's partition*: `~E` with the identity `rootIdent A`, whose block of `π@0` is its
  wire (`starPartition_rootIdent`, through `holdsSite_ofPairs_iff`).
- *The composite as a contraction*: the counit law's composite is the wired cut of `δ` and the
  counit named at the root `3` (`repComp_counit`, `counitAt3`), so the model's
  `wiredCut_contraction` makes it a presentation of the frozen contraction of a solvable forest
  (`counit_cut_facts`), whose star partition off the interface is `starPartition_frozen_iff`.
- *Triples*, D's argument: the star of `π@0` reaches, in the cut, every leaf of its block of the
  composite, the wire `{π@0, π@1}` (step 3); were it to hold no leaf at the root `2`, it would by
  symmetry (step 2) hold none at the root `1`, have no link (`linkReach_eq_of_isolated`), and miss
  `π@1`.
- *No tensor*: the triples are the blocks of `δ`, one for each leaf of `A`, so the model's
  `blockCount_starPartition` and the main library's `SitePartition.siteCount_image` count them as
  `p + t + 1` (`leafCount_eq`), against `p + 2t + 1` (step 1).

**Theorem D2 is not used.** From D2's development the proofs use only results of
`LocalisedStellar.AdmissibleShape`: D's note (`admissibleShaped_of_isAdmissibleArrow`), applied to
admissible arrows, the shape's coverage and erasure (`AdmissibleShaped.cover`,
`AdmissibleShaped.erase`, `starPartition_erasePlain`),
`erasedEquivalent_iff_presentationEquivalent` and `ShapedSide.dom`; and `located_frame`, of
`LocalisedStellar.TestFrames`. No separation theorem of D2 is used, none is generalised, and D2's
module, `LocalisedStellar.AdmissibleSeparation`, is not imported.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. D4's contract, as agent PP's package (§5) states it: `hMGU` is taken wherever a
composite occurs, and never discharged; composites are `repComp`; formulas are MLL formulas
without units; (i) is up to `~E` and (ii) up to `~ps`.

**What is not claimed.**
- Here: the payloads, the signs and the uniqueness (in `LocalisedStellar.ReusablePayloads` and
  `LocalisedStellar.ReusableUniqueness`).
- Closure under isomorphism: agent D's consequence that the class of formulas carrying the
  structure is closed under isomorphism is not formalised; nor is uniqueness up to `~ps` under (i)
  alone.
- Anything about formulas with units, about composites other than `repComp`, or about a category of
  comonoids, comonoid morphisms or the naturality of copying.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: D4 is agent D's theorem in #58's research, not a statement of ES2022 or
  the thesis; no priority is claimed for it.

**The public surface.** All 39 declarations are public, and none is private, as the promotion's map
keeps them:
- the headlines above: `starCount_copy`, `starCount_discard`, `copy_symmetry`, `counit_partition`,
  `copy_triples`, `copy_noTensor`, `counitCocomm_of_commParComonoid`,
  `tensorCount_eq_zero_of_commParComonoid` and `starPartition_frozen_iff`;
- the counts: `leafCount_eq`, `copyPlacement`, `discardPlacement`, `placedTensors_copy` and, in the
  module's own namespace, `ReusableShape.placedTensors_discard`, a helper of `starCount_discard`;
- the frozen contraction: `plainTerm_underlying`, `not_dual_outside`,
  `holdsSite_frozen_of_linkReach` and `exists_origin_of_holdsSite_frozen`;
- symmetry: `starPartition_of_erasedEquivalent`, `holdsSite_relocate_iff`,
  `starPartition_relocate_iff`, `starPartition_congr_sign`, `swapPos`, `swapRel`, `swapRel_moves`
  and `leafSign_copy`;
- the counit law's partition: `pairEnds_getElem?_even`, `pairEnds_getElem?_odd`,
  `holdsSite_ofPairs_iff`, `placedSign_ident` and `starPartition_rootIdent`;
- triples: `counitAt3`, `repComp_counit`, `counit_cut_facts`, `not_cutSites_low`,
  `cutUnion_offCut`, `linkReach_eq_of_isolated`, `placedSign_copy_low` and `copy_leaf`.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
`LocalisedStellar.ReusablePayloads` builds on it.

**The records** (#58). Theorem D4 is agent D's, by hand (issuecomment-7224838632, §1). Agent L1
proved steps 1–5 and (ii) ⇒ (i) in Lean in its phase 1 (issuecomment-7227598704), and D4 in full in
its phase 2 (issuecomment-7228101774). Review 32 (issuecomment-7235747978) decided to promote the
R00 results; agent PP's package (issuecomment-7236523004), review 33 (issuecomment-7236752909) and
PP's addendum (issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The declarations come from the probe
`Probe/ReusableShape.lean` of branch `research/c3-r00-products` at 408998d (blob e67ede9; its
declarations unchanged since bde17ef, and its header changed in 7d5beff), with their statements
and proofs unchanged but for the names: the probe's namespace `MLL.ProbeR00` is the model's,
`MLL.LocalisedStellar`, and `placedTensors_discard` is `ReusableShape.placedTensors_discard`.
- Not ported: the probe's copies `tensorCount_dual` and `subst_siteRay`, for the model's
  (`LocalisedStellar.SignTestedCut` and `LocalisedStellar.Core`), which the proofs use instead.
- Not ported: the six statement propositions. `D4SymmetryStatement`, `D4CounitPartitionStatement`,
  `D4TriplesStatement` and `D4NoTensorStatement` are written out as the types of `copy_symmetry`,
  `counit_partition`, `copy_triples` and `copy_noTensor`; `D4PayloadStatement` and
  `D4SignStatement` as those of `copy_payloads` and `copy_signs` in
  `LocalisedStellar.ReusablePayloads`.

The module header is new. Docstrings are made exact, with no change to any statement:
the four steps carry their statements' docstrings; `starCount_copy` and `starCount_discard` say
that they need admissibility only; `not_dual_outside` and `linkReach_eq_of_isolated` state their
hypotheses; `counitCocomm_of_commParComonoid` says which conjuncts it weakens and how; and "main's"
model lemmas are the model's. Lines longer than 100 characters are broken, with no other change.

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports:
- `LocalisedStellar.ReusableObjects`, which owns `CounitCocomm` and `CommParComonoid` (PR E3);
- `LocalisedStellar.AdmissibleShape`, which owns D's note, the erasure and `ShapedSide.dom`, the
  leaves as the domain of a shaped side's star partition.

`ShapedSide.dom` and `located_frame`, with `unifiable_var_right`, which
`LocalisedStellar.ReusableUniqueness` uses, were first in Theorem D2's module,
`LocalisedStellar.AdmissibleSeparation`. PR E4 of the promotion moved them unchanged to the
modules of their notions, `AdmissibleShape` (`ShapedSide`) and `LocalisedStellar.TestFrames`
(`frame`, beside `unifiable_var`), so that the imports do not suggest that D4 needs D2. The
import closure has 363 modules, three fewer than with D2's module (`AdmissibleSeparation`,
`HubTests` and `InstanceTerms`).

Every other module that owns a declaration the proofs use is in their closure: in the model,
`TestFrames` (`located_frame`), `MemberCount` (`admissible_starCount`,
`blockCount_starPartition`), `BlockFusion` (`wiredCut_contraction`, `contracted_star_rays`,
`frozenContraction_ray_origin`), `ForestContraction`, `ArrowStarPolycategory` (`repComp`, `named`),
`AdmissibleCategory` (`rootIdent`), `CanonicalIdentity`, `GNetConditions`, `ErasureCongruence`,
`ExternalCoverage`, `StarPartitions`, `SignTestedCut` and `Core`, among others; in the main library,
`PartitionTreeCount` and `PartitionOrthogonality` (the counts of blocks and sites) and the
constellations, placements, sites and terms below them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The counts -/

section Counts

/-- **A formula's leaves are its connectives plus one.** -/
theorem leafCount_eq : ∀ C : Formula, leafCount C = tensorCount C + parCount C + 1
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [leafCount, tensorCount, parCount, leafCount_eq a, leafCount_eq b]
      omega
  | .par a b => by
      simp only [leafCount, tensorCount, parCount, leafCount_eq a, leafCount_eq b]
      omega

/-- **The copy placement** `A^⊥, A, A` at the roots `0, 1, 2`. -/
abbrev copyPlacement (A : Formula) : Placement := rootPlacement [A.dual, A, A] 0

/-- **The counit placement** `A^⊥` at the root `0`. -/
abbrev discardPlacement (A : Formula) : Placement := rootPlacement [A.dual] 0

theorem placedTensors_copy (A : Formula) :
    placedTensors (copyPlacement A) = parCount A + 2 * tensorCount A := by
  simp only [placedTensors, rootPlacement, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, tensorCount_dual]
  omega

theorem ReusableShape.placedTensors_discard (A : Formula) :
    placedTensors (discardPlacement A) = parCount A := by
  simp only [placedTensors, rootPlacement, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, tensorCount_dual]
  omega

/-- **Step 1, `δ`'s stars**: an admissible arrow over `⊢ A^⊥, A, A` at the roots has `p + 2t + 1`
stars, for `A` with `p` pars and `t` tensors. -/
theorem starCount_copy {A : Formula} {δ : RawConstellation signature}
    (h : IsAdmissibleArrow (copyPlacement A) δ) {M : Nat} (hM : δ.SupportBelow M) :
    starCount M δ = parCount A + 2 * tensorCount A + 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (copyPlacement A)
  rw [admissible_starCount h.arrow.apart (by simp [rootPlacement]) h hM hN, placedTensors_copy]

/-- **Step 1, `ε`'s stars**: an admissible arrow over `⊢ A^⊥` at the root has `p + 1` stars, for
`A` with `p` pars. -/
theorem starCount_discard {A : Formula} {ε : RawConstellation signature}
    (h : IsAdmissibleArrow (discardPlacement A) ε) {M : Nat} (hM : ε.SupportBelow M) :
    starCount M ε = parCount A + 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (discardPlacement A)
  rw [admissible_starCount h.arrow.apart (by simp [rootPlacement]) h hM hN,
    ReusableShape.placedTensors_discard]

end Counts

/-! ## The star partition of a frozen contraction, off the interface -/

section FrozenPartition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L S : StableSite → Prop} {N : Nat}
  (H : SolvableForest R (siteColours L) N)

/-- **Colour erasure always gives a plain term.** -/
theorem plainTerm_underlying : ∀ t : Term signature, PlainTerm (Term.underlying t)
  | .var x => .var x
  | .app _ args => PlainTerm.app _ _ fun i => plainTerm_underlying (args i)

/-- **A site ray off the interface has no partner**: with a plain payload, at a site outside `L`,
it is the first ray of no link for the colours of `L`. -/
theorem not_dual_outside {b : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hℓ : ¬ L ℓ) (y : Term signature) : ¬ Dual (siteColours L) (siteRay b ℓ t) y :=
  fun hd => hℓ ((hasSelectedColour_siteRay_iff ht).mp hd.1)

include H in
/-- **A ray off the interface of a star that `o` reaches is in the frozen contraction's star of
`o`'s component**, with its sign and site. -/
theorem holdsSite_frozen_of_linkReach (hloc : Located S R) {s : StableSite → Bool}
    (o : R.Occurrence) {a : Nat × Nat} {ℓ : StableSite} {t : Term signature}
    (ha : R.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t)) (hℓ : ¬ L ℓ)
    (hr : R.LinkReach (siteColours L) o.val a.1) :
    HoldsSite (frozenContraction hMGU L R) s (forestClass H o).val.val.natCode ℓ := by
  have ht : PlainTerm t := (hloc.rayRef_siteRay ha).1
  obtain ⟨q, hq, -⟩ := (contracted_star_rays hMGU H o).2.2.2 a _ ha hr
    (fun _ y _ hd => not_dual_outside ht hℓ y hd)
  have h1 := (contracted_star_rays hMGU H o).1 q
  rw [hq, ha] at h1
  refine ⟨q.val, Term.subst (vertexSubst hMGU (forestClass H o)
    (freePortAt (forestClass H o) q).val.vertex) t, ?_⟩
  rw [frozenContraction_rayRef, h1]
  simp only [Option.map_some, subst_siteRay]
  exact congrArg some (freezeRay_of_not_selected fun hs => hℓ ((hasSelectedColour_siteRay_iff
    (ht.subst_closed _ (plainTerm_vertexSubst hMGU _ _))).mp hs))

include H in
/-- **A site ray off the interface in the frozen contraction comes from a star of its component**,
with its sign and site. -/
theorem exists_origin_of_holdsSite_frozen (hloc : Located S R) {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} (h : HoldsSite (frozenContraction hMGU L R) s k ℓ) :
    ∃ (o : R.Occurrence) (a : Nat × Nat) (t : Term signature),
      (forestClass H o).val.val.natCode = k ∧ R.LinkReach (siteColours L) o.val a.1 ∧
        R.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t) := by
  obtain ⟨p, u, hp⟩ := h
  obtain ⟨o, a, x, hk, hr, hx, -, hy⟩ := frozenContraction_ray_origin hMGU H hp
  rcases hloc _ _ _ hx with ⟨b, ℓ', t, -, ht, rfl⟩ | hpl
  · rw [subst_siteRay] at hy
    have hpt : PlainTerm (Term.subst (principalSubst hMGU H a.1) t) :=
      ht.subst_closed _ (plainTerm_principalSubst hMGU H a.1)
    by_cases hsel : L ℓ'
    · have hs : HasSelectedColour (siteColours L)
          (siteRay b ℓ' (Term.subst (principalSubst hMGU H a.1) t)) :=
        (hasSelectedColour_siteRay_iff hpt).mpr hsel
      unfold freezeRay at hy
      rw [ite_eq_left hs] at hy
      exact absurd (hy ▸ plainTerm_underlying _) siteRay_not_plain
    · have hs : ¬ HasSelectedColour (siteColours L)
          (siteRay b ℓ' (Term.subst (principalSubst hMGU H a.1) t)) :=
        fun h' => hsel ((hasSelectedColour_siteRay_iff hpt).mp h')
      rw [freezeRay_of_not_selected hs] at hy
      obtain ⟨rfl, rfl, -⟩ := siteRay_inj hy
      exact ⟨o, a, t, hk, hr, hx⟩
  · have hpl' : PlainTerm (Term.subst (principalSubst hMGU H a.1) x) :=
      hpl.subst_closed _ (plainTerm_principalSubst hMGU H a.1)
    rw [freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hpl')] at hy
    exact absurd (hy ▸ hpl') siteRay_not_plain

include H in
/-- **The star partition of a frozen contraction, off the interface, is reachability**: two sites
off the interface are in one star exactly when the stars of the union holding them reach each
other. -/
theorem starPartition_frozen_iff (hloc : Located S R) {s : StableSite → Bool} {ℓ ℓ' : StableSite}
    (hℓ : ¬ L ℓ) (hℓ' : ¬ L ℓ') :
    starPartition (frozenContraction hMGU L R) s ℓ ℓ' ↔
      ∃ (a a' : Nat × Nat) (t t' : Term signature), R.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t) ∧
        R.rayRef a'.1 a'.2 = some (siteRay (s ℓ') ℓ' t') ∧
          R.LinkReach (siteColours L) a.1 a'.1 := by
  constructor
  · rintro ⟨k, h, h'⟩
    obtain ⟨o, a, t, hk, hr, ha⟩ := exists_origin_of_holdsSite_frozen hMGU H hloc h
    obtain ⟨o', a', t', hk', hr', ha'⟩ := exists_origin_of_holdsSite_frozen hMGU H hloc h'
    have hc : forestClass H o = forestClass H o' :=
      RayInjectiveCorrectSaturatedDiagram.natCode_injective (hk.trans hk'.symm)
    have hoo := (forestClass_eq_iff H o o').mp hc
    exact ⟨a, a', t, t', ha, ha', hr.symm.trans (hoo.trans hr')⟩
  · rintro ⟨a, a', t, t', ha, ha', hr⟩
    let o : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩
    exact ⟨_, holdsSite_frozen_of_linkReach hMGU H hloc o ha hℓ .refl,
      holdsSite_frozen_of_linkReach hMGU H hloc o ha' hℓ' hr⟩

end FrozenPartition

/-! ## Step 2: symmetry -/

section Symmetry

/-- **`~E` keeps the star partition.** -/
theorem starPartition_of_erasedEquivalent {X Y : RawConstellation signature}
    (h : ErasedEquivalent X Y) (s : StableSite → Bool) : starPartition X s = starPartition Y s := by
  rw [← starPartition_erasePlain (Φ := X), ← starPartition_erasePlain (Φ := Y)]
  exact (starPartition_presentationEquivalent (erasedEquivalent_iff_presentationEquivalent.mp h)
    s).symm

/-- **A relocated located constellation holds the image of a site exactly when it held the site**,
with the signs read at the image. -/
theorem holdsSite_relocate_iff {ρ : SiteRelocation} {Φ : RawConstellation signature}
    {S : StableSite → Prop} (hl : Located S Φ) {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} :
    HoldsSite (ρ.relocate Φ) s k (ρ.map ℓ) ↔ HoldsSite Φ (fun z => s (ρ.map z)) k ℓ :=
  ⟨fun ⟨p, t, h⟩ => ⟨p, t, (rayRef_relocate_iff (ρ := ρ) hl).mp h⟩,
    fun ⟨p, t, h⟩ => ⟨p, t, (rayRef_relocate_iff (ρ := ρ) hl).mpr h⟩⟩

theorem starPartition_relocate_iff {ρ : SiteRelocation} {Φ : RawConstellation signature}
    {S : StableSite → Prop} (hl : Located S Φ) {s : StableSite → Bool} {x y : StableSite} :
    starPartition (ρ.relocate Φ) s (ρ.map x) (ρ.map y) ↔
      starPartition Φ (fun z => s (ρ.map z)) x y := by
  simp only [starPartition, holdsSite_relocate_iff hl]

/-- **The star partition at two sites sees the signs there only.** -/
theorem starPartition_congr_sign {Φ : RawConstellation signature} {s s' : StableSite → Bool}
    {x y : StableSite} (hx : s x = s' x) (hy : s y = s' y) :
    starPartition Φ s x y ↔ starPartition Φ s' x y := by
  simp only [starPartition, HoldsSite, hx, hy]

/-- **The naming of the swap of the two outputs.** -/
abbrev swapPos (A : Formula) : List (Formula × Nat) := (ListIso.swap [A.dual] [A] [A] []).pos

/-- **The relocation of the swap.** -/
noncomputable abbrev swapRel (A : Formula) : SiteRelocation :=
  moveRel (rootsAt ((swapPos A).map Prod.fst).zipIdx) (rootsAt (swapPos A))

/-- **The swap fixes the input and exchanges the two outputs.** -/
theorem swapRel_moves (A : Formula) : (swapRel A).MovesBelow (0, []) (0, []) ∧
    (swapRel A).MovesBelow (1, []) (2, []) ∧ (swapRel A).MovesBelow (2, []) (1, []) := by
  have hm : MovesPlacement (swapRel A) [(A.dual, (0, [])), (A, (1, [])), (A, (2, []))]
      [(A.dual, (0, [])), (A, (2, [])), (A, (1, []))] :=
    named_moves (Q := swapPos A) (ListIso.nodup _)
  cases hm with
  | cons _ h₀ hm =>
      cases hm with
      | cons _ h₁ hm =>
          cases hm with
          | cons _ h₂ _ => exact ⟨h₀, h₁, h₂⟩

theorem leafSign_copy {A : Formula} (hΘ : PlacedApart (copyPlacement A)) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) {i : Nat} (hi : i = 1 ∨ i = 2) :
    placedSign (copyPlacement A) (.address (i, π)) = !isNegativeRoute A π := by
  have hc : (A, ((i, []) : SequentVertex)) ∈ copyPlacement A := by
    rcases hi with rfl | rfl <;> simp [rootPlacement]
  have hs : formulaSites A (i, []) (.address (i, π)) := by
    have := formulaSites_of_route A (i, []) hπ
    simpa using this
  rw [placedSign_eq_leafSign hΘ hc hs]
  have := leafSign_route A (i, []) hπ
  simpa using this

/-- **Step 2, symmetry**: `σ·δ ~E δ` makes `δ`'s star partition invariant under the exchange of the
two outputs; for the star of an input leaf, it holds `π'@1` exactly when it holds `π'@2`. -/
theorem copy_symmetry :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
      (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
      ∀ π π', π ∈ A.leafRoutes → π' ∈ A.leafRoutes →
        (starPartition δ (placedSign (copyPlacement A)) (.address (0, π)) (.address (1, π')) ↔
          starPartition δ (placedSign (copyPlacement A)) (.address (0, π)) (.address (2, π'))) := by
  intro hMGU A δ ε h π π' hπ hπ'
  obtain ⟨h₀, h₁, h₂⟩ := swapRel_moves A
  have e₀ : (swapRel A).map (.address (0, π)) = .address (0, π) := by
    have := h₀ π
    simpa using this
  have e₁ : (swapRel A).map (.address (1, π')) = .address (2, π') := by
    have := h₁ π'
    simpa using this
  have hP := starPartition_of_erasedEquivalent h.2.2.2 (placedSign (copyPlacement A))
  have hl : Located (placedSites (copyPlacement A)) δ := h.1.arrow.mem.1.2
  have hΘ := h.1.arrow.apart
  have key := starPartition_relocate_iff (ρ := swapRel A) (s := placedSign (copyPlacement A))
    (x := .address (0, π)) (y := .address (1, π')) hl
  rw [e₀, e₁] at key
  have hnamed : named (swapPos A) δ = (swapRel A).relocate δ := rfl
  rw [← hnamed, hP] at key
  rw [key]
  refine starPartition_congr_sign (by rw [e₀]) ?_
  rw [e₁, leafSign_copy hΘ hπ' (.inr rfl), leafSign_copy hΘ hπ' (.inl rfl)]

end Symmetry

/-! ## Step 3: the counit law's partition is the identity's -/

section Identity

theorem pairEnds_getElem?_even : ∀ (l : List (SignedSite × SignedSite)) (i : Nat),
    (pairEnds l)[2 * i]? = (l[i]?).map Prod.fst
  | [], _ => by simp [pairEnds]
  | _ :: _, 0 => by simp [pairEnds]
  | e :: l, i + 1 => by
      rw [show 2 * (i + 1) = 2 * i + 2 by omega]
      simp only [pairEnds, List.getElem?_cons_succ]
      exact pairEnds_getElem?_even l i

theorem pairEnds_getElem?_odd : ∀ (l : List (SignedSite × SignedSite)) (i : Nat),
    (pairEnds l)[2 * i + 1]? = (l[i]?).map Prod.snd
  | [], _ => by simp [pairEnds]
  | _ :: _, 0 => by simp [pairEnds]
  | e :: l, i + 1 => by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
      simp only [pairEnds, List.getElem?_cons_succ]
      exact pairEnds_getElem?_odd l i

/-- **The star `k` of a list of binary stars holds the sites of the two ends of the `k`-th
pair.** -/
theorem holdsSite_ofPairs_iff {l : List (SignedSite × SignedSite)} {s : StableSite → Bool}
    {k : Nat} {ℓ : StableSite} :
    HoldsSite (ofPairs l) s k ℓ ↔ ∃ e, l[k]? = some e ∧ (e.1 = (s ℓ, ℓ) ∨ e.2 = (s ℓ, ℓ)) := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hp, y, hy, ey⟩ := rayRef_ofPairs_lt h
    obtain ⟨e₁, e₂, -⟩ := siteRay_inj (ey : siteRay (s ℓ) ℓ t = siteRay y.1 y.2 X)
    have hy' : y = (s ℓ, ℓ) := Prod.ext e₁.symm e₂.symm
    subst hy'
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, pairEnds_getElem?_even] at hy
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨e, he, .inl he'⟩
    · rw [pairEnds_getElem?_odd] at hy
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨e, he, .inr he'⟩
  · rintro ⟨e, he, h | h⟩
    · have hy : (pairEnds l)[2 * k]? = some e.1 := by rw [pairEnds_getElem?_even, he]; rfl
      have hr := rayRef_ofPairs_of_getElem? hy
      rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, h] at hr
      exact ⟨0, X, hr⟩
    · have hy : (pairEnds l)[2 * k + 1]? = some e.2 := by rw [pairEnds_getElem?_odd, he]; rfl
      have hr := rayRef_ofPairs_of_getElem? hy
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, h] at hr
      exact ⟨1, X, hr⟩

/-- **The identity's sign at its leaves.** -/
theorem placedSign_ident {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSign (rootPlacement [A.dual, A] 0) (.address (0, π)) = !isNegativeRoute A.dual π ∧
      placedSign (rootPlacement [A.dual, A] 0) (.address (1, π)) = isNegativeRoute A.dual π := by
  have hap : PlacedApart (rootPlacement [A.dual, A] 0) := by
    rw [rootPlacement_eq_rootsAt]
    exact rootsAt_apart (zipIdx_nodup _ 0)
  have hπ' : π ∈ A.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
  have h₀ : formulaSites A.dual (0, []) (.address (0, π)) := by
    simpa using formulaSites_of_route A.dual (0, []) hπ'
  have h₁ : formulaSites A (1, []) (.address (1, π)) := by
    simpa using formulaSites_of_route A (1, []) hπ
  refine ⟨?_, ?_⟩
  · rw [placedSign_eq_leafSign hap (c := (A.dual, (0, []))) (by simp [rootPlacement]) h₀]
    simpa using leafSign_route A.dual (0, []) hπ'
  · rw [placedSign_eq_leafSign hap (c := (A, (1, []))) (by simp [rootPlacement]) h₁,
      isNegativeRoute_dual A hπ]
    simpa using leafSign_route A (1, []) hπ

/-- **The block of `π@0` in the identity is the wire `{π@0, π@1}`.** -/
theorem starPartition_rootIdent {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes)
    (ℓ : StableSite) :
    starPartition (rootIdent A) (placedSign (rootPlacement [A.dual, A] 0)) (.address (0, π)) ℓ ↔
      ℓ = .address (0, π) ∨ ℓ = .address (1, π) := by
  have hπ' : π ∈ A.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
  obtain ⟨s₀, s₁⟩ := placedSign_ident hπ
  unfold rootIdent
  rw [etaWires_eq_ofPairs]
  constructor
  · rintro ⟨k, h₀, hℓ⟩
    rw [holdsSite_ofPairs_iff] at h₀ hℓ
    obtain ⟨e, he, h0⟩ := h₀
    obtain ⟨e', he', h1⟩ := hℓ
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    rw [List.getElem?_map] at he
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨π₀, -, rfl⟩ := (mem_wires_iff_route _ _ _).mp (List.mem_of_getElem? hw)
    cases hneg : isNegativeRoute A.dual π₀ <;>
      simp only [hneg, oneLinkPair, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        Prod.mk.injEq, StableSite.address.injEq] at h0 h1 <;>
      · obtain e : π₀ = π := by rcases h0 with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> exact e
        subst e
        rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  · intro hℓ
    have hw : (if isNegativeRoute A.dual π = true then (((1 : Nat), π), ((0 : Nat), π))
        else ((0, π), (1, π))) ∈ wires A.dual (0, []) (1, []) :=
      (mem_wires_iff_route _ _ _).mpr ⟨π, hπ', by simp⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
    have hl : ((wires A.dual (0, []) (1, [])).map oneLinkPair)[k]? =
        some (oneLinkPair (if isNegativeRoute A.dual π = true then (((1 : Nat), π), ((0 : Nat), π))
          else ((0, π), (1, π)))) := by rw [List.getElem?_map, hk]; rfl
    have hold : ∀ ℓ', (ℓ' = .address (0, π) ∨ ℓ' = .address (1, π)) →
        HoldsSite (ofPairs ((wires A.dual (0, []) (1, [])).map oneLinkPair))
          (placedSign (rootPlacement [A.dual, A] 0)) k ℓ' := by
      rintro ℓ' (rfl | rfl) <;> refine holdsSite_ofPairs_iff.mpr ⟨_, hl, ?_⟩ <;>
        cases hneg : isNegativeRoute A.dual π <;> simp [hneg, oneLinkPair, s₀, s₁]
    exact ⟨k, hold _ (.inl rfl), hold ℓ hℓ⟩

/-- **Step 3, the counit law's partition**: the block of `π@0` in `ε ∘_b δ` is the wire
`{π@0, π@1}`, by `~E` with the identity. -/
theorem counit_partition :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
      (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
      ∀ π, π ∈ A.leafRoutes → ∀ ℓ,
        (starPartition (repComp hMGU A [] [] [A.dual, A] [] ε δ)
            (placedSign (rootPlacement [A.dual, A] 0)) (.address (0, π)) ℓ ↔
          ℓ = .address (0, π) ∨ ℓ = .address (1, π)) := by
  intro hMGU A δ ε h π hπ ℓ
  rw [starPartition_of_erasedEquivalent h.2.2.1]
  exact starPartition_rootIdent hπ ℓ

end Identity

/-! ## Step 4: triples -/

section Triples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The counit, at the root `3`**, as the counit law's composite names it. -/
noncomputable abbrev counitAt3 (A : Formula) (ε : RawConstellation signature) :
    RawConstellation signature :=
  named [(A.dual, 3)] ε

/-- **The counit law's composite is the wired cut of `δ` and the counit at the root `3`.** -/
theorem repComp_counit {A : Formula} {δ ε : RawConstellation signature}
    (hδ : IsAdmissibleArrow (copyPlacement A) δ) :
    repComp hMGU A [] [] [A.dual, A] [] ε δ =
      wiredCut hMGU A (2, []) (3, []) δ (counitAt3 A ε) := by
  have eL : leftNames A [] [] [A.dual, A] [] = [A.dual, A, A].zipIdx := rfl
  have eR : rightNames A [] [] [A.dual, A] [] = [(A.dual, 3)] := rfl
  have eC : cutIdx [A.dual, A] [] [] [] = 2 := rfl
  have e : named [A.dual, A, A].zipIdx δ = δ :=
    named_zipIdx (Γ := [A.dual, A, A]) (by rw [← rootPlacement_eq_rootsAt]; exact hδ.arrow) rfl
  rw [repComp_eq, eL, eR, eC, e]

/-- **The counit law's cut**: a solvable forest, whose frozen contraction presents the composite. -/
theorem counit_cut_facts {A : Formula} {δ ε : RawConstellation signature}
    (hδ : IsAdmissibleArrow (copyPlacement A) δ) (hε : IsAdmissibleArrow (discardPlacement A) ε) :
    placed [(A.dual, ((2 : Nat), ([] : List Branch))), (A, (3, []))]
        (wiring A (2, []) (3, [])) ∧
      placed [(A.dual, ((3 : Nat), ([] : List Branch)))] (counitAt3 A ε) ∧
      ∃ N, ∃ _ : SolvableForest (cutUnion A (2, []) (3, []) δ (counitAt3 A ε))
          (siteColours (cutSites A (2, []) (3, []))) N,
        (repComp hMGU A [] [] [A.dual, A] [] ε δ).PresentationEquivalent
          (frozenContraction hMGU (cutSites A (2, []) (3, []))
            (cutUnion A (2, []) (3, []) δ (counitAt3 A ε))) := by
  have hap : PlacedApart ((A, ((2 : Nat), ([] : List Branch))) :: (A, (3, [])) ::
      ([(A.dual, (0, [])), (A, (1, []))] ++ [])) :=
    rootsAt_apart (l := [(A, 2), (A, 3), (A.dual, 0), (A, 1)])
      (show ([2, 3, 0, 1] : List Nat).Nodup by decide)
  have hX : placed ((A, ((2 : Nat), ([] : List Branch))) :: [(A.dual, (0, [])), (A, (1, []))]) δ :=
    placed_perm (List.perm_middle (l₁ := [(A.dual, ((0 : Nat), ([] : List Branch))), (A, (1, []))])
      (l₂ := [])) hδ.arrow.mem
  have hY : placed [(A.dual, ((3 : Nat), ([] : List Branch)))] (counitAt3 A ε) :=
    (IsArrow.naming (Γ := [A.dual]) (Q := [(A.dual, 3)])
      (by rw [← rootPlacement_eq_rootsAt]; exact hε.arrow) rfl
      (show ([3] : List Nat).Nodup by decide)).mem
  obtain ⟨⟨N, H⟩, he⟩ := wiredCut_contraction hMGU hap hX hY
  exact ⟨placed_wiring hap, hY, N, H, by rw [repComp_counit hMGU hδ]; exact he⟩

/-- **The leaves at the roots `0` and `1` are off the interface.** -/
theorem not_cutSites_low {A : Formula} {i : Nat} (hi : i = 0 ∨ i = 1) (π : List Branch) :
    ¬ cutSites A (2, []) (3, []) (.address (i, π)) := by
  rintro (h | h) <;> obtain ⟨π', -, e⟩ := (formulaSites_iff_route _ _).mp h <;>
    simp only [StableSite.address.injEq, Prod.mk.injEq] at e <;> omega

/-- **A ray of the counit law's union off the interface is a ray of `δ`**, at the star `4k`. -/
theorem cutUnion_offCut {A : Formula} {δ ε : RawConstellation signature}
    (hK : placed [(A.dual, ((2 : Nat), ([] : List Branch))), (A, (3, []))]
      (wiring A (2, []) (3, [])))
    (hY : placed [(A.dual, ((3 : Nat), ([] : List Branch)))] (counitAt3 A ε)) {n p : Nat}
    {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef n p = some (siteRay b ℓ t))
    (hℓ : ¬ cutSites A (2, []) (3, []) ℓ) : n = 4 * (n / 4) ∧ δ.rayRef (n / 4) p =
      some (siteRay b ℓ t) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases h₁ : n % 2 = 0
  · rw [ite_eq_left h₁, RawConstellation.rayRef_disjointUnion] at h
    by_cases h₂ : n / 2 % 2 = 0
    · rw [ite_eq_left h₂] at h
      rw [show n / 2 / 2 = n / 4 by omega] at h
      exact ⟨by omega, h⟩
    · rw [ite_eq_right h₂] at h
      obtain ⟨c, hc, hcℓ⟩ := (hK.1.2.rayRef_siteRay h).2
      exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [formulaSites_dual] at hcℓ
        exact hℓ (.inl hcℓ)
      · exact hℓ (.inr hcℓ)
  · rw [ite_eq_right h₁] at h
    obtain ⟨c, hc, hcℓ⟩ := (hY.1.2.rayRef_siteRay h).2
    exfalso
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    rw [formulaSites_dual] at hcℓ
    exact hℓ (.inr hcℓ)

/-- **A star with no ray of a selected colour reaches no other star**: it is linked to none. -/
theorem linkReach_eq_of_isolated {Φ : RawConstellation signature} {B : Bool → Nat → Prop}
    {i j : Nat} (hiso : ∀ p x, Φ.rayRef i p = some x → ¬ HasSelectedColour B x)
    (h : Φ.LinkReach B i j) : j = i := by
  induction h with
  | refl => rfl
  | tail _ hl ih =>
      subst ih
      obtain ⟨r, s, hd⟩ := hl
      exact absurd hd.1 (hiso _ _ r.rayRef_eq)

/-- **The signs of the copy and of the identity agree at the roots `0` and `1`.** -/
theorem placedSign_copy_low {A : Formula} (hΘ : PlacedApart (copyPlacement A)) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) {i : Nat} (hi : i = 0 ∨ i = 1) :
    placedSign (copyPlacement A) (.address (i, π)) =
      placedSign (rootPlacement [A.dual, A] 0) (.address (i, π)) := by
  obtain ⟨s₀, s₁⟩ := placedSign_ident hπ
  rcases hi with rfl | rfl
  · have hπ' : π ∈ A.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
    have h₀ : formulaSites A.dual (0, []) (.address (0, π)) := by
      simpa using formulaSites_of_route A.dual (0, []) hπ'
    rw [s₀, placedSign_eq_leafSign hΘ (c := (A.dual, (0, []))) (by simp [rootPlacement]) h₀]
    simpa using leafSign_route A.dual (0, []) hπ'
  · rw [s₁, leafSign_copy hΘ hπ (.inl rfl), isNegativeRoute_dual A hπ]

/-- **The leaves of the copy placement.** -/
theorem copy_leaf {A : Formula} {ℓ : StableSite} (h : placedSites (copyPlacement A) ℓ) :
    ∃ i π, (i = 0 ∨ i = 1 ∨ i = 2) ∧ π ∈ A.leafRoutes ∧ ℓ = .address (i, π) := by
  obtain ⟨c, hc, hcℓ⟩ := h
  simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route _ _).mp hcℓ
    exact ⟨0, π, .inl rfl, by rwa [Formula.leafRoutes_dual] at hπ, by simp⟩
  · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route _ _).mp hcℓ
    exact ⟨1, π, .inr (.inl rfl), hπ, by simp⟩
  · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route _ _).mp hcℓ
    exact ⟨2, π, .inr (.inr rfl), hπ, by simp⟩

/-- **Step 4, triples**: the star of `δ` holding `π@0` holds exactly `π@0`, `π@1` and `π@2`.
D's argument: the star of `π@0` reaches, in the counit law's cut, every leaf of its block of the
composite, which is the wire `{π@0, π@1}` (step 3); were it to hold no leaf at the root `2`, it
would by symmetry (step 2) hold none at the root `1`, have no link, and miss `π@1`. -/
theorem copy_triples :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
      (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
      ∀ π, π ∈ A.leafRoutes → ∀ k, HoldsSite δ (placedSign (copyPlacement A)) k (.address (0, π)) →
        ∀ ℓ, (HoldsSite δ (placedSign (copyPlacement A)) k ℓ ↔
          ℓ = .address (0, π) ∨ ℓ = .address (1, π) ∨ ℓ = .address (2, π)) := by
  intro hMGU A δ ε h π hπ k₀ hk₀ ℓ
  obtain ⟨hδ, hε, hc, hs⟩ := h
  obtain ⟨hK, hY, N, H, he⟩ := counit_cut_facts hMGU hδ hε
  have hΘ := hδ.arrow.apart
  have hu := placed_atMostOneRayPerSite hΘ hδ.arrow.mem
  have hlocδ : Located (placedSites (copyPlacement A)) δ := hδ.arrow.mem.1.2
  have hloc : Located (fun _ => True) (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) :=
    located_frame (located_frame (hlocδ.mono fun _ _ => trivial) (hK.1.2.mono fun _ _ => trivial))
      (hY.1.2.mono fun _ _ => trivial)
  -- the composite's partition, off the interface, is reachability in the union
  have hpart : ∀ x y, ¬ cutSites A (2, []) (3, []) x → ¬ cutSites A (2, []) (3, []) y →
      (starPartition (repComp hMGU A [] [] [A.dual, A] [] ε δ)
          (placedSign (rootPlacement [A.dual, A] 0)) x y ↔
        ∃ (a a' : Nat × Nat) (t t' : Term signature),
          (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef a.1 a.2 =
            some (siteRay (placedSign (rootPlacement [A.dual, A] 0) x) x t) ∧
          (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef a'.1 a'.2 =
            some (siteRay (placedSign (rootPlacement [A.dual, A] 0) y) y t') ∧
          (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).LinkReach
            (siteColours (cutSites A (2, []) (3, []))) a.1 a'.1) := by
    intro x y hx hy
    rw [← starPartition_presentationEquivalent he]
    exact starPartition_frozen_iff hMGU H hloc hx hy
  -- the block of `π@0` in `δ` is the star `k₀`
  have hblock : ∀ x, starPartition δ (placedSign (copyPlacement A)) (.address (0, π)) x ↔
      HoldsSite δ (placedSign (copyPlacement A)) k₀ x := fun x =>
    ⟨fun ⟨k, h₁, h₂⟩ => by rw [AtMostOneRayPerSite.star_eq hu hk₀ h₁]; exact h₂,
      fun h' => ⟨k₀, hk₀, h'⟩⟩
  -- symmetry for the star `k₀`
  have hsym : ∀ π', π' ∈ A.leafRoutes →
      (HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (1, π')) ↔
        HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (2, π'))) := fun π' hπ' => by
    rw [← hblock, ← hblock]
    exact copy_symmetry hMGU A δ ε ⟨hδ, hε, hc, hs⟩ π π' hπ hπ'
  -- the counit law's block of `π@0`
  have hwire := counit_partition hMGU A δ ε ⟨hδ, hε, hc, hs⟩ π hπ
  obtain ⟨p₀, t₀, hp₀⟩ := hk₀
  have hs₀ := placedSign_copy_low hΘ hπ (.inl rfl)
  -- (F2) every leaf of `k₀` at the roots `0`, `1` is in the wire of `π`
  have F2 : ∀ {i π'}, (i = 0 ∨ i = 1) → π' ∈ A.leafRoutes →
      HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (i, π')) →
        StableSite.address (i, π') = .address (0, π) ∨
          StableSite.address (i, π') = .address (1, π) := by
    intro i π' hi hπ' ⟨p, t, hp⟩
    refine (hwire _).mp ((hpart _ _ (not_cutSites_low (.inl rfl) π) (not_cutSites_low hi π')).mpr
      ⟨(4 * k₀, p₀), (4 * k₀, p), t₀, t, ?_, ?_, .refl⟩)
    · rw [← hs₀, show 4 * k₀ = 2 * (2 * k₀) by omega]
      exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp₀)
    · rw [← placedSign_copy_low hΘ hπ' hi, show 4 * k₀ = 2 * (2 * k₀) by omega]
      exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp)
  -- (F4) `k₀` holds `π@1`
  have F4 : HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (1, π)) := by
    refine Classical.byContradiction fun hn => ?_
    -- `k₀` holds no leaf at the roots `1` and `2`
    have hn₁ : ∀ π', π' ∈ A.leafRoutes →
        ¬ HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (1, π')) := by
      intro π' hπ' h₁
      rcases F2 (.inr rfl) hπ' h₁ with e | e
      · simp only [StableSite.address.injEq, Prod.mk.injEq] at e
        omega
      · simp only [StableSite.address.injEq, Prod.mk.injEq] at e
        exact hn (e.2 ▸ h₁)
    have hiso : ∀ p x, (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (4 * k₀) p = some x →
        ¬ HasSelectedColour (siteColours (cutSites A (2, []) (3, []))) x := by
      intro p x hx
      have hx' : δ.rayRef k₀ p = some x := by
        rw [show 4 * k₀ = 2 * (2 * k₀) by omega, RawConstellation.rayRef_disjointUnion,
          ite_eq_left (by omega), RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega),
          show 2 * (2 * k₀) / 2 / 2 = k₀ by omega] at hx
        exact hx
      rcases hlocδ _ _ _ hx' with ⟨b, ℓ', t, hℓ', ht, rfl⟩ | hpl
      · obtain ⟨i, π', hi, hπ', rfl⟩ := copy_leaf hℓ'
        rw [hasSelectedColour_siteRay_iff ht]
        rcases hi with rfl | rfl | rfl
        · exact not_cutSites_low (.inl rfl) π'
        · exact fun _ => hn₁ π' hπ' ⟨p, t, by rw [← (sign_of_admissible hΘ hδ hx').1]; exact hx'⟩
        · exact fun _ => hn₁ π' hπ' ((hsym π' hπ').mpr
            ⟨p, t, by rw [← (sign_of_admissible hΘ hδ hx').1]; exact hx'⟩)
      · exact PlainTerm.not_hasSelectedColour hpl
    -- but the composite's block of `π@0` holds `π@1`
    obtain ⟨a, a', t, t', ha, ha', hr⟩ := (hpart _ _ (not_cutSites_low (.inl rfl) π)
      (not_cutSites_low (.inr rfl) π)).mp ((hwire _).mpr (.inr rfl))
    obtain ⟨ea, ha₀⟩ := cutUnion_offCut hK hY ha (not_cutSites_low (.inl rfl) π)
    obtain ⟨-, ha₁⟩ := cutUnion_offCut hK hY ha' (not_cutSites_low (.inr rfl) π)
    rw [← hs₀] at ha₀
    have hk : a.1 / 4 = k₀ := AtMostOneRayPerSite.star_eq hu ⟨_, _, ha₀⟩ ⟨p₀, t₀, hp₀⟩
    rw [ea, hk] at hr
    have e := linkReach_eq_of_isolated hiso hr
    have hk' : a'.1 / 4 = k₀ := by omega
    rw [hk', ← placedSign_copy_low hΘ hπ (.inr rfl)] at ha₁
    exact hn ⟨_, _, ha₁⟩
  constructor
  · intro hℓ
    obtain ⟨p, t, hp⟩ := hℓ
    obtain ⟨i, π', hi, hπ', rfl⟩ := copy_leaf ((hlocδ.rayRef_siteRay hp).2)
    rcases hi with rfl | rfl | rfl
    · exact (F2 (.inl rfl) hπ' ⟨p, t, hp⟩).elim .inl (fun e => .inr (.inl e))
    · exact (F2 (.inr rfl) hπ' ⟨p, t, hp⟩).elim .inl (fun e => .inr (.inl e))
    · rcases F2 (.inr rfl) hπ' ((hsym π' hπ').mpr ⟨p, t, hp⟩) with e | e
      · simp only [StableSite.address.injEq, Prod.mk.injEq] at e
        omega
      · simp only [StableSite.address.injEq, Prod.mk.injEq] at e
        exact .inr (.inr (by rw [e.2]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨p₀, t₀, hp₀⟩
    · exact F4
    · exact (hsym π hπ).mp F4

end Triples

/-! ## Step 5: no tensor -/

section NoTensor

open Classical
open SitePartition (IsPart Rep blockCount exists_rep rep_unique siteCount siteCount_congr
  siteCount_image)

/-- **Step 5, no tensor**: `A` is a `⅋` of literals; the triples are `δ`'s blocks, one for each leaf
of `A`, so `p + 2t + 1 = n = p + t + 1` (step 1 and the model's `blockCount_starPartition`). -/
theorem copy_noTensor :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
      (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → tensorCount A = 0 := by
  intro hMGU A δ ε h
  have htr := copy_triples hMGU A δ ε h
  obtain ⟨hδ, -, -, -⟩ := h
  have hΘ := hδ.arrow.apart
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  obtain ⟨M, hM⟩ := hδ.arrow.mem.1.1.1
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (copyPlacement A)
  have hu := placed_atMostOneRayPerSite hΘ hδ.arrow.mem
  have hP : IsPart (starPartition δ (placedSign (copyPlacement A))) := isPart_starPartition hu
  have hsh := admissibleShaped_of_isAdmissibleArrow hne hδ
  have hdom : ∀ ℓ, starPartition δ (placedSign (copyPlacement A)) ℓ ℓ ↔
      placedSites (copyPlacement A) ℓ := by
    have := hsh.erase.dom
    rwa [starPartition_erasePlain] at this
  -- the leaves at the root `0`
  have hπd : ∀ π, π ∈ A.leafRoutes → π ∈ A.dual.leafRoutes := fun π h => by
    rwa [Formula.leafRoutes_dual]
  have hT : ∀ x, formulaSites A.dual (0, []) x → ∃ π, π ∈ A.leafRoutes ∧ x = .address (0, π) :=
    fun x hx => by
      obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route _ _).mp hx
      exact ⟨π, by rwa [Formula.leafRoutes_dual] at hπ, by simp⟩
  have hTl : ∀ x, formulaSites A.dual (0, []) x → placedSites (copyPlacement A) x :=
    fun x hx => ⟨(A.dual, (0, [])), by simp [rootPlacement], hx⟩
  -- the block of `π@0` is its triple
  have hblock : ∀ π, π ∈ A.leafRoutes → ∀ y,
      (starPartition δ (placedSign (copyPlacement A)) (.address (0, π)) y ↔
        (y = .address (0, π) ∨ y = .address (1, π) ∨ y = .address (2, π))) := by
    intro π hπ y
    have h0 : placedSites (copyPlacement A) (.address (0, π)) :=
      hTl _ (by simpa using (formulaSites_of_route A.dual (0, []) (hπd π hπ)))
    obtain ⟨k, hk⟩ := hsh.cover _ h0
    constructor
    · rintro ⟨k', h₁, h₂⟩
      rw [← AtMostOneRayPerSite.star_eq hu hk h₁] at h₂
      exact (htr π hπ k hk y).mp h₂
    · exact fun hy => ⟨k, hk, (htr π hπ k hk y).mpr hy⟩
  -- the representatives of the blocks, through the leaves at the root `0`
  let g : StableSite → StableSite := fun x =>
    if hx : starPartition δ (placedSign (copyPlacement A)) x x then
      Classical.choose (exists_rep hP hx) else x
  have hg : ∀ x, starPartition δ (placedSign (copyPlacement A)) x x →
      starPartition δ (placedSign (copyPlacement A)) x (g x) ∧
        Rep (starPartition δ (placedSign (copyPlacement A))) (g x) := fun x hx => by
    have e : g x = Classical.choose (exists_rep hP hx) := dite_eq_left hx
    rw [e]
    exact Classical.choose_spec (exists_rep hP hx)
  have hcount : blockCount N (starPartition δ (placedSign (copyPlacement A))) =
      siteCount N (formulaSites A.dual (0, [])) := by
    unfold blockCount
    rw [← siteCount_image (A := formulaSites A.dual (0, [])) (g := g)
      (fun x hx => hN x (hTl x hx))
      (fun x hx => hN _ ((hdom _).mp (hP.right (hg x ((hdom x).mpr (hTl x hx))).1)))
      (fun x y hx hy e => ?_)]
    · refine siteCount_congr fun y _ => ⟨fun hy => ?_, ?_⟩
      · obtain ⟨i, π, hi, hπ, rfl⟩ := copy_leaf ((hdom _).mp hy.1)
        have hx0 : formulaSites A.dual (0, []) (.address (0, π)) := by
          simpa using (formulaSites_of_route A.dual (0, []) (hπd π hπ))
        refine ⟨_, hx0, ?_⟩
        obtain ⟨hgx, hrep⟩ := hg _ ((hdom _).mpr (hTl _ hx0))
        refine rep_unique hP hrep hy (hP.trans (hP.symm hgx) ((hblock π hπ _).mpr ?_))
        rcases hi with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · rintro ⟨x, hx, rfl⟩
        exact (hg x ((hdom x).mpr (hTl x hx))).2
    · obtain ⟨π, hπ, rfl⟩ := hT x hx
      obtain ⟨π', hπ', rfl⟩ := hT y hy
      obtain ⟨hx₁, -⟩ := hg _ ((hdom _).mpr (hTl _ hx))
      obtain ⟨hy₁, -⟩ := hg _ ((hdom _).mpr (hTl _ hy))
      rw [e] at hx₁
      have hxy := hP.trans hx₁ (hP.symm hy₁)
      rcases (hblock π hπ _).mp hxy with h | h | h <;>
        simp only [StableSite.address.injEq, Prod.mk.injEq] at h
      · rw [h.2]
      · omega
      · omega
  have h1 := starCount_copy hδ hM
  have hb := blockCount_starPartition hΘ hne hδ.arrow.mem hM hN
  rw [hcount, siteCount_formulaSites A.dual (0, []) (fun ℓ h => hN ℓ (hTl ℓ h)),
    leafCount_dual, leafCount_eq] at hb
  omega

end NoTensor

/-! ## (ii) ⇒ (i), and the shape of a comonoid in 𝐀 -/

section Comonoid

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **D4 (ii) ⇒ (i), the weakening of `CommParComonoid` to `CounitCocomm`**: it keeps the
admissibility of `δ` and `ε`, and weakens two of the four laws, the counit law at the second
output and cocommutativity, from `~ps` to `~E` (`ErasedEquivalent.of_plainSite`); the counit law
at the first output and coassociativity are not used. Both predicates are statements about the
given representatives `δ` and `ε`. -/
theorem counitCocomm_of_commParComonoid {A : Formula} {δ ε : RawConstellation signature}
    (h : CommParComonoid hMGU A δ ε) : CounitCocomm hMGU A δ ε :=
  ⟨h.1, h.2.1, ErasedEquivalent.of_plainSite h.2.2.2.1,
    ErasedEquivalent.of_plainSite h.2.2.2.2.2⟩

/-- **A commutative `⅋`-comonoid in 𝐀 sits on a formula with no tensor** (steps 1–5 through
(ii) ⇒ (i)). -/
theorem tensorCount_eq_zero_of_commParComonoid {A : Formula} {δ ε : RawConstellation signature}
    (h : CommParComonoid hMGU A δ ε) : tensorCount A = 0 :=
  copy_noTensor hMGU A δ ε (counitCocomm_of_commParComonoid hMGU h)

end Comonoid

end TranscendentalSyntax.MLL.LocalisedStellar
