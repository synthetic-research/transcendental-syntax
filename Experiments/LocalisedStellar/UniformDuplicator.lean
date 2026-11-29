import Experiments.LocalisedStellar.ErasedStarSites
import Experiments.LocalisedStellar.DuplicatorLinks

/-!
# The localised stellar model: Theorem N2, no uniform duplicator

**Theorem N2** (agent N's, issuecomment-7223562759). A constellation `d` that duplicates admissible
members of `⊢ A` separately, into two relocated copies up to `~E`, duplicates at most one of them up
to `~E`: any two admissible members that `d` duplicates are `~E`. So no single `d`, under the
hypotheses below, duplicates two admissible members that are not `~E`. In the localised stellar
model ((V0) in #58, C3), in its regime R00. Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**The setting** (N's), with the model's notions:
- `a` and `b`: admissible members of `⊢ A` at the address `w` (`IsAdmissibleArrow [(A, w)] a`,
  `LocalisedStellar.Admissibility`).
- `K`: the wiring of the cut of `A`, `wiring A w w'`, a member of `⊢ A^⊥, A` with `A^⊥` at `w` and
  `A` at `w'` (`placed_wiring`, `LocalisedStellar.WiredCut`).
- `d`: any constellation located at the sites of `A^⊥` at `w'` and of a placement `Δ`
  (`Located (placedSites ((A.dual, w') :: Δ)) d`), with `(A, w)`, `(A, w')` and `Δ` apart
  (`PlacedApart ((A, w) :: (A, w') :: Δ)`).
- `U_a = a ⊎ K ⊎ d`: `compose a (wiring A w w') d`, with the stars of `a` at `4i`, those of `K` at
  `4k + 2` and those of `d` at `2m + 1` (`LocalisedStellar.DuplicatorLinks`).
- The cut: the executed wired cut `exWiredCut hMGU A w w' a d`, the execution of `U_a` with every
  stable site selected, frozen at the sites of `A` at `w` and at `w'` (`LocalisedStellar.WiredCut`).
- `DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a`: that cut is `~E` (`ErasedEquivalent`) to the two
  relocated copies `ρ₁a ⊎ ρ₂a`, `(ρ₁.relocate a).disjointUnion (ρ₂.relocate a)`. The definition asks
  nothing of the relocations; the theorems ask that `ρᵢ` move `(A, w)` onto `(A, vᵢ)`
  (`MovesPlacement ρᵢ [(A, w)] [(A, vᵢ)]`), with the sites below `v₁` and below `v₂` apart
  (`MLL.Apart (Below v₁) (Below v₂)`).
- `AtMostOneSiteRay d`: two site rays of `d` at one site, of either sign, are at one position.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`. Each is stated as
one `∀`, as the research's statement propositions were, with `hMGU` (the existence of most general
unifiers for single equations, which the execution needs) its first argument.
- `no_uniform_duplicator`, Theorem N2 as N states it, with the #58 record's hypothesis on `d`. Its
  arguments, in order: `hMGU`, `A`, `w w' v₁ v₂`, `Δ`, `d`, `ρ₁ ρ₂`;
  `PlacedApart ((A, w) :: (A, w') :: Δ)`; `Located (placedSites ((A.dual, w') :: Δ)) d`;
  `AtMostOneSiteRay d`; `MovesPlacement ρ₁ [(A, w)] [(A, v₁)]`;
  `MovesPlacement ρ₂ [(A, w)] [(A, v₂)]`; `MLL.Apart (Below v₁) (Below v₂)`; then for all `a b`,
  `IsAdmissibleArrow [(A, w)] a`, `IsAdmissibleArrow [(A, w)] b`,
  `DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a` and the same for `b`. Conclusion:
  `ErasedEquivalent a b`.
- `no_uniform_duplicator_of_atMostOnePartner`, the general form as N states it: the same arguments,
  with, in place of `AtMostOneSiteRay d`, bounded support of `d` (`∃ M, d.SupportBelow M`), and,
  after the admissibility of `b`, at most one partner in `U_a` for the selection of the execution
  (`(compose a (wiring A w w') d).AtMostOnePartner selectStable`). Nothing is asked of `U_b`.
- `no_uniform_duplicator_of_atMostOnePartner_both`, the symmetric form that agent L3's phase 1
  stated (issuecomment-7227273746): the general form with at most one partner in `U_b` as well. It
  is a corollary of the general form, and its hypothesis on `U_b` is unused.
- `erasedEquivalent_of_duplicatesSeparately`, the core that all three use: `hMGU`, then
  `hap : PlacedApart …`, `hd : Located …`, `hρ₁`, `hρ₂`, `hv : MLL.Apart …`, `ha`, `hb`, bounded
  support of `U_a` itself (`hNa : (compose a (wiring A w w') d).SupportBelow N`), at most one
  partner in `U_a` (`honea`), and `hda`, `hdb`; its other arguments are implicit.

**The proof** (N's steps, in agent L3's Lean proof).
1. Separate duplication forces finitely many classes in `U_a`
   (`finiteClasses_of_duplicatesSeparately`, N's step 1): `~E` matches the stars of the frozen
   execution, which are the classes of `U_a`, with those of `ρ₁a ⊎ ρ₂a`, and `a` has bounded
   support, as a member.
2. The matching (`exists_copyMatching`): `~E` matches the classes of `U_a` one to one with the
   copies `ρ₁s` and `ρ₂s` (`relocatedCopy`) of the stars `s` of `a`; and those of `U_b` with the
   copies of the stars of `b`.
3. Common stars (`Common a b`): a star of `a` with a star of `b` `~E` to it, its twin. Twins are
   unique (`twin_unique`), and twins for every star give `a ~E b` (`erasedEquivalent_of_allCommon`).
4. Rigid classes (`Rigid a b`): a class of `U_a` all of whose stars of `a` are common. By Lemma CL
   in `U_a` (the main library's `RawConstellation.classLinearity_atMostOnePartner`: bounded support,
   at most one partner and finitely many classes), its vertices are exactly the stars of its
   component. With the stars of `a` replaced by their twins, that component becomes a part of `U_b`
   that is `~E` to it and closed under the links of `U_b`, by the partners of the members and of the
   wiring (`member_partner`, `member_dual_wire`), with no hypothesis on `U_b`. So the class has a
   class of `U_b` with a `~E` frozen entry (`rigid_transfer`), and it is matched with a copy of a
   common star (`rigid_common`): copies by the two relocations are never `~E`, and copies by one are
   `~E` only if the stars are (`EStar.relocate_ne`, `EStar.of_relocate`).
5. The count (in `erasedEquivalent_of_duplicatesSeparately`): a class that is not rigid has a vertex
   at a star of `a` that is not common, a different star for each class (Lemma CL's
   `RawConstellation.unique_class_at`). The two copies of each of the `j` stars that are not common
   are matched with classes that are not rigid, so `2j ≤ j`, the classical pigeonhole principle
   (`false_of_injective_double`), and every star of `a` is common.

The special form adds N's step 0 and a bound on `d`, for every admissible member `x` and `U_x`:
- step 0 (`atMostOnePartner_of_atMostOneSiteRay`): when `d` has at most one site ray at each site,
  every ray of `U_x` has at most one partner. A ray of `x` has only the wire at its leaf on the side
  of `w` (`partner_of_member`); that wire has only the members' rays at its leaf
  (`partner_of_wireLeft`); a wire on the side of `w'` has only the rays of `d` at its leaf
  (`partner_of_wireRight`); and a ray of `d` has only the wire at its site
  (`partner_of_duplicator`), since two rays of `d` at one site are one ray, and a ray is not dual to
  itself.
- the bound (`supportBelow_of_finiteClasses`): with finitely many classes in `U_x`, `d` has bounded
  support. A star of `d` with no partner is a class on its own (`singleClass`), so there are
  finitely many; a star of `d` with a partner holds a site ray at a leaf of `A` at `w'`, where only
  one star of `d` has a site ray. This is agent L3's addition to N's step 1, which needs it.

**The supporting results**, public, as the promotion's map keeps them: the definitions
`AtMostOneSiteRay`, `DuplicatesSeparately`, `Common`, `Rigid`, `relocatedCopy`, `copies` and
`copyOccurrences`; the steps named above; and their lemmas on lists and counting
(`exists_list_occurrences`, `nodup_filterMap`, `split_double`, `exists_nodup_occurrences`,
`exists_nodup_subtype`, `getElem?_inj_of_nodup`), on members (`member_holds`, `member_located`,
`member_mem_rays`, `member_payload`), on the copies (`copies_isSome`, `copies_starAt`), on the two
unions (`EStar.of_eq`, `starAt_eq_of`, `compose_off`, `rayRef_off`, `relocations_apart`), on bounded
support (`supportBelow_disjointUnion`, `supportBelow_wiring`, `supportBelow_compose`), and on the
rays of `d` (`duplicator_ray`).

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states its
contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. N2 is in N's formulation (issuecomment-7223562759): equality `~E`
(`ErasedEquivalent`: the constellations with their plain rays erased are equivalent up to the sites
of plain rays), every stable site selected (`selectStable`), and the cut frozen at the two
placements of `A`, at `w` and at `w'`. MLL without units. `hMGU` is the first explicit argument of
the headlines and of every theorem that takes it, except `exists_copyMatching`, whose relocations
and member come first (the section's variables, as in the research).

**What is not claimed.**
- That the bounded support of `d` is derivable in the general form. The special form derives it
  (`supportBelow_of_finiteClasses`); in the general form two stars of `d` may be linked, and
  infinitely many components of `d` alone with jointly unsolvable equations give no class, so step 1
  does not bound `d`. That is agent L3's remark, by hand (issuecomment-7228250117), with no instance
  formalised; the general forms assume the bound.
- Anything about the partners in `U_b`: N's general form asks nothing of `U_b`, and the symmetric
  form's hypothesis on `U_b` is unused.
- More than the separate duplication defined here. The theorems are about one constellation `d`,
  under their hypotheses on `d`, and two relocated copies up to `~E`, in R00. They say nothing about
  duplicators that break H3 at their input sites, which N found, by computation, to duplicate every
  member whose stars carry one variable class (a fan-out with side markers; not formalised here), or
  about equalities other than `~E`. That some `d` duplicates a given member (N: `id ⊗ a` duplicates
  `a`, by hand) is not formalised either.
- That `⊢ A` has admissible members that are not `~E`, which makes the theorem a no-go for that `A`:
  the theorem is the implication.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification: ES2022 takes orthogonals among all constellations, with all colours.
- A result of the sources: N2 is new mathematics from #58's research. Its counting step is the
  classical pigeonhole principle; what is new is the theorem, and its formalisation in this setting.

**The public surface.** 46 of the module's 47 declarations are public, as the promotion's map and
its re-audit keep them: the headlines `no_uniform_duplicator`,
`no_uniform_duplicator_of_atMostOnePartner` and `no_uniform_duplicator_of_atMostOnePartner_both`
(kept by the re-audit, issuecomment-7237456343); the core
`erasedEquivalent_of_duplicatesSeparately`; `AtMostOneSiteRay`, `DuplicatesSeparately`,
`exists_list_occurrences`, `finiteClasses_of_erasedEquivalent`,
`finiteClasses_of_duplicatesSeparately`, `nodup_filterMap`, `split_double`,
`false_of_injective_double`, `exists_nodup_occurrences`, `exists_nodup_subtype`, `member_holds`,
`member_located`, `member_mem_rays`, `relocatedCopy`, `copies`, `copies_isSome`, `copyOccurrences`,
`copies_starAt`, `exists_copyMatching`, `Common`, `twin_unique`, `member_payload`,
`erasedEquivalent_of_allCommon`, `EStar.of_eq`, `starAt_eq_of`, `compose_off`, `rayRef_off`,
`Rigid`, `rigid_transfer`, `relocations_apart`, `rigid_common`, `supportBelow_disjointUnion`,
`supportBelow_wiring`, `supportBelow_compose`, `getElem?_inj_of_nodup`, `duplicator_ray`,
`partner_of_member`, `partner_of_wireLeft`, `partner_of_wireRight`, `partner_of_duplicator`,
`atMostOnePartner_of_atMostOneSiteRay` and `supportBelow_of_finiteClasses`. The 47th,
`exists_lt_of_list` (a list of numbers is bounded), is private, as the map places it: it is a copy
of a lemma that E7 ports (`UnaryComposites.exists_lt_of_list`), kept here to avoid a dependency
across the package's tracks.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model. Its
tools are in `LocalisedStellar.ErasedMatching`, `LocalisedStellar.ErasedStarSites` and
`LocalisedStellar.DuplicatorLinks`.

**The records** (#58). Agent N stated and proved Theorem N2 by hand, with Lemma CL
(issuecomment-7223562759, §1). Agent L3 stated it in Lean and proved its step 1
(issuecomment-7227273746), then proved it in its special form and in both general forms
(issuecomment-7228250117), which also withdrew L3's phase-1 precision that the general form needs at
most one partner in `U_b` ("N was right"). Review 32 (issuecomment-7235747978) decided to promote
the R00 results; agent PP's package (issuecomment-7236523004), review 33 (issuecomment-7236752909,
its record corrected in place: the symmetric form is L3's phase-1 statement, and N's general form is
the one-union form) and PP's addendum (issuecomment-7237456343) set their names and contracts. Lemma
CL is the main library's `ClassLinearity` (#450), and the counting of `exists_injective_fin_of_mem`
is the main library's `PermutationCount` (#449).

**Changes from the research proofs.** From the probes of branch `research/c3-r00-obstructions` at
3af604e: `Probe/UniformDuplicator.lean` (blob d7fd381, last changed in 3af604e), with its statements
and step 1; `Probe/UniformDuplicatorProof.lean` (blob a539f96, last changed in 3af604e), the proof
and the general forms; and `Probe/UniformDuplicatorSpecial.lean` (blob d22f141, unchanged since its
one commit, 311cf3a), the special form. Their statements and proofs are unchanged but for these:
- the names: the probes' namespace `MLL.R00Obstructions` is the model's, `MLL.LocalisedStellar`;
  `theoremN2`, `theoremN2GeneralOneUnion` and `theoremN2General` are `no_uniform_duplicator`,
  `no_uniform_duplicator_of_atMostOnePartner` and `no_uniform_duplicator_of_atMostOnePartner_both`;
  `n2_core` is `erasedEquivalent_of_duplicatesSeparately`; `copyStar` is `relocatedCopy`; and the
  private `exists_lt_of_list` was `exists_bound`;
- the statement propositions `TheoremN2`, `TheoremN2GeneralOneUnion` and `TheoremN2General` are not
  ported: their content is written out as the types of the three headlines, in the same `∀` form,
  and their docstrings are merged with the theorems';
- the probe's `leafRoutes_nodup` is not ported: the type-hash duplicate check found that it restates
  the main library's `Formula.leafRoutes_nodup` (`MultiLeafTransport`), with the same type and
  binder. Its two uses, in `atMostOnePartner_of_atMostOneSiteRay`, take the main library's lemma;
  that also drops the probe's only use of `leafRoutes_eq_routes`, which the model's
  `VariablePairing` hosts;
- `occurrenceBijection` moves to `LocalisedStellar.ErasedMatching`, which uses it;
- the probes' own Lemma CL and counting (`Probe/ClassLinearity.lean`, `Probe/PermutationCount.lean`)
  are the main library's ports of them, under the names that wave 1 of the package gave them:
  `RawConstellation.classLinearity_atMostOnePartner` and `RawConstellation.unique_class_at`
  (`ClassLinearity`, #450), and `PermutationCount.exists_injective_fin_of_mem` (`PermutationCount`,
  #449);
- in the docstrings, the probes' "main's" names the model or the main library;
  `finiteClasses_of_erasedEquivalent` says that its conclusion is about `U`, and `member_mem_rays`
  that it holds in any constellation (the probe described the members' rays, its use); the lines
  that the renames pushed past 100 characters are re-wrapped. The module header is new.

**Imports.** Each import owns declarations that the module uses, and every other owner is in their
import closure:
- `LocalisedStellar.ErasedStarSites`: the sites of stars up to `~E` and the relocated copies
  (`EStar.signedSite`, `EStar.of_relocate`, `EStar.relocate_ne`, `mem_rays_iff`); through it,
  `LocalisedStellar.ErasedMatching` (`EStar`, the classes and frozen entries, the parts closed under
  links, `singleClass`), and the model's execution, `~E` and relocations;
- `LocalisedStellar.DuplicatorLinks`: the links of `U_x` (`member_partner`, `wiring_rayRef`, the
  layout of `compose`, `sites_apart`); through it, the model's admissible members, wiring and wired
  cut.

The main library's `ClassLinearity` (Lemma CL) and `PermutationCount` are in that closure, through
the model's `ForestContraction` and the main library's `ProofLikeStructure`, which import them; so
are `MultiLeafTransport` (`Formula.leafRoutes_nodup`) and `Indexing` (`fin_le_of_injective`).
Importing them directly would also pass the import check; the module imports only the owners that no
other owner imports, as the package's earlier modules do.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-- **At most one site ray at each site**, of either sign: N2's hypothesis on the duplicator. -/
def AtMostOneSiteRay (d : RawConstellation signature) : Prop :=
  ∀ {ℓ : StableSite} {k p k' p' : Nat} {b b' : Bool} {t t' : Term signature},
    d.rayRef k p = some (siteRay b ℓ t) → d.rayRef k' p' = some (siteRay b' ℓ t') →
      (k, p) = (k', p')

/-- **`d` duplicates `a` separately**: the executed wired cut of `a` and `d` is two relocated copies
of `a`, up to `~E`. -/
def DuplicatesSeparately (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (A : Formula) (w w' : SequentVertex) (ρ₁ ρ₂ : SiteRelocation)
    (d a : RawConstellation signature) : Prop :=
  ErasedEquivalent (exWiredCut hMGU A w w' a d) ((ρ₁.relocate a).disjointUnion (ρ₂.relocate a))

/-! ## Step 1 of N's proof: finitely many classes

`~E` matches the stars of two constellations one to one (the model's `plainSiteEquivalent_iff`),
and the stars of an execution are its classes (the main library's
`rayInjectiveExecutionRaw_occurrences`); erasing plain rays and freezing keep the stars. So a
constellation whose frozen execution is `~E` to a constellation of bounded support has finitely
many classes. -/

section StepOne

variable {σ : Signature}

/-- **The occurrences of a constellation of bounded support lie in one list.** -/
theorem exists_list_occurrences {Φ : RawConstellation σ} {M : Nat} (h : Φ.SupportBelow M) :
    ∃ L : List Φ.Occurrence, ∀ o, o ∈ L := by
  refine ⟨(List.range M).filterMap fun i => if hi : (Φ i).isSome then some ⟨i, hi⟩ else none,
    fun o => ?_⟩
  refine List.mem_filterMap.mpr ⟨o.val, List.mem_range.mpr (h o.val o.property), ?_⟩
  simp [o.property]

/-- **Step 1 of N's proof**: when the frozen execution of `U` is `~E` to a constellation of bounded
support, `U` has finitely many correct saturated classes. -/
theorem finiteClasses_of_erasedEquivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) {U Y : RawConstellation signature} {M : Nat} (hY : Y.SupportBelow M)
    (h : ErasedEquivalent (frozenExecution hMGU L U) Y) : U.FiniteClasses selectStable := by
  obtain ⟨b, -⟩ := plainSiteEquivalent_iff.mp h
  have hX : IndexBijection (rayInjectiveExecutionRaw hMGU U selectStable).Occurrence
      (erasePlain (frozenExecution hMGU L U)).Occurrence :=
    occurrenceBijection fun i => by
      show (((rayInjectiveExecutionRaw hMGU U selectStable).mapRays (freezeRay L) i).map _).isSome
        = _
      simp [RawConstellation.mapRays]
  have hY' : IndexBijection (erasePlain Y).Occurrence Y.Occurrence :=
    occurrenceBijection fun i => by
      show (Y i).isSome = ((Y i).map _).isSome
      simp
  have hcl := rayInjectiveExecutionRaw_occurrences hMGU (Φ := U) (A := selectStable)
  obtain ⟨LY, hLY⟩ := exists_list_occurrences hY
  refine ⟨LY.map fun o => hcl.forward (hX.backward (b.backward (hY'.backward o))), fun c => ?_⟩
  refine List.mem_map.mpr ⟨hY'.forward (b.forward (hX.forward (hcl.backward c))), hLY _, ?_⟩
  rw [hY'.leftInv, b.leftInv, hX.leftInv, hcl.rightInv]

/-- **So separate duplication forces finitely many classes**, in `U_a = a ⊎ K ⊎ d`: `a` has
bounded support, as a member. -/
theorem finiteClasses_of_duplicatesSeparately
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} {w w' : SequentVertex} {ρ₁ ρ₂ : SiteRelocation} {d a : RawConstellation signature}
    (ha : IsAdmissibleArrow [(A, w)] a) (h : DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a) :
    (compose a (wiring A w w') d).FiniteClasses selectStable := by
  obtain ⟨M, hM⟩ := ha.arrow.mem.1.1.1
  have hρ : ∀ ρ : SiteRelocation, (ρ.relocate a).SupportBelow M := fun ρ i hi => hM i (by
    simpa [SiteRelocation.relocate, RawConstellation.mapRays] using hi)
  exact finiteClasses_of_erasedEquivalent hMGU _
    ((hρ ρ₁).disjointUnion (hρ ρ₂)) h

end StepOne

/-! ## Counting -/

section Counting

theorem nodup_filterMap {α β : Type} {f : α → Option β}
    (hinj : ∀ a a' b, f a = some b → f a' = some b → a = a') :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      cases hfa : f a with
      | none =>
          simp only [List.filterMap_cons, hfa]
          exact nodup_filterMap hinj hl
      | some b =>
          simp only [List.filterMap_cons, hfa]
          refine List.nodup_cons.mpr ⟨fun hb => ?_, nodup_filterMap hinj hl⟩
          obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
          exact ha (hinj a' a b hfa' hfa ▸ ha')

theorem split_double {n m : Nat} (hm : m < 2 * n) :
    m = (if m < n then 0 else n) + m % n := by
  by_cases h : m < n
  · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]; omega
  · simp only [h, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **A finite type into which two copies of itself inject is empty.** -/
theorem false_of_injective_double {X : Type} {L : List X} (hL : ∀ x, x ∈ L) (hnd : L.Nodup)
    {g : Bool × X → X} (hg : Function.Injective g) (x₀ : X) : False := by
  have hn : 0 < L.length := List.length_pos_of_mem (hL x₀)
  obtain ⟨ι, hι⟩ := PermutationCount.exists_injective_fin_of_mem L
  let e : Fin L.length → X := fun k => L[k]
  have he : Function.Injective e := fun k k' h => Fin.ext ((List.Nodup.getElem_inj hnd).mp h)
  let F : Fin (2 * L.length) → Fin L.length := fun k =>
    ι ⟨g (decide (k.val < L.length), e ⟨k.val % L.length, Nat.mod_lt _ hn⟩), hL _⟩
  have hF : Function.Injective F := by
    intro k k' h
    have h1 := hg (congrArg Subtype.val (hι h))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 : k.val % L.length = k'.val % L.length := congrArg Fin.val (he h3)
    have h5 : (k.val < L.length) ↔ (k'.val < L.length) := by
      simpa using h2
    apply Fin.ext
    rw [split_double k.isLt, split_double k'.isLt, h4]
    by_cases hk : k.val < L.length
    · simp only [hk, h5.mp hk, ↓reduceIte]
    · have hk' : ¬ k'.val < L.length := fun h => hk (h5.mpr h)
      simp only [hk, hk', ↓reduceIte]
  have := SourceStellar.fin_le_of_injective F hF
  omega

/-- **The occurrences of a constellation of bounded support, without repetition.** -/
theorem exists_nodup_occurrences {Φ : RawConstellation signature} {M : Nat}
    (h : Φ.SupportBelow M) : ∃ L : List Φ.Occurrence, (∀ o, o ∈ L) ∧ L.Nodup := by
  refine ⟨(List.range M).filterMap fun i => if hi : (Φ i).isSome then some ⟨i, hi⟩ else none,
    fun o => ?_, nodup_filterMap (fun i i' o hi hi' => ?_) List.nodup_range⟩
  · refine List.mem_filterMap.mpr ⟨o.val, List.mem_range.mpr (h o.val o.property), ?_⟩
    simp [o.property]
  · by_cases h₁ : (Φ i).isSome <;> by_cases h₂ : (Φ i').isSome <;> simp_all
    rw [← hi] at hi'
    exact (congrArg Subtype.val hi').symm

/-- **And of a part of them.** -/
theorem exists_nodup_subtype {Φ : RawConstellation signature} {M : Nat} (h : Φ.SupportBelow M)
    (P : Φ.Occurrence → Prop) : ∃ L : List {o // P o}, (∀ o, o ∈ L) ∧ L.Nodup := by
  classical
  obtain ⟨L, hL, hnd⟩ := exists_nodup_occurrences h
  refine ⟨L.filterMap fun o => if ho : P o then some ⟨o, ho⟩ else none, fun o => ?_,
    nodup_filterMap (fun o o' p hp hp' => ?_) hnd⟩
  · exact List.mem_filterMap.mpr ⟨o.val, hL _, by simp [o.property]⟩
  · by_cases h₁ : P o <;> by_cases h₂ : P o' <;> simp_all
    rw [← hp] at hp'
    exact (congrArg Subtype.val hp').symm

end Counting

/-! ## Members: the stars hold sites, and their rays are located -/

section Members

variable {A : Formula} {w : SequentVertex} {x : RawConstellation signature}

/-- **Every star of an admissible member holds a leaf**, with the members' sign. -/
theorem member_holds (hx : IsAdmissibleArrow [(A, w)] x) (o : x.Occurrence) :
    ∃ π ∈ A.leafRoutes, ∃ p t, PlainTerm t ∧
      x.rayRef o.val p = some (siteRay (!isNegativeRoute A π) (routeSite w π) t) := by
  obtain ⟨ℓ, p, t, h⟩ := placed_holdsSite (List.pairwise_singleton _ _) (List.cons_ne_nil _ _)
    hx.arrow.mem o.property
  rcases member_ray hx h with hp | ⟨π, hπ, t', ht', e⟩
  · exact absurd hp siteRay_not_plain
  · exact ⟨π, hπ, p, t', ht', e ▸ h⟩

theorem member_located (hx : IsAdmissibleArrow [(A, w)] x) (o : x.Occurrence) :
    ∀ v ∈ List.ofFn (x.starAt o).2, LocatedRay (formulaSites A w) v := fun v hv => by
  obtain ⟨p, hp⟩ := (mem_rays_iff o).mp hv
  refine (hx.arrow.mem.1.2 o.val p v hp).mono fun ℓ hℓ => ?_
  rw [placedSites_cons] at hℓ
  rcases hℓ with hℓ | ⟨c, hc, -⟩
  · exact hℓ
  · cases hc

/-- **A ray at a reference of a star is one of the star's rays**, in any constellation; the proof
uses it for the rays of admissible members. -/
theorem member_mem_rays {o : x.Occurrence} {p : Nat} {v : Term signature}
    (h : x.rayRef o.val p = some v) : v ∈ List.ofFn (x.starAt o).2 :=
  (mem_rays_iff o).mpr ⟨p, h⟩

end Members

/-! ## Relocated copies of the stars -/

section Copies

variable (ρ₁ ρ₂ : SiteRelocation) (x : RawConstellation signature)

/-- **The copy of a star of `x`**, relocated by `ρ₁` (`true`) or `ρ₂` (`false`). -/
noncomputable abbrev relocatedCopy (c : Bool × x.Occurrence) : RawStar signature :=
  (x.starAt c.2).mapRays (if c.1 then ρ₁ else ρ₂).ray

/-- **The two copies** `ρ₁x ⊎ ρ₂x`. -/
noncomputable abbrev copies : RawConstellation signature :=
  (ρ₁.relocate x).disjointUnion (ρ₂.relocate x)

theorem copies_isSome (k : Nat) : ((copies ρ₁ ρ₂ x) k).isSome = (x (k / 2)).isSome := by
  simp only [copies, RawConstellation.disjointUnion, SiteRelocation.relocate,
    RawConstellation.mapRays]
  split <;> simp

/-- **The occurrences of the two copies.** -/
noncomputable def copyOccurrences : IndexBijection (copies ρ₁ ρ₂ x).Occurrence (Bool × x.Occurrence) where
  forward y := (decide (y.val % 2 = 0), ⟨y.val / 2, (copies_isSome ρ₁ ρ₂ x y.val).symm.trans y.property⟩)
  backward c := ⟨2 * c.2.val + (if c.1 then 0 else 1), by
    rw [copies_isSome]
    have : (2 * c.2.val + (if c.1 then 0 else 1)) / 2 = c.2.val := by split <;> omega
    rw [this]
    exact c.2.property⟩
  leftInv y := by
    apply Subtype.ext
    show 2 * (y.val / 2) + (if decide (y.val % 2 = 0) = true then 0 else 1) = y.val
    by_cases h : y.val % 2 = 0 <;> simp [h] <;> omega
  rightInv c := by
    obtain ⟨s, o⟩ := c
    refine Prod.ext ?_ (Subtype.ext ?_)
    · cases s
      · show decide ((2 * o.val + 1) % 2 = 0) = false
        simp only [decide_eq_false_iff_not]; omega
      · show decide ((2 * o.val + 0) % 2 = 0) = true
        simp only [decide_eq_true_eq]; omega
    · cases s
      · show (2 * o.val + 1) / 2 = o.val; omega
      · show (2 * o.val + 0) / 2 = o.val; omega

theorem copies_starAt (y : (copies ρ₁ ρ₂ x).Occurrence) :
    (copies ρ₁ ρ₂ x).starAt y = relocatedCopy ρ₁ ρ₂ x ((copyOccurrences ρ₁ ρ₂ x).forward y) := by
  have h1 : some ((copies ρ₁ ρ₂ x).starAt y) = (copies ρ₁ ρ₂ x) y.val := Option.some_get _
  have h3 : x (y.val / 2) = some (x.starAt ⟨y.val / 2, (copies_isSome ρ₁ ρ₂ x y.val).symm.trans
      y.property⟩) := (Option.some_get _).symm
  have h2 : (copies ρ₁ ρ₂ x) y.val = (x (y.val / 2)).map
      (RawStar.mapRays (if decide (y.val % 2 = 0) then ρ₁ else ρ₂).ray) := by
    simp only [copies, RawConstellation.disjointUnion, SiteRelocation.relocate,
      RawConstellation.mapRays]
    by_cases h : y.val % 2 = 0 <;> simp [h]
  rw [h2, h3] at h1
  exact Option.some.inj h1

/-- **`~E` with the two copies matches the classes with the copies**, one to one. -/
theorem exists_copyMatching (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) {U : RawConstellation signature}
    (h : ErasedEquivalent (frozenExecution hMGU L U) (copies ρ₁ ρ₂ x)) :
    ∃ β : IndexBijection (Cls U) (Bool × x.Occurrence),
      ∀ c, EStar (frozenEntry hMGU L c) (relocatedCopy ρ₁ ρ₂ x (β.forward c)) := by
  obtain ⟨b₀, hb₀⟩ := erasedEquivalent_iff_stars.mp h
  refine ⟨((frozenClasses hMGU L U).symm.trans b₀).trans (copyOccurrences ρ₁ ρ₂ x), fun c => ?_⟩
  have h₁ := frozenExecution_starAt hMGU L U ((frozenClasses hMGU L U).backward c)
  rw [(frozenClasses hMGU L U).rightInv] at h₁
  have h₂ := hb₀ ((frozenClasses hMGU L U).backward c)
  rw [copies_starAt] at h₂
  exact h₁.symm.trans h₂

end Copies

/-! ## Common stars and twins -/

section Twins

variable {A : Formula} {w : SequentVertex} {a b : RawConstellation signature}

/-- **A star of `a` is common** when a star of `b` is `~E` to it. -/
def Common (a b : RawConstellation signature) (o : a.Occurrence) : Prop :=
  ∃ o' : b.Occurrence, EStar (a.starAt o) (b.starAt o')

/-- **One star of `b` is `~E` to at most one star of `a`.** -/
theorem twin_unique (ha : IsAdmissibleArrow [(A, w)] a) {o₁ o₂ : a.Occurrence}
    {o' : b.Occurrence} (h₁ : EStar (a.starAt o₁) (b.starAt o'))
    (h₂ : EStar (a.starAt o₂) (b.starAt o')) : o₁ = o₂ := by
  obtain ⟨π, hπ, p, t, -, hr⟩ := member_holds ha o₁
  obtain ⟨t', ht'⟩ := h₁.signedSite (member_mem_rays hr)
  obtain ⟨t'', ht''⟩ := h₂.symm.signedSite ht'
  obtain ⟨p'', hp''⟩ := (mem_rays_iff o₂).mp ht''
  exact Subtype.ext (congrArg Prod.fst (member_ray_unique ha hπ hr hp''))

/-- **The payload of a member's ray is plain.** -/
theorem member_payload (ha : IsAdmissibleArrow [(A, w)] a) {i p : Nat} {b' : Bool}
    {ℓ : StableSite} {t : Term signature} (h : a.rayRef i p = some (siteRay b' ℓ t)) :
    PlainTerm t := by
  rcases member_ray ha h with hp | ⟨π, -, t', ht', e⟩
  · exact absurd hp siteRay_not_plain
  · rw [(siteRay_inj e).2.2]; exact ht'

/-- **Twins everywhere give `a ~E b`**: the twin map is a bijection of the stars. -/
theorem erasedEquivalent_of_allCommon (ha : IsAdmissibleArrow [(A, w)] a)
    (hb : IsAdmissibleArrow [(A, w)] b) (h : ∀ o, Common a b o) : ErasedEquivalent a b := by
  classical
  let tw : a.Occurrence → b.Occurrence := fun o => Classical.choose (h o)
  have htw : ∀ o, EStar (a.starAt o) (b.starAt (tw o)) := fun o => Classical.choose_spec (h o)
  have hinj : ∀ o₁ o₂, tw o₁ = tw o₂ → o₁ = o₂ := fun o₁ o₂ e =>
    twin_unique ha (htw o₁) (e ▸ htw o₂)
  have hsurj : ∀ o', ∃ o, tw o = o' := fun o' => by
    obtain ⟨π, hπ, p, t, -, hr⟩ := member_holds hb o'
    obtain ⟨i₀, p₀, t₀, hp₀⟩ := member_covers ha hπ
    let o : a.Occurrence := ⟨i₀, by
      have := RawConstellation.isSome_of_rayRef hp₀
      exact this⟩
    obtain ⟨t', ht'⟩ := (htw o).signedSite (member_mem_rays (o := o) hp₀)
    obtain ⟨p', hp'⟩ := (mem_rays_iff (tw o)).mp ht'
    exact ⟨o, Subtype.ext (congrArg Prod.fst (member_ray_unique hb hπ hp' hr))⟩
  refine erasedEquivalent_iff_stars.mpr ⟨⟨tw, fun o' => Classical.choose (hsurj o'),
    fun o => hinj _ _ (Classical.choose_spec (hsurj (tw o))),
    fun o' => Classical.choose_spec (hsurj o')⟩, htw⟩

end Twins

/-! ## Rigid classes -/

section Rigid

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement} {d a b : RawConstellation signature}

theorem EStar.of_eq {s s' : RawStar signature} (h : s = s') : EStar s s' := by
  rw [h]
  exact EStar.refl _

theorem starAt_eq_of {Φ Ψ : RawConstellation signature} (o : Φ.Occurrence) (o' : Ψ.Occurrence)
    (h : Φ o.val = Ψ o'.val) : Φ.starAt o = Ψ.starAt o' := by
  have h1 : some (Φ.starAt o) = Φ o.val := Option.some_get _
  have h2 : some (Ψ.starAt o') = Ψ o'.val := Option.some_get _
  exact Option.some.inj (h1.trans (h.trans h2.symm))

theorem compose_off (K : RawConstellation signature) {j : Nat} (h : j % 4 ≠ 0) :
    compose b K d j = compose a K d j := by
  rcases index_cases j with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨m, rfl⟩
  · exact absurd (by show 2 * (2 * i) % 4 = 0; omega) h
  · rw [compose_iK, compose_iK]
  · rw [compose_iD, compose_iD]

theorem rayRef_off (K : RawConstellation signature) {j : Nat} (h : j % 4 ≠ 0) (p : Nat) :
    (compose b K d).rayRef j p = (compose a K d).rayRef j p := by
  unfold RawConstellation.rayRef
  rw [compose_off K h]

/-- **A class is rigid** when every star of `a` at which it has a vertex is common. -/
def Rigid (a b : RawConstellation signature) {U : RawConstellation signature} (c : Cls U) : Prop :=
  ∀ (i : Nat) (hi : (a i).isSome), c.HasVertexAt (composeMemberIndex i) → Common a b ⟨i, hi⟩

/-- **A rigid class of `U_a` has a class of `U_b` with a `~E` frozen entry.** -/
theorem rigid_transfer (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d)
    (ha : IsAdmissibleArrow [(A, w)] a) (hb : IsAdmissibleArrow [(A, w)] b)
    {N : Nat} (hNa : (compose a (wiring A w w') d).SupportBelow N)
    (honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable)
    (hfa : (compose a (wiring A w w') d).FiniteClasses selectStable)
    (c : Cls (compose a (wiring A w w') d)) (hrigid : Rigid a b c) :
    ∃ c' : Cls (compose b (wiring A w w') d),
      EStar (frozenEntry hMGU L c) (frozenEntry hMGU L c') := by
  classical
  -- a vertex of the class, and the stars of its component (CL)
  obtain ⟨o₀, ho₀⟩ : ∃ o, c.HasVertexAt o :=
    ⟨_, presentedDiagramOver c.onRaw, c.onRaw_class, ⟨0, c.onRaw.connected.1⟩, rfl⟩
  obtain ⟨-, hstars, -, -⟩ :=
    SourceStellar.RawConstellation.classLinearity_atMostOnePartner hNa honea hfa c ho₀
  let V := (compose a (wiring A w w') d).component selectStable N o₀
  have hV : ∀ j, c.HasVertexAt j ↔ j ∈ V := hstars
  have hVS : ∀ j ∈ V, ((compose a (wiring A w w') d) j).isSome := fun j hj =>
    (RawConstellation.mem_component.mp hj).2.1
  have hVc : LinkClosed (compose a (wiring A w w') d) V := fun {i j} hi hl => by
    obtain ⟨-, -, hreach⟩ := RawConstellation.mem_component.mp hi
    obtain ⟨r, s, hrs⟩ := hl
    have hjS : ((compose a (wiring A w w') d) j).isSome := s.occurrence.property
    exact RawConstellation.mem_component.mpr ⟨hNa j hjS, hjS, .tail hreach ⟨r, s, hrs⟩⟩
  -- the twins of the stars of `a` in `V`
  have hcommon : ∀ i (hi : (a i).isSome), composeMemberIndex i ∈ V → Common a b ⟨i, hi⟩ :=
    fun i hi h => hrigid i hi ((hV _).mpr h)
  let tw : Nat → Nat := fun i =>
    if h : ∃ hi : (a i).isSome, Common a b ⟨i, hi⟩ then (Classical.choose h.choose_spec).val else i
  have htw : ∀ i (hi : (a i).isSome), Common a b ⟨i, hi⟩ →
      ∃ hb' : (b (tw i)).isSome, EStar (a.starAt ⟨i, hi⟩) (b.starAt ⟨tw i, hb'⟩) := by
    intro i hi hc
    have h : ∃ hi : (a i).isSome, Common a b ⟨i, hi⟩ := ⟨hi, hc⟩
    have e : tw i = (Classical.choose h.choose_spec).val := by simp only [tw, h, ↓reduceDIte]
    refine ⟨e ▸ (Classical.choose h.choose_spec).property, ?_⟩
    have := Classical.choose_spec h.choose_spec
    have e1 : (⟨tw i, e ▸ (Classical.choose h.choose_spec).property⟩ : b.Occurrence) =
        Classical.choose h.choose_spec := Subtype.ext e
    rw [e1]
    exact this
  have haV : ∀ i, composeMemberIndex i ∈ V → (a i).isSome := fun i h => by
    have := hVS _ h
    rwa [compose_iA] at this
  let φ : Nat → Nat := fun j => if j % 4 = 0 then composeMemberIndex (tw (j / 4)) else j
  have hφA : ∀ i, φ (composeMemberIndex i) = composeMemberIndex (tw i) := fun i => by
    show (if 2 * (2 * i) % 4 = 0 then composeMemberIndex (tw (2 * (2 * i) / 4))
      else 2 * (2 * i)) = _
    simp only [show 2 * (2 * i) % 4 = 0 by omega, ↓reduceIte, show 2 * (2 * i) / 4 = i by omega]
  have hφo : ∀ j, j % 4 ≠ 0 → φ j = j := fun j h => by
    show (if j % 4 = 0 then composeMemberIndex (tw (j / 4)) else j) = j
    simp only [h, ↓reduceIte]
  let V' := V.map φ
  -- `φ` is injective on `V`
  have hφinj : ∀ j₁ ∈ V, ∀ j₂ ∈ V, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ e
    by_cases e₁ : j₁ % 4 = 0 <;> by_cases e₂ : j₂ % 4 = 0
    · obtain ⟨i₁, rfl⟩ : ∃ i, j₁ = composeMemberIndex i :=
        ⟨j₁ / 4, by show j₁ = 2 * (2 * (j₁ / 4)); omega⟩
      obtain ⟨i₂, rfl⟩ : ∃ i, j₂ = composeMemberIndex i :=
        ⟨j₂ / 4, by show j₂ = 2 * (2 * (j₂ / 4)); omega⟩
      rw [hφA, hφA] at e
      have e' : tw i₁ = tw i₂ := by
        have : 2 * (2 * tw i₁) = 2 * (2 * tw i₂) := e
        omega
      obtain ⟨hb₁, t₁⟩ := htw i₁ (haV i₁ h₁) (hcommon i₁ (haV i₁ h₁) h₁)
      obtain ⟨hb₂, t₂⟩ := htw i₂ (haV i₂ h₂) (hcommon i₂ (haV i₂ h₂) h₂)
      have hb₂' : (b (tw i₁)).isSome := e' ▸ hb₂
      have t₂' : EStar (a.starAt ⟨i₂, haV i₂ h₂⟩) (b.starAt ⟨tw i₁, hb₂'⟩) := by
        have e2 : (⟨tw i₁, hb₂'⟩ : b.Occurrence) = ⟨tw i₂, hb₂⟩ := Subtype.ext e'
        rw [e2]
        exact t₂
      have := twin_unique ha t₁ t₂'
      exact congrArg (fun i => composeMemberIndex i) (congrArg Subtype.val this)
    · obtain ⟨i₁, rfl⟩ : ∃ i, j₁ = composeMemberIndex i :=
        ⟨j₁ / 4, by show j₁ = 2 * (2 * (j₁ / 4)); omega⟩
      rw [hφA, hφo j₂ e₂] at e
      exact absurd (e ▸ (by show 2 * (2 * tw i₁) % 4 = 0; omega)) e₂
    · obtain ⟨i₂, rfl⟩ : ∃ i, j₂ = composeMemberIndex i :=
        ⟨j₂ / 4, by show j₂ = 2 * (2 * (j₂ / 4)); omega⟩
      rw [hφo j₁ e₁, hφA] at e
      exact absurd (e.symm ▸ (by show 2 * (2 * tw i₂) % 4 = 0; omega)) e₁
    · rwa [hφo j₁ e₁, hφo j₂ e₂] at e
  -- the image of a star of `V` is a star of `U_b`
  have hφS : ∀ j ∈ V, ((compose b (wiring A w w') d) (φ j)).isSome ∧
      ((compose b (wiring A w w') d).restrict V' (φ j)) = (compose b (wiring A w w') d) (φ j) := by
    intro j hj
    refine ⟨?_, RawConstellation.restrict_of_mem (List.mem_map_of_mem hj)⟩
    by_cases e : j % 4 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = composeMemberIndex i :=
        ⟨j / 4, by show j = 2 * (2 * (j / 4)); omega⟩
      rw [hφA, compose_iA]
      exact (htw i (haV i hj) (hcommon i (haV i hj) hj)).1
    · rw [hφo j e, compose_off _ e]
      exact hVS j hj
  have hresA : ∀ j ∈ V, ((compose a (wiring A w w') d).restrict V j) =
      (compose a (wiring A w w') d) j := fun j hj => RawConstellation.restrict_of_mem hj
  have hmemV : ∀ j, ((compose a (wiring A w w') d).restrict V j).isSome → j ∈ V := fun j h =>
    Classical.byContradiction fun hn => by simp [RawConstellation.restrict, hn] at h
  have hmemV' : ∀ j, ((compose b (wiring A w w') d).restrict V' j).isSome → j ∈ V' := fun j h =>
    Classical.byContradiction fun hn => by simp [RawConstellation.restrict, hn] at h
  -- claim 1: the two parts are `~E`
  have claim1 : ErasedEquivalent ((compose a (wiring A w w') d).restrict V)
      ((compose b (wiring A w w') d).restrict V') := by
    let fw : ((compose a (wiring A w w') d).restrict V).Occurrence →
        ((compose b (wiring A w w') d).restrict V').Occurrence := fun o =>
      ⟨φ o.val, by
        rw [(hφS o.val (hmemV _ o.property)).2]
        exact (hφS o.val (hmemV _ o.property)).1⟩
    have hpre : ∀ o' : ((compose b (wiring A w w') d).restrict V').Occurrence,
        ∃ j, j ∈ V ∧ φ j = o'.val := fun o' => List.mem_map.mp (hmemV' _ o'.property)
    let bw : ((compose b (wiring A w w') d).restrict V').Occurrence →
        ((compose a (wiring A w w') d).restrict V).Occurrence := fun o' =>
      ⟨Classical.choose (hpre o'), by
        rw [hresA _ (Classical.choose_spec (hpre o')).1]
        exact hVS _ (Classical.choose_spec (hpre o')).1⟩
    refine erasedEquivalent_iff_stars.mpr ⟨⟨fw, bw, fun o => ?_, fun o' => ?_⟩, fun o => ?_⟩
    · apply Subtype.ext
      exact hφinj _ (Classical.choose_spec (hpre (fw o))).1 _ (hmemV _ o.property)
        (Classical.choose_spec (hpre (fw o))).2
    · exact Subtype.ext (Classical.choose_spec (hpre o')).2
    · have hj := hmemV _ o.property
      by_cases e : o.val % 4 = 0
      · obtain ⟨i, hi⟩ : ∃ i, o.val = composeMemberIndex i :=
          ⟨o.val / 4, by show o.val = 2 * (2 * (o.val / 4)); omega⟩
        have hai := haV i (hi ▸ hj)
        obtain ⟨hb', htwin⟩ := htw i hai (hcommon i hai (hi ▸ hj))
        rw [starAt_eq_of o ⟨i, hai⟩ (by rw [hresA _ hj, hi, compose_iA]),
          starAt_eq_of (fw o) ⟨tw i, hb'⟩ (by
            show ((compose b (wiring A w w') d).restrict V') (φ o.val) = b (tw i)
            rw [(hφS o.val hj).2, hi, hφA, compose_iA])]
        exact htwin
      · rw [starAt_eq_of o (fw o) (by
          show _ = ((compose b (wiring A w w') d).restrict V') (φ o.val)
          rw [(hφS o.val hj).2, hφo _ e, compose_off _ e, hresA _ hj])]
        exact EStar.refl _
  -- claim 2: the image is closed under the links of `U_b`
  have claim2 : LinkClosed (compose b (wiring A w w') d) V' := by
    intro j' k hj' hl
    obtain ⟨j, hjV, rfl⟩ := List.mem_map.mp hj'
    obtain ⟨r, s, hrs⟩ := hl
    have hr := r.rayRef_eq
    have hs := s.rayRef_eq
    generalize r.index.val = p at hr
    generalize r.value = u at hr hrs
    generalize s.index.val = q at hs
    generalize s.value = v at hs hrs
    by_cases e : j % 4 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = composeMemberIndex i :=
        ⟨j / 4, by show j = 2 * (2 * (j / 4)); omega⟩
      rw [hφA, rayRef_iA] at hr
      obtain ⟨π, hπ, k₀, t, rfl, rfl, -, rfl, rfl⟩ := member_partner hap hd hb hr hs hrs
      have hai := haV i hjV
      obtain ⟨hb', htwin⟩ := htw i hai (hcommon i hai hjV)
      obtain ⟨t₀, ht₀⟩ := htwin.symm.signedSite ((mem_rays_iff ⟨tw i, hb'⟩).mpr ⟨p, hr⟩)
      obtain ⟨p₀, hp₀⟩ := (mem_rays_iff ⟨i, hai⟩).mp ht₀
      have hdual := member_dual_wire (A := A) (w := w) (π := π) (member_payload ha hp₀)
      rw [rayRef_iK] at hs
      obtain ⟨r₀, -, hr₀⟩ := RawConstellation.exists_ray_of_rayRef
        (by rw [rayRef_iA]; exact hp₀ :
          (compose a (wiring A w w') d).rayRef (composeMemberIndex i) p₀ = _)
      obtain ⟨s₀, -, hs₀⟩ := RawConstellation.exists_ray_of_rayRef
        (by rw [rayRef_iK]; exact hs :
          (compose a (wiring A w w') d).rayRef (composeWiringIndex k₀) 0 = _)
      have hk := hVc hjV ⟨r₀, s₀, by rw [hr₀, hs₀]; exact hdual⟩
      exact List.mem_map.mpr
        ⟨composeWiringIndex k₀, hk, hφo _ (by show 2 * (2 * k₀ + 1) % 4 ≠ 0; omega)⟩
    · rw [hφo j e] at hr
      by_cases ek : k % 4 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, k = composeMemberIndex m :=
          ⟨k / 4, by show k = 2 * (2 * (k / 4)); omega⟩
        rw [rayRef_iA] at hs
        obtain ⟨π, hπ, k₀, t, rfl, -, -, rfl, rfl⟩ := member_partner hap hd hb hs hr hrs.symm
        obtain ⟨i₀, p₀, t₀, hp₀⟩ := member_covers ha hπ
        have hdual := member_dual_wire (A := A) (w := w) (π := π) (member_payload ha hp₀)
        rw [rayRef_off _ e] at hr
        obtain ⟨r₀, -, hr₀⟩ := RawConstellation.exists_ray_of_rayRef hr
        obtain ⟨s₀, -, hs₀⟩ := RawConstellation.exists_ray_of_rayRef
          (by rw [rayRef_iA]; exact hp₀ :
            (compose a (wiring A w w') d).rayRef (composeMemberIndex i₀) p₀ = _)
        have hi₀V := hVc hjV ⟨r₀, s₀, by rw [hr₀, hs₀]; exact hdual.symm⟩
        have hai₀ := haV i₀ hi₀V
        obtain ⟨hb', htwin⟩ := htw i₀ hai₀ (hcommon i₀ hai₀ hi₀V)
        obtain ⟨t', ht'⟩ := htwin.signedSite ((mem_rays_iff ⟨i₀, hai₀⟩).mpr ⟨p₀, hp₀⟩)
        obtain ⟨p', hp'⟩ := (mem_rays_iff ⟨tw i₀, hb'⟩).mp ht'
        have hm : tw i₀ = m := congrArg Prod.fst (member_ray_unique hb hπ hp' hs)
        exact List.mem_map.mpr ⟨composeMemberIndex i₀, hi₀V, by rw [hφA, hm]⟩
      · rw [rayRef_off _ e] at hr
        rw [rayRef_off _ ek] at hs
        obtain ⟨r₀, -, hr₀⟩ := RawConstellation.exists_ray_of_rayRef hr
        obtain ⟨s₀, -, hs₀⟩ := RawConstellation.exists_ray_of_rayRef hs
        have hk := hVc hjV ⟨r₀, s₀, by rw [hr₀, hs₀]; exact hrs⟩
        exact List.mem_map.mpr ⟨k, hk, hφo k ek⟩
  -- the classes: `c`, in the part, across to the part of `U_b`, and back to `U_b`
  obtain ⟨c₁, hc₁⟩ := exists_class_restrict hMGU hNa hVc c ho₀ ((hV o₀).mp ho₀)
  obtain ⟨β₁, hβ₁⟩ := erasedEquivalent_iff_stars.mp (erasedEquivalent_frozenExecution hMGU L claim1)
  let o₁ := (frozenClasses hMGU L ((compose a (wiring A w w') d).restrict V)).backward c₁
  obtain ⟨c', hc'⟩ := exists_class_unrestrict hMGU claim2
    ((frozenClasses hMGU L ((compose b (wiring A w w') d).restrict V')).forward (β₁.forward o₁))
  refine ⟨c', ?_⟩
  have h₁ := frozenExecution_starAt hMGU L _ o₁
  rw [(frozenClasses hMGU L _).rightInv] at h₁
  have h₂ := frozenExecution_starAt hMGU L _ (β₁.forward o₁)
  exact (EStar.of_eq (frozenEntry_eq hMGU L hc₁.symm)).trans
    (((h₁.symm.trans (hβ₁ o₁)).trans h₂).trans (EStar.of_eq (frozenEntry_eq hMGU L hc').symm))

end Rigid

/-! ## The core of N2 -/

section Core

variable {A : Formula} {w w' v₁ v₂ : SequentVertex} {Δ : Placement}
  {d a b : RawConstellation signature} {ρ₁ ρ₂ : SiteRelocation}

/-- **The copies of the two relocations are at apart sites.** -/
theorem relocations_apart (hρ₁ : MovesPlacement ρ₁ [(A, w)] [(A, v₁)])
    (hρ₂ : MovesPlacement ρ₂ [(A, w)] [(A, v₂)]) (hv : MLL.Apart (Below v₁) (Below v₂)) :
    ∀ ℓ ℓ', formulaSites A w ℓ → formulaSites A w ℓ' → ρ₁.map ℓ ≠ ρ₂.map ℓ' := by
  intro ℓ ℓ' hℓ hℓ' e
  have h₁ : placedSites [(A, v₁)] (ρ₁.map ℓ) := by
    rw [← hρ₁.imageSites]
    exact ⟨ℓ, by rw [placedSites_cons]; exact .inl hℓ, rfl⟩
  have h₂ : placedSites [(A, v₂)] (ρ₂.map ℓ') := by
    rw [← hρ₂.imageSites]
    exact ⟨ℓ', by rw [placedSites_cons]; exact .inl hℓ', rfl⟩
  rw [placedSites_cons] at h₁ h₂
  rcases h₁ with h₁ | ⟨c, hc, -⟩
  · rcases h₂ with h₂ | ⟨c, hc, -⟩
    · exact hv _ (formulaSites_below A v₁ h₁) (e ▸ formulaSites_below A v₂ h₂)
    · cases hc
  · cases hc

/-- **A rigid class is matched to a copy of a common star.** -/
theorem rigid_common (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d)
    (ha : IsAdmissibleArrow [(A, w)] a) (hb : IsAdmissibleArrow [(A, w)] b)
    (hapart : ∀ ℓ ℓ', formulaSites A w ℓ → formulaSites A w ℓ' → ρ₁.map ℓ ≠ ρ₂.map ℓ')
    {N : Nat} (hNa : (compose a (wiring A w w') d).SupportBelow N)
    (honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable)
    (hfa : (compose a (wiring A w w') d).FiniteClasses selectStable)
    (βa : IndexBijection (Cls (compose a (wiring A w w') d)) (Bool × a.Occurrence))
    (hβa : ∀ c, EStar (frozenEntry hMGU L c) (relocatedCopy ρ₁ ρ₂ a (βa.forward c)))
    (βb : IndexBijection (Cls (compose b (wiring A w w') d)) (Bool × b.Occurrence))
    (hβb : ∀ c, EStar (frozenEntry hMGU L c) (relocatedCopy ρ₁ ρ₂ b (βb.forward c)))
    (c : Cls (compose a (wiring A w w') d)) (hrigid : Rigid a b c) :
    Common a b (βa.forward c).2 := by
  obtain ⟨c', hc'⟩ := rigid_transfer hMGU L hap hd ha hb hNa honea hfa c hrigid
  have h := ((hβa c).symm.trans hc').trans (hβb c')
  generalize βa.forward c = x at h ⊢
  generalize βb.forward c' = y at h
  obtain ⟨s, o⟩ := x
  obtain ⟨s', o'⟩ := y
  obtain ⟨π, -, p, t, -, hr⟩ := member_holds ha o
  have hsite : ∃ b' ℓ t', siteRay b' ℓ t' ∈ List.ofFn (a.starAt o).2 :=
    ⟨_, _, _, member_mem_rays hr⟩
  cases s <;> cases s'
  · exact ⟨o', EStar.of_relocate (member_located ha o) (member_located hb o') h⟩
  · exact (EStar.relocate_ne (member_located ha o) (member_located hb o') hsite
      (fun ℓ ℓ' hℓ hℓ' e => hapart ℓ' ℓ hℓ' hℓ e.symm) h).elim
  · exact (EStar.relocate_ne (member_located ha o) (member_located hb o') hsite hapart h).elim
  · exact ⟨o', EStar.of_relocate (member_located ha o) (member_located hb o') h⟩

/-- **The core of Theorem N2.** Two admissible members `a` and `b` of `⊢ A` at `w`, duplicated
separately by `d`, are `~E` when `U_a` has at most one partner and bounded support. Nothing is asked
of `U_b`: CL is used in `U_a` only, and the twin image of a rigid component is closed under the
links of `U_b` by the structure of the members and the wiring (`rigid_transfer`). -/
theorem erasedEquivalent_of_duplicatesSeparately
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d)
    (hρ₁ : MovesPlacement ρ₁ [(A, w)] [(A, v₁)]) (hρ₂ : MovesPlacement ρ₂ [(A, w)] [(A, v₂)])
    (hv : MLL.Apart (Below v₁) (Below v₂))
    (ha : IsAdmissibleArrow [(A, w)] a) (hb : IsAdmissibleArrow [(A, w)] b)
    {N : Nat} (hNa : (compose a (wiring A w w') d).SupportBelow N)
    (honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable)
    (hda : DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a)
    (hdb : DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b) : ErasedEquivalent a b := by
  classical
  let L := sitesUnion (formulaSites A w) (formulaSites A w')
  have hfa := finiteClasses_of_duplicatesSeparately hMGU ha hda
  obtain ⟨βa, hβa⟩ := exists_copyMatching ρ₁ ρ₂ a hMGU L hda
  obtain ⟨βb, hβb⟩ := exists_copyMatching ρ₁ ρ₂ b hMGU L hdb
  have hapart := relocations_apart hρ₁ hρ₂ hv
  refine erasedEquivalent_of_allCommon ha hb fun o₀ => Classical.byContradiction fun hno₀ => ?_
  -- the stars that are not common, and two of their copies in each class that is not rigid
  let X := {o : a.Occurrence // ¬ Common a b o}
  have hnr : ∀ (s : Bool) (x : X), ¬ Rigid a b (βa.backward (s, x.val)) := fun s x hr => by
    have := rigid_common hMGU L hap hd ha hb hapart hNa honea hfa βa hβa βb hβb _ hr
    rw [βa.rightInv] at this
    exact x.property this
  have hpick : ∀ (s : Bool) (x : X), ∃ i, ∃ hi : (a i).isSome,
      (βa.backward (s, x.val)).HasVertexAt (composeMemberIndex i) ∧ ¬ Common a b ⟨i, hi⟩ :=
    fun s x => Classical.byContradiction fun hn => hnr s x fun i hi hv' =>
      Classical.byContradiction fun hc => hn ⟨i, hi, hv', hc⟩
  let g : Bool × X → X := fun sx =>
    ⟨⟨Classical.choose (hpick sx.1 sx.2), (Classical.choose_spec (hpick sx.1 sx.2)).choose⟩,
      (Classical.choose_spec (hpick sx.1 sx.2)).choose_spec.2⟩
  have hg : Function.Injective g := by
    intro sx sx' e
    have e' : Classical.choose (hpick sx.1 sx.2) = Classical.choose (hpick sx'.1 sx'.2) :=
      congrArg (fun z : X => z.val.val) e
    have h₁ := (Classical.choose_spec (hpick sx.1 sx.2)).choose_spec.1
    have h₂ := (Classical.choose_spec (hpick sx'.1 sx'.2)).choose_spec.1
    rw [e'] at h₁
    have hc := SourceStellar.RawConstellation.unique_class_at hNa honea hfa h₂ h₁
    have := congrArg βa.forward hc
    rw [βa.rightInv, βa.rightInv] at this
    obtain ⟨s, x⟩ := sx
    obtain ⟨s', x'⟩ := sx'
    obtain ⟨hs, hx⟩ := Prod.mk.inj this
    exact Prod.ext hs (Subtype.ext hx)
  obtain ⟨M, hM⟩ := ha.arrow.mem.1.1.1
  obtain ⟨Lx, hLx, hnd⟩ := exists_nodup_subtype hM fun o => ¬ Common a b o
  exact false_of_injective_double hLx hnd hg ⟨o₀, hno₀⟩

end Core

/-! ## Theorem N2, the general form -/

section General

theorem supportBelow_disjointUnion {Φ Ψ : RawConstellation signature} {N M : Nat}
    (hΦ : Φ.SupportBelow N) (hΨ : Ψ.SupportBelow M) :
    (Φ.disjointUnion Ψ).SupportBelow (2 * (N + M) + 1) := by
  intro k hk
  unfold RawConstellation.disjointUnion at hk
  split at hk
  · have := hΦ _ hk
    omega
  · have := hΨ _ hk
    omega

theorem supportBelow_wiring (A : Formula) (w w' : SequentVertex) :
    (wiring A w w').SupportBelow (cutWirePairs A w w').length := by
  intro k hk
  have h : ((cutWirePairs A w w').map pairStar)[k]?.isSome = true := hk
  rw [List.getElem?_map] at h
  cases e : (cutWirePairs A w w')[k]? with
  | none => rw [e] at h; cases h
  | some x => exact (List.getElem?_eq_some_iff.mp e).1

/-- **The union has bounded support** when `d` has. -/
theorem supportBelow_compose {A : Formula} {w w' : SequentVertex} {a d : RawConstellation signature}
    (ha : IsAdmissibleArrow [(A, w)] a) {M : Nat} (hd : d.SupportBelow M) :
    ∃ N, (compose a (wiring A w w') d).SupportBelow N := by
  obtain ⟨Ma, hMa⟩ := ha.arrow.mem.1.1.1
  exact ⟨_, supportBelow_disjointUnion (supportBelow_disjointUnion hMa (supportBelow_wiring A w w'))
    hd⟩

/-- **Theorem N2, the general form, as agent N states it** (issuecomment-7223562759): in place of
the hypothesis on `d`, at most one partner in `U_a = a ⊎ K ⊎ d`, for the selection of the
execution (`(compose a (wiring A w w') d).AtMostOnePartner selectStable`), and bounded support of
`d` (`∃ M, d.SupportBelow M`), which CL needs. Nothing is asked of `U_b`. -/
theorem no_uniform_duplicator_of_atMostOnePartner :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (A : Formula) (w w' v₁ v₂ : SequentVertex) (Δ : Placement) (d : RawConstellation signature)
      (ρ₁ ρ₂ : SiteRelocation),
      PlacedApart ((A, w) :: (A, w') :: Δ) → Located (placedSites ((A.dual, w') :: Δ)) d →
      (∃ M, d.SupportBelow M) →
      MovesPlacement ρ₁ [(A, w)] [(A, v₁)] → MovesPlacement ρ₂ [(A, w)] [(A, v₂)] →
      MLL.Apart (Below v₁) (Below v₂) →
      ∀ a b : RawConstellation signature,
        IsAdmissibleArrow [(A, w)] a → IsAdmissibleArrow [(A, w)] b →
        (compose a (wiring A w w') d).AtMostOnePartner selectStable →
        DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a → DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b →
          ErasedEquivalent a b := by
  intro hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd hdS hρ₁ hρ₂ hv a b ha hb honea hda hdb
  obtain ⟨M, hM⟩ := hdS
  obtain ⟨N, hN⟩ := supportBelow_compose (w' := w') ha hM
  exact erasedEquivalent_of_duplicatesSeparately hMGU hap hd hρ₁ hρ₂ hv ha hb hN honea hda hdb

/-- **Theorem N2, the symmetric general form**: at most one partner in `U_a` and in `U_b`, with
bounded support of `d`, as agent L3's phase 1 stated it (issuecomment-7227273746). It follows from
N's one-union form (`no_uniform_duplicator_of_atMostOnePartner`): its hypothesis on `U_b` is
unused. -/
theorem no_uniform_duplicator_of_atMostOnePartner_both :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (A : Formula) (w w' v₁ v₂ : SequentVertex) (Δ : Placement) (d : RawConstellation signature)
      (ρ₁ ρ₂ : SiteRelocation),
      PlacedApart ((A, w) :: (A, w') :: Δ) → Located (placedSites ((A.dual, w') :: Δ)) d →
      (∃ M, d.SupportBelow M) →
      MovesPlacement ρ₁ [(A, w)] [(A, v₁)] → MovesPlacement ρ₂ [(A, w)] [(A, v₂)] →
      MLL.Apart (Below v₁) (Below v₂) →
      ∀ a b : RawConstellation signature,
        IsAdmissibleArrow [(A, w)] a → IsAdmissibleArrow [(A, w)] b →
        (compose a (wiring A w w') d).AtMostOnePartner selectStable →
        (compose b (wiring A w w') d).AtMostOnePartner selectStable →
        DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a → DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b →
          ErasedEquivalent a b := by
  intro hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd hdS hρ₁ hρ₂ hv a b ha hb honea _ hda hdb
  exact no_uniform_duplicator_of_atMostOnePartner hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd hdS hρ₁ hρ₂ hv
    a b ha hb honea hda hdb

end General

/-! ## Lists -/

section Lists

theorem getElem?_inj_of_nodup {α : Type} {l : List α} (h : l.Nodup) {k k' : Nat} {y : α}
    (hk : l[k]? = some y) (hk' : l[k']? = some y) : k = k' := by
  obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp hk'
  exact (List.Nodup.getElem_inj h).mp (e₁.trans e₂.symm)

/-- **A list of numbers is bounded.** -/
private theorem exists_lt_of_list : ∀ l : List Nat, ∃ M, ∀ n ∈ l, n < M
  | [] => ⟨0, fun _ h => by cases h⟩
  | a :: l => by
      obtain ⟨M, hM⟩ := exists_lt_of_list l
      refine ⟨a + 1 + M, fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · have := hM n hn
        omega

end Lists

/-! ## The partners in `U_x` -/

section Partners

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement} {d x : RawConstellation signature}

/-- **A ray of `d`** is plain, or a site ray at `A` at `w'` or at `Δ` with a plain payload. -/
theorem duplicator_ray (hd : Located (placedSites ((A.dual, w') :: Δ)) d) {m p : Nat}
    {y : Term signature} (hy : d.rayRef m p = some y) :
    PlainTerm y ∨ ∃ b ℓ t, (formulaSites A w' ℓ ∨ placedSites Δ ℓ) ∧ PlainTerm t ∧
      y = siteRay b ℓ t := by
  rcases hd m p y hy with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
  · rw [placedSites_cons, formulaSites_dual] at hℓ
    exact .inr ⟨b, ℓ, t, hℓ, ht, rfl⟩
  · exact .inl hp

variable (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
  (hd : Located (placedSites ((A.dual, w') :: Δ)) d) (hx : IsAdmissibleArrow [(A, w)] x)

include hap hd hx

/-- **A ray of `x` has only the wire at its leaf, on the side of `w`.** -/
theorem partner_of_member {i₀ p j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (composeMemberIndex i₀) p = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π k t, j = composeWiringIndex k ∧ q = 0 ∧ (A.leafRoutes)[k]? = some π ∧
      u = siteRay (!isNegativeRoute A π) (routeSite w π) t := by
  rw [rayRef_iA] at hu
  obtain ⟨π, -, k, t, rfl, rfl, -, rfl, rfl⟩ := member_partner hap hd hx hu hv h
  rw [rayRef_iK] at hv
  obtain ⟨π', -, hk, ⟨-, e⟩ | ⟨h0, -⟩⟩ := wiring_rayRef hv
  · rw [← leafAt_inj (siteRay_inj e).2.1] at hk
    exact ⟨π, k, t, rfl, rfl, hk, rfl⟩
  · cases h0

/-- **A wire on the side of `w` has only the members' rays at its leaf.** -/
theorem partner_of_wireLeft {k j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (composeWiringIndex k) 0 = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π, (A.leafRoutes)[k]? = some π ∧ ∃ j₀ t, j = composeMemberIndex j₀ ∧ PlainTerm t ∧
      v = siteRay (!isNegativeRoute A π) (routeSite w π) t := by
  obtain ⟨hww', hwΔ, -⟩ := sites_apart hap
  have hu' := hu
  rw [rayRef_iK] at hu'
  obtain ⟨π, hπ, hk, hw⟩ := wiring_rayRef hu'
  obtain ⟨-, rfl⟩ := hw.resolve_right fun ⟨h0, _⟩ => by cases h0
  refine ⟨π, hk, ?_⟩
  rcases index_cases j with ⟨j₀, rfl⟩ | ⟨k', rfl⟩ | ⟨m, rfl⟩
  · rw [rayRef_iA] at hv
    obtain ⟨π', -, k'', t, -, -, ht, rfl, e⟩ := member_partner hap hd hx hv hu h.symm
    have e' := leafAt_inj (siteRay_inj e).2.1
    subst e'
    exact ⟨j₀, t, rfl, ht, rfl⟩
  · rw [rayRef_iK] at hv
    obtain ⟨π', hπ', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨hb, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      rw [← leafAt_inj hℓ] at hb
      cases hn : isNegativeRoute A π <;> rw [hn] at hb <;> cases hb
    · obtain ⟨-, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      exact absurd (hℓ ▸ formulaSites_leafAt (w := w') hπ')
        (hww' _ (formulaSites_leafAt (w := w) hπ))
  · rw [rayRef_iD] at hv
    rcases duplicator_ray hd hv with hp | ⟨b, ℓ, t, hℓ, ht, rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) ht).mp h
      rcases hℓ with hℓ | hℓ
      · exact absurd hℓ (hww' _ (formulaSites_leafAt hπ))
      · exact absurd hℓ (hwΔ _ (formulaSites_leafAt hπ))

/-- **A wire on the side of `w'` has only the rays of `d` at its leaf.** -/
theorem partner_of_wireRight {k j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (composeWiringIndex k) 1 = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π, (A.leafRoutes)[k]? = some π ∧ ∃ m t, j = composeDuplicatorIndex m ∧
      v = siteRay (isNegativeRoute A π) (routeSite w' π) t := by
  obtain ⟨hww', -, -⟩ := sites_apart hap
  have hu' := hu
  rw [rayRef_iK] at hu'
  obtain ⟨π, hπ, hk, ⟨h0, -⟩ | ⟨-, rfl⟩⟩ := wiring_rayRef hu'
  · cases h0
  refine ⟨π, hk, ?_⟩
  rcases index_cases j with ⟨j₀, rfl⟩ | ⟨k', rfl⟩ | ⟨m, rfl⟩
  · rw [rayRef_iA] at hv
    obtain ⟨-, -, -, -, -, h0, -⟩ := member_partner hap hd hx hv hu h.symm
    cases h0
  · rw [rayRef_iK] at hv
    obtain ⟨π', hπ', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨-, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      exact absurd (hℓ ▸ formulaSites_leafAt (w := w') hπ)
        (hww' _ (formulaSites_leafAt (w := w) hπ'))
    · obtain ⟨hb, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      rw [← leafAt_inj hℓ] at hb
      cases hn : isNegativeRoute A π <;> rw [hn] at hb <;> cases hb
  · rw [rayRef_iD] at hv
    rcases duplicator_ray hd hv with hp | ⟨b, ℓ, t, -, ht, rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    · obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) ht).mp h
      refine ⟨m, t, rfl, ?_⟩
      have e : b = isNegativeRoute A π := by
        cases b <;> cases hn : isNegativeRoute A π <;> rw [hn] at hb <;> first | rfl | cases hb
      rw [e]

/-- **A ray of `d` has only the wire at its site**, which is a leaf of `A` at `w'`: two rays of `d`
at one site are one ray, and a ray is not linked to itself. -/
theorem partner_of_duplicator (h1 : AtMostOneSiteRay d) {m p j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (composeDuplicatorIndex m) p = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π, π ∈ A.leafRoutes ∧ ∃ k t, j = composeWiringIndex k ∧ q = 1 ∧ (A.leafRoutes)[k]? = some π ∧
      u = siteRay (isNegativeRoute A π) (routeSite w' π) t := by
  obtain ⟨hww', hwΔ, -⟩ := sites_apart hap
  have hu' := hu
  rw [rayRef_iD] at hu'
  rcases duplicator_ray hd hu' with hp | ⟨b, ℓ, t, hℓ, ht, rfl⟩
  · exact absurd h (not_dual_plain_left hp)
  rcases index_cases j with ⟨j₀, rfl⟩ | ⟨k, rfl⟩ | ⟨m', rfl⟩
  · rw [rayRef_iA] at hv
    obtain ⟨-, -, k, -, e, -⟩ := member_partner hap hd hx hv hu h.symm
    have e' : 2 * m + 1 = 2 * (2 * k + 1) := e
    omega
  · rw [rayRef_iK] at hv
    obtain ⟨π, hπ, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff ht (PlainTerm.var 0)).mp h
      rcases hℓ with hℓ | hℓ
      · exact absurd hℓ (hww' _ (formulaSites_leafAt hπ))
      · exact absurd hℓ (hwΔ _ (formulaSites_leafAt hπ))
    · obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff ht (PlainTerm.var 0)).mp h
      refine ⟨π, hπ, k, t, rfl, rfl, hk, ?_⟩
      rw [hb, Bool.not_not]
  · rw [rayRef_iD] at hv
    rcases duplicator_ray hd hv with hp | ⟨b', ℓ', t', -, ht', rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff ht ht').mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1 hu' hv)
      rw [hu'] at hv
      rw [← Option.some.inj hv] at h
      exact absurd h (not_dual_self _ _)

/-- **N's step 0**: with at most one site ray at each site in `d`, every ray of `U_x` has at most
one partner. -/
theorem atMostOnePartner_of_atMostOneSiteRay (h1 : AtMostOneSiteRay d) :
    (compose x (wiring A w w') d).AtMostOnePartner selectStable := by
  intro i j j' r s s' hs hs'
  have hu := r.rayRef_eq
  have hv := s.rayRef_eq
  have hv' := s'.rayRef_eq
  generalize r.index.val = p at hu
  generalize r.value = u at hu hs hs'
  generalize s.index.val = q at hv ⊢
  generalize s.value = v at hv hs
  generalize s'.index.val = q' at hv' ⊢
  generalize s'.value = v' at hv' hs'
  rcases index_cases i with ⟨i₀, rfl⟩ | ⟨k, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨π, k, t, rfl, rfl, hk, e⟩ := partner_of_member hap hd hx hu hv hs
    obtain ⟨π', k', t', rfl, rfl, hk', e'⟩ := partner_of_member hap hd hx hu hv' hs'
    rw [e] at e'
    have eπ := leafAt_inj (siteRay_inj e').2.1
    subst eπ
    exact ⟨by rw [getElem?_inj_of_nodup (Formula.leafRoutes_nodup A) hk hk'], rfl⟩
  · have hu₀ := hu
    rw [rayRef_iK] at hu₀
    obtain ⟨π, hπ, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hu₀
    · obtain ⟨π₁, hk₁, j₀, t, rfl, -, rfl⟩ := partner_of_wireLeft hap hd hx hu hv hs
      obtain ⟨π₂, hk₂, j₀', t', rfl, -, rfl⟩ := partner_of_wireLeft hap hd hx hu hv' hs'
      rw [hk] at hk₁ hk₂
      obtain rfl := Option.some.inj hk₁
      obtain rfl := Option.some.inj hk₂
      rw [rayRef_iA] at hv hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (member_ray_unique hx hπ hv hv')
      exact ⟨rfl, rfl⟩
    · obtain ⟨π₁, hk₁, m, t, rfl, rfl⟩ := partner_of_wireRight hap hd hx hu hv hs
      obtain ⟨π₂, hk₂, m', t', rfl, rfl⟩ := partner_of_wireRight hap hd hx hu hv' hs'
      rw [hk] at hk₁ hk₂
      obtain rfl := Option.some.inj hk₁
      obtain rfl := Option.some.inj hk₂
      rw [rayRef_iD] at hv hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1 hv hv')
      exact ⟨rfl, rfl⟩
  · obtain ⟨π, -, k, t, rfl, rfl, hk, e⟩ := partner_of_duplicator hap hd hx h1 hu hv hs
    obtain ⟨π', -, k', t', rfl, rfl, hk', e'⟩ := partner_of_duplicator hap hd hx h1 hu hv' hs'
    rw [e] at e'
    have eπ := leafAt_inj (siteRay_inj e').2.1
    subst eπ
    exact ⟨by rw [getElem?_inj_of_nodup (Formula.leafRoutes_nodup A) hk hk'], rfl⟩

/-- **N's step 1 bounds `d`**: with finitely many classes in `U_x`, a duplicator with at most one
site ray at each site has bounded support. -/
theorem supportBelow_of_finiteClasses (h1 : AtMostOneSiteRay d)
    (hfin : (compose x (wiring A w w') d).FiniteClasses selectStable) : ∃ M, d.SupportBelow M := by
  classical
  obtain ⟨L, hL⟩ := hfin
  -- a vertex of each class, and the star of `d` with a site ray at each leaf at `w'`
  have hvert : ∀ c : Cls (compose x (wiring A w w') d), ∃ o, c.HasVertexAt o := fun c =>
    ⟨_, presentedDiagramOver c.onRaw, c.onRaw_class, ⟨0, c.onRaw.connected.1⟩, rfl⟩
  let f : Cls (compose x (wiring A w w') d) → Nat := fun c => Classical.choose (hvert c)
  let g : List Branch → Nat := fun π =>
    if h : ∃ m p b t, d.rayRef m p = some (siteRay b (routeSite w' π) t) then Classical.choose h
    else 0
  obtain ⟨M, hM⟩ := exists_lt_of_list (L.map f ++ A.leafRoutes.map g)
  refine ⟨M, fun m hm => ?_⟩
  by_cases hlink : ∃ (r : IndexedRay (compose x (wiring A w w') d) (composeDuplicatorIndex m))
      (j : Nat) (s : IndexedRay (compose x (wiring A w w') d) j), Dual selectStable r.value s.value
  · -- a star with a partner: the star of `d` at a leaf at `w'`
    obtain ⟨r, j, s, hrs⟩ := hlink
    obtain ⟨π, hπ, -, t, -, -, -, e⟩ :=
      partner_of_duplicator hap hd hx h1 r.rayRef_eq s.rayRef_eq hrs
    have hr := r.rayRef_eq
    rw [rayRef_iD, e] at hr
    have hex : ∃ m p b t, d.rayRef m p = some (siteRay b (routeSite w' π) t) := ⟨m, _, _, t, hr⟩
    have hg : g π = Classical.choose hex := by simp only [g, hex, ↓reduceDIte]
    obtain ⟨p', b', t', hp'⟩ := Classical.choose_spec hex
    have hmg : g π = m := by
      rw [hg]
      exact (congrArg Prod.fst (h1 hr hp')).symm
    exact hM m (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨π, hπ, hmg⟩)))
  · -- a star with no partner: a class on its own
    let o : (compose x (wiring A w w') d).Occurrence :=
      ⟨composeDuplicatorIndex m, by rw [compose_iD]; exact hm⟩
    have hno : ∀ (r : IndexedRay (compose x (wiring A w w') d) o.val) {j : Nat}
        (s : IndexedRay (compose x (wiring A w w') d) j), ¬ Dual selectStable r.value s.value :=
      fun r {j} s hrs => hlink ⟨r, j, s, hrs⟩
    have hfo : f (singleClass o hno) = composeDuplicatorIndex m :=
      eq_of_singleClass_hasVertexAt o hno (Classical.choose_spec (hvert (singleClass o hno)))
    have := hM _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨singleClass o hno, hL _, hfo⟩)))
    have h' : 2 * m + 1 < M := this
    omega

end Partners

/-! ## Theorem N2 -/

/-- **Theorem N2, no uniform duplicator**, as agent N states it (issuecomment-7223562759): a
duplicator `d` with at most one site ray at each site (`AtMostOneSiteRay d`) duplicates separately
(`DuplicatesSeparately`) at most one admissible member of `⊢ A` at `w`, up to `~E`: any two that it
duplicates are `~E`. The addresses `(A, w)`, `(A, w')` and `Δ` are apart, `d` is located at the
sites of `A^⊥` at `w'` and of `Δ`, and the copies go to apart addresses `v₁` and `v₂`. -/
theorem no_uniform_duplicator :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (A : Formula) (w w' v₁ v₂ : SequentVertex) (Δ : Placement) (d : RawConstellation signature)
      (ρ₁ ρ₂ : SiteRelocation),
      PlacedApart ((A, w) :: (A, w') :: Δ) → Located (placedSites ((A.dual, w') :: Δ)) d →
      AtMostOneSiteRay d →
      MovesPlacement ρ₁ [(A, w)] [(A, v₁)] → MovesPlacement ρ₂ [(A, w)] [(A, v₂)] →
      MLL.Apart (Below v₁) (Below v₂) →
      ∀ a b : RawConstellation signature,
        IsAdmissibleArrow [(A, w)] a → IsAdmissibleArrow [(A, w)] b →
        DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a → DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b →
          ErasedEquivalent a b := by
  intro hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd h1 hρ₁ hρ₂ hv a b ha hb hda hdb
  have honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable :=
    atMostOnePartner_of_atMostOneSiteRay hap hd ha h1
  obtain ⟨M, hM⟩ := supportBelow_of_finiteClasses hap hd ha h1
    (finiteClasses_of_duplicatesSeparately hMGU ha hda)
  obtain ⟨N, hN⟩ := supportBelow_compose (w' := w') ha hM
  exact erasedEquivalent_of_duplicatesSeparately hMGU hap hd hρ₁ hρ₂ hv ha hb hN honea hda hdb

end TranscendentalSyntax.MLL.LocalisedStellar
