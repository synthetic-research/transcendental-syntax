import Experiments.LocalisedStellar.AdmissibleCotensor
import Experiments.LocalisedStellar.GNetConditions

/-!
# The localised stellar model: Theorem T in R00, no terminal object in R00's `C`

In the localised stellar model ((V0) in #58, C3), in its regime R00, for R00's category `C` of
commutative `⅋`-comonoids and comonoid morphisms (`CObj (admStar hMGU)` and `IsCMor`), with Fox's
`⅋` of the cotensor of `LocalisedStellar.AdmissibleCotensor` (`admCotensor`): the two projections
of `T ⅋ T` differ, for every object `T` (`admCotensor_proj_ne`), so that the full subcategory of `C`
on any class of objects closed under Fox's `⅋` has no terminal object (`admCotensor_noTerminal`), by
the abstract Theorem T (`Cotensor.no_terminal`, `LocalisedStellar.FoxTheorem`). Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with their exact
hypotheses. `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument of both, and never discharged.
- `admCotensor_proj_ne`, with the binders `(hMGU) (Tc : CObj (admStar hMGU))`:
  `(admCotensor hMGU).proj₁ Tc Tc ≠ (admCotensor hMGU).proj₂ Tc Tc`.
- `admCotensor_noTerminal`, with the binders `(hMGU) (O : CObj (admStar hMGU) → Prop)` and
  `(hO : ∀ X Y, O X → O Y → O ((admCotensor hMGU).parObj X Y))`:
  `¬ ∃ T₀, Cotensor.IsTerminalIn O T₀`.

**What they exclude, exactly.** `Cotensor.IsTerminalIn O T₀` is a terminal object of the full
subcategory of `C` on the class `O`: `O T₀`, and every object `Z` with `O Z` has exactly one
comonoid morphism `Z → T₀`. With `O` every object, it is a terminal object of `C`, so `C` has none.
The proof uses only uniqueness, at the one object `T₀ ⅋ T₀`, which is in `O` by `hO`: its two
projections are two comonoid morphisms `T₀ ⅋ T₀ → T₀` (Fox's P0 and P1), and they differ. Weakly
terminal objects, with a morphism from every object of the class but not a unique one, are not
excluded.

**Relative, and not a terminal completion.** These theorems are about the objects of `C`: no
object of `C` is terminal in `C`, or in the full subcategory on a class closed under Fox's `⅋`. They
say nothing about a formal completion with a terminal object, and exclude none. R00's term category,
for instance, has the stages `ObCPlus` (C⁺, `LocalisedStellar.TermCategory`), where the empty family
is a formal terminal object; it is not an object of `C`. Since `C` has no terminal object, K3,
which relates `C` to that term category (on the literals in `LocalisedStellar.UnaryComposites`,
E7, for one input in `LocalisedStellar.FamilyProducts`, E8, and for several inputs in
`LocalisedStellar.FamilyFunctor`, E9, with the explicit representative in
`LocalisedStellar.ExplicitRepresentative`, E10), is stated for nonempty families.

**The proof** (agent K's, by hand; agent L2's, in Lean). For an object `T` with carrier `A`, write
`∂` for the root cotensor over `(A ⅋ A)^⊥, A, A`, `π₁ = ε ∘_{T₂} ∂` and `π₂ = ε ∘_{T₁} ∂`.
- In `π₁`, the wires of the first copy of `A` are a bystander of the cut (the model's
  `wiredCut_bystander`, with `etaWires_bystander_facts`), so one of their stars joins a leaf of that
  copy of `A^⊥` to the output leaf (`etaWires_star`).
- In `π₂`, which composes `ε` with the root cotensor named with its two outputs exchanged
  (`named_swapCotensor`), the wires of the second copy are the bystander, and they already hold the
  output leaves; an admissible arrow has one ray at each leaf (the model's
  `placed_atMostOneRayPerSite`), so no star joins the output leaf to the first copy.
- Star partitions do not see `~ps` (`starPartition_plainSite`, through `starPartition_forgetSite`),
  so the two classes differ.

**The other declarations' hypotheses**, none of which takes `hMGU`:
- `starPartition_forgetSite`: a constellation `(Φ)` and signs `(s)`, nothing more;
- `starPartition_plainSite`: `h : PlainSiteEquivalent Φ Φ'`;
- `etaWires_star`: `he : e ∈ wires C v v'`;
- `named_swapCotensor`: a formula `(A)`, nothing more;
- `etaWires_bystander_facts`: `hvv' : v.1 ≠ v'.1`, `hu : u.1 ≠ v.1 ∧ u.1 ≠ v'.1` and
  `hx : x.1 ≠ v.1 ∧ x.1 ≠ v'.1`, for formulas `(C)` and `(D)`.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00, the repaired model: intrinsic polarity, the one-class
pole, the localised universe, admissibility, static saturation and the wired cut, under the
hypotheses H1–H4; not ES2022 as printed. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. The contract of Fox's theorem, Theorem T and the objects in R00, as agent PP's
package (§5) states it: `hMGU` is taken wherever a composite occurs, and never discharged; R00's `C`
is up to `~ps`; and `C` has no terminal object, so K3 is for nonempty families. Theorem T is the
elementary obstruction, two distinct arrows into a terminal object contradicting its uniqueness,
and it is not claimed as new; what is new is the inequality of the two projections in R00, agent
K's argument, in #58's research.

**What is not claimed.**
- That `C` has objects: `LocalisedStellar.ReusableComonoids` exhibits them (`noTerminal_C`), so
  that these theorems are not vacuous.
- That weakly terminal objects are excluded, or that a formal completion with a terminal object is
  (above).
- That interaction tests alone determine the arrows: the inequality uses admissibility, supplied
  from outside as the class of admissible arrows, so nothing here shows that the tests determine
  the reusable sector.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.

**The public surface.** All seven declarations are public, as the promotion's map keeps them: the
headlines, `admCotensor_proj_ne` and `admCotensor_noTerminal`, and the steps of the proof,
`starPartition_forgetSite`, `starPartition_plainSite`, `etaWires_star`, `named_swapCotensor` and
`etaWires_bystander_facts`.

**Axioms** (`#print axioms`): `propext`, `Classical.choice` and `Quot.sound`, but `propext` and
`Quot.sound` only for `etaWires_star`; the same as on the research branch for all seven.

**The records** (#58). Theorem T is agent K's, by hand (issuecomment-7224838632). Agent L2 proved
it in Lean, abstractly and in R00 (`proj_ne_R00` and `noTerminal_R00`; issuecomment-7228052142),
and made it non-vacuous with R00's objects (issuecomment-7228641003) [Lean research, branch
`research/c3-r00-products`]. Review 32 (issuecomment-7235747978) decided to promote the R00 results;
agent PP's package (issuecomment-7236523004, PR E6, its contract in §5), review 33
(issuecomment-7236752909) and PP's addendum (issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The probe `Probe/R00NoTerminal.lean` of branch
`research/c3-r00-products` at 408998d (blob 15034c7, unchanged since its one commit, 06e3643): its
declarations but one, with their statements and proofs unchanged but for the names and two
deprecated lemmas. The probe's namespace `…LocalisedStellar.ProbeR00` is the model's;
`proj_ne_R00` and `noTerminal_R00` are `admCotensor_proj_ne` and `admCotensor_noTerminal`; and
Lean's deprecated `if_pos` and `if_neg` are `ite_eq_left` and `ite_eq_right` (the build with
`--wfail` fails on a deprecation). The probe's `pairEnds_getElem?` (which the promotion's map names
`pairEnds_getElem?_of_getElem?`) is not ported: the main library's `getElem?_pairEnds`
(`TranscendentalSyntax.LocatedCutElimination`) states it, with the same type (type hash
3558262081), its `e` explicit where the probe's is implicit, and `etaWires_star` uses it. The module
header is new. Docstrings are made exact, with no change to any statement:
`starPartition_plainSite`'s names `~ps`; `etaWires_bystander_facts`'s says what it proves, of one
constellation of wires;
`admCotensor_proj_ne`'s and `admCotensor_noTerminal`'s cite agent K without his report's section,
and the latter says what it excludes. Lines longer than 100 characters are broken, with no other
change.

**Imports.** The module imports two modules:
- `LocalisedStellar.AdmissibleCotensor`, which owns `admStar` and `admCotensor`. Every module that
  owns a declaration the proofs use is in its closure but two: in the model,
  `LocalisedStellar.FoxTheorem` (`Cotensor.no_terminal`, `Cotensor.proj₁`, `Cotensor.proj₂`),
  `KernelStarPolycategory` (`rootCotensor_isCotensor`), `ArrowStarPolycategory`, `ArrowTensor`,
  `CutNamings`, `WiredCut` (`wiredCut_bystander`), `StarPartitions`, `PlainSiteEquivalence`,
  `Admissibility`, `ExternalCoverage`, `CanonicalIdentity`, `FrozenWires` and `Core`; in the main
  library, `LocatedCutElimination` (`getElem?_pairEnds`), `DerivationTransport` (`pairEnds`) and the
  placements, sites and constellations below them.
- `LocalisedStellar.GNetConditions`, for one generic lemma, `starPartition_presentationEquivalent`
  (star partitions do not change under presentation equivalence), as the probe imported it. The
  lemma is generic, but its host is G-net theory: the import adds 42 modules to this module's
  closure (among them `GNets`, `GNetCells`, `GCellDerivations`, `SwitchingWitnesses`, the model's
  cut derivations and definable arrows, and the main library's cell nets and switching tests), and
  none to the package's, since `LocalisedStellar.ReusableComonoids` reaches `GNetConditions` through
  D4 (`LocalisedStellar.ReusableUniqueness`) in any case. In its closure is the other owner,
  `LocalisedStellar.MemberCount` (`placed_atMostOneRayPerSite`). Moving the lemma, with
  `presentationEquiv_refMap`, `LocalisedStellar.GNetCells`' `rayRef_starAt_iff` and the main
  library's `rayRef_starAt`, to a generic owner is a consolidation item, outside this PR.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Star partitions up to the sites of plain rays -/

section Partitions

variable {Φ Φ' : RawConstellation signature}

/-- **Forgetting the sites of plain rays keeps the star partition**: site rays are not plain, so
they are untouched. -/
theorem starPartition_forgetSite (Φ : RawConstellation signature) (s : StableSite → Bool) :
    starPartition (Φ.mapRays forgetSite) s = starPartition Φ s := by
  have key : ∀ k ℓ, HoldsSite (Φ.mapRays forgetSite) s k ℓ ↔ HoldsSite Φ s k ℓ := by
    intro k ℓ
    constructor
    · rintro ⟨p, t, h⟩
      rw [RawConstellation.rayRef_mapRays] at h
      cases hx : Φ.rayRef k p with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        have hx' : forgetSite x = siteRay (s ℓ) ℓ t := Option.some.inj h
        by_cases hp : PlainTerm x
        · exact absurd (hx' ▸ plainTerm_forgetSite_iff.mpr hp) siteRay_not_plain
        · rw [forgetSite_of_not_plain hp] at hx'
          exact ⟨p, t, hx' ▸ hx⟩
    · rintro ⟨p, t, h⟩
      refine ⟨p, t, ?_⟩
      rw [RawConstellation.rayRef_mapRays, h, Option.map_some,
        forgetSite_of_not_plain siteRay_not_plain]
  funext x y
  exact propext ⟨fun ⟨k, a, b⟩ => ⟨k, (key k x).mp a, (key k y).mp b⟩,
    fun ⟨k, a, b⟩ => ⟨k, (key k x).mpr a, (key k y).mpr b⟩⟩

/-- **`~ps` keeps the star partition**: star partitions do not see the sites of plain rays. -/
theorem starPartition_plainSite (h : PlainSiteEquivalent Φ Φ') (s : StableSite → Bool) :
    starPartition Φ s = starPartition Φ' s := by
  rw [← starPartition_forgetSite Φ s, ← starPartition_forgetSite Φ' s]
  exact (starPartition_presentationEquivalent h s).symm

end Partitions

/-! ## A wire star holds both its ends -/

section Wires

/-- **The star of a wire holds both its ends**: `+` at the first, `−` at the second. -/
theorem etaWires_star (C : Formula) (v v' : SequentVertex) {e : SequentVertex × SequentVertex}
    (he : e ∈ wires C v v') :
    ∃ i, (etaWires C v v').rayRef i 0 = some (siteRay true (.address e.1) X) ∧
      (etaWires C v v').rayRef i 1 = some (siteRay false (.address e.2) X) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have h := getElem?_pairEnds ((wires C v v').map oneLinkPair) i (oneLinkPair e)
    (by rw [List.getElem?_map, hi]; rfl)
  refine ⟨i, ?_, ?_⟩
  · rw [etaWires_eq_ofPairs, rayRef_ofPairs]
    simp only [show (0 : Nat) < 2 from by omega, ↓reduceIte, Nat.add_zero]
    rw [h.1]
    rfl
  · rw [etaWires_eq_ofPairs, rayRef_ofPairs]
    simp only [show (1 : Nat) < 2 from by omega, ↓reduceIte]
    rw [h.2]
    rfl

end Wires

/-! ## The two projections differ -/

section Projections

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The root cotensor named with its two outputs exchanged**, as in the composite of `π₂`. -/
theorem named_swapCotensor (A : Formula) :
    named [((Formula.par A A).dual, 0), (A, 2), (A, 1)]
        (tensorArrow A.dual A.dual (1, []) (2, []) (0, [])) =
      tensorArrow A.dual A.dual (2, []) (1, []) (0, []) := by
  have hρ := named_moves (Q := [((Formula.par A A).dual, 0), (A, 2), (A, 1)])
    (by simp only [List.map_cons, List.map_nil]; decide)
  unfold named
  generalize moveRel _ _ = ρ at hρ ⊢
  simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, rootsAt] at hρ
  cases hρ with
  | cons _ h₀ t =>
    cases t with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t =>
        unfold tensorArrow
        rw [SiteRelocation.relocate_disjointUnion, relocate_etaWires _ h₁ (h₀.child .left),
          relocate_etaWires _ h₂ (h₀.child .right)]

/-- **The wires `etaWires C v v'`, as a bystander of a cut at `u` and `x`**: for `v` and `v'` at
distinct roots, and `u` and `x` at roots distinct from both, the sites of `D` at `u` and at `x` are
apart from those of `C` at `v` and `C^⊥` at `v'`, and the wires are located at the latter. -/
theorem etaWires_bystander_facts (C : Formula) {v v' u x : SequentVertex}
    (hvv' : v.1 ≠ v'.1) (hu : u.1 ≠ v.1 ∧ u.1 ≠ v'.1) (hx : x.1 ≠ v.1 ∧ x.1 ≠ v'.1)
    (D : Formula) :
    Apart (formulaSites D u) (placedSites [(C, v), (C.dual, v')]) ∧
      Apart (formulaSites D x) (placedSites [(C, v), (C.dual, v')]) ∧
      Located (placedSites [(C, v), (C.dual, v')]) (etaWires C v v') := by
  refine ⟨formulaSites_apart_placed fun d hd => ?_, formulaSites_apart_placed fun d hd => ?_,
    (placed_etaWires C (apart_of_index hvv')).1.2⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index hu.1
    · rcases List.mem_singleton.mp hd with rfl
      exact apart_of_index hu.2
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index hx.1
    · rcases List.mem_singleton.mp hd with rfl
      exact apart_of_index hx.2

/-- **The two projections of `T ⅋ T` differ in R00**, for every object `T` of `C` (agent K): in
`π₁` a star joins a leaf of the first copy of `T^⊥` to the output leaf, in `π₂` none does. -/
theorem admCotensor_proj_ne (Tc : CObj (admStar hMGU)) :
    (admCotensor hMGU).proj₁ Tc Tc ≠ (admCotensor hMGU).proj₂ Tc Tc := by
  intro e
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨ε₀, hε₀⟩, hX⟩ := Quotient.exists_rep Tc.ε
  have hg : IsAdmissibleArrow (rootPlacement [(Formula.par Tc.carrier Tc.carrier).dual, Tc.carrier,
      Tc.carrier] 0) (tensorArrow Tc.carrier.dual Tc.carrier.dual (1, []) (2, []) (0, [])) :=
    (rootCotensor_isCotensor hMGU Tc.carrier Tc.carrier).over
  unfold Cotensor.proj₁ Cotensor.proj₂ at e
  rw [← hX] at e
  have e₁ := ((homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) Tc.carrier (Ψ₁ := [])
    (Ψ₂ := []) (Δ₁ := [(Formula.par Tc.carrier Tc.carrier).dual, Tc.carrier]) (Δ₂ := []) hε₀
    hg).symm.trans e).trans (homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) Tc.carrier
      (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [(Formula.par Tc.carrier Tc.carrier).dual])
      (Δ₂ := [Tc.carrier]) hε₀ hg)
  have hR₂ := repComp_mem hMGU K (Ψ₁ := []) (Ψ₂ := [])
    (Δ₁ := [(Formula.par Tc.carrier Tc.carrier).dual]) (Δ₂ := [Tc.carrier]) hε₀ hg
  have hsame := (K.laws.cls_eq_iff _ _).mp e₁
  -- the generic names
  clear e e₁ hX
  generalize Tc.carrier = A at *
  -- a leaf of `A`
  obtain ⟨ℓ₀, hℓ₀⟩ := SitePartition.formulaSites_nonempty A (1, [])
  obtain ⟨π₀, hπ₀, -⟩ := (formulaSites_iff_route A (1, [])).mp hℓ₀
  -- the composites, unfolded: the names of `∂`, and its two halves
  have hL₁ : leftNames A [] [] [(Formula.par A A).dual, A] [] =
      [(Formula.par A A).dual, A, A].zipIdx := rfl
  have hL₂ : leftNames A [] [] [(Formula.par A A).dual] [A] =
      [((Formula.par A A).dual, 0), (A, 2), (A, 1)] := rfl
  simp only [repComp_eq] at hsame hR₂
  rw [hL₁, named_zipIdx (ClosedClass.isArrow hMGU K hg) rfl, hL₂, named_swapCotensor] at hsame
  rw [hL₂, named_swapCotensor] at hR₂
  unfold tensorArrow at hsame hR₂
  rw [Formula.dual_dual] at hsame hR₂
  generalize named (rightNames A [] [] [(Formula.par A A).dual, A] []) ε₀ = ε₁ at hsame
  generalize named (rightNames A [] [] [(Formula.par A A).dual] [A]) ε₀ = ε₂ at hsame hR₂
  replace hsame : PlainSiteEquivalent
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (1, []) (child (0, []) .left)).disjointUnion
          (etaWires A (2, []) (child (0, []) .right))) ε₁)
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (2, []) (child (0, []) .left)).disjointUnion
          (etaWires A (1, []) (child (0, []) .right))) ε₂) := hsame
  replace hR₂ : IsAdmissibleArrow (rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0)
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (2, []) (child (0, []) .left)).disjointUnion
          (etaWires A (1, []) (child (0, []) .right))) ε₂) := hR₂
  obtain ⟨u₁, x₁, f₁⟩ := etaWires_bystander_facts A (v := (1, [])) (v' := child (0, []) .left)
    (u := (2, [])) (x := (3, [])) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ A
  obtain ⟨u₂, x₂, f₂⟩ := etaWires_bystander_facts A (v := (1, [])) (v' := child (0, []) .right)
    (u := (2, [])) (x := (3, [])) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ A
  have b₁ := wiredCut_bystander hMGU u₁ x₁ f₁ (f := etaWires A (2, []) (child (0, []) .right))
    (h := ε₁)
  have b₂ := wiredCut_bystander hMGU u₂ x₂ f₂ (f := etaWires A (2, []) (child (0, []) .left))
    (h := ε₂)
  have c₁ : PlainSiteEquivalent
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (1, []) (child (0, []) .left)).disjointUnion
          (etaWires A (2, []) (child (0, []) .right))) ε₁)
      ((wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .right))
          ε₁).disjointUnion
        (etaWires A (1, []) (child (0, []) .left))) :=
    (PlainSiteEquivalent.wiredCut hMGU
      (PlainSiteEquivalent.of_equivalent ⟨RawConstellation.disjointUnion_comm _ _⟩)
      (PlainSiteEquivalent.refl _)).trans (PlainSiteEquivalent.of_equivalent b₁)
  -- the wire of the leaf `π₀`, in the first copy
  let ℓ₁ : StableSite := .address (((1, []) : SequentVertex).1, ((1, []) : SequentVertex).2 ++ π₀)
  let ℓ₂ : StableSite := .address ((child (0, []) .left).1, (child (0, []) .left).2 ++ π₀)
  have h₁₂ : ℓ₁ ≠ ℓ₂ := fun h =>
    absurd (congrArg Prod.fst (StableSite.address.inj h)) (by simp [child])
  let s : StableSite → Bool := fun ℓ =>
    @ite _ (ℓ = ℓ₁) (Classical.propDecidable _) (!isNegativeRoute A π₀) (isNegativeRoute A π₀)
  have hs₁ : s ℓ₁ = !isNegativeRoute A π₀ := ite_eq_left rfl
  have hs₂ : s ℓ₂ = isNegativeRoute A π₀ := ite_eq_right (Ne.symm h₁₂)
  have hjoin : starPartition (etaWires A (1, []) (child (0, []) .left)) s ℓ₁ ℓ₂ := by
    have he := (mem_wires_iff_route A (1, []) (child (0, []) .left)).mpr ⟨π₀, hπ₀, rfl⟩
    obtain ⟨i, hi₀, hi₁⟩ := etaWires_star A _ _ he
    cases hneg : isNegativeRoute A π₀
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hi₀ hi₁
      exact ⟨i, ⟨0, X, by rw [hs₁, hneg]; exact hi₀⟩, ⟨1, X, by rw [hs₂, hneg]; exact hi₁⟩⟩
    · simp only [hneg, ↓reduceIte] at hi₀ hi₁
      exact ⟨i, ⟨1, X, by rw [hs₁, hneg]; exact hi₁⟩, ⟨0, X, by rw [hs₂, hneg]; exact hi₀⟩⟩
  -- so in the second projection too
  have hjoin₂ : starPartition
      ((wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .left)) ε₂).disjointUnion
        (etaWires A (1, []) (child (0, []) .right))) s ℓ₁ ℓ₂ := by
    rw [← starPartition_plainSite (PlainSiteEquivalent.of_equivalent b₂), ← starPartition_plainSite
      (c₁.symm.trans hsame), starPartition_disjointUnion]
    exact .inr hjoin
  rw [starPartition_disjointUnion] at hjoin₂
  -- the wires of the second copy hold no site of the first
  rcases hjoin₂ with ⟨k, hk₁, -⟩ | ⟨k, -, hk₂⟩
  · -- a star of the cut holds the output leaf, and so does a wire: two rays of one sign at one site
    obtain ⟨e₂⟩ := b₂
    have hZ := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent ⟨e₂⟩)).mp hR₂
    have hap := hZ.arrow.apart
    have hu := placed_atMostOneRayPerSite hap hZ.arrow.mem
    have hmem : (A, ((1, []) : SequentVertex)) ∈
        rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0 := by
      simp [rootPlacement]
    have hsite : formulaSites A (1, []) ℓ₁ := (formulaSites_iff_route A (1, [])).mpr ⟨π₀, hπ₀, rfl⟩
    have hsign := placedSign_eq_leafSign hap hmem hsite
    have hadm := admissibleAt_iff_leafSign.mp (hZ.admissible _ hmem) ℓ₁ hsite
    obtain ⟨p, t, hp⟩ := hk₁
    have hwire :
        HasSiteRay (etaWires A (1, []) (child (0, []) .right)) (!isNegativeRoute A π₀) ℓ₁ :=
      hasSiteRay_etaWires.mpr ⟨π₀, hπ₀, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨k', p', t', hp'⟩ := hwire
    have hZk : (RawConstellation.disjointUnion
        (wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .left)) ε₂)
        (etaWires A (1, []) (child (0, []) .right))).rayRef (2 * k) p =
          some (siteRay (s ℓ₁) ℓ₁ t) := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
      exact hp
    have hZk' : (RawConstellation.disjointUnion
        (wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .left)) ε₂)
        (etaWires A (1, []) (child (0, []) .right))).rayRef (2 * k' + 1) p' =
          some (siteRay (!isNegativeRoute A π₀) ℓ₁ t') := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (2 * k' + 1) % 2 = 1 by omega, show (2 * k' + 1) / 2 = k' by omega]
      exact hp'
    have hl₁ :
        s ℓ₁ = placedSign (rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0) ℓ₁ := by
      rw [hsign]
      exact (hadm _).mp ⟨2 * k, p, t, hZk⟩
    have hl₂ : (!isNegativeRoute A π₀) =
        placedSign (rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0) ℓ₁ := by
      rw [hsign]
      exact (hadm _).mp ⟨2 * k' + 1, p', t', hZk'⟩
    rw [hl₁] at hZk
    rw [hl₂] at hZk'
    have := hu.eq hZk hZk'
    simp only [Prod.mk.injEq] at this
    omega
  · -- the wires of the second copy are at the output and at the second copy's leaves
    obtain ⟨p, t, hp⟩ := hk₂
    obtain ⟨π, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := hasSiteRay_etaWires.mp ⟨k, p, t, hp⟩
    · exact absurd (congrArg Prod.fst (StableSite.address.inj h)) (by simp [child])
    · have hh := congrArg List.head? (congrArg Prod.snd (StableSite.address.inj h))
      simp [child] at hh

/-- **Theorem T in R00** (agent K): for every class `O` of objects of R00's category `C` of
commutative `⅋`-comonoids and comonoid morphisms, closed under Fox's `⅋` (`hO`), the full
subcategory of `C` on `O` has no terminal object; with `O` every object, `C` has none. It is about
the objects of `C`, not about a formal completion with a terminal object, and it does not exclude
weakly terminal objects. -/
theorem admCotensor_noTerminal (O : CObj (admStar hMGU) → Prop)
    (hO : ∀ X Y, O X → O Y → O ((admCotensor hMGU).parObj X Y)) :
    ¬ ∃ T₀, Cotensor.IsTerminalIn O T₀ :=
  (admCotensor hMGU).no_terminal O hO fun X _ => admCotensor_proj_ne hMGU X

end Projections

end TranscendentalSyntax.MLL.LocalisedStellar
