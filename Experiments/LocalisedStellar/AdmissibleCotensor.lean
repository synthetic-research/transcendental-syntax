import Experiments.LocalisedStellar.ComonoidCategoryData
import Experiments.LocalisedStellar.KernelStarPolycategory

/-!
# The localised stellar model: R00's admissible arrows as a `StarPoly`, with a cotensor

In the localised stellar model ((V0) in #58, C3), in its regime R00: the admissible arrows up to
`~ps` as a right-sided `∗`-polycategory with units, bundled for the abstract interface of
`LocalisedStellar.ComonoidCategory` (`admStar`); a cotensor for them at the level of classes
(`admCotensor`), in the sense of `LocalisedStellar.FoxTheorem`; and Fox's theorem in R00's category
`C` of commutative `⅋`-comonoids and comonoid morphisms, as that module states it
(`admCotensor_fox`) and as a product of `LocalisedStellar.ComonoidCategoryData`'s adapter
(`admCotensor_fox_isProd`). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with their exact
hypotheses. `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)` is the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
which every composite needs; it is never discharged.
- `admStar hMGU : StarPoly Formula`, R00's admissible `∗`-polycategory: the duality
  `Formula.dual`; the hom-sets `Hom hMGU (isAdmissibleArrow_closed hMGU) Γ`, the classes of the
  admissible arrows over the root placement of `Γ` up to `PlainSiteEquivalent` (`~ps`); Shulman's
  action, composition and identities (`homAct`, `homComp`, `homIdent … etaWires_roots_admissible`);
  and their laws, `admissibleArrows_rightStarUnits hMGU` (`LocalisedStellar.ArrowStarPolycategory`).
- `admCotensor hMGU : Cotensor (admStar hMGU)`, with `par := Formula.par` and
  `cot := cotensorClass hMGU` (`LocalisedStellar.KernelStarPolycategory`), the class of the root
  cotensor `tensorArrow C^⊥ D^⊥` at the roots `1`, `2` and `0`; its bijections are `cotensor_inj`
  and `cotensor_surj`, for every `Λ`.
- `admCotensor_fox`, with the binders `(hMGU) (X Y : CObj (admStar hMGU))`: Fox's theorem in R00's
  `C`, `(admCotensor hMGU).fox X Y`. The projections from `parObj X Y` are comonoid morphisms, and
  for every object `Γ` and comonoid morphisms `f : Γ → X` and `g : Γ → Y` the pairing is one, its
  projections are `f` and `g`, and it is the only comonoid morphism with these projections.
- `admCotensor_fox_isProd`, with the same binders: the same product, as `IsProd (fun _ => True)` in
  `comonoidCategory (admStar hMGU)`, R00's `C` as `CategoryData`. It is `Cotensor.fox_isProd` at
  R00's cotensor: `Cotensor.fox` stays the one product proof.

**Two readings of Shulman's cotensor, and how they meet here.**
- `CyclicOperadLaws.IsCotensor` (`LocalisedStellar.CyclicOperadLaws`; Shulman's Definition 2.9,
  read entries-only) is a property of one representative arrow `t` over named entries `(C ⅋ D)^⊥` at
  `p`, `C` at `a` and `D` at `b`: composing `t` at `p` with the arrows over `C ⅋ D` at `v` and `Λ`
  is, up to `~ps`, injective and onto the arrows over `C`, `D` and `Λ`, for every `v` and `Λ` with
  the entries apart. `tensorArrow_isCotensor` (`LocalisedStellar.ArrowTensor`) proves it of
  `tensorArrow C^⊥ D^⊥ a b p`, at any apart addresses; `rootCotensor_isCotensor` is its case at the
  roots.
- `Cotensor` (`LocalisedStellar.FoxTheorem`, E5; Definition 2.9 read on `P(; Λ, −)`) is a choice of
  an object `par A B` and a class `cot A B ∈ P(; (A ⅋ B)^⊥, A, B)` for every `A` and `B`, such that
  composing with `cot A B` at the last entry, from `P(; Λ, A ⅋ B)` to `P(; Λ, A, B)`, is a bijection
  for every `Λ`, separately: on classes, with the cotensor entry last, and with no naturality in
  `Λ`.
- Here the first gives the second, for R00's admissible arrows, in this direction only. For an
  arrow `f` over `Λ, C ⅋ D`, Shulman's composite of `cotensorClass hMGU C D` with its class is the
  class of the composite on representatives (the model's `homComp_cls`), and that composite is, up
  to `~ps`, the wired cut, at the composite's addresses, of `tensorArrow` there with `f` named
  (`repComp_cotensor`, through `named_rootCotensor` and the model's `comp_comm`). At those addresses
  the entries are apart (`cotensor_apart`), so `tensorArrow_isCotensor`'s injectivity and
  surjectivity apply; and a relocation undoes the naming (`exists_unname`, `unname`). This gives
  `cotensor_inj` and `cotensor_surj`, hence `admCotensor`. Nothing here derives `IsCotensor` from
  `Cotensor`, or identifies the two notions in general.

**The abstract interfaces, in R00.** `admStar hMGU` is a `StarPoly` whose hom-sets are classes, so
E5's notions are read on classes: `IsComonoid (admStar hMGU)`, `PresDelta`, `PresEps` and `IsCMor`
are equations of classes, that is `~ps` of representatives; `CObj (admStar hMGU)` are the objects
of R00's `C`; and `comonoidCategory (admStar hMGU)` is R00's `C` itself, as `CategoryData`, the one
canonical adapter. Its arrows preserve both the copy and the discard of their objects: `IsCMor` is
(M1), `PresDelta`, and (M2), `PresEps`. Which objects `C` has, and how E3's comonoids on
representatives (`CommParComonoid`, up to `~ps`) are objects of it, is
`LocalisedStellar.ReusableComonoids`.

**The other declarations' hypotheses.** `hMGU` is the first argument of each declaration that
takes it: explicit in the four headlines, and implicit, inferred from the other arguments, in
`repComp_cotensor`, `cotensor_inj` and `cotensor_surj`, as on the research branch.
`named_rootCotensor`, `cotensor_apart`, `exists_unname` and `unname` compose nothing and take no
`hMGU`. Beyond the formulas and lists named:
- `repComp_cotensor`: `hf : IsAdmissibleArrow (rootPlacement (Λ ++ [C ⅋ D]) 0) f`;
- `cotensor_inj`: `e`, the equality of the two composites with `cotensorClass hMGU C D`;
- `exists_unname`: `hQ : Q.map Prod.fst = Γ` and `hn : (Q.map Prod.snd).Nodup`; `unname`: the
  same, with `hρ : MovesPlacement ρ (rootsAt Q) (rootsAt Γ.zipIdx)` and
  `hf : IsArrow (rootsAt Γ.zipIdx) f`;
- `cotensor_surj`, `named_rootCotensor` and `cotensor_apart`: nothing more.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00, the repaired model: intrinsic polarity, the one-class
pole, the localised universe, admissibility, static saturation and the wired cut, under the
hypotheses H1–H4; not ES2022 as printed. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. The contract of Fox's theorem, Theorem T and the objects in R00, as agent PP's
package (§5) states it: `hMGU` is taken wherever a composite occurs, and never discharged; R00's `C`
is up to `~ps`, since its hom-sets are classes up to `~ps`. Shulman's Definition 7.2 is read as in
`LocalisedStellar.StarPolycategoryLaws`, and his Definition 2.9 as above. Fox's theorem is classical
(T. Fox, 1976, for symmetric monoidal categories); what is new is its reading in R00, in #58's
research, and no priority is claimed.

**What is not claimed.**
- That R00's `C` has objects: `LocalisedStellar.ReusableComonoids` exhibits them (`cobj_nonempty`);
  without them, `admCotensor_fox` would hold vacuously.
- Naturality of copying for arbitrary arrows. The comonoid laws hold for the objects of `C`; (M1),
  that copying commutes with an arrow, is asked of the comonoid morphisms only, and holds for them
  by definition. Nothing here says that `δ` commutes with an admissible arrow that is not a
  comonoid morphism.
- A product among all admissible unary arrows: Fox's universal property holds in `C`, among the
  arrows that preserve copy and discard, not among all admissible arrows.
- A terminal object, a unit of `⅋`, that the cotensor is unique up to isomorphism, or that its
  bijections are natural in `Λ`.
- An exponential modality, or dependent comprehension: nothing here states or suggests either.
- That interaction tests alone determine these arrows: admissibility is supplied from outside, as
  the class of admissible arrows (`isAdmissibleArrow_closed`), so nothing here shows that the tests
  determine the reusable sector.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.

**The public surface.** All 11 declarations are public, as the promotion's map keeps them: the four
headlines, `admStar`, `admCotensor`, `admCotensor_fox` and `admCotensor_fox_isProd` (new); the
cotensor's bijections, `cotensor_inj` and `cotensor_surj`; and their steps, `named_rootCotensor`,
`cotensor_apart`, `exists_unname`, `unname` and `repComp_cotensor`. The only private item is the
proofs' local tactic `idx_nodup`.

**Axioms** (`#print axioms`): `propext`, `Classical.choice` and `Quot.sound` for all 11, the same as
on the research branch for the 10 that come from it.

**The records** (#58). Agent K's results by hand: issuecomment-7224838632 (the category `C`, Fox's
theorem and Theorem T). Agent L2 proved Fox's theorem in Lean abstractly and instantiated it in R00,
with `admStar`, `admCotensor` from `tensorArrow_isCotensor`, and `fox_R00` (issuecomment-7228052142,
[Lean research, branch `research/c3-r00-products`]). Review 32 (issuecomment-7235747978) decided to
promote the R00 results; agent PP's package (issuecomment-7236523004, PR E6, its contract in §5),
review 33 (issuecomment-7236752909) and PP's addendum (issuecomment-7237456343) set their names and
contracts.

**Changes from the research proofs.** The probe `Probe/R00FoxModel.lean` of branch
`research/c3-r00-products` at 408998d (blob a290bf0, unchanged since its one commit, 14b68f4): its
10 declarations, with their statements and proofs unchanged but for the names. The probe's namespace
`…LocalisedStellar.ProbeR00` is the model's, and `fox_R00` is `admCotensor_fox`. The local tactic
`idx_nodup` is a copy of the model's (local in `LocalisedStellar.ArrowStarPolycategory` and
`LocalisedStellar.KernelStarPolycategory`). `admCotensor_fox_isProd` is new. The module header is
new. Docstrings are made exact, with no change to any statement: the probe's "main's"
`admissibleArrows_rightStarUnits`, `cotensorClass` and `idx_nodup` are the model's;
`repComp_cotensor`'s says that it is about representatives; `cotensor_apart`'s names the addresses;
`admCotensor`'s says what a `Cotensor` asks; and `admCotensor_fox`'s cites agent K without his
report's section. Lines longer than 100 characters are broken, with no other change.

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports:
- `LocalisedStellar.ComonoidCategoryData`, which owns `comonoidCategory` and `Cotensor.fox_isProd`;
  in its closure are `LocalisedStellar.FoxTheorem` (`Cotensor`, `Cotensor.fox`) and
  `LocalisedStellar.ComonoidCategory` (`StarPoly`, `CObj`, `IsCMor`);
- `LocalisedStellar.KernelStarPolycategory`, which owns `cotensorClass` and
  `rootCotensor_isCotensor`.

Every other module that owns a declaration the proofs use is in their closure: in the model,
`ArrowStarPolycategory` (`Hom`, `homAct`, `homComp`, `homIdent`, `homComp_cls`, `repComp`, `named`,
`admissibleArrows_rightStarUnits`), `ArrowTensor` (`tensorArrow`, `tensorArrow_isCotensor`),
`CutNamings`, `ArrowOperad`, `CyclicOperadLaws`, `PlacementRelocation`, `PlainSiteEquivalence`,
`WiredCut`, `CanonicalIdentity`, `CutArrows` and `Core`; in the main library, the placements,
relocations, sites and constellations below them. The probe imported `Probe/R00Fox.lean`, whose
declarations are in `LocalisedStellar.ComonoidCategory` and `LocalisedStellar.FoxTheorem`, and
`LocalisedStellar.KernelStarPolycategory`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **R00's admissible `∗`-polycategory** (the model's `admissibleArrows_rightStarUnits`), bundled:
the admissible arrows over root placements, up to `PlainSiteEquivalent`, with Shulman's action,
composition and identities. -/
noncomputable def admStar : StarPoly Formula where
  dual := Formula.dual
  Hom := Hom hMGU (isAdmissibleArrow_closed hMGU)
  act := homAct hMGU (isAdmissibleArrow_closed hMGU)
  comp := homComp hMGU (isAdmissibleArrow_closed hMGU)
  ident := homIdent hMGU (isAdmissibleArrow_closed hMGU) etaWires_roots_admissible
  laws := admissibleArrows_rightStarUnits hMGU

/-- **The root cotensor, named as the second operand of a composite along `C ⅋ D`**, is the
cotensor's arrow at the composite's addresses. -/
theorem named_rootCotensor (C D : Formula) (Λ : List Formula) :
    named (rightNames (.par C D) [] [C, D] Λ [])
        (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) =
      tensorArrow C.dual D.dual (Λ.length, [])
        (Λ.length + 1, []) (cutIdx Λ [] [] [C, D] + 1, []) := by
  have hρ := named_moves (Q := rightNames (.par C D) [] [C, D] Λ [])
    (rightNames_nodup (.par C D) [] [C, D] Λ [])
  unfold named
  generalize moveRel _ _ = ρ at hρ ⊢
  simp only [rightNames, List.zipIdx_nil, List.nil_append, List.zipIdx_cons, List.map_cons,
    List.map_nil, rootsAt] at hρ
  cases hρ with
  | cons _ h₀ t =>
    cases t with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t =>
        unfold tensorArrow
        rw [SiteRelocation.relocate_disjointUnion, relocate_etaWires _ h₁ (h₀.child .left),
          relocate_etaWires _ h₂ (h₀.child .right)]
        rfl

/-- **Distinct indices**, for lists built from lists with their indices and single entries (a copy
of the model's local `idx_nodup`). -/
local macro "idx_nodup" : tactic => `(tactic| (
  simp only [List.map_append, List.map_cons, List.map_nil, List.zipIdx_map_snd, List.nodup_append,
    List.nodup_cons, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
    List.nodup_nil, or_false, not_false_eq_true, and_true, true_and, List.length_append,
    List.length_cons, List.length_nil, cutIdx]
  repeat' (first | exact List.nodup_range' | apply And.intro)
  all_goals first | exact List.nodup_range' | (intro a ha b hb; omega) | omega))

/-- **The entries of the cotensor's bijection, apart**, at the composite's addresses: `(C ⅋ D)^⊥`
at `cutIdx Λ [] [] [C, D] + 1`, `C ⅋ D` at `cutIdx Λ [] [] [C, D]`, `C` and `D` at `Λ.length` and
`Λ.length + 1`, and `Λ` at its roots. -/
theorem cotensor_apart (C D : Formula) (Λ : List Formula) :
    PlacedApart (((Formula.par C D).dual, ((cutIdx Λ [] [] [C, D] + 1, []) : SequentVertex)) ::
      (Formula.par C D, ((cutIdx Λ [] [] [C, D], []) : SequentVertex)) ::
      (C, ((Λ.length, []) : SequentVertex)) :: (D, ((Λ.length + 1, []) : SequentVertex)) ::
      rootsAt (Λ.zipIdx ++ ([] : List Formula).zipIdx Λ.length)) :=
  rootsAt_apart (l := ((Formula.par C D).dual, cutIdx Λ [] [] [C, D] + 1) ::
    (Formula.par C D, cutIdx Λ [] [] [C, D]) :: (C, Λ.length) :: (D, Λ.length + 1) ::
    (Λ.zipIdx ++ ([] : List Formula).zipIdx Λ.length)) (by idx_nodup)

/-- **A relocation back from a naming** to the root placement. -/
theorem exists_unname {Γ : List Formula} {Q : List (Formula × Nat)} (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) :
    ∃ ρ : SiteRelocation, MovesPlacement ρ (rootsAt Q) (rootsAt Γ.zipIdx) := by
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := rootsAt Q) (Θ' := rootsAt Γ.zipIdx)
    (by rw [map_fst_rootsAt, map_fst_rootsAt, hQ, List.zipIdx_map_fst]) (rootsAt_apart hn)
    (rootsAt_apart (zipIdx_nodup Γ 0)) [] fun _ _ _ hc => absurd hc List.not_mem_nil
  exact ⟨ρ, hρ⟩

/-- **Undoing a naming**: such a relocation takes the named arrow back to the arrow. -/
theorem unname {Γ : List Formula} {Q : List (Formula × Nat)} {ρ : SiteRelocation}
    (hρ : MovesPlacement ρ (rootsAt Q) (rootsAt Γ.zipIdx)) {f : RawConstellation signature}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup) :
    ρ.relocate (named Q f) = f :=
  (relocate_named hf hQ (List.zipIdx_map_fst 0 Γ) hn (zipIdx_nodup Γ 0) hρ).trans
    (named_zipIdx hf rfl)

variable {hMGU}

/-- **The cotensor in a composite, on representatives**: Shulman's composite (`repComp`) of the
root cotensor's arrow with an admissible arrow `f` over `Λ, C ⅋ D` is, up to `PlainSiteEquivalent`,
the wired cut, at the composite's addresses, of the cotensor's arrow there with `f` named (by the
model's `comp_comm`). -/
theorem repComp_cotensor (C D : Formula) (Λ : List Formula) {f : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Λ ++ [Formula.par C D]) 0) f) :
    PlainSiteEquivalent
      (repComp hMGU (.par C D) [] [C, D] Λ [] (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) f)
      (wiredCut hMGU (Formula.par C D).dual (cutIdx Λ [] [] [C, D] + 1, [])
        (cutIdx Λ [] [] [C, D], [])
        (tensorArrow C.dual D.dual (Λ.length, []) (Λ.length + 1, [])
          (cutIdx Λ [] [] [C, D] + 1, []))
        (named (leftNames (.par C D) [] [C, D] Λ []) f)) := by
  have K := isAdmissibleArrow_closed hMGU
  have hg : IsAdmissibleArrow (rootPlacement [(Formula.par C D).dual, C, D] 0)
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) := (rootCotensor_isCotensor hMGU C D).over
  have hF := K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []))
  have hG := K.perm (rootsAt_rightNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hg (map_fst_rightNames (.par C D) [] [C, D] Λ [])
      (rightNames_nodup (.par C D) [] [C, D] Λ []))
  have e := comp_comm hMGU (repComp_apart (.par C D) [] [C, D] Λ []) hF.arrow hG.arrow
  rw [repComp_eq, ← named_rootCotensor C D Λ]
  exact PlainSiteEquivalent.of_equivalent e

/-- **Composing with the cotensor's class is injective** on `P(; Λ, C ⅋ D)`. -/
theorem cotensor_inj (C D : Formula) (Λ : List Formula)
    (h h' : Hom hMGU (isAdmissibleArrow_closed hMGU) (Λ ++ [Formula.par C D]))
    (e : homComp hMGU (isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
        (Δ₁ := Λ) (Δ₂ := []) (cotensorClass hMGU C D) h =
      homComp hMGU (isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
        (Δ₁ := Λ) (Δ₂ := []) (cotensorClass hMGU C D) h') : h = h' := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨f, hf⟩, rfl⟩ := Quotient.exists_rep h
  obtain ⟨⟨f', hf'⟩, rfl⟩ := Quotient.exists_rep h'
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.par C D).dual :: [C, D]) 0)
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) := (rootCotensor_isCotensor hMGU C D).over
  have e₀ := ((homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := [])
    (Ψ₂ := [C, D]) (Δ₁ := Λ) (Δ₂ := []) hg hf).symm.trans e).trans
    (homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
      (Δ₁ := Λ) (Δ₂ := []) hg hf')
  have e₁ := (K.laws.cls_eq_iff _ _).mp e₀
  have e₂ : PlainSiteEquivalent
      (wiredCut hMGU (Formula.par C D).dual (cutIdx Λ [] [] [C, D] + 1, [])
        (cutIdx Λ [] [] [C, D], [])
        (tensorArrow C.dual D.dual (Λ.length, []) (Λ.length + 1, [])
          (cutIdx Λ [] [] [C, D] + 1, []))
        (named (leftNames (.par C D) [] [C, D] Λ []) f))
      (wiredCut hMGU (Formula.par C D).dual (cutIdx Λ [] [] [C, D] + 1, [])
        (cutIdx Λ [] [] [C, D], [])
        (tensorArrow C.dual D.dual (Λ.length, []) (Λ.length + 1, [])
          (cutIdx Λ [] [] [C, D] + 1, []))
        (named (leftNames (.par C D) [] [C, D] Λ []) f')) :=
    ((repComp_cotensor C D Λ hf).symm.trans e₁).trans (repComp_cotensor C D Λ hf')
  have hT := tensorArrow_isCotensor hMGU (C := C) (D := D)
    (a := (Λ.length, [])) (b := (Λ.length + 1, [])) (p := (cutIdx Λ [] [] [C, D] + 1, []))
    (rootsAt_apart (l := [((Formula.par C D).dual, cutIdx Λ [] [] [C, D] + 1), (C, Λ.length),
      (D, Λ.length + 1)]) (by idx_nodup))
  have hF := K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []))
  have hF' := K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hf' (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []))
  have e₃ : PlainSiteEquivalent (named (leftNames (.par C D) [] [C, D] Λ []) f)
      (named (leftNames (.par C D) [] [C, D] Λ []) f') :=
    hT.injective (cotensor_apart C D Λ) hF hF' e₂
  obtain ⟨ρ, hρ⟩ := exists_unname (map_fst_leftNames (.par C D) [] [C, D] Λ [])
    (leftNames_nodup (.par C D) [] [C, D] Λ [])
  have e₄ := e₃.relocate ρ
  rw [unname hρ (ClosedClass.isArrow hMGU K hf) (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []),
    unname hρ (ClosedClass.isArrow hMGU K hf') (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ [])] at e₄
  exact K.laws.cls_eq hf hf' e₄

/-- **Composing with the cotensor's class is surjective** onto `P(; Λ, C, D)`. -/
theorem cotensor_surj (C D : Formula) (Λ : List Formula)
    (k : Hom hMGU (isAdmissibleArrow_closed hMGU) (Λ ++ [] ++ [] ++ [C, D])) :
    ∃ h : Hom hMGU (isAdmissibleArrow_closed hMGU) (Λ ++ [Formula.par C D]),
      homComp hMGU (isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
        (Δ₁ := Λ) (Δ₂ := []) (cotensorClass hMGU C D) h = k := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨k₀, hk₀⟩, rfl⟩ := Quotient.exists_rep k
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.par C D).dual :: [C, D]) 0)
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) := (rootCotensor_isCotensor hMGU C D).over
  have hT := tensorArrow_isCotensor hMGU (C := C) (D := D)
    (a := (Λ.length, [])) (b := (Λ.length + 1, [])) (p := (cutIdx Λ [] [] [C, D] + 1, []))
    (rootsAt_apart (l := [((Formula.par C D).dual, cutIdx Λ [] [] [C, D] + 1), (C, Λ.length),
      (D, Λ.length + 1)]) (by idx_nodup))
  have hperm : (rootPlacement (Λ ++ [] ++ [] ++ [C, D]) 0).Perm
      ((C, ((Λ.length, []) : SequentVertex)) :: (D, ((Λ.length + 1, []) : SequentVertex)) ::
        rootsAt (Λ.zipIdx ++ ([] : List Formula).zipIdx Λ.length)) := by
    rw [rootPlacement_eq_rootsAt]
    simp only [List.append_nil, List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, rootsAt,
      List.map_append, List.map_cons, List.map_nil, Nat.zero_add]
    exact List.perm_append_comm
  obtain ⟨h₁, hh₁, e₁⟩ := hT.surjective (cotensor_apart C D Λ) (K.perm hperm hk₀)
  obtain ⟨ρ, hρ⟩ := exists_unname (map_fst_leftNames (.par C D) [] [C, D] Λ [])
    (leftNames_nodup (.par C D) [] [C, D] Λ [])
  have hQ : IsAdmissibleArrow (rootsAt (leftNames (.par C D) [] [C, D] Λ [])) h₁ :=
    K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ []).symm hh₁
  have hh₀ : IsAdmissibleArrow (rootPlacement (Λ ++ [Formula.par C D]) 0) (ρ.relocate h₁) := by
    rw [rootPlacement_eq_rootsAt]
    exact K.relocate hρ hQ
  have hname : named (leftNames (.par C D) [] [C, D] Λ []) (ρ.relocate h₁) = h₁ := by
    have hm := named_moves (Q := leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ [])
    rw [map_fst_leftNames] at hm
    unfold named
    rw [map_fst_leftNames, SiteRelocation.relocate_comp]
    exact (hρ.comp hm).relocate_self hQ.arrow.mem.1.2
  refine ⟨K.laws.cls hh₀, ?_⟩
  have e₂ := repComp_cotensor (hMGU := hMGU) C D Λ hh₀
  rw [hname] at e₂
  exact (homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := [])
    (Ψ₂ := [C, D]) (Δ₁ := Λ) (Δ₂ := []) hg hh₀).trans (K.laws.cls_eq _ hk₀ (e₂.trans e₁))

variable (hMGU)

/-- **R00's admissible arrows have a cotensor at the level of classes**: `C ⅋ D`, with the model's
`cotensorClass`. Composing with it at the last entry is a bijection from `P(; Λ, C ⅋ D)` to
`P(; Λ, C, D)` for every `Λ` (`cotensor_inj`, `cotensor_surj`), separately at each `Λ`. -/
noncomputable def admCotensor : Cotensor (admStar hMGU) where
  par := Formula.par
  cot := cotensorClass hMGU
  inj := fun C D Λ h h' e => cotensor_inj C D Λ h h' e
  surj := fun C D Λ k => cotensor_surj C D Λ k

/-- **Theorem F in R00** (agent K): in the category `C` of commutative `⅋`-comonoids of R00's
admissible `∗`-polycategory and comonoid morphisms, `A ⅋ B` with `π₁` and `π₂` is a product of `A`
and `B`; the pairing is `⟨f, g⟩ = (f ⅋ g) ∘ δ_Γ`, and it is the unique comonoid morphism with
these projections. -/
theorem admCotensor_fox (X Y : CObj (admStar hMGU)) :
    IsCMor ((admCotensor hMGU).parObj X Y) X ((admCotensor hMGU).proj₁ X Y) ∧
      IsCMor ((admCotensor hMGU).parObj X Y) Y ((admCotensor hMGU).proj₂ X Y) ∧
      ∀ (Γ : CObj (admStar hMGU)) (f : (admStar hMGU).Hom [Formula.dual Γ.carrier, X.carrier])
        (g : (admStar hMGU).Hom [Formula.dual Γ.carrier, Y.carrier]),
        IsCMor Γ X f → IsCMor Γ Y g →
          IsCMor Γ ((admCotensor hMGU).parObj X Y) ((admCotensor hMGU).pair Γ f g) ∧
            (admStar hMGU).ucomp ((admCotensor hMGU).proj₁ X Y) ((admCotensor hMGU).pair Γ f g) =
              f ∧
            (admStar hMGU).ucomp ((admCotensor hMGU).proj₂ X Y) ((admCotensor hMGU).pair Γ f g) =
              g ∧
            ∀ h, IsCMor Γ ((admCotensor hMGU).parObj X Y) h →
              (admStar hMGU).ucomp ((admCotensor hMGU).proj₁ X Y) h = f →
              (admStar hMGU).ucomp ((admCotensor hMGU).proj₂ X Y) h = g →
                h = (admCotensor hMGU).pair Γ f g :=
  (admCotensor hMGU).fox X Y

/-- **Fox's theorem in R00, as `IsProd` in `comonoidCategory (admStar hMGU)`**: for objects `X`
and `Y` of R00's `C`, `(admCotensor hMGU).parObj X Y` with its two projections, as arrows of the
category, is a product of `X` and `Y`, every object of `C` being a test object. It is
`Cotensor.fox_isProd` at R00's cotensor, so `Cotensor.fox` is its source; no second product proof
is given here. -/
theorem admCotensor_fox_isProd (X Y : CObj (admStar hMGU)) :
    (comonoidCategory (admStar hMGU)).IsProd (fun _ => True)
      (⟨(admCotensor hMGU).proj₁ X Y, (admCotensor hMGU).proj₁_isCMor X Y⟩ :
        (comonoidCategory (admStar hMGU)).Hom ((admCotensor hMGU).parObj X Y) X)
      (⟨(admCotensor hMGU).proj₂ X Y, (admCotensor hMGU).proj₂_isCMor X Y⟩ :
        (comonoidCategory (admStar hMGU)).Hom ((admCotensor hMGU).parObj X Y) Y) :=
  (admCotensor hMGU).fox_isProd X Y

end TranscendentalSyntax.MLL.LocalisedStellar
