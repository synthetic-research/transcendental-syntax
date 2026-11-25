import Experiments.LocalisedStellar.DefectGrading
import Experiments.LocalisedStellar.DefinableArrowClasses
import Experiments.LocalisedStellar.PaddedVehicle

/-!
# The localised stellar model: the sign-tested arrows, a graded `∗`-polycategory

**The class** (`IsSignTestedArrow Θ Φ`): `Θ` apart, and `Φ` a member of `Θ` that passes the sign
test of `Θ`. Admissibility is not assumed: the sign test gives it (`IsSignTestedArrow.admissible`,
from `isAdmissibleArrow_of_signTest`). In the localised stellar model ((V0) in #58, C3). Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.
- **For members, the sign test is three conditions** (`signTest_iff_polar`): an admissible arrow,
  with variable payloads and polar conflicts. The last two are conditions on the constellation
  alone, which relocation keeps. Admissibility cannot be dropped from them: `∅` is a member of
  `⊢ Xᵢ^⊥` with no star, so with variable payloads and polar conflicts, and it fails the sign test
  (`empty_polar_not_signTest`); so it is not admissible.
- **It is a closed class** (`isSignTestedArrow_closed`, a `ClosedClass`): for the equality, as
  membership and orthogonality do not see the sites of plain rays; for exchange (`signTest_perm`)
  and relocation (`signTest_relocate`), through the three conditions; and for composition
  (`signTested_wiredCut`). Relocation needs no admissibility hypothesis, as the sign test gives it;
  the form with the three conditions as hypotheses is `signTest_relocate_of_polar`.
- **The laws** (`signTested_arrow_laws`): those of a coloured cyclic operad with units, the
  canonical identities, which are definable (`etaWires_roots_definable`), hence sign-tested
  (`isSignTestedArrow_of_definable`, `etaWires_roots_signTested`). Shulman's Definition 7.2 for
  `X = {0} × N`, as recorded in `LocalisedStellar.StarPolycategoryLaws`
  (`signTestedArrows_rightStar`, and `signTestedArrows_rightStarUnits` with the identities), with
  `hadm` from `isAdmissibleArrow_of_signTest`.
- **Between the definable and the admissible arrows** (`inclQ_signTested_injective`): the inclusions
  are injective on the arrows up to the equality, and keep the composition and the identities
  (`inclQ_compQ`, `inclQ_identQ`).

**The equalities** are those of the framework, for every closed class
(`LocalisedStellar.ArrowStarPolycategory`): the equality of arrows is `PlainSiteEquivalent`
(`~ps`), and Shulman's hom-sets `Hom hMGU K Γ` are its classes, so each axiom of Definition 7.2 is
an equality of classes for `~ps`. The closure under composition is about the wired cut itself, with
no equivalence. The class is closed under `~ps` and under `~E`, which is coarser
(`isSignTestedArrow_erasedEquivalent`).

**The grading** (`degree Θ`, the defect `δ(Θ) = n − 2(k⊗ + 1)` of the placement; for Shulman's
`Hom hMGU K Γ` it is `listDefect Γ`, `degree_rootPlacement`). The degree is the sequent's, not the
arrow's: every arrow over `Θ` has degree `δ(Θ)`.
- Composition adds the degrees (`degree_comp`, `listDefect_homComp`); exchange, renaming and the
  action of an isomorphism of lists keep them (`degree_perm`, `listDefect_perm`, `degree_moves`,
  `listDefect_listIso`); and the identities have degree `0` (`degree_ident`, `listDefect_ident`).
  These hold for all placements and lists.
- A sign-tested arrow has degree at least `0`, over every placement
  (`IsSignTestedArrow.degree_nonneg`, `listDefect_nonneg_of_hom`). Over the empty placement nothing
  is sign-tested (`not_signTested_nil`), so Shulman's `(0, 0)`-ary hom-set, of degree `−2`, is empty
  (`signTestedHom_nil_empty`).
- **The degree-`0` part is the definable arrows up to `~E`** (`isSignTestedArrow_degree_zero_iff`),
  with no nonemptiness hypothesis. It is not the definable arrows up to `~ps`: the padded vehicle
  `[+0(X), −1(X), t]` is sign-tested, of degree `0`, and `~ps` to no definable arrow
  (`paddedVehicle_isSignTestedArrow`). Strict definability (`IsDefinableArrow`, up to `~ps`) stays
  the model's reference notion. The statement is about arrows, one at a time (`DefinableUpToErased`,
  the predicate `D^E`); it is not an isomorphism from the strict definable arrows onto the
  degree-`0` `~ps`-classes, which the padded vehicle rules out. The quotient by `~E`, where degree
  `0` is the definable arrows, is in `LocalisedStellar.ErasedArrowClasses`.
- **Every even degree has a sign-tested arrow** (`exists_signTestedHom_even`): `0` the identities,
  and `2(k + 1)` the fused star and its composites with fused stars, each adding `2`
  (`exists_signTestedHom_even_succ`). The odd degrees are in `LocalisedStellar.VariableMembers`,
  which shows, under `hMGU`, that every degree `d ≥ 0` is that of some list with a sign-tested
  arrow (`signTestedHom_degree_iff`); not that every list of nonnegative defect has one.

**An independent instance of degree `0`** [derived]: Theorem Z of `docs/rst-theorem-z.md`
("Theorem Z for the RST model: a derived result"), a hand result on the nets of Ragot, Seiller and
Tortora de Falco, with no Lean. At zero defect, testing by orientations characterises the proofs
there, as the sign test here characterises the definable arrows up to `~E`. The two differ in
positive degrees: RST's conflict sector inhabits exactly the nonnegative even degrees (its §7),
while here every degree `d ≥ 0` is that of some sequent with a sign-tested arrow
(`signTestedHom_degree_iff`, under `hMGU`).

`hMGU` only where the cut executes: the closed class, the laws, the hom-sets and their elements.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.DefectGrading`, `LocalisedStellar.ArrowStarPolycategory`,
`LocalisedStellar.DefinableArrowClasses` and `LocalisedStellar.PaddedVehicle`, through their
theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGradedStar.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same file
at `research/c3-v0-multiplicative` 97f7640), unchanged but for these:
- the names: `SignTestedOver` is `IsSignTestedArrow` (and `signTestedOver` is `isSignTestedArrow`
  in the names of its lemmas), `SameErased` is `ErasedEquivalent`, and `hom_nil_empty`,
  `exists_hom_even` and `exists_hom_even_succ` take the `signTestedHom_` prefix
  (`signTestedHom_nil_empty`, `exists_signTestedHom_even`, `exists_signTestedHom_even_succ`);
- `main`'s `Hom`, `homAct`, `homComp`, `homIdent`, `inclQ`, `inclQ_injective` and
  `ClosedClass.rightStarUnits` take `hMGU` as their first explicit argument, where the probe's have
  it implicit;
- `etaWires_roots_definable`, of the probe `Probe/PolycategoryStar.lean`, which package 2 did not
  port, is here.

`listDefect_listIso` is here since layer 15d, whose degree-`0` part uses it
(`LocalisedStellar.ErasedArrowClasses`), with the core's `List.zipIdx_map_fst` for the probe's
`map_fst_zipIdx`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (without)

open Classical

/-! ## The class -/

section Class

variable {Θ Θ' : Placement} {Φ Φ' : RawConstellation signature} {ρ : SiteRelocation}

/-- **The sign-tested arrows over `Θ`**: `Θ` apart, and `Φ` a member of `Θ` that passes the sign
test of `Θ`. -/
def IsSignTestedArrow (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  PlacedApart Θ ∧ SignTested Θ Φ

/-- **A sign-tested arrow is an admissible arrow** (`isAdmissibleArrow_of_signTest`). -/
theorem IsSignTestedArrow.admissible (h : IsSignTestedArrow Θ Φ) : IsAdmissibleArrow Θ Φ :=
  isAdmissibleArrow_of_signTest h.1 h.2.1 h.2.2

/-- **For members, the sign test is three conditions**: an admissible arrow, with variable payloads
and polar conflicts. The last two are conditions on the constellation alone. -/
theorem signTest_iff_polar (hΘ : PlacedApart Θ) (h : placed Θ Φ) :
    Orthogonal (placedSites Θ) (signTest Θ) Φ ↔
      IsAdmissibleArrow Θ Φ ∧ VariablePayloads Φ ∧ PolarConflict Φ :=
  ⟨fun hT => ⟨isAdmissibleArrow_of_signTest hΘ h hT, variablePayloads_of_signTest hΘ h hT,
      polarConflict_of_signTest hΘ h hT⟩,
    fun ⟨ha, hv, hp⟩ => signTest_of_polar hΘ ha hv hp⟩

/-- **Admissibility cannot be dropped from the three conditions**: `∅` is a member of `⊢ Xᵢ^⊥`, with
variable payloads and polar conflicts, as it has no star, and it fails the sign test, as the degree
of `⊢ Xᵢ^⊥` is `−1` (`defect_nonneg`). So it is not admissible (`signTest_of_polar`). -/
theorem empty_polar_not_signTest (i : Nat) (w : SequentVertex) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      VariablePayloads (emptyConstellation signature) ∧
      PolarConflict (emptyConstellation signature) ∧
      ¬ Orthogonal (placedSites [(.negAtom i, w)]) (signTest [(.negAtom i, w)])
        (emptyConstellation signature) := by
  refine ⟨empty_placed_negAtom i w, ?_, ?_, fun hT => ?_⟩
  · intro k p b ℓ t hr
    simp [RawConstellation.rayRef, emptyConstellation] at hr
  · intro k hk
    simp [emptyConstellation] at hk
  · have h := defect_nonneg (List.pairwise_singleton _ _) (List.cons_ne_nil _ _)
      (empty_placed_negAtom i w) hT
    have h₀ : defect [(Formula.negAtom i, w)] = -1 := rfl
    omega

/-- **The sign test under exchange.** -/
theorem signTest_perm (p : Θ.Perm Θ') (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) :
    Orthogonal (placedSites Θ') (signTest Θ') Φ := by
  obtain ⟨ha, hv, hp⟩ := (signTest_iff_polar hΘ h).mp hT
  have ha' := ha.perm p
  exact (signTest_iff_polar ha'.arrow.apart ha'.arrow.mem).mpr ⟨ha', hv, hp⟩

/-- **The sign test under relocation, for an admissible arrow with variable payloads and polar
conflicts**: relocation keeps the three (`IsAdmissibleArrow.relocate`, `variablePayloads_relocate`,
`polarConflict_relocate`). -/
theorem signTest_relocate_of_polar (hρ : MovesPlacement ρ Θ Θ') (ha : IsAdmissibleArrow Θ Φ)
    (hv : VariablePayloads Φ) (hp : PolarConflict Φ) :
    Orthogonal (placedSites Θ') (signTest Θ') (ρ.relocate Φ) := by
  have ha' := ha.relocate hρ
  exact signTest_of_polar ha'.arrow.apart ha'
    (variablePayloads_relocate ρ ha.arrow.mem.1.2 hv) (polarConflict_relocate ρ hp)

/-- **The sign test under relocation**, with no admissibility hypothesis: the sign test gives it. -/
theorem signTest_relocate (hρ : MovesPlacement ρ Θ Θ') (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) :
    Orthogonal (placedSites Θ') (signTest Θ') (ρ.relocate Φ) := by
  obtain ⟨ha, hv, hp⟩ := (signTest_iff_polar hΘ h).mp hT
  exact signTest_relocate_of_polar hρ ha hv hp

/-- **The class does not see what `~E` erases**: membership and orthogonality do not
(`placed_erasedEquivalent_iff`, `orthogonal_erasedEquivalent_iff`). -/
theorem isSignTestedArrow_erasedEquivalent (e : ErasedEquivalent Φ Φ') :
    IsSignTestedArrow Θ Φ ↔ IsSignTestedArrow Θ Φ' :=
  and_congr Iff.rfl (and_congr (placed_erasedEquivalent_iff e Θ)
      (orthogonal_erasedEquivalent_iff e _ _))

/-- **The definable arrows are sign-tested** (`orthogonal_signTest_of_definable`). -/
theorem isSignTestedArrow_of_definable (h : IsDefinableArrow Θ Φ) : IsSignTestedArrow Θ Φ :=
  ⟨h.admissible.arrow.apart, h.admissible.arrow.mem,
    orthogonal_signTest_of_definable h.admissible.arrow.apart h⟩

/-- **And a definable one.** -/
theorem etaWires_roots_definable (A : Formula) :
    IsDefinableArrow (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, [])) :=
  ⟨etaWires_roots_admissible A, wireShaped_etaWires _ _ _⟩

/-- **The canonical identity at the roots is sign-tested.** -/
theorem etaWires_roots_signTested (A : Formula) :
    IsSignTestedArrow (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, [])) :=
  isSignTestedArrow_of_definable (etaWires_roots_definable A)

/-- **The fused star is sign-tested**, over `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`. -/
theorem fusedStar_isSignTestedArrow (i j : Nat) :
    IsSignTestedArrow (rootPlacement (fusedSequent i j) 0) fusedStar :=
  ⟨rootPlacement_apart _ 0, (fusedStar_isAdmissibleArrow i j).arrow.mem, fusedStar_signTest i j⟩

end Class

/-! ## The closed class, its laws, and Shulman's definition -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The sign-tested arrows are a class that equality, exchange, relocation and composition
respect.** -/
theorem isSignTestedArrow_closed : ClosedClass hMGU IsSignTestedArrow where
  arrow h := ⟨h.1, h.2.1⟩
  congr e h := ⟨h.1, e.placed_iff.mp h.2.1, e.orthogonal_iff.mp h.2.2⟩
  perm p h := ⟨(IsArrow.perm p ⟨h.1, h.2.1⟩).apart, (IsArrow.perm p ⟨h.1, h.2.1⟩).mem,
    signTest_perm p h.1 h.2.1 h.2.2⟩
  relocate hρ h := ⟨(IsArrow.relocate hρ ⟨h.1, h.2.1⟩).apart,
    (IsArrow.relocate hρ ⟨h.1, h.2.1⟩).mem, signTest_relocate hρ h.1 h.2.1 h.2.2⟩
  comp hap hf hg := ⟨hap.tail.tail, signTested_wiredCut hMGU hap hf.2.1 hg.2.1 hf.2.2 hg.2.2⟩

/-- **The sign-tested arrows satisfy the laws, with the canonical identities as units**: those of
the admissible arrows (`admissible_arrow_laws`), as the equality, the renamings and the composition
are the same. -/
theorem signTested_arrow_laws : CyclicOperadUnitLaws (arrowData hMGU IsSignTestedArrow)
    (fun A x y => etaWires A.dual x y) where
  toCyclicOperadLaws := (isSignTestedArrow_closed hMGU).laws
  ident_over h := isSignTestedArrow_of_definable (etaWires_isDefinableArrow _ h)
  ident_symm A x y := (admissible_arrow_laws hMGU).ident_symm A x y
  rename_ident h := (admissible_arrow_laws hMGU).rename_ident
    ((arrowData_moves hMGU).mpr ((arrowData_moves hMGU).mp h))
  unit hap hf hρ := (admissible_arrow_laws hMGU).unit hap hf.admissible
    ((arrowData_moves hMGU).mpr ((arrowData_moves hMGU).mp hρ))

/-- **The sign-tested arrows, up to the equality, satisfy Shulman's Definition 7.2 for
`X = {0} × N`, without the identities.** -/
theorem signTestedArrows_rightStar :
    RightStarPolycategory Formula.dual (Hom hMGU (isSignTestedArrow_closed hMGU))
      (homAct hMGU (isSignTestedArrow_closed hMGU))
      (homComp hMGU (isSignTestedArrow_closed hMGU)) :=
  (isSignTestedArrow_closed hMGU).rightStar

/-- **And with the canonical identities**: the unit laws hold as the arrows are admissible
(`isAdmissibleArrow_of_signTest`). -/
theorem signTestedArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual (Hom hMGU (isSignTestedArrow_closed hMGU))
      (homAct hMGU (isSignTestedArrow_closed hMGU)) (homComp hMGU (isSignTestedArrow_closed hMGU))
      (homIdent hMGU (isSignTestedArrow_closed hMGU) etaWires_roots_signTested) :=
  ClosedClass.rightStarUnits hMGU (isSignTestedArrow_closed hMGU) (fun h => h.admissible)
    etaWires_roots_signTested

/-- **The definable arrows in the sign-tested ones, and those in the admissible ones**, up to the
equality: both inclusions are injective. With `inclQ_compQ` and `inclQ_identQ`
(`LocalisedStellar.DefinableArrowClasses`) they keep the composition and the identities. -/
theorem inclQ_signTested_injective {Θ : Placement} :
    Function.Injective (inclQ hMGU (Θ := Θ) (definable_arrow_laws hMGU).toCyclicOperadLaws
      (signTested_arrow_laws hMGU).toCyclicOperadLaws isSignTestedArrow_of_definable) ∧
      Function.Injective (inclQ hMGU (Θ := Θ) (signTested_arrow_laws hMGU).toCyclicOperadLaws
        (admissible_arrow_laws hMGU).toCyclicOperadLaws IsSignTestedArrow.admissible) :=
  ⟨fun _ _ h => inclQ_injective hMGU _ _ _ h, fun _ _ h => inclQ_injective hMGU _ _ _ h⟩

end Laws

/-! ## The grading -/

section Grading

variable {Θ Θ' : Placement} {Φ : RawConstellation signature} {ρ : SiteRelocation}
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}

/-- **The degree of the arrows over `Θ`**: the defect `δ(Θ) = n − 2(k⊗ + 1)` of `Θ`. It is attached
to the placement, and depends on its formulas only (`defect_eq_listDefect`). -/
abbrev degree (Θ : Placement) : Int := defect Θ

/-- **Composition adds the degrees** (`defect_cut`), for all placements. -/
theorem degree_comp : degree (Γ ++ Δ) = degree ((A, w) :: Γ) + degree ((A.dual, v) :: Δ) :=
  defect_cut

/-- **The defect of a list of formulas does not see their order.** -/
theorem listDefect_perm {Γ Γ' : List Formula} (p : Γ.Perm Γ') : listDefect Γ = listDefect Γ' := by
  unfold listDefect
  rw [(p.map leafCount).sum_nat, (p.map tensorCount).sum_nat]

/-- **Exchange keeps the degree.** -/
theorem degree_perm (p : Θ.Perm Θ') : degree Θ = degree Θ' := by
  show defect Θ = defect Θ'
  rw [defect_eq_listDefect, defect_eq_listDefect]
  exact listDefect_perm (p.map Prod.fst)

/-- **And renaming.** -/
theorem degree_moves (h : MovesPlacement ρ Θ Θ') : degree Θ = degree Θ' := by
  show defect Θ = defect Θ'
  rw [defect_eq_listDefect, defect_eq_listDefect, MovesPlacement.map_fst h]

/-- **The list of an identity has defect `0`.** -/
theorem listDefect_ident (A : Formula) : listDefect [A, A.dual] = 0 := by
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_dual A
  have e₃ := leafCount_dual A
  simp [listDefect]
  omega

/-- **The identities have degree `0`.** -/
theorem degree_ident (A : Formula) (x y : SequentVertex) : degree [(A.dual, x), (A, y)] = 0 := by
  show defect _ = 0
  rw [defect_eq_listDefect]
  have h := listDefect_ident A.dual
  rw [Formula.dual_dual] at h
  exact h

/-- **Over the empty placement nothing is sign-tested**: a member is orthogonal to `∅`, so it has a
class, and the sign test of `[]`, which is `[X]`, asks it to have none. -/
theorem not_signTested_nil : ¬ SignTested [] Φ := by
  rintro ⟨h, hT⟩
  obtain ⟨d, -⟩ := (h.2 _ rfl).2
  exact (blank_union_singleClass_iff _ Φ).mp hT.2 d

/-- **A sign-tested arrow has degree at least `0`**, over every placement. -/
theorem IsSignTestedArrow.degree_nonneg (h : IsSignTestedArrow Θ Φ) : 0 ≤ degree Θ := by
  cases Θ with
  | nil => exact absurd h.2 not_signTested_nil
  | cons c Θ => exact defect_nonneg h.1 (List.cons_ne_nil _ _) h.2.1 h.2.2

/-- **The degree-`0` part is the definable arrows up to erasing plain rays**, over every apart
placement. A definable arrow is sign-tested, so its placement is not empty, and it has the count. -/
theorem isSignTestedArrow_degree_zero_iff :
    IsSignTestedArrow Θ Φ ∧ degree Θ = 0 ↔ PlacedApart Θ ∧ DefinableUpToErased Θ Φ := by
  constructor
  · rintro ⟨h, hd⟩
    have hne : Θ ≠ [] := by
      rintro rfl
      exact not_signTested_nil h.2
    exact ⟨h.1, ((signTestedAt_zero_iff h.1 hne).mp ⟨hd, h.2⟩).2⟩
  · rintro ⟨hΘ, Φ', hd', e⟩
    have hne : Θ ≠ [] := by
      rintro rfl
      exact not_signTested_nil (isSignTestedArrow_of_definable hd').2
    have hn := pairing_count_of_wireShaped hΘ hne hd'.admissible hd'.wires
    obtain ⟨hm, hT⟩ := (definableUpToErased_iff hΘ hne hn).mp ⟨Φ', hd', e⟩
    exact ⟨⟨hΘ, hm, hT⟩, (defect_eq_zero_iff Θ).mpr hn⟩

/-- **Not up to `~ps`**: the padded vehicle `[+0(X), −1(X), t]`, for a plain `t`, is a sign-tested
arrow of degree `0` over `⊢ Xᵢ, Xᵢ^⊥`, and it is `~ps` to no definable arrow, while it is `~E` to
the axiom vehicle (`erasedEquivalent_paddedVehicle`). -/
theorem paddedVehicle_isSignTestedArrow (i : Nat) {t : Term signature} (ht : PlainTerm t) :
    IsSignTestedArrow (rootPlacement [.atom i, .negAtom i] 0) (paddedVehicle t) ∧
      degree (rootPlacement [.atom i, .negAtom i] 0) = 0 ∧
      ∀ Φ', PlainSiteEquivalent (paddedVehicle t) Φ' →
        ¬ IsDefinableArrow (rootPlacement [.atom i, .negAtom i] 0) Φ' :=
  ⟨⟨rootPlacement_apart _ 0, paddedVehicle_mem i ht, (orthogonal_paddedVehicle_iff ht _ _).mp
      (orthogonal_signTest_of_definable (rootPlacement_apart _ 0) (axiomVehicle_definable i))⟩,
    degree_ident (.negAtom i) (0, []) (1, []), fun _ e => paddedVehicle_plainSite_not_definable e⟩

end Grading

/-! ## The grading of Shulman's hom-sets -/

section Hom

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The degree of `Hom K Γ`**, that of the root placement of `Γ`, is `listDefect Γ`. -/
theorem degree_rootPlacement (Γ : List Formula) (k : Nat) :
    degree (rootPlacement Γ k) = listDefect Γ := by
  show defect _ = _
  rw [defect_eq_listDefect, map_fst_rootPlacement]

/-- **Shulman's composition `∘^r_A` adds the degrees**: from `Hom (Ψ₁, A•, Ψ₂) × Hom (Δ₁, A, Δ₂)`
to `Hom (Δ₁, Δ₂, Ψ₁, Ψ₂)`. -/
theorem listDefect_homComp (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    listDefect (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) =
      listDefect (Δ₁ ++ A :: Δ₂) + listDefect (Ψ₁ ++ A.dual :: Ψ₂) := by
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_dual A
  have e₃ := leafCount_dual A
  simp [listDefect]
  omega

/-- **The action of an isomorphism of lists keeps it.** -/
theorem listDefect_listIso {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    listDefect Γ = listDefect Γ' := by
  have p := σ.perm.map Prod.fst
  rw [σ.fst, List.zipIdx_map_fst] at p
  exact listDefect_perm p

/-- **An element of a hom-set of the sign-tested arrows makes its degree at least `0`.** -/
theorem listDefect_nonneg_of_hom {Γ : List Formula}
    (a : Hom hMGU (isSignTestedArrow_closed hMGU) Γ) :
    0 ≤ listDefect Γ := by
  refine (isSignTestedArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  rw [← degree_rootPlacement Γ 0]
  exact IsSignTestedArrow.degree_nonneg hf

/-- **So Shulman's `(0, 0)`-ary hom-set of the sign-tested arrows is empty**: its degree is `−2`. -/
theorem signTestedHom_nil_empty :
    ¬ Nonempty (Hom hMGU (isSignTestedArrow_closed hMGU) []) := fun ⟨a⟩ => by
  have h := listDefect_nonneg_of_hom hMGU a
  have h₀ : listDefect [] = -2 := rfl
  omega

/-- **Every degree `2(k + 1)` has a sign-tested arrow**, over a list with an entry `Xᵢ`: the fused
star over `⊢ Xᵢ, Xᵢ^⊥, Xᵢ, Xᵢ^⊥` (degree `2`), and the composite of an arrow of degree `2(k + 1)`
with a fused star along `Xᵢ`, read over the equal list (degree `2(k + 2)`). -/
theorem exists_signTestedHom_even_succ (i : Nat) : ∀ k : Nat, ∃ Δ₁ Δ₂ : List Formula,
    listDefect (Δ₁ ++ .atom i :: Δ₂) = 2 * ((k : Int) + 1) ∧
      Nonempty (Hom hMGU (isSignTestedArrow_closed hMGU) (Δ₁ ++ .atom i :: Δ₂))
  | 0 => ⟨[], [.negAtom i, .atom i, .negAtom i], rfl,
      ⟨(isSignTestedArrow_closed hMGU).laws.cls (fusedStar_isSignTestedArrow i i)⟩⟩
  | k + 1 => by
      obtain ⟨Δ₁, Δ₂, hd, ⟨a⟩⟩ := exists_signTestedHom_even_succ i k
      have b : Hom hMGU (isSignTestedArrow_closed hMGU)
          ([.atom i] ++ (Formula.atom i).dual :: [.atom i, .negAtom i]) :=
        (isSignTestedArrow_closed hMGU).laws.cls (fusedStar_isSignTestedArrow i i)
      have e : Δ₁ ++ Δ₂ ++ [Formula.atom i] ++ [.atom i, .negAtom i] =
          (Δ₁ ++ Δ₂ ++ [.atom i]) ++ .atom i :: [.negAtom i] := by simp
      refine ⟨Δ₁ ++ Δ₂ ++ [.atom i], [.negAtom i], ?_,
        ⟨homAct hMGU _ (ListIso.ofEq e) (homComp hMGU _ (.atom i) (Ψ₁ := [.atom i])
          (Ψ₂ := [.atom i, .negAtom i]) b a)⟩⟩
      rw [← e, listDefect_homComp, hd]
      have h₂ : listDefect ([Formula.atom i] ++ (Formula.atom i).dual ::
          [.atom i, .negAtom i]) = 2 := rfl
      rw [h₂]
      push_cast
      omega

/-- **Every even degree has a sign-tested arrow**: `0` the canonical identities, and `2(k + 1)`
by `exists_signTestedHom_even_succ`. They are not definable up to `~E` unless the degree is `0`
(`isSignTestedArrow_degree_zero_iff`). -/
theorem exists_signTestedHom_even (k : Nat) :
    ∃ Γ : List Formula, listDefect Γ = 2 * (k : Int) ∧
      Nonempty (Hom hMGU (isSignTestedArrow_closed hMGU) Γ) := by
  cases k with
  | zero =>
      exact ⟨[.atom 0, .negAtom 0], rfl,
        ⟨homIdent hMGU (isSignTestedArrow_closed hMGU) etaWires_roots_signTested (.atom 0)⟩⟩
  | succ k =>
      obtain ⟨Δ₁, Δ₂, hd, ha⟩ := exists_signTestedHom_even_succ hMGU 0 k
      exact ⟨_, by rw [hd]; push_cast; omega, ha⟩

end Hom

end TranscendentalSyntax.MLL.LocalisedStellar
