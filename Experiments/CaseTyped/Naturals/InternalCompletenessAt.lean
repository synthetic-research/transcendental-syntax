import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.InternalCompleteness

/-!
# R_c⁺ with N: internal completeness over any signature with a value of each sort, and at N

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves P3's "base at N, by instance" targets of
internal completeness, IC2, IC3 and IC6, as the review of #506 orders them
(issuecomment-7339544419: "generalized grounding/IC"). The base first proved them at the generated
types only, and P3's first proof wave (#509) restated their proofs here over any sort signature
with a value of each sort, the `…_at` lemmas. After the review of #509 (issuecomment-7342955052,
item 6 (ii): "Approve generalizing the base proofs in place … then delete duplicates via forwarding
aliases"), the base proves them in that generality itself, in `CaseTyped.CoPoints` and
`CaseTyped.InternalCompleteness`, under the same names, and the base's statements at the generated
types are their instances. The `…_at` lemmas here keep their names and statements, as forwarding
aliases of the base's. Since P3's second proof wave (the review of #518, item 5 (i): "Canonical
owners are CaseTyped.CoPoints/InternalCompleteness/Exactness; Naturals aliases are compatibility
wrappers, not new proof owners … In P3 wave 2 migrate callers to canonical names") the three
targets at N call the base's canonical forms, `CaseTyped.copoints_at`, `CaseTyped.typeMembers_at`
and `CaseTyped.memberIffExhaustive_at`, and no naturals module calls an alias.

**What it proves.** For every sort signature `S` and every value function `d` (`IsValue S s (d s)`
for every sort `s`), as aliases of the base's general forms:
- *IC2, G2′, the co-points* (`copoints_at`, the statement `copointsAt S`): the co-points of a
  type are `∅` and the nonempty exhaustive disjoint families of consumers, up to pads, each `≃_c`
  to `∅` or to `ε`; with its parts `coPoints_of_shape_at`, `shape_of_coPoints_at` and
  `equivC_familyConsumers_discard_at` (η-ref, through `starRefinement_consumers_at` and
  `newSplit_consumers_at`), and `exists_value_of_inT_at`;
- *IC3, the members of a type* (`typeMembers_at`, `typeMembersAt S`), through
  `psh_point_coPoint_at`;
- *IC6, member iff exhaustive* (`memberIffExhaustive_at`, `memberIffExhaustiveAt S`), whose base
  form holds for every R_c-shaped arrow (`CaseTyped.arrowSequent_iff_exhaustiveAt_at`, the review
  of #509, item 3).

And at N, with `d` the value `caseValue` gives each type of `M_c^N` (`z` at `N`, `natValue`):
`copointsNat_holds`, `typeMembersNat_holds` and `memberIffExhaustiveNat_holds`.

**Where finiteness entered the base, and where it does not.** None of the three base proofs reads
the finiteness of a sort. They read a closed value of each sort: to pick a closed instance of a
term (`exists_value_of_inT_at`, a closed instance of a guard or of a point's payload), to find a
closed point that a co-point's consumers must meet, and for the inhabitedness of `τ` (Z2, and `ε`
as a test). At N these are `natValue`'s values, `z` at `N`. So IK's claim that IC1–IC6 hold at N
with the same proofs (IK report §1.0, ll. 133–161, "No step uses the size of V_A or V_B") is checked
here for IC2, IC3 and IC6 as the base states them.

**Source contract.** IK report §1.0, l. 137 (the co-points at every type of `M_c^N`), l. 138
(`Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}`), and §1.1, ll. 146–161 (A1, member iff exhaustive, "No step uses
the size of V_A or V_B"); IF report ll. 79–83 and §1.2, ll. 149–154 (at N); VIK report l. 23, l. 36
and l. 106 (η-ref at infinite sorts, "Step 4 grounds ψ(π) using Z2 only"); TFa record 7230024791
§§1, 3, the base's sources. Read-only in the Gate 0 notes (reports/IK-final-report.md,
reports/IF-final-report.md, reports/VIK-final-report.md).

**What is not claimed.** IC5 at N (`teruiClosedPoints`, Terui's form) is proved in
`CaseTyped.Naturals.ClosedPoints`, and D1-a at N in `CaseTyped.Naturals.Members`; composition at N
is a later wave. Nothing about the base's statements at the generated types, which are unchanged.

**Choices made here.**
- *The value function is a parameter*, `d` with `hd`, rather than a sort oracle: the proofs read
  values only, and at N it is `caseValue` with `z`, without choice. The base's general forms take
  the same parameter.
- *The names are kept, as aliases.* Each `…_at` lemma here has the statement it had, and is proved
  by the base's lemma of the same name; none is deleted. They are compatibility wrappers with no
  caller in the naturals modules; removing them is an API cleanup that needs approval.

**Choice.** The aliases use the axioms of the base's forms. `memberIffExhaustive_at` and
`memberIffExhaustiveNat_holds` use `Classical.choice`, as the base's IC6 does
(`Classical.byContradiction` in (⇒), and the base's lemmas through F2's erasure); `copoints_at`,
`typeMembers_at`, their N instances, and the lemmas that mention `~E`
(`LocalisedStellar.ErasedEquivalent`) or read verdicts through it, `coPoints_of_shape_at`,
`shape_of_coPoints_at`, `psh_point_coPoint_at` and `equivC_familyConsumers_discard_at`, use it
through `~E`. `exists_value_of_inT_at`, `starRefinement_consumers_at`, `newSplit_consumers_at`,
`natValue` and `isValue_natValue` use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `copoints_at`, `typeMembers_at` and
`memberIffExhaustive_at` (G3.IC, given S0.*), aliases of the base's generated rows, and
`copointsNat_holds`, `typeMembersNat_holds` and `memberIffExhaustiveNat_holds` (G3.IC, given S0.*
and S3.N). Support, proved: the other aliases (S0.*), and `natValue` with `isValue_natValue` (S3.N,
S0.pres).

**Imports.** `CaseTyped.Naturals.Constructors` (`isValue_zeroTerm`), and through it the naturals'
targets; `CaseTyped.InternalCompleteness`, for the base's general forms (`copoints_at`,
`typeMembers_at`, `memberIffExhaustive_at`, `psh_point_coPoint_at`, and through it
`CaseTyped.CoPoints`' `coPoints_of_shape_at`, `shape_of_coPoints_at`,
`starRefinement_consumers_at`, `newSplit_consumers_at`, `equivC_familyConsumers_discard_at` and
`exists_value_of_inT_at`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

section At

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **Every term of a sort has a closed instance it unifies with** (support; ledger S0.pres), given
a value of each sort: the alias of the base's `exists_value_of_inT_at`, in `CaseTyped.CoPoints`,
the general form of `exists_value_of_inT`. -/
theorem exists_value_of_inT_at (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S}
    {τ : CaseSort S.Base} {g : Term signature} (hg : InT S Γ τ g) :
    ∃ v, IsValue S τ v ∧ LocalisedStellar.Unifiable v g :=
  CaseTyped.exists_value_of_inT_at hd hg

variable {τ : CaseSort S.Base} {o : StableSite} {T : RawConstellation signature}

/-- **G2′, (⇐), over any signature** (support; ledger G0.copoints): the alias of the base's
`coPoints_of_shape_at`, in `CaseTyped.CoPoints`. -/
theorem coPoints_of_shape_at (hT : TestUniverse (Location.single o τ) T)
    (h : LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
      ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
        DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
        LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) :
    coPoints τ o T :=
  CaseTyped.coPoints_of_shape_at hT h

/-- **G2′, (⇒), over any signature with a value of each sort** (support; ledger G0.copoints): the
alias of the base's `shape_of_coPoints_at`, in `CaseTyped.CoPoints`. -/
theorem shape_of_coPoints_at (hd : ∀ s, IsValue S s (d s)) (hc : coPoints τ o T) :
    TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
          DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) :=
  CaseTyped.shape_of_coPoints_at hd hc

variable {G : GuardFamily S}

/-- **The consumers of an exhaustive family refine `ε`, over any signature with a value of each
sort** (support; ledger S0.psh; H report ll. 340–355, η-ref; VIK report l. 106): the alias of the
base's `starRefinement_consumers_at`, in `CaseTyped.CoPoints`. -/
theorem starRefinement_consumers_at (hd : ∀ s, IsValue S s (d s)) (hne : G ≠ [])
    (hws : WellSortedFamily S τ G) (hexh : ExhaustiveFamily S τ G) :
    StarRefinement (Location.single o τ) (unaryStar (LocalisedStellar.siteRay true o X))
      (consumerStars o G) :=
  CaseTyped.starRefinement_consumers_at hd hne hws hexh

/-- **They make a new split, with disjoint guards** (support; ledger S0.H3c; VH's repair 1): the
alias of the base's `newSplit_consumers_at`, in `CaseTyped.CoPoints`. -/
theorem newSplit_consumers_at (hdisj : DisjointFamily S G) :
    NewSplit (Location.single o τ) (discardStar o) 0
      (unaryStar (LocalisedStellar.siteRay true o X)) (consumerStars o G) o 0 :=
  CaseTyped.newSplit_consumers_at hdisj

/-- **An exhaustive disjoint family of consumers is `≃_c` to `ε`, over any signature with a value of
each sort** (support; ledger G1.eqc; TFa record 7230024791 §1; VIK report l. 106): the alias of the
base's `equivC_familyConsumers_discard_at`, in `CaseTyped.CoPoints`. -/
theorem equivC_familyConsumers_discard_at (hd : ∀ s, IsValue S s (d s)) (hne : G ≠ [])
    (hws : WellSortedFamily S τ G) (hdisj : DisjointFamily S G)
    (hexh : ExhaustiveFamily S τ G) :
    EquivC (Location.single o τ) (familyConsumers o G) (discardStar o) :=
  CaseTyped.equivC_familyConsumers_discard_at hd hne hws hdisj hexh

variable (S) in
/-- **IC2, G2′, over any signature with a value of each sort** (generated; ledger G3.IC, given
S0.*; TFa record 7230024791 §1; IK report l. 137): `copointsAt S`, the alias of the base's
`copoints_at`, in `CaseTyped.CoPoints`, whose statement is `copointsAt S` unfolded. -/
theorem copoints_at (hd : ∀ s, IsValue S s (d s)) : copointsAt S := CaseTyped.copoints_at S hd

/-- **A point of `T_τ` passes every co-point, over any signature with a value of each sort**
(support; ledger G0.members): the alias of the base's `psh_point_coPoint_at`, in
`CaseTyped.InternalCompleteness`. -/
theorem psh_point_coPoint_at (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S} {t : Term signature}
    (ht : InT S Γ τ t) (hT : coPoints τ o T) : PSh (Location.single o τ) (point o t) T :=
  CaseTyped.psh_point_coPoint_at hd ht hT

variable (S) in
/-- **IC3, the members of a type, over any signature with a value of each sort** (generated; ledger
G3.IC, given S0.*; TFa record 7230024791 §3; IK report l. 138): `typeMembersAt S`, the alias of the
base's `typeMembers_at`, in `CaseTyped.InternalCompleteness`. -/
theorem typeMembers_at (hd : ∀ s, IsValue S s (d s)) : typeMembersAt S :=
  CaseTyped.typeMembers_at S hd

variable (S) in
/-- **IC6, member iff exhaustive, over any signature with a value of each sort** (generated; ledger
G3.IC, given S0.*; TFa record 7230024791 §1; IK report §1.1, ll. 146–161): `memberIffExhaustiveAt
S`, the alias of the base's `memberIffExhaustive_at`, in `CaseTyped.InternalCompleteness`, which is
IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt_at`, at R_c-admissible ones. -/
theorem memberIffExhaustive_at (hd : ∀ s, IsValue S s (d s)) : memberIffExhaustiveAt S :=
  CaseTyped.memberIffExhaustive_at S hd

end At

/-! ## At N -/

/-- **A value of each type of `M_c^N`** (support; ledger S3.N): `caseValue` with `z` at `N`. -/
def natValue : CaseSort natSignature.Base → Term signature :=
  caseValue fun _ => zeroTerm

/-- (support; ledger S0.pres) -/
theorem isValue_natValue (s : CaseSort natSignature.Base) : IsValue natSignature s (natValue s) :=
  isValue_caseValue (fun b => by cases b; exact isValue_zeroTerm) s

/-- **`copointsNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IK report l. 137; IF
report ll. 82–83, ll. 152–154; VIK report l. 106): the base's `CaseTyped.copoints_at`, the
canonical form, with N's values. -/
theorem copointsNat_holds : copointsNat := CaseTyped.copoints_at natSignature isValue_natValue

/-- **`typeMembersNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IK report l. 138;
IF report ll. 79–80, l. 149): the base's `CaseTyped.typeMembers_at`, the canonical form, with N's
values. -/
theorem typeMembersNat_holds : typeMembersNat :=
  CaseTyped.typeMembers_at natSignature isValue_natValue

/-- **`memberIffExhaustiveNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IK report
§1.1, ll. 146–161): the base's `CaseTyped.memberIffExhaustive_at`, the canonical form, with N's
values. -/
theorem memberIffExhaustiveNat_holds : memberIffExhaustiveNat :=
  CaseTyped.memberIffExhaustive_at natSignature isValue_natValue

end TranscendentalSyntax.MLL.CaseTyped.Naturals
