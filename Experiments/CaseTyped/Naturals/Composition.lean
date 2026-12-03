import Experiments.CaseTyped.Naturals.Instances
import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Composition

/-!
# R_c⁺ with N: composition of the case-defined arrows of `M_c^N` (D-3 at N)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the five composition targets of P3's item 1,
"the base at N, by instance" (`CaseTyped.Naturals.Targets`): `compositionExecutionsNat`,
`compositionLemmaANat`, `compositionCongrNat`, `compositionUnitsNat` and `compositionAssocNat`. P3's
first two proof waves left them stated, `CaseTyped.Composition`'s proofs being written at the
generated types; the review of #518 (item 5 (ii)) approved their generalisation over the sort
signature, and each target is now the instance at N of its general form.

**What it proves.**
- *Non-vacuity* (`compositionExecutionsNat_holds`): with principal unifiers, for case-defined arrows
  `f : A → B` and `g : B → C` between types of `M_c^N`, relocations of the composite exist, the
  wired cut has an execution for every choice of them, and every composite lies in the members'
  universe at `⊢ A^⊥, C`.
- *Lemma A* (`compositionLemmaANat_holds`, IK's A4): nothing is frozen, and every composite is a
  case-defined arrow `A → C` whose relation is `R_g ∘ R_f`. No principal unifiers.
- *The laws on classes* (`compositionCongrNat_holds`, `compositionUnitsNat_holds`,
  `compositionAssocNat_holds`): `≃_c` is a congruence for composition, the identity
  `[+i(x), −o(x)]` is a unit on both sides, and composition is associative, each up to `≃_c`.

None of this is new mathematics at N. The base proves each statement over any sort signature with a
sort oracle, a code of its sorts and a value of each sort (`CaseTyped.Composition`'s
`compositionExecutions_at`, `compositionLemmaA_at`, `compositionCongr_at`, `compositionUnits_at`
and `compositionAssoc_at`), and these are their instances at N's oracle `natOracle`, code
`SortCode.nat` and values `natValue`. `N`'s infinitely many values are never enumerated: the
proofs ground substitutions sort by sort, type the output stars by the principal solution's sorts,
and read IC6 at one closed value of each sort.

**Source contract.** IK report §1.4, ll. 265–272 (A4: "For arrows f and g of M_c^N, the executed
wired cut g∘f is an arrow: typed, by A_N(iii); determinate, with non-unifiable guards …; exhaustive,
and it computes ḡ∘f̄; nothing is frozen"; "Laws: associativity and units, with the single-star
identity, hold up to ~ps"; "Congruence: f ≃_c f′ ⟹ f̄ = f̄′ ⟹ (g∘f)‾ = (g∘f′)‾ ⟹ g∘f ≃_c g∘f′, by
S both times"), and §1.5, l. 286 (K1: "M_c^N is a category, by A4"); VIK report l. 18 ("Φ is a
functor (A4)") and l. 253. Read-only in the Gate 0 notes (reports/IK-final-report.md,
reports/VIK-final-report.md). The base's sources are `CaseTyped.Composition`'s: H's T3, VH's §1.2,
TFb's Lemma A, DT's §1.10 and VDT's repair R6. The reviews of #509 (issuecomment-7342955052, items
6 (ii) and 7) and #518 (items 5 (ii) and 7).

**What is not claimed.**
- *A category at N.* The five targets are laws of composition by execution on the case-defined
  arrows, up to `≃_c`. No category of `M_c^N` is bundled here, its hom-sets are not compared with
  PM's here (`pmAdequacy`, K2's image and objects on relations, is proved in
  `CaseTyped.Naturals.PM`, with no category), and no embedding of `M_c^gen` into it, or
  equivalence, is
  constructed: the review of #509 asks that none be marked as constructed before the category at N
  is built. Conservativity (`CaseTyped.Naturals.Conservativity`) is about verdicts, `≃_c` and
  arrows, not about a functor. The category is built, under `HMGU`, in
  `CaseTyped.Naturals.Category` (P3's fourth proof wave), with its comparison with PM: from these
  laws until the switch-over to the quotient owner, and since then from the owner
  (`CaseTyped.ArrowQuotientProofs`), which reads the same base forms at N's oracle, code and
  values, so that module no longer imports this one. No embedding of `M_c^gen` and no functor is
  constructed there either. The embedding is
  `CaseTyped.Naturals.GeneratedEmbedding`'s, a fully faithful transfer from the generated types'
  category to the category at N; no equivalence of categories is constructed.
- *The laws up to `~ps`*, IK's wording: only `≃_c` is claimed, as in the base.
- *Composition beyond the case-defined arrows.* The base's general forms for per-star arrows
  (`composite_perStarArrows_at`), for R_c-shaped members with a functional first factor
  (`composite_execution_shaped_at`) and for every member with a functional relation
  (`composite_functionalMembers_at`) apply at N with the same data; they are not restated here.
  IK's broader class, a fresh output variable of sort `N` before `pred`, leaves the universe
  (`Fixtures.fixtureFreshThenPred`, stated).
- *Existence without principal unifiers.* `HMGU` is a hypothesis of the one existence clause, in
  `compositionExecutionsNat`; no property of an execution assumes it.

**Choices made here.** None: the targets are the base's general statements at `natSignature`, and
their proofs are the base's, with N's oracle, code and values.

**Choice.** The five proofs use `Classical.choice`, as the base's general forms do, through the cut
union's relocations (`SiteRelocation.relocate`), the frozen output stars, IC6 and D1-b.

**Ledger** (plan §4). Scope: naturals. Generated here: `compositionExecutionsNat_holds` (G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N), and `compositionLemmaANat_holds`,
`compositionCongrNat_holds`, `compositionUnitsNat_holds` and `compositionAssocNat_holds` (G3.PM,
given S0.*, S1.wire and S3.N). The five targets (G3.PM) are proved here. Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.Instances`, for N's sort oracle `natOracle` and the code of its
sorts `SortCode.nat`; `CaseTyped.Naturals.InternalCompletenessAt`, for N's values (`natValue`,
`isValue_natValue`); and `CaseTyped.Composition`, for the five general forms. The naturals' targets
come through the first two.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-- **`compositionExecutionsNat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; IK report §1.4, ll. 266–270; VIK report l. 18): the base's `compositionExecutions_at` at N's
oracle, code and values. With principal unifiers, the composites of case-defined arrows between
types of `M_c^N` exist, for every choice of relocations, and lie in the members' universe. -/
theorem compositionExecutionsNat_holds : compositionExecutionsNat :=
  compositionExecutions_at natOracle SortCode.nat isValue_natValue

/-- **`compositionLemmaANat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; IK
report §1.4, ll. 266–270, A4: "the executed wired cut g∘f is an arrow … and it computes ḡ∘f̄;
nothing is frozen"; VIK report l. 18): the base's `compositionLemmaA_at` at N's oracle, code and
values. Nothing is frozen, and every composite of case-defined arrows between types of `M_c^N` is a
case-defined arrow whose relation is `R_g ∘ R_f`. No principal unifiers. -/
theorem compositionLemmaANat_holds : compositionLemmaANat :=
  compositionLemmaA_at natOracle SortCode.nat isValue_natValue

/-- **`compositionCongrNat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; IK
report l. 272: "Congruence: f ≃_c f′ ⟹ f̄ = f̄′ ⟹ (g∘f)‾ = (g∘f′)‾ ⟹ g∘f ≃_c g∘f′, by S both
times"): the base's `compositionCongr_at` at N's oracle, code and values. `≃_c` is a congruence for
composition by execution, in both arguments at once. -/
theorem compositionCongrNat_holds : compositionCongrNat :=
  compositionCongr_at natOracle SortCode.nat isValue_natValue

/-- **`compositionUnitsNat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; IK
report l. 271: "Laws: associativity and units, with the single-star identity"): the base's
`compositionUnits_at` at N's oracle, code and values. The identity `[+i(x), −o(x)]` is a
case-defined arrow at every type of `M_c^N`, and a unit on both sides up to `≃_c`; IK's `~ps` is not
claimed. -/
theorem compositionUnitsNat_holds : compositionUnitsNat :=
  compositionUnits_at natOracle SortCode.nat isValue_natValue

/-- **`compositionAssocNat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; IK
report l. 271; IK's K1, l. 286): the base's `compositionAssoc_at` at N's oracle, code and values.
Composition by execution is associative up to `≃_c` on the case-defined arrows between types of
`M_c^N`; IK's `~ps` is not claimed, and no category is bundled here: it is in
`CaseTyped.Naturals.Category`, which read these laws until the switch-over to the quotient owner
and since then reads the same base forms through the owner. -/
theorem compositionAssocNat_holds : compositionAssocNat :=
  compositionAssoc_at natOracle SortCode.nat isValue_natValue

end TranscendentalSyntax.MLL.CaseTyped.Naturals
