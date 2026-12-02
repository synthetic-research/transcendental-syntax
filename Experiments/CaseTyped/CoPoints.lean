import Experiments.CaseTyped.ConsumerTests
import Experiments.CaseTyped.Roles
import Experiments.CaseTyped.ErasureInvariance

/-!
# R_c⁺: the co-points (G2′)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is IC2 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Internal completeness": "the co-points are ∅ and the exhaustive
one-ray splits, and up to ≃_c only ∅ and ε remain"). It proves the target `copoints` of
`CaseTyped.Targets`, on the generated types (`genSignature`), at a type's own site `{o : τ}`, and
its statement over any sort signature with a value of each sort (`copoints_at`).

**What it proves.**
- *Over any sort signature with a value of each sort* (the review of #509, issuecomment-7342955052,
  item 6 (ii): "Approve generalizing the base proofs in place"): the proofs below read the
  generated types only through a value of each type (`genValue`) and its inhabitedness, so they
  are stated over any signature `S` with a value function `d`, `hd : ∀ s, IsValue S s (d s)`:
  `exists_value_of_inT_at`, `coPoints_of_shape_at`, `shape_of_coPoints_at`,
  `starRefinement_consumers_at`, `newSplit_consumers_at`, `equivC_familyConsumers_discard_at` and
  `copoints_at`. The statements at the generated types, `copoints_holds` among them, are their
  instances with `genValue`, unchanged. P3's first proof wave had restated these proofs in
  `CaseTyped.Naturals.InternalCompletenessAt`, under the same names; those are now aliases of these.
- *The co-points are the tests of the closed points* (`coPoints_iff_testsOf_basis`), by the
  triple-polar identity of the role swaps (`polarGalois_holds`); so the co-points are read against
  the closed points, which Lemma B counts.
- *G2′, (⇒)* (`shape_of_coPoints`): a co-point is `~E` to `∅` or to an exhaustive disjoint family of
  consumers. It has no `−` ray, since a closed point passes it (`negativeTestRejection_holds`; the
  generated types are inhabited, `sortInhabited_gen`, proved here and moved to `CaseTyped.Sorts` in
  the layering follow-up after D4, the review of #486, one definition with
  `CaseTyped.ChainExecutions`' `genSortInhabited`), so Lemma B's normal form and count apply
  (`exists_normalForm`, `shadowClassCount_of_testLists`, in `CaseTyped.ConsumerTests`). A count of
  one is the only count (`pSh_iff_of_count`): at a closed point that unifies with a guard
  (`exists_value_of_inT`), or at any closed point when there is no consumer, it leaves no blank
  star; then one class at every closed point is exhaustiveness, a closed value unifying with a
  sorted guard being one of its instances (`instanceSet_of_unifiable`).
- *G2′, (⇐)* (`coPoints_of_shape`): `∅` and the exhaustive disjoint families of consumers pass every
  closed point (`psh_point_empty`, `psh_point_familyConsumers`, Lemma B's count, one class), and
  `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`).
- *Up to `≃_c`, only `∅` and `ε` remain*: `~E ⇒ ≃_c` (F2, `equivC_of_erasedEquivalent`) for `∅`,
  and for a family F2's η-ref (`equivC_replaceStar`): `ε`'s one star is refined into the family's
  consumers (`starRefinement_consumers`, `newSplit_consumers`), and the refined constellation
  presents them (`equivC_familyConsumers_discard`). `≃_c` is symmetric and transitive
  (`EquivC.symm`, `EquivC.trans`): proved here, and moved to `CaseTyped.Behaviours`, beside
  `EquivC`, in the layering follow-up after D4 (the review of #484).
- `copoints_holds`: `copoints`.
- *Lemma B's fixtures* (`Fixtures.fixtureLemmaBCounts_holds`,
  `Fixtures.fixtureLemmaBVerdicts_holds`): the six tests of tfsorts' `predict` against `[−o(inl ⋆)]`
  at `{o : 2}`, with blank stars (`pairUniverseCore_blanks`, `testLists_blanks`) and a consumer
  beside a blank star (`Fixtures.pairUniverseCore_consumerBlank`), counted by
  `shadowClassCount_of_testLists`. They are proved here, beside the families of consumers that they
  use. That blank stars are typed (`typed_blanks`, with `blanks_apply`) was proved here too, and
  moved to `CaseTyped.Constellations`, the owner of `blanks`, in the layering follow-up after D4
  (the review of #485).

**Choices made here.** These are proofs of `copoints` about the definitions of
`CaseTyped.Targets`, unchanged. The co-points are compared by `EquivC`, the target's `≃_c`, with
the co-point in the member's place, as the target states. *The signature's values are a
parameter*, `d` with `hd`, as P3's first proof wave chose and the review of #509 approved (item 3:
"The proof parameter d with hd supplies a closed value at each sort, which is exactly the needed
grounding property"), not a sort oracle, whose decoder the proofs do not read; at the generated
types it is `genValue`, with no choice.

**What is not claimed.** The co-points of a type at a larger location, or at a signature with an
empty sort: `copoints` is stated for the generated types at their own site, and `copoints_at` for
any signature with a value of each sort, where every sort is inhabited and no unused sorted
variable can empty an instance set (the review of #480, §3). That the members of `⟦τ⟧` are the
points of `T_τ` (`typeMembers`, IC3): only the closed points are used here.

**Choice.** `instanceSet_of_unifiable`, `exists_value_of_inT_at` and its instance, the lemmas on
families of consumers, on blank stars and on `∅`, the refinement of `ε` and its split
(`starRefinement_consumers_at`, `newSplit_consumers_at` and their instances), and Lemma B's
fixtures use no choice; the instance's substitution lists the guard's variables instead of deciding
them. Every declaration whose statement mentions `~E`, and the theorems that go through F2's RIT
(`equivC_replaceStar`, `psh_iff_of_erasedEquivalent`, whose sort oracle is classical) or Lemma B's
normal form, depend on `Classical.choice`: `erasedEquivalent_disjointUnion_blanks_zero`,
`coPoints_of_shape_at`, `coPoints_of_shape`, `shape_of_coPoints_at`, `shape_of_coPoints`,
`equivC_familyConsumers_discard_at`, `equivC_familyConsumers_discard`, `copoints_at` and
`copoints_holds`. `shape_of_coPoints_at` also decides classically whether a closed point unifies
with a guard.

**Ledger** (plan §4). Scope: base. Generated here: `copoints_at` and `copoints_holds`
(G0.copoints, given S0.*), `equivC_familyConsumers_discard_at` and
`equivC_familyConsumers_discard` (G1.eqc). Support: the lemmas above, on instances and values
(S0.pres, S0.sorts), families of consumers (S0.pres, S0.universe, S0.H3c) and the refinement of
`ε` (S0.psh, S0.H3c), with their general forms; the two directions of G2′ and their general forms
(G0.copoints). Calibration: Lemma B's fixtures and their lemmas (G0.lemmaB). Supplied here:
nothing.

**Imports.** `CaseTyped.ConsumerTests`, for Lemma B (`exists_normalForm`,
`shadowClassCount_of_testLists`, `h3c_point_of_structure`, `pSh_iff_of_count`); `CaseTyped.Roles`,
for the triple-polar identity (`polarGalois_holds`) and the typing of points and of `ε`
(`universeOne_point`, `typed_point`, `typed_discardStar`); `CaseTyped.ErasureInvariance`, for
F2's `~E ⇒ ≃_c` and its verdicts (`equivC_of_erasedEquivalent`, `psh_iff_of_erasedEquivalent`),
and through it `CaseTyped.RelationalInvariance`, for η-ref (`equivC_replaceStar`,
`StarRefinement`, `NewSplit`, `typed_replaceStar`, `evenProfiles_of_agree`) and
`InTWith.subst_inv`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Instances and values -/

section Instances

/-- **The variable occurrences of a term are its variables** (support; ledger S0.pres). -/
theorem mem_varOccurrences_iff {x : Nat} : ∀ {t : Term signature},
    x ∈ varOccurrences t ↔ t.HasVar x := by
  intro t
  induction t with
  | var y =>
      show x ∈ [y] ↔ y = x
      rw [List.mem_singleton]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
  | app head args ih =>
      show x ∈ (List.ofFn fun i => varOccurrences (args i)).flatten ↔ ∃ i, (args i).HasVar x
      rw [List.mem_flatten]
      constructor
      · rintro ⟨l, hl, hx⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        exact ⟨i, (ih i).mp hx⟩
      · rintro ⟨i, hi⟩
        exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (ih i).mpr hi⟩

/-- **A closed value that unifies with a sorted term is one of its instances** (support; ledger
S0.pres), given a value of every sort, for the sorted variables that the term does not hold. No
choice: the term's variables are listed (`varOccurrences`). -/
theorem instanceSet_of_unifiable {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S} {τ : CaseSort S.Base} {g v : Term signature}
    (hg : InT S Γ τ g) (hv : IsValue S τ v) (hu : LocalisedStellar.Unifiable v g) :
    InstanceSet S Γ g v := by
  obtain ⟨α, β, hαβ⟩ := hu
  rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at hαβ
  let θ : Nat → Term signature := fun x =>
    if x ∈ varOccurrences g then β x else
      match Γ x with
      | some s => d s
      | none => .var x
  have hθg : Term.subst θ g = Term.subst β g :=
    Term.subst_congr_hasVar θ β fun x hx => ite_eq_left (mem_varOccurrences_iff.mpr hx)
  refine ⟨θ, fun x s hx => ?_, hθg.trans hαβ.symm⟩
  by_cases hgx : x ∈ varOccurrences g
  · show IsValue S s (if x ∈ varOccurrences g then β x else _)
    rw [ite_eq_left hgx]
    exact InTWith.subst_inv (fun _ _ _ h h' => Option.some.inj (h.1.symm.trans h'.1)) hg
      (hαβ ▸ hv) (mem_varOccurrences_iff.mp hgx) ⟨hx, _, hd s⟩
  · show IsValue S s (if x ∈ varOccurrences g then β x else _)
    rw [ite_eq_right hgx]
    show IsValue S s (match Γ x with | some s => d s | none => .var x)
    rw [hx]
    exact hd s

/-- **An instance of a term unifies with it** (support; ledger S0.pres). -/
theorem unifiable_of_instanceSet {Γ : SortCtx S} {g v : Term signature}
    (h : InstanceSet S Γ g v) : LocalisedStellar.Unifiable v g := by
  obtain ⟨θ, -, rfl⟩ := h
  exact ⟨fun x => .var x, θ, Term.subst_var _⟩

/-- **Every term of a sort has a closed instance it unifies with** (support; ledger S0.pres), over
any sort signature with a value `d s` of each sort `s`: the values at the term's sorted variables.
The general form of `exists_value_of_inT`, moved here, as the signature generalisation asks, from
`CaseTyped.Naturals.InternalCompletenessAt`, where its name is now its alias. No choice. -/
theorem exists_value_of_inT_at {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S} {τ : CaseSort S.Base} {g : Term signature}
    (hg : InT S Γ τ g) : ∃ v, IsValue S τ v ∧ LocalisedStellar.Unifiable v g := by
  let θ : Nat → Term signature := fun x =>
    match Γ x with
    | some s => d s
    | none => .var x
  refine ⟨Term.subst θ g, InTWith.subst hg fun x s hx => ?_, ⟨fun x => .var x, θ, Term.subst_var _⟩⟩
  show IsValue S s (match Γ x with | some s => d s | none => .var x)
  rw [hx.1]
  exact hd s

/-- **A value of each generated type** (support; ledger S0.pres): `caseValue` with no base sort. -/
def genValue (τ : CaseSort genSignature.Base) : Term signature :=
  caseValue (fun b => nomatch (b : Empty)) τ

/-- **It is a value of its type** (support; ledger S0.pres). -/
theorem isValue_genValue (τ : CaseSort genSignature.Base) : IsValue genSignature τ (genValue τ) :=
  isValue_caseValue (fun b => nomatch (b : Empty)) τ

/-- **Every term of a generated type has a closed instance** (support; ledger S0.pres):
`exists_value_of_inT_at` with the generated types' values, `genValue`. -/
theorem exists_value_of_inT {Γ : SortCtx genSignature} {τ : CaseSort genSignature.Base}
    {g : Term signature} (hg : InT genSignature Γ τ g) :
    ∃ v, IsValue genSignature τ v ∧ LocalisedStellar.Unifiable v g :=
  exists_value_of_inT_at isValue_genValue hg

end Instances

section Families

variable {τ : CaseSort S.Base} {o : StableSite} {G : GuardFamily S}

/-- **The consumers of a family, as a list of one-ray stars** (support; ledger S0.pres). -/
theorem familyConsumers_eq (o : StableSite) (G : GuardFamily S) :
    familyConsumers o G = RawConstellation.ofList
      (G.map fun g => unaryStar (LocalisedStellar.siteRay true o g.2)) := by
  unfold familyConsumers consumers
  rw [List.map_map]
  rfl

/-- **The star at `j` of a family's consumers** (support; ledger S0.pres). -/
theorem familyConsumers_apply (o : StableSite) (G : GuardFamily S) (j : Nat) :
    familyConsumers o G j =
      (G[j]?).map fun g => unaryStar (LocalisedStellar.siteRay true o g.2) := by
  rw [familyConsumers_eq]
  exact List.getElem?_map

/-- **The consumer of the `j`-th guard** (support; ledger S0.pres). -/
theorem familyConsumers_of_lt {j : Nat} (hj : j < G.length) :
    familyConsumers o G j = some (unaryStar (LocalisedStellar.siteRay true o (G[j]'hj).2)) := by
  rw [familyConsumers_apply, List.getElem?_eq_getElem hj]
  rfl

/-- **Its one ray** (support; ledger S0.pres). -/
theorem rayRef_familyConsumers_of_lt {j : Nat} (hj : j < G.length) :
    (familyConsumers o G).rayRef j 0 = some (LocalisedStellar.siteRay true o (G[j]'hj).2) := by
  rw [LocalisedStellar.rayRef_of_some (familyConsumers_of_lt hj)]
  rfl

/-- **The rays of a family's consumers** (support; ledger S0.pres): each star's one `+` ray at
`o`, its guard. -/
theorem rayRef_familyConsumers {j p : Nat} {x : Term signature}
    (h : (familyConsumers o G).rayRef j p = some x) :
    p = 0 ∧ ∃ hj : j < G.length, x = LocalisedStellar.siteRay true o (G[j]'hj).2 := by
  have hj : j < G.length := by
    have hs := RawConstellation.isSome_of_rayRef h
    rw [familyConsumers_apply] at hs
    rcases Nat.lt_or_ge j G.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hs
      cases hs
  rw [LocalisedStellar.rayRef_of_some (familyConsumers_of_lt hj)] at h
  split at h
  · rename_i hp
    have hp' : p = 0 := by
      have : p < 1 := hp
      omega
    exact ⟨hp', hj, (Option.some.inj h).symm⟩
  · cases h

/-- **The stars of a family's consumers** (support; ledger S0.pres). -/
theorem occurs_familyConsumers {j : Nat} : Occurs (familyConsumers o G) j ↔ j < G.length := by
  unfold Occurs
  rw [familyConsumers_apply]
  constructor
  · intro hs
    rcases Nat.lt_or_ge j G.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hs
      cases hs
  · intro hj
    rw [List.getElem?_eq_getElem hj]
    rfl

/-- **A well-sorted family's consumers are typed at `{o : τ}`** (support; ledger S0.universe). -/
theorem typed_familyConsumers (hws : WellSortedFamily S τ G) :
    Typed S (Location.single o τ) (familyConsumers o G) := by
  intro k s hs
  have hk : k < G.length := occurs_familyConsumers.mp (by unfold Occurs; rw [hs]; rfl)
  rw [familyConsumers_of_lt hk] at hs
  cases hs
  exact ⟨(G[k]'hk).1, fun _ => .inl ⟨true, o, _, rfl, rfl,
    .inl ⟨τ, ite_eq_left rfl, hws _ (List.getElem_mem hk)⟩⟩⟩

/-- **And in the universe** (support; ledger S0.universe). -/
theorem universeOne_familyConsumers (hws : WellSortedFamily S τ G) :
    UniverseOne (Location.single o τ) (familyConsumers o G) :=
  ⟨typed_familyConsumers hws, G.length, fun _ h => occurs_familyConsumers.mp h⟩

/-- **A family's consumers have no `−` ray** (support; ledger S0.pres). -/
theorem noMinusRayAt_familyConsumers : NoMinusRayAt o (familyConsumers o G) := by
  rintro ⟨j, p, u, h⟩
  obtain ⟨-, _, he⟩ := rayRef_familyConsumers h
  exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1

/-- **Each of them holds a `+` ray at `o`** (support; ledger S0.H3c). -/
theorem holdsPlusAt_familyConsumers {j : Nat} :
    HoldsPlusAt (familyConsumers o G) j o ↔ j < G.length := by
  constructor
  · rintro ⟨p, u, h⟩
    exact (rayRef_familyConsumers h).2.1
  · intro hj
    exact ⟨0, _, rayRef_familyConsumers_of_lt hj⟩

/-- **The ray of a one-ray star** (support; ledger S0.pres). -/
theorem starRayAt_unaryStar {x r : Term signature} {p : Nat}
    (h : starRayAt (unaryStar x) p = some r) : r = x := by
  unfold starRayAt at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **A disjoint family's consumers have a well-shaped split** (support; ledger S0.H3c): one guard
each, pairwise non-unifiable, one split, even profiles. -/
theorem splitsWellShaped_familyConsumers (hws : WellSortedFamily S τ G)
    (hdisj : DisjointFamily S G) :
    SplitsWellShaped (Location.single o τ) (familyConsumers o G) := by
  have hguard : ∀ {k d p g}, GuardAt (familyConsumers o G) k d p g →
      p = 0 ∧ ∃ hk : k < G.length, g = (G[k]'hk).2 := by
    intro k d p g h
    obtain ⟨rfl, hk, he⟩ := rayRef_familyConsumers h
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨rfl, hk, rfl⟩
  have hsite : ∀ {k d}, IsAlternative (Location.single o τ) (familyConsumers o G) k d → d = o :=
    fun ⟨⟨_, hd, _⟩, _⟩ => hd
  refine ⟨fun k d _ p p' g g' h h' => (hguard h).1.trans (hguard h').1.symm, ?_,
    fun k d d' h h' => (hsite h).trans (hsite h').symm, ?_⟩
  · intro k k' d _ _ hne p p' g g' h h'
    obtain ⟨-, hk, rfl⟩ := hguard h
    obtain ⟨-, hk', rfl⟩ := hguard h'
    rcases Nat.lt_or_ge k k' with hlt | hge
    · exact List.pairwise_iff_getElem.mp hdisj k k' hk hk' hlt
    · exact fun hu => List.pairwise_iff_getElem.mp hdisj k' k hk' hk (by omega) hu.symm
  · intro k k' d s s' _ _ hs hs'
    have hk : k < G.length := occurs_familyConsumers.mp (by unfold Occurs; rw [hs]; rfl)
    have hk' : k' < G.length := occurs_familyConsumers.mp (by unfold Occurs; rw [hs']; rfl)
    rw [familyConsumers_of_lt hk] at hs
    rw [familyConsumers_of_lt hk'] at hs'
    cases hs
    cases hs'
    refine evenProfiles_of_agree (L := Location.single o τ) rfl fun p r r' hr hr' => ?_
    rw [starRayAt_unaryStar hr, starRayAt_unaryStar hr']
    exact .inr ⟨true, o, _, _, ⟨τ, rfl, ite_eq_left rfl⟩,
      (hws _ (List.getElem_mem hk)).plainTerm, (hws _ (List.getElem_mem hk')).plainTerm, rfl, rfl⟩

/-- **A family's consumers, listed** (support; ledger G0.lemmaB): all consumers, no blank star.
-/
theorem testLists_familyConsumers :
    TestLists o (familyConsumers o G) (List.range G.length) [] where
  consumers j := by
    rw [List.mem_range]
    exact holdsPlusAt_familyConsumers.symm
  blanks j := by
    constructor
    · intro h
      cases h
    · rintro ⟨hj, hn⟩
      exact (hn (holdsPlusAt_familyConsumers.mpr (occurs_familyConsumers.mp hj))).elim
  nodup := List.nodup_nil

/-- **A point against a well-sorted disjoint family's consumers is a pair of the universe**
(support; ledger S0.universe): H3_c from the family's shape (`h3c_point_of_structure`). -/
theorem pairUniverseCore_familyConsumers {Γ : SortCtx S} {t : Term signature}
    (ht : InT S Γ τ t) (hws : WellSortedFamily S τ G) (hdisj : DisjointFamily S G) :
    PairUniverseCore (Location.single o τ) (point o t) (familyConsumers o G) :=
  ⟨universeOne_point ht, universeOne_familyConsumers hws,
    h3c_point_of_structure (typed_familyConsumers hws) noMinusRayAt_familyConsumers
      (splitsWellShaped_familyConsumers hws hdisj) fun _ _ _ _ _ h h' =>
        (rayRef_familyConsumers h).1.trans (rayRef_familyConsumers h').1.symm⟩

/-- **A point passes a family's consumers when it unifies with a guard** (support; ledger
G0.copoints): Lemma B's count, one class (`shadowClassCount_of_testLists`). -/
theorem psh_point_familyConsumers {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t)
    (hws : WellSortedFamily S τ G) (hdisj : DisjointFamily S G) {g : SortCtx S × Term signature}
    (hg : g ∈ G) (hu : LocalisedStellar.Unifiable t g.2) :
    PSh (Location.single o τ) (point o t) (familyConsumers o G) := by
  have hU := pairUniverseCore_familyConsumers (o := o) ht hws hdisj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hc := (shadowClassCount_of_testLists hU noMinusRayAt_familyConsumers
    testLists_familyConsumers).1 (.inr ⟨i, 0, _, rayRef_familyConsumers_of_lt hi, hu⟩)
  exact (pSh_iff_of_count hU hc).mpr rfl

/-- **The empty test, listed** (support; ledger G0.lemmaB). -/
theorem testLists_empty : TestLists o (emptyConstellation signature) [] [] where
  consumers j := ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
  blanks j := ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
  nodup := List.nodup_nil

/-- **The empty constellation is typed** (support; ledger S0.universe). -/
theorem typed_empty {L : Location S} : Typed S L (emptyConstellation signature) :=
  fun _ _ h => (by cases h)

/-- **A point against `∅` is a pair of the universe** (support; ledger S0.universe). -/
theorem pairUniverseCore_empty {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t) :
    PairUniverseCore (Location.single o τ) (point o t) (emptyConstellation signature) :=
  ⟨universeOne_point ht, ⟨typed_empty, 0, fun _ h => (by cases h)⟩,
    h3c_point_of_structure typed_empty (fun ⟨_, _, _, h⟩ => (by cases h))
      ⟨fun _ _ ⟨_, ⟨_, _, h⟩, _⟩ => (by cases h), fun _ _ _ ⟨_, ⟨_, _, h⟩, _⟩ => (by cases h),
        fun _ _ _ ⟨_, ⟨_, _, h⟩, _⟩ => (by cases h),
        fun _ _ _ _ _ ⟨_, ⟨_, _, h⟩, _⟩ => (by cases h)⟩
      fun _ _ _ _ _ h => (by cases h)⟩

/-- **Every point passes `∅`** (support; ledger G0.copoints): Lemma B's count with `G = ∅` and no
blank star, one class. -/
theorem psh_point_empty {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t) :
    PSh (Location.single o τ) (point o t) (emptyConstellation signature) := by
  have hU := pairUniverseCore_empty (o := o) ht
  have hc := (shadowClassCount_of_testLists hU (fun ⟨_, _, _, h⟩ => (by cases h))
    testLists_empty).1 (.inl rfl)
  exact (pSh_iff_of_count hU hc).mpr rfl

end Families

/-! ## The co-points (G2′) -/

section CoPoints

variable {d : CaseSort S.Base → Term signature} {τ : CaseSort S.Base} {o : StableSite}
  {T : RawConstellation signature}

/-- **The co-points are the tests of the closed points** (support; ledger G0.copoints): the
triple-polar identity (`polarGalois_holds`), as for `ε` (`discardStar_coPoints`). -/
theorem coPoints_iff_testsOf_basis {S : SortSignature} {τ : CaseSort S.Base}
    (T : RawConstellation signature) :
    coPoints τ o T ↔ testsOf (Location.single o τ) (basisPoints S τ o) T := by
  refine (polarGalois_holds S (Location.single o τ)).2.2.2.1 (basisPoints S τ o) ?_ T
  rintro _ ⟨v, hv, rfl⟩
  exact universeOne_point (isValue_iff_inT_none.mp hv)

/-- **No blank star is the empty constellation** (support; ledger S0.interface). -/
theorem blanks_zero : blanks 0 = emptyConstellation signature := by
  funext k
  rfl

/-- **The consumers of no guard are the empty constellation** (support; ledger S0.pres). -/
theorem familyConsumers_nil (o : StableSite) :
    familyConsumers o ([] : GuardFamily S) = emptyConstellation signature := by
  funext k
  rw [familyConsumers_apply]
  rfl

/-- **Adding no blank star changes nothing, up to `~E`** (support; ledger S0.interface). -/
theorem erasedEquivalent_disjointUnion_blanks_zero (Φ : RawConstellation signature) :
    LocalisedStellar.ErasedEquivalent (Φ.disjointUnion (blanks 0)) Φ := by
  rw [blanks_zero]
  exact LocalisedStellar.ErasedEquivalent.of_equivalent
    ⟨RawConstellation.disjointUnion_empty_right Φ⟩

/-- **G2′, (⇐), over any sort signature: `∅` and the exhaustive disjoint families of consumers are
co-points** (support; ledger G0.copoints): every closed point passes them (`psh_point_empty`,
`psh_point_familyConsumers`), and `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`). The
proof reads no signature; `coPoints_of_shape` is its instance at the generated types. -/
theorem coPoints_of_shape_at (hT : TestUniverse (Location.single o τ) T)
    (h : LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
      ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
        DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
        LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) :
    coPoints τ o T := by
  refine (coPoints_iff_testsOf_basis T).mpr ⟨hT, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have ht := isValue_iff_inT_none.mp hv
  have hpv := typed_point (o := o) ht
  rcases h with hE | ⟨G, -, hws, hdisj, hexh, hE⟩
  · exact (psh_iff_of_erasedEquivalent hpv hT.1.1 hpv typed_empty
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr (psh_point_empty ht)
  · obtain ⟨g, hg, hgv⟩ := hexh v hv
    exact (psh_iff_of_erasedEquivalent hpv hT.1.1 hpv (typed_familyConsumers hws)
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr
      (psh_point_familyConsumers ht hws hdisj hg (unifiable_of_instanceSet hgv))

/-- **G2′, (⇒), over any sort signature with a value `d s` of each sort: a co-point is `∅` or an
exhaustive disjoint family of consumers, up to `~E`** (support; ledger G0.copoints; TFa record
7230024791 §1). Every closed point passes it, so it has no `−` ray (`negativeTestRejection_holds`,
at the closed point `d τ`), and Lemma B's normal form and count apply against each closed point.
One shadow class at a closed point that unifies with a guard (`exists_value_of_inT_at`), or at any
closed point with no consumer, leaves no blank star, and then one class at every closed point is
exhaustiveness. The values `d` are all the proof reads of the signature; `shape_of_coPoints` is its
instance at the generated types. -/
theorem shape_of_coPoints_at (hd : ∀ s, IsValue S s (d s)) (hc : coPoints τ o T) :
    TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
          DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) := by
  obtain ⟨hT, hpass⟩ := (coPoints_iff_testsOf_basis T).mp hc
  have hpt : ∀ v, IsValue S τ v →
      PSh (Location.single o τ) (point o v) T := fun v hv => hpass _ ⟨v, hv, rfl⟩
  obtain ⟨v₀, hv₀⟩ : SortInhabited S τ := ⟨d τ, hd τ⟩
  have hm : NoMinusRayAt o T := fun hmin =>
    ((negativeTestRejection_holds S τ o T hT hmin).2 (fun _ => none) v₀
      (isValue_iff_inT_none.mp hv₀)).2 (hpt v₀ hv₀)
  have hU₀ := (hpt v₀ hv₀).1.core
  obtain ⟨cs, bl, G, hl, hws, hdisj, hE, hG0, hGu⟩ :=
    exists_normalForm hT.1 hm hU₀.h3c.splitsTest (guard_unique_of_universe hU₀)
  have hbl : bl.length = 0 := by
    by_cases hcs : cs = []
    · have h := (pSh_iff_of_count hU₀
        ((shadowClassCount_of_testLists hU₀ hm hl).1 (.inl hcs))).mp (hpt v₀ hv₀)
      omega
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil cs hcs
      obtain ⟨q, g, hg⟩ := (hl.consumers j).mp hj
      obtain ⟨-, Γ, hgΓ⟩ := siteRay_of_typed_single hT.1.1 hg
      obtain ⟨v₁, hv₁, hu⟩ := exists_value_of_inT_at hd hgΓ
      have hU₁ := (hpt v₁ hv₁).1.core
      have h := (pSh_iff_of_count hU₁ ((shadowClassCount_of_testLists hU₁ hm hl).1
        (.inr ⟨j, q, g, hg, hu⟩))).mp (hpt v₁ hv₁)
      omega
  have hall : ∀ v, IsValue S τ v →
      cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable v g := by
    intro v hv
    have hUv := (hpt v hv).1.core
    by_cases hc : cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable v g
    · exact hc
    · exfalso
      have h := (pSh_iff_of_count hUv ((shadowClassCount_of_testLists hUv hm hl).2
        ⟨fun h => hc (.inl h), fun j q g hg hu => hc (.inr ⟨j, q, g, hg, hu⟩)⟩)).mp (hpt v hv)
      omega
  have hblnil : bl = [] := List.eq_nil_of_length_eq_zero hbl
  rw [hblnil] at hE
  have hE' := hE.trans (erasedEquivalent_disjointUnion_blanks_zero _)
  refine ⟨hT, ?_⟩
  by_cases hcs : cs = []
  · left
    rw [hG0.mpr hcs, familyConsumers_nil] at hE'
    exact hE'
  · right
    refine ⟨G, fun h => hcs (hG0.mp h), hws, hdisj, fun v hv => ?_, hE'⟩
    rcases hall v hv with h | h
    · exact (hcs h).elim
    · obtain ⟨g, hg, hu⟩ := (hGu v).mpr h
      exact ⟨g, hg, instanceSet_of_unifiable hd (hws g hg) hv hu⟩

end CoPoints

/-! ### At the generated types

The base's statements of G2′'s two directions, unchanged: the instances of `coPoints_of_shape_at`
and `shape_of_coPoints_at` at `genSignature`, whose values are `genValue`. -/

section CoPointsGen

variable {τ : CaseSort genSignature.Base} {o : StableSite} {T : RawConstellation signature}

/-- **G2′, (⇐): `∅` and the exhaustive disjoint families of consumers are co-points** (support;
ledger G0.copoints): every closed point passes them (`psh_point_empty`,
`psh_point_familyConsumers`), and `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`);
`coPoints_of_shape_at` at the generated types. -/
theorem coPoints_of_shape (hT : TestUniverse (Location.single o τ) T)
    (h : LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
      ∃ G : GuardFamily genSignature, G ≠ [] ∧ WellSortedFamily genSignature τ G ∧
        DisjointFamily genSignature G ∧ ExhaustiveFamily genSignature τ G ∧
        LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) :
    coPoints τ o T :=
  coPoints_of_shape_at hT h

/-- **G2′, (⇒): a co-point is `∅` or an exhaustive disjoint family of consumers, up to `~E`**
(support; ledger G0.copoints; TFa record 7230024791 §1): `shape_of_coPoints_at` with the generated
types' values, `genValue`. -/
theorem shape_of_coPoints (hc : coPoints τ o T) :
    TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily genSignature, G ≠ [] ∧ WellSortedFamily genSignature τ G ∧
          DisjointFamily genSignature G ∧ ExhaustiveFamily genSignature τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) :=
  shape_of_coPoints_at isValue_genValue hc

end CoPointsGen

/-! ## Up to `≃_c`, only `∅` and `ε` remain -/

section Eta

variable {d : CaseSort S.Base → Term signature} {τ : CaseSort S.Base} {o : StableSite}
  {G : GuardFamily S}

/-- **The consumers of a family, as refining stars** (support; ledger S0.pres): `[+o(g)]`, one per
guard, in the family's order. -/
def consumerStars (o : StableSite) (G : GuardFamily S) : List (RawStar signature) :=
  G.map fun g => unaryStar (LocalisedStellar.siteRay true o g.2)

/-- **A refining star is a guard's consumer** (support; ledger S0.pres). -/
theorem mem_consumerStars {o : StableSite} {G : GuardFamily S} {σ' : RawStar signature}
    (h : σ' ∈ consumerStars o G) :
    ∃ g ∈ G, σ' = unaryStar (LocalisedStellar.siteRay true o g.2) := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
  exact ⟨g, hg, rfl⟩

/-- **The ray of `ε`'s star** (support; ledger S0.pres). -/
theorem starRayAt_discard {o : StableSite} {p : Nat} {r : Term signature}
    (h : starRayAt (unaryStar (LocalisedStellar.siteRay true o X)) p = some r) :
    p = 0 ∧ r = LocalisedStellar.siteRay true o X := by
  unfold starRayAt at h
  split at h
  · rename_i hp
    exact ⟨by have : p < 1 := hp; omega, (Option.some.inj h).symm⟩
  · cases h

/-- **The consumers of an exhaustive family refine `ε`, over any sort signature with a value `d s`
of each sort** (support; ledger S0.psh; H report ll. 340–355, η-ref; VH report ll. 276–280, repair
1; VIK report l. 106): each has `ε`'s one ray at `o` up to its payload, and the sorted ground
instances agree both ways: a closed value of `τ` is an instance of some guard (exhaustiveness), and
a closed instance of a guard is a value of `τ`. The values give `τ`'s inhabitedness, for `ε`'s
typing (Z2); `starRefinement_consumers` is the instance at the generated types. -/
theorem starRefinement_consumers_at (hd : ∀ s, IsValue S s (d s)) (hne : G ≠ [])
    (hws : WellSortedFamily S τ G) (hexh : ExhaustiveFamily S τ G) :
    StarRefinement (Location.single o τ) (unaryStar (LocalisedStellar.siteRay true o X))
      (consumerStars o G) where
  nonempty := fun h => hne (List.eq_nil_of_length_eq_zero (by
    rw [← List.length_map (f := fun g : SortCtx S × Term signature =>
      unaryStar (LocalisedStellar.siteRay true o g.2))]
    exact congrArg List.length h))
  shape σ' hσ' := by
    obtain ⟨g, hg, rfl⟩ := mem_consumerStars hσ'
    refine ⟨rfl, fun p r r' hr hr' => ?_⟩
    rw [(starRayAt_discard hr).2, starRayAt_unaryStar hr']
    exact .inr ⟨true, o, X, g.2, ⟨τ, rfl, ite_eq_left rfl⟩, plainTerm_X, (hws g hg).plainTerm,
      rfl, rfl⟩
  typed σ' hσ' := by
    obtain ⟨g, hg, rfl⟩ := mem_consumerStars hσ'
    exact ⟨g.1, fun _ => .inl ⟨true, o, g.2, rfl, rfl, .inl ⟨τ, ite_eq_left rfl, hws g hg⟩⟩⟩
  forth ζ hζ := by
    obtain ⟨Γ, hΓ, hcl, -⟩ := hζ
    have hX : InT S Γ τ X := by
      rcases payload_of_rayTyped (hΓ ⟨0, Nat.one_pos⟩) with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
      · have : τ' = τ := Option.some.inj (hτ'.symm.trans (ite_eq_left rfl))
        subst this
        exact hin
      · exact absurd ((show (Location.single o τ).sortAt o = some τ from ite_eq_left rfl).symm.trans
          hn) (fun h => by cases h)
    have hv : IsValue S τ (ζ 0) := hcl 0 τ (InTWith.inv_var hX).1
    obtain ⟨g, hg, θ, hθ, hθg⟩ := hexh _ hv
    let ζ' : Nat → Term signature := fun x =>
      match g.1 x with
      | some _ => θ x
      | none => branchTerm .left
    have hζ'g : Term.subst ζ' g.2 = ζ 0 := by
      rw [← hθg]
      refine Term.subst_congr_hasVar ζ' θ fun x hx => ?_
      obtain ⟨s, hs, -⟩ := InTWith.exists_of_hasVar (hws g hg) hx
      show (match g.1 x with | some _ => θ x | none => branchTerm .left) = θ x
      rw [hs]
    refine ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, ζ', ⟨g.1, fun _ => .inl ⟨true, o, g.2, rfl, rfl,
      .inl ⟨τ, ite_eq_left rfl, hws g hg⟩⟩, fun x s hx => ?_, fun x hx => ?_⟩,
      fun p r r' hr hr' => ?_⟩
    · show IsValue S s (match g.1 x with | some _ => θ x | none => branchTerm .left)
      rw [hx]
      exact hθ x s hx
    · show Term.Ground (match g.1 x with | some _ => θ x | none => branchTerm .left) ∧
        R00Payload S g.1 (match g.1 x with | some _ => θ x | none => branchTerm .left)
      rw [hx]
      exact ⟨ground_branchTerm _, plainTerm_branchTerm _,
        fun y hy => absurd hy ((Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _)) y),
        noGenCtor_branchTerm _⟩
    · obtain ⟨-, rfl⟩ := starRayAt_discard hr
      rw [starRayAt_unaryStar hr', LocalisedStellar.subst_underlying_siteRay _ _ _
        (hws g hg).plainTerm, LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X, hζ'g]
      rfl
  back σ' hσ' ζ' hζ' := by
    obtain ⟨g, hg, rfl⟩ := mem_consumerStars hσ'
    obtain ⟨Γ', hΓ', hcl', -⟩ := hζ'
    have hgΓ : InT S Γ' τ g.2 := by
      rcases payload_of_rayTyped (hΓ' ⟨0, Nat.one_pos⟩) with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
      · have : τ' = τ := Option.some.inj (hτ'.symm.trans (ite_eq_left rfl))
        subst this
        exact hin
      · exact absurd ((show (Location.single o τ).sortAt o = some τ from ite_eq_left rfl).symm.trans
          hn) (fun h => by cases h)
    have hv : IsValue S τ (Term.subst ζ' g.2) :=
      InTWith.subst hgΓ fun x s hx => hcl' x s hx.1
    let Γ : SortCtx S := fun x => if x = 0 then some τ else none
    let ζ : Nat → Term signature := fun x => if x = 0 then Term.subst ζ' g.2 else branchTerm .left
    refine ⟨ζ, ⟨Γ, fun _ => .inl ⟨true, o, X, rfl, rfl, .inl ⟨τ, ite_eq_left rfl,
      InTWith.var ⟨ite_eq_left rfl, ⟨d τ, hd τ⟩⟩⟩⟩, fun x s hx => ?_, fun x hx => ?_⟩,
      fun p r r' hr hr' => ?_⟩
    · by_cases h0 : x = 0
      · subst h0
        have : s = τ := Option.some.inj (hx.symm.trans (ite_eq_left rfl))
        subst this
        exact hv
      · have : Γ x = none := ite_eq_right h0
        rw [this] at hx
        cases hx
    · have h0 : x ≠ 0 := fun h0 => by
        subst h0
        cases hx
      show Term.Ground (if x = 0 then _ else _) ∧ R00Payload S Γ (if x = 0 then _ else _)
      rw [ite_eq_right h0]
      exact ⟨ground_branchTerm _, plainTerm_branchTerm _,
        fun y hy => absurd hy ((Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _)) y),
        noGenCtor_branchTerm _⟩
    · obtain ⟨-, rfl⟩ := starRayAt_discard hr
      rw [starRayAt_unaryStar hr', LocalisedStellar.subst_underlying_siteRay _ _ _
        (hws g hg).plainTerm, LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X]
      rfl

/-- **They make a new split, with disjoint guards, over any sort signature** (support; ledger
S0.H3c; VH's repair 1): the proof reads no signature; `newSplit_consumers` is its instance at the
generated types. -/
theorem newSplit_consumers_at (hdisj : DisjointFamily S G) :
    NewSplit (Location.single o τ) (discardStar o) 0
      (unaryStar (LocalisedStellar.siteRay true o X)) (consumerStars o G) o 0 where
  caseTyped := ⟨τ, rfl, ite_eq_left rfl⟩
  guard := ⟨X, rfl⟩
  onlyGuard _ _ _ _ h := (starRayAt_discard h).1
  keys := .inr fun _ _ _ _ _ _ hp hq => (starRayAt_discard hp).1.trans (starRayAt_discard hq).1.symm
  disjoint i j σi σj πi πj hij hi hj hπi hπj := by
    unfold consumerStars at hi hj
    rw [List.getElem?_map] at hi hj
    obtain ⟨gi, hgi, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨gj, hgj, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (starRayAt_unaryStar hπi)
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (starRayAt_unaryStar hπj)
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hgi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hgj
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact List.pairwise_iff_getElem.mp hdisj i j hi' hj' hlt
    · exact fun hu => List.pairwise_iff_getElem.mp hdisj j i hj' hi' (by omega) hu.symm

/-- **`ε` without its one star is empty** (support; ledger S0.psh). -/
theorem eraseStar_discardStar (o : StableSite) :
    eraseStar (discardStar o) 0 = emptyConstellation signature := by
  funext k
  unfold eraseStar
  cases k with
  | zero => rfl
  | succ k => rfl

/-- **An exhaustive disjoint family of consumers is `≃_c` to `ε`, over any sort signature with a
value `d s` of each sort** (generated; ledger G1.eqc; TFa record 7230024791 §1: "Up to ≃_c only two
remain, ∅ and ε (by η-ref)"; VIK report l. 106): F2's η-ref refines `ε`'s star into the consumers
(`equivC_replaceStar`, `starRefinement_consumers_at`, `newSplit_consumers_at`), and the refined
constellation presents the consumers (`~E ⇒ ≃_c`, `equivC_of_erasedEquivalent`).
`equivC_familyConsumers_discard` is its instance at the generated types. -/
theorem equivC_familyConsumers_discard_at (hd : ∀ s, IsValue S s (d s)) (hne : G ≠ [])
    (hws : WellSortedFamily S τ G) (hdisj : DisjointFamily S G)
    (hexh : ExhaustiveFamily S τ G) :
    EquivC (Location.single o τ) (familyConsumers o G) (discardStar o) := by
  have hε : Typed S (Location.single o τ) (discardStar o) := typed_discardStar ⟨d τ, hd τ⟩
  have hR := starRefinement_consumers_at (o := o) hd hne hws hexh
  have h₁ : EquivC (Location.single o τ) (discardStar o)
      (replaceStar (discardStar o) 0 (consumerStars o G)) :=
    equivC_replaceStar rfl hε hR fun _ => ⟨o, 0, newSplit_consumers_at hdisj⟩
  have hrep : replaceStar (discardStar o) 0 (consumerStars o G) =
      (emptyConstellation signature).disjointUnion (familyConsumers o G) := by
    unfold replaceStar
    rw [eraseStar_discardStar, familyConsumers_eq]
    rfl
  have h₂ : EquivC (Location.single o τ) (replaceStar (discardStar o) 0 (consumerStars o G))
      (familyConsumers o G) := by
    refine equivC_of_erasedEquivalent (typed_replaceStar hε hR) (typed_familyConsumers hws) ?_
    rw [hrep]
    exact LocalisedStellar.ErasedEquivalent.of_equivalent
      ⟨RawConstellation.disjointUnion_empty_left _⟩
  exact (h₁.trans h₂).symm

variable (S) in
/-- **IC2, G2′, over any sort signature with a value `d s` of each sort** (generated; ledger
G0.copoints, given S0.*; TFa record 7230024791 §1; IK report §1.0, l. 137): `copoints` with `S` for
`genSignature`, the statement `CaseTyped.Naturals.Targets` names `copointsAt S`. The classification
is `shape_of_coPoints_at` and `coPoints_of_shape_at`; up to `≃_c`, `∅` by `~E ⇒ ≃_c` and the
families by η-ref (`equivC_familyConsumers_discard_at`). Moved here from
`CaseTyped.Naturals.InternalCompletenessAt`, where its name is now its alias; `copoints_holds` is
its instance at the generated types. -/
theorem copoints_at (hd : ∀ s, IsValue S s (d s)) :
    ∀ (τ : CaseSort S.Base) (o : StableSite) (T : RawConstellation signature),
      (coPoints τ o T ↔ TestUniverse (Location.single o τ) T ∧
        (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
          ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
            DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
            LocalisedStellar.ErasedEquivalent T (familyConsumers o G))) ∧
      (coPoints τ o T → EquivC (Location.single o τ) T (emptyConstellation signature) ∨
        EquivC (Location.single o τ) T (discardStar o)) := by
  intro τ o T
  refine ⟨⟨shape_of_coPoints_at hd, fun ⟨hT, h⟩ => coPoints_of_shape_at hT h⟩, fun hc => ?_⟩
  obtain ⟨hT, hE | ⟨G, hne, hws, hdisj, hexh, hE⟩⟩ := shape_of_coPoints_at hd hc
  · exact .inl (equivC_of_erasedEquivalent hT.1.1 typed_empty hE)
  · exact .inr ((equivC_of_erasedEquivalent hT.1.1 (typed_familyConsumers hws) hE).trans
      (equivC_familyConsumers_discard_at hd hne hws hdisj hexh))

end Eta

/-! ### At the generated types

The base's statements of η-ref's two lemmas, of `≃_c` to `ε` and of IC2, unchanged: the instances
of their general forms at `genSignature`, whose values are `genValue`. -/

section EtaGen

variable {τ : CaseSort genSignature.Base} {o : StableSite} {G : GuardFamily genSignature}

/-- **The consumers of an exhaustive family refine `ε`** (support; ledger S0.psh; H report
ll. 340–355, η-ref; VH report ll. 276–280, repair 1): `starRefinement_consumers_at` with the
generated types' values. -/
theorem starRefinement_consumers (hne : G ≠ []) (hws : WellSortedFamily genSignature τ G)
    (hexh : ExhaustiveFamily genSignature τ G) :
    StarRefinement (Location.single o τ) (unaryStar (LocalisedStellar.siteRay true o X))
      (consumerStars o G) :=
  starRefinement_consumers_at isValue_genValue hne hws hexh

/-- **They make a new split, with disjoint guards** (support; ledger S0.H3c; VH's repair 1):
`newSplit_consumers_at` at the generated types. -/
theorem newSplit_consumers (hdisj : DisjointFamily genSignature G) :
    NewSplit (Location.single o τ) (discardStar o) 0
      (unaryStar (LocalisedStellar.siteRay true o X)) (consumerStars o G) o 0 :=
  newSplit_consumers_at hdisj

/-- **An exhaustive disjoint family of consumers is `≃_c` to `ε`** (generated; ledger G1.eqc;
TFa record 7230024791 §1: "Up to ≃_c only two remain, ∅ and ε (by η-ref)"):
`equivC_familyConsumers_discard_at` with the generated types' values. -/
theorem equivC_familyConsumers_discard (hne : G ≠ []) (hws : WellSortedFamily genSignature τ G)
    (hdisj : DisjointFamily genSignature G) (hexh : ExhaustiveFamily genSignature τ G) :
    EquivC (Location.single o τ) (familyConsumers o G) (discardStar o) :=
  equivC_familyConsumers_discard_at isValue_genValue hne hws hdisj hexh

/-- **IC2, G2′, proved** (generated; ledger G0.copoints, given S0.*; TFa record 7230024791 §1):
`copoints`, which is `copoints_at` at the generated types, with their values `genValue`. The
classification is `shape_of_coPoints` and `coPoints_of_shape`; up to `≃_c`, `∅` by `~E ⇒ ≃_c` and
the families by η-ref (`equivC_familyConsumers_discard`). -/
theorem copoints_holds : copoints := copoints_at genSignature isValue_genValue

end EtaGen

/-! ## Blank stars, and Lemma B's fixtures -/

section Blanks

variable {τ : CaseSort S.Base} {o : StableSite}

/-- **Blank stars have no ray** (support; ledger S0.interface). -/
theorem rayRef_blanks (k j p : Nat) : (blanks k).rayRef j p = none := by
  by_cases h : j < k
  · rw [LocalisedStellar.rayRef_of_some
      (show blanks k j = some blankStar by rw [blanks_apply, ite_eq_left h])]
    exact dite_eq_right (Nat.not_lt_zero p)
  · unfold RawConstellation.rayRef
    rw [blanks_apply, ite_eq_right h]

/-- **The stars of `k` blank stars** (support; ledger S0.interface). -/
theorem occurs_blanks {k j : Nat} : Occurs (blanks k) j ↔ j < k := by
  unfold Occurs
  rw [blanks_apply]
  by_cases h : j < k
  · rw [ite_eq_left h]
    exact iff_of_true rfl h
  · rw [ite_eq_right h]
    exact iff_of_false (by decide) h

/-- **A point against blank stars is a pair of the universe** (support; ledger S0.universe). -/
theorem pairUniverseCore_blanks {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t)
    (k : Nat) :
    PairUniverseCore (Location.single o τ) (point o t) (blanks k) :=
  ⟨universeOne_point ht, ⟨typed_blanks k, k, fun _ h => occurs_blanks.mp h⟩,
    h3c_point_of_structure (typed_blanks k)
      (fun ⟨j, p, u, h⟩ => by rw [rayRef_blanks] at h; cases h)
      ⟨fun _ _ ⟨_, ⟨p, u, h⟩, _⟩ => (by rw [rayRef_blanks] at h; cases h),
        fun _ _ _ ⟨_, ⟨p, u, h⟩, _⟩ => (by rw [rayRef_blanks] at h; cases h),
        fun _ _ _ ⟨_, ⟨p, u, h⟩, _⟩ => (by rw [rayRef_blanks] at h; cases h),
        fun _ _ _ _ _ ⟨_, ⟨p, u, h⟩, _⟩ => (by rw [rayRef_blanks] at h; cases h)⟩
      fun j q _ _ _ h _ => (by rw [rayRef_blanks] at h; cases h)⟩

/-- **Blank stars, listed** (support; ledger G0.lemmaB): no consumer. -/
theorem testLists_blanks (k : Nat) : TestLists o (blanks k) [] (List.range k) where
  consumers j := ⟨fun h => (by cases h), fun ⟨p, u, h⟩ => (by rw [rayRef_blanks] at h; cases h)⟩
  blanks j := by
    rw [List.mem_range]
    exact ⟨fun h => ⟨occurs_blanks.mpr h,
      fun ⟨p, u, h'⟩ => (by rw [rayRef_blanks] at h'; cases h')⟩,
      fun h => occurs_blanks.mp h.1⟩
  nodup := range_nodup k

end Blanks

namespace Fixtures

section LemmaB

variable {τ : CaseSort S.Base} {o : StableSite} {g : SortCtx S × Term signature}

/-- **The rays of one consumer beside a blank star** (calibration; ledger G0.lemmaB): the
consumer's. -/
theorem rayRef_consumerBlank {j p : Nat} {x : Term signature}
    (h : ((familyConsumers o [g]).disjointUnion (blanks 1)).rayRef j p = some x) :
    j = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true o g.2 := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · rename_i hj
    obtain ⟨hp, hj', rfl⟩ := rayRef_familyConsumers h
    have hj0 : j / 2 = 0 := by
      have : j / 2 < 1 := hj'
      omega
    refine ⟨by omega, hp, ?_⟩
    simp only [hj0]
    rfl
  · rw [rayRef_blanks] at h
    cases h

/-- **Its stars** (calibration; ledger G0.lemmaB). -/
theorem occurs_consumerBlank {j : Nat}
    (h : Occurs ((familyConsumers o [g]).disjointUnion (blanks 1)) j) : j = 0 ∨ j = 1 := by
  have h' : (if j % 2 = 0 then familyConsumers o [g] (j / 2) else blanks 1 (j / 2)).isSome = true :=
    h
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h'
    have := occurs_familyConsumers.mp h'
    exact .inl (by have : j / 2 < 1 := this; omega)
  · rw [ite_eq_right hj] at h'
    have := occurs_blanks.mp h'
    exact .inr (by omega)

/-- **A point against one consumer beside a blank star is a pair of the universe** (calibration;
ledger G0.lemmaB). -/
theorem pairUniverseCore_consumerBlank {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t)
    (hg : InT S g.1 τ g.2) :
    PairUniverseCore (Location.single o τ) (point o t)
      ((familyConsumers o [g]).disjointUnion (blanks 1)) := by
  have hws : WellSortedFamily S τ [g] := fun g' hg' => by
    rw [List.mem_singleton.mp hg']
    exact hg
  have hty : Typed S (Location.single o τ) ((familyConsumers o [g]).disjointUnion (blanks 1)) := by
    intro j s hs
    by_cases hj : j % 2 = 0
    · exact typed_familyConsumers (o := o) hws (j / 2) s
        (by have := hs; unfold RawConstellation.disjointUnion at this; rwa [ite_eq_left hj] at this)
    · exact typed_blanks 1 (j / 2) s
        (by
          have := hs
          unfold RawConstellation.disjointUnion at this
          rwa [ite_eq_right hj] at this)
  have hnoalt : ∀ k d, ¬ IsAlternative (Location.single o τ)
      ((familyConsumers o [g]).disjointUnion (blanks 1)) k d := by
    rintro k d ⟨-, ⟨p, u, h⟩, k', hk', p', u', h'⟩
    exact hk' ((rayRef_consumerBlank h').1.trans (rayRef_consumerBlank h).1.symm)
  refine ⟨universeOne_point ht, ⟨hty, 2, fun j h => ?_⟩, h3c_point_of_structure hty
    (fun ⟨j, p, u, h⟩ => Bool.noConfusion (LocalisedStellar.siteRay_inj
      (rayRef_consumerBlank h).2.2).1)
    ⟨fun k d hk => (hnoalt k d hk).elim, fun k _ d hk => (hnoalt k d hk).elim,
      fun k d _ hk => (hnoalt k d hk).elim, fun k _ d _ _ hk => (hnoalt k d hk).elim⟩
    fun _ _ _ _ _ h h' => (rayRef_consumerBlank h).2.1.trans (rayRef_consumerBlank h').2.1.symm⟩
  rcases occurs_consumerBlank h with rfl | rfl <;> decide

/-- **One consumer beside a blank star, listed** (calibration; ledger G0.lemmaB). -/
theorem testLists_consumerBlank :
    TestLists o ((familyConsumers o [g]).disjointUnion (blanks 1)) [0] [1] where
  consumers j := by
    constructor
    · intro hj
      rw [List.mem_singleton.mp hj]
      refine ⟨0, g.2, ?_⟩
      rw [RawConstellation.rayRef_disjointUnion, ite_eq_left rfl]
      exact rayRef_familyConsumers_of_lt (G := [g]) Nat.one_pos
    · rintro ⟨p, u, h⟩
      rw [(rayRef_consumerBlank h).1]
      exact List.mem_singleton.mpr rfl
  blanks j := by
    constructor
    · intro hj
      rw [List.mem_singleton.mp hj]
      refine ⟨by show (blanks 1 0).isSome = true; rfl, fun ⟨p, u, h⟩ => ?_⟩
      exact absurd (rayRef_consumerBlank h).1 (by decide)
    · rintro ⟨hocc, hn⟩
      rcases occurs_consumerBlank hocc with rfl | rfl
      · exact (hn ⟨0, g.2, by
          rw [RawConstellation.rayRef_disjointUnion, ite_eq_left rfl]
          exact rayRef_familyConsumers_of_lt (G := [g]) Nat.one_pos⟩).elim
      · exact List.mem_singleton.mpr rfl
  nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

end LemmaB

/-- **`inl ⋆` is a term of `2`** (calibration; ledger G0.lemmaB). -/
theorem inT_inl_two : InT genSignature (fun _ => none) two (inlTerm unitTerm) :=
  InTWith.inl InTWith.unit

/-- **`inr ⋆` is a term of `2`** (calibration; ledger G0.lemmaB). -/
theorem inT_inr_two : InT genSignature (fun _ => none) two (inrTerm unitTerm) :=
  InTWith.inr InTWith.unit

/-- **`inl ⋆` and `inr ⋆` do not unify** (calibration; ledger G0.lemmaB). -/
theorem not_unifiable_inl_inr :
    ¬ LocalisedStellar.Unifiable (inlTerm unitTerm) (inrTerm unitTerm) := by
  rintro ⟨α, β, h⟩
  rw [LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (isValue_iff_inT_none.mpr inT_inl_two)),
    LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (isValue_iff_inT_none.mpr inT_inr_two))] at h
  exact absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) h).1 (by decide)

/-- **The guard `inl ⋆`** (calibration; ledger G0.lemmaB). -/
abbrev guardInl : SortCtx genSignature × Term signature := (fun _ => none, inlTerm unitTerm)

/-- **The guard `inr ⋆`** (calibration; ledger G0.lemmaB). -/
abbrev guardInr : SortCtx genSignature × Term signature := (fun _ => none, inrTerm unitTerm)

/-- **`[inl ⋆]` is well-sorted at `2`** (calibration; ledger G0.lemmaB). -/
theorem wellSorted_inl : WellSortedFamily genSignature two [guardInl] := fun g hg => by
  rw [List.mem_singleton.mp hg]
  exact inT_inl_two

/-- **`[inr ⋆]` is well-sorted at `2`** (calibration; ledger G0.lemmaB). -/
theorem wellSorted_inr : WellSortedFamily genSignature two [guardInr] := fun g hg => by
  rw [List.mem_singleton.mp hg]
  exact inT_inr_two

/-- **`[inl ⋆, inr ⋆]` is well-sorted at `2`** (calibration; ledger G0.lemmaB). -/
theorem wellSorted_inl_inr : WellSortedFamily genSignature two [guardInl, guardInr] :=
  fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact inT_inl_two
    · rw [List.mem_singleton.mp hg]
      exact inT_inr_two

/-- **`[inl ⋆, inr ⋆]` is disjoint** (calibration; ledger G0.lemmaB). -/
theorem disjoint_inl_inr : DisjointFamily genSignature [guardInl, guardInr] :=
  .cons (fun g hg => by rw [List.mem_singleton.mp hg]; exact not_unifiable_inl_inr)
    (List.pairwise_singleton _ _)

/-- **A test whose rays are `+o(inr ⋆)` has no guard unifying with `inl ⋆`** (calibration; ledger
G0.lemmaB). -/
theorem not_unifiable_guard_inr {T : RawConstellation signature}
    (hT : ∀ {j q x}, T.rayRef j q = some x → x = LocalisedStellar.siteRay true (rootSite 1)
      (inrTerm unitTerm)) :
    ∀ j q g, GuardAt T j (rootSite 1) q g → ¬ LocalisedStellar.Unifiable (inlTerm unitTerm) g := by
  intro j q g h
  obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (hT h)
  exact not_unifiable_inl_inr

/-- **Lemma B's six pairs, with their counts** (calibration; ledger G0.lemmaB): each in the pair's
universe, with the count of `fixtureLemmaBCounts`, by Lemma B's count
(`shadowClassCount_of_testLists`). -/
theorem lemmaB_fixturePairs :
    (PairUniverseCore (Location.single (rootSite 1) two) pointInl
        (consumers (rootSite 1) [inlTerm unitTerm]) ∧
      ShadowClassCount (Location.single (rootSite 1) two) pointInl
        (consumers (rootSite 1) [inlTerm unitTerm]) 1) ∧
    (PairUniverseCore (Location.single (rootSite 1) two) pointInl
        (consumers (rootSite 1) [inrTerm unitTerm]) ∧
      ShadowClassCount (Location.single (rootSite 1) two) pointInl
        (consumers (rootSite 1) [inrTerm unitTerm]) 0) ∧
    (PairUniverseCore (Location.single (rootSite 1) two) pointInl
        ((consumers (rootSite 1) [inrTerm unitTerm]).disjointUnion (blanks 1)) ∧
      ShadowClassCount (Location.single (rootSite 1) two) pointInl
        ((consumers (rootSite 1) [inrTerm unitTerm]).disjointUnion (blanks 1)) 1) ∧
    (PairUniverseCore (Location.single (rootSite 1) two) pointInl (blanks 1) ∧
      ShadowClassCount (Location.single (rootSite 1) two) pointInl (blanks 1) 2) ∧
    (PairUniverseCore (Location.single (rootSite 1) two) pointInl
        (emptyConstellation signature) ∧
      ShadowClassCount (Location.single (rootSite 1) two) pointInl
        (emptyConstellation signature) 1) ∧
    (PairUniverseCore (Location.single (rootSite 1) two) pointInl
        (consumers (rootSite 1) [inlTerm unitTerm, inrTerm unitTerm]) ∧
      ShadowClassCount (Location.single (rootSite 1) two) pointInl
        (consumers (rootSite 1) [inlTerm unitTerm, inrTerm unitTerm]) 1) := by
  have hu : LocalisedStellar.Unifiable (inlTerm unitTerm) (inlTerm unitTerm) :=
    ⟨fun x => .var x, fun x => .var x, rfl⟩
  have h₁ := pairUniverseCore_familyConsumers (o := rootSite 1) inT_inl_two wellSorted_inl
    (List.pairwise_singleton _ _)
  have h₂ := pairUniverseCore_familyConsumers (o := rootSite 1) inT_inl_two wellSorted_inr
    (List.pairwise_singleton _ _)
  have h₃ := pairUniverseCore_consumerBlank (o := rootSite 1) inT_inl_two (g := guardInr)
    inT_inr_two
  have h₄ := pairUniverseCore_blanks (o := rootSite 1) inT_inl_two 1
  have h₅ := pairUniverseCore_empty (o := rootSite 1) inT_inl_two
  have h₆ := pairUniverseCore_familyConsumers (o := rootSite 1) inT_inl_two wellSorted_inl_inr
    disjoint_inl_inr
  refine ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩, ⟨h₃, ?_⟩, ⟨h₄, ?_⟩, ⟨h₅, ?_⟩, ⟨h₆, ?_⟩⟩
  · exact (shadowClassCount_of_testLists h₁ noMinusRayAt_familyConsumers
      testLists_familyConsumers).1 (.inr ⟨0, 0, _, rayRef_familyConsumers_of_lt Nat.one_pos, hu⟩)
  · exact (shadowClassCount_of_testLists h₂ noMinusRayAt_familyConsumers
      testLists_familyConsumers).2 ⟨List.cons_ne_nil _ _, not_unifiable_guard_inr fun h => by
        obtain ⟨-, hj, rfl⟩ := rayRef_familyConsumers h
        have : _ = 0 := Nat.lt_one_iff.mp hj
        subst this
        rfl⟩
  · exact (shadowClassCount_of_testLists h₃
      (fun ⟨j, p, u, h⟩ => Bool.noConfusion (LocalisedStellar.siteRay_inj
        (rayRef_consumerBlank h).2.2).1) testLists_consumerBlank).2
      ⟨List.cons_ne_nil _ _, not_unifiable_guard_inr fun h => (rayRef_consumerBlank h).2.2⟩
  · exact (shadowClassCount_of_testLists h₄
      (fun ⟨j, p, u, h⟩ => by rw [rayRef_blanks] at h; cases h) (testLists_blanks 1)).1
      (.inl rfl)
  · exact (shadowClassCount_of_testLists h₅ (fun ⟨_, _, _, h⟩ => (by cases h))
      testLists_empty).1 (.inl rfl)
  · exact (shadowClassCount_of_testLists h₆ noMinusRayAt_familyConsumers
      testLists_familyConsumers).1 (.inr ⟨0, 0, _, rayRef_familyConsumers_of_lt (by decide), hu⟩)

/-- **Lemma B's counts, proved** (calibration; ledger G0.lemmaB; `fixtureLemmaBCounts`). -/
theorem fixtureLemmaBCounts_holds : fixtureLemmaBCounts :=
  let ⟨⟨_, c₁⟩, ⟨_, c₂⟩, ⟨_, c₃⟩, ⟨_, c₄⟩, ⟨_, c₅⟩, ⟨_, c₆⟩⟩ := lemmaB_fixturePairs
  ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩

/-- **Lemma B's verdicts, proved** (calibration; ledger G0.lemmaB; `fixtureLemmaBVerdicts`): a pair
of the universe passes exactly when its count is one (`pSh_iff_of_count`). -/
theorem fixtureLemmaBVerdicts_holds : fixtureLemmaBVerdicts := by
  obtain ⟨⟨h₁, c₁⟩, ⟨h₂, c₂⟩, ⟨h₃, c₃⟩, ⟨h₄, c₄⟩, ⟨h₅, c₅⟩, ⟨h₆, c₆⟩⟩ := lemmaB_fixturePairs
  exact ⟨(pSh_iff_of_count h₁ c₁).mpr rfl, fun h => absurd ((pSh_iff_of_count h₂ c₂).mp h)
    (by decide), (pSh_iff_of_count h₃ c₃).mpr rfl, fun h => absurd ((pSh_iff_of_count h₄ c₄).mp h)
    (by decide), (pSh_iff_of_count h₅ c₅).mpr rfl, (pSh_iff_of_count h₆ c₆).mpr rfl⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
