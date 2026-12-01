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
`CaseTyped.Targets`, on the generated types (`genSignature`), at a type's own site `{o : τ}`.

**What it proves.**
- *The co-points are the tests of the closed points* (`coPoints_iff_testsOf_basis`), by the
  triple-polar identity of the role swaps (`polarGalois_holds`); so the co-points are read against
  the closed points, which Lemma B counts.
- *G2′, (⇒)* (`shape_of_coPoints`): a co-point is `~E` to `∅` or to an exhaustive disjoint family of
  consumers. It has no `−` ray, since a closed point passes it (`negativeTestRejection_holds`; the
  generated types are inhabited, `sortInhabited_gen`), so Lemma B's normal form and count apply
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
  presents them (`equivC_familyConsumers_discard`).
- `copoints_holds`: `copoints`.

**Choices made here.** None: these are proofs of `copoints` about the definitions of
`CaseTyped.Targets`, unchanged. The co-points are compared by `EquivC`, the target's `≃_c`, with
the co-point in the member's place, as the target states.

**What is not claimed.** The co-points of a type at a larger location, or with base sorts: the
target is stated for the generated types at their own site, where every sort is inhabited and no
unused sorted variable can empty an instance set (the review of #480, §3). That the members of
`⟦τ⟧` are the points of `T_τ` (`typeMembers`, IC3): only the closed points are used here.

**Choice.** `instanceSet_of_unifiable`, the lemmas on families of consumers and on `∅`, the
refinement of `ε` and its split use no choice; the instance's substitution lists the guard's
variables instead of deciding them. Every declaration whose statement mentions `~E`, and the
theorems that go through F2's RIT (`equivC_replaceStar`, `psh_iff_of_erasedEquivalent`, whose
sort oracle is classical) or Lemma B's normal form, depend on `Classical.choice`:
`erasedEquivalent_disjointUnion_blanks_zero`, `coPoints_of_shape`, `shape_of_coPoints`,
`equivC_familyConsumers_discard` and `copoints_holds`. `shape_of_coPoints` also decides classically
whether a closed point unifies with a guard.

**Ledger** (plan §4). Scope: base. Generated here: `copoints_holds` (G0.copoints, given S0.*) and
`equivC_familyConsumers_discard` (G1.eqc). Support: the lemmas above, on instances and values
(S0.pres, S0.sorts), families of consumers (S0.pres, S0.universe, S0.H3c), `≃_c` (S0.interface)
and the refinement of `ε` (S0.psh, S0.H3c); the two directions of G2′ (G0.copoints). Supplied here:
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

/-- **A value of each generated type** (support; ledger S0.pres): `caseValue` with no base sort. -/
def genValue (τ : CaseSort genSignature.Base) : Term signature :=
  caseValue (fun b => nomatch (b : Empty)) τ

/-- **It is a value of its type** (support; ledger S0.pres). -/
theorem isValue_genValue (τ : CaseSort genSignature.Base) : IsValue genSignature τ (genValue τ) :=
  isValue_caseValue (fun b => nomatch (b : Empty)) τ

/-- **Every generated type is inhabited** (support; ledger S0.sorts). -/
theorem sortInhabited_gen (τ : CaseSort genSignature.Base) : SortInhabited genSignature τ :=
  ⟨_, isValue_genValue τ⟩

/-- **Every term of a generated type has a closed instance** (support; ledger S0.pres). -/
theorem exists_value_of_inT {Γ : SortCtx genSignature} {τ : CaseSort genSignature.Base}
    {g : Term signature} (hg : InT genSignature Γ τ g) :
    ∃ v, IsValue genSignature τ v ∧ LocalisedStellar.Unifiable v g := by
  let θ : Nat → Term signature := fun x =>
    match Γ x with
    | some s => genValue s
    | none => .var x
  refine ⟨Term.subst θ g, InTWith.subst hg fun x s hx => ?_, ⟨fun x => .var x, θ, Term.subst_var _⟩⟩
  show IsValue genSignature s (match Γ x with | some s => genValue s | none => .var x)
  rw [hx.1]
  exact isValue_genValue s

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

variable {τ : CaseSort genSignature.Base} {o : StableSite} {T : RawConstellation signature}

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

/-- **G2′, (⇐): `∅` and the exhaustive disjoint families of consumers are co-points** (support;
ledger G0.copoints): every closed point passes them (`psh_point_empty`,
`psh_point_familyConsumers`), and `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`). -/
theorem coPoints_of_shape (hT : TestUniverse (Location.single o τ) T)
    (h : LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
      ∃ G : GuardFamily genSignature, G ≠ [] ∧ WellSortedFamily genSignature τ G ∧
        DisjointFamily genSignature G ∧ ExhaustiveFamily genSignature τ G ∧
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

/-- **G2′, (⇒): a co-point is `∅` or an exhaustive disjoint family of consumers, up to `~E`**
(support; ledger G0.copoints; TFa record 7230024791 §1). Every closed point passes it, so it has no
`−` ray (`negativeTestRejection_holds`), and Lemma B's normal form and count apply against each
closed point. One shadow class at a closed point that unifies with a guard (or at any closed point,
with no consumer) leaves no blank star, and then one class at every closed point is exhaustiveness.
-/
theorem shape_of_coPoints (hc : coPoints τ o T) :
    TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily genSignature, G ≠ [] ∧ WellSortedFamily genSignature τ G ∧
          DisjointFamily genSignature G ∧ ExhaustiveFamily genSignature τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) := by
  obtain ⟨hT, hpass⟩ := (coPoints_iff_testsOf_basis T).mp hc
  have hpt : ∀ v, IsValue genSignature τ v →
      PSh (Location.single o τ) (point o v) T := fun v hv => hpass _ ⟨v, hv, rfl⟩
  obtain ⟨v₀, hv₀⟩ := sortInhabited_gen τ
  have hm : NoMinusRayAt o T := fun hmin =>
    ((negativeTestRejection_holds genSignature τ o T hT hmin).2 (fun _ => none) v₀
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
      obtain ⟨v₁, hv₁, hu⟩ := exists_value_of_inT hgΓ
      have hU₁ := (hpt v₁ hv₁).1.core
      have h := (pSh_iff_of_count hU₁ ((shadowClassCount_of_testLists hU₁ hm hl).1
        (.inr ⟨j, q, g, hg, hu⟩))).mp (hpt v₁ hv₁)
      omega
  have hall : ∀ v, IsValue genSignature τ v →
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
      exact ⟨g, hg, instanceSet_of_unifiable isValue_genValue (hws g hg) hv hu⟩


end CoPoints

/-! ## Up to `≃_c`, only `∅` and `ε` remain -/

section Eta

variable {τ : CaseSort genSignature.Base} {o : StableSite} {G : GuardFamily genSignature}

/-- **`≃_c` is symmetric** (support; ledger S0.interface). -/
theorem EquivC.symm {S : SortSignature} {L : Location S} {f g : RawConstellation signature}
    (h : EquivC L f g) : EquivC L g f :=
  fun T hT => (h T hT).symm

/-- **`≃_c` is transitive** (support; ledger S0.interface). -/
theorem EquivC.trans {S : SortSignature} {L : Location S} {f g k : RawConstellation signature}
    (h : EquivC L f g) (h' : EquivC L g k) : EquivC L f k :=
  fun T hT => (h T hT).trans (h' T hT)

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

/-- **The consumers of an exhaustive family refine `ε`** (support; ledger S0.psh; H report
ll. 340–355, η-ref; VH report ll. 276–280, repair 1): each has `ε`'s one ray at `o` up to its
payload, and the sorted ground instances agree both ways: a closed value of `τ` is an instance of
some guard (exhaustiveness), and a closed instance of a guard is a value of `τ`. -/
theorem starRefinement_consumers (hne : G ≠ []) (hws : WellSortedFamily genSignature τ G)
    (hexh : ExhaustiveFamily genSignature τ G) :
    StarRefinement (Location.single o τ) (unaryStar (LocalisedStellar.siteRay true o X))
      (consumerStars o G) where
  nonempty := fun h => hne (List.eq_nil_of_length_eq_zero (by
    rw [← List.length_map (f := fun g : SortCtx genSignature × Term signature =>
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
    have hX : InT genSignature Γ τ X := by
      rcases payload_of_rayTyped (hΓ ⟨0, Nat.one_pos⟩) with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
      · have : τ' = τ := Option.some.inj (hτ'.symm.trans (ite_eq_left rfl))
        subst this
        exact hin
      · exact absurd ((show (Location.single o τ).sortAt o = some τ from ite_eq_left rfl).symm.trans
          hn) (fun h => by cases h)
    have hv : IsValue genSignature τ (ζ 0) := hcl 0 τ (InTWith.inv_var hX).1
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
    · show IsValue genSignature s (match g.1 x with | some _ => θ x | none => branchTerm .left)
      rw [hx]
      exact hθ x s hx
    · show Term.Ground (match g.1 x with | some _ => θ x | none => branchTerm .left) ∧
        R00Payload genSignature g.1 (match g.1 x with | some _ => θ x | none => branchTerm .left)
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
    have hgΓ : InT genSignature Γ' τ g.2 := by
      rcases payload_of_rayTyped (hΓ' ⟨0, Nat.one_pos⟩) with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
      · have : τ' = τ := Option.some.inj (hτ'.symm.trans (ite_eq_left rfl))
        subst this
        exact hin
      · exact absurd ((show (Location.single o τ).sortAt o = some τ from ite_eq_left rfl).symm.trans
          hn) (fun h => by cases h)
    have hv : IsValue genSignature τ (Term.subst ζ' g.2) :=
      InTWith.subst hgΓ fun x s hx => hcl' x s hx.1
    let Γ : SortCtx genSignature := fun x => if x = 0 then some τ else none
    let ζ : Nat → Term signature := fun x => if x = 0 then Term.subst ζ' g.2 else branchTerm .left
    refine ⟨ζ, ⟨Γ, fun _ => .inl ⟨true, o, X, rfl, rfl, .inl ⟨τ, ite_eq_left rfl,
      InTWith.var ⟨ite_eq_left rfl, sortInhabited_gen τ⟩⟩⟩, fun x s hx => ?_, fun x hx => ?_⟩,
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
      show Term.Ground (if x = 0 then _ else _) ∧ R00Payload genSignature Γ (if x = 0 then _ else _)
      rw [ite_eq_right h0]
      exact ⟨ground_branchTerm _, plainTerm_branchTerm _,
        fun y hy => absurd hy ((Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _)) y),
        noGenCtor_branchTerm _⟩
    · obtain ⟨-, rfl⟩ := starRayAt_discard hr
      rw [starRayAt_unaryStar hr', LocalisedStellar.subst_underlying_siteRay _ _ _
        (hws g hg).plainTerm, LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X]
      rfl

/-- **They make a new split, with disjoint guards** (support; ledger S0.H3c; VH's repair 1). -/
theorem newSplit_consumers (hdisj : DisjointFamily genSignature G) :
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

/-- **An exhaustive disjoint family of consumers is `≃_c` to `ε`** (generated; ledger G1.eqc;
TFa record 7230024791 §1: "Up to ≃_c only two remain, ∅ and ε (by η-ref)"): F2's η-ref refines
`ε`'s star into the consumers (`equivC_replaceStar`), and the refined constellation presents the
consumers (`~E ⇒ ≃_c`, `equivC_of_erasedEquivalent`). -/
theorem equivC_familyConsumers_discard (hne : G ≠ []) (hws : WellSortedFamily genSignature τ G)
    (hdisj : DisjointFamily genSignature G) (hexh : ExhaustiveFamily genSignature τ G) :
    EquivC (Location.single o τ) (familyConsumers o G) (discardStar o) := by
  have hε : Typed genSignature (Location.single o τ) (discardStar o) :=
    typed_discardStar (sortInhabited_gen τ)
  have hR := starRefinement_consumers (o := o) hne hws hexh
  have h₁ : EquivC (Location.single o τ) (discardStar o)
      (replaceStar (discardStar o) 0 (consumerStars o G)) :=
    equivC_replaceStar rfl hε hR fun _ => ⟨o, 0, newSplit_consumers hdisj⟩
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

/-- **IC2, G2′, proved** (generated; ledger G0.copoints, given S0.*; TFa record 7230024791 §1):
`copoints`. The classification is `shape_of_coPoints` and `coPoints_of_shape`; up to `≃_c`, `∅`
by `~E ⇒ ≃_c` and the families by η-ref (`equivC_familyConsumers_discard`). -/
theorem copoints_holds : copoints := by
  intro τ o T
  refine ⟨⟨shape_of_coPoints, fun ⟨hT, h⟩ => coPoints_of_shape hT h⟩, fun hc => ?_⟩
  obtain ⟨hT, hE | ⟨G, hne, hws, hdisj, hexh, hE⟩⟩ := shape_of_coPoints hc
  · exact .inl (equivC_of_erasedEquivalent hT.1.1 typed_empty hE)
  · exact .inr ((equivC_of_erasedEquivalent hT.1.1 (typed_familyConsumers hws) hE).trans
      (equivC_familyConsumers_discard hne hws hdisj hexh))


end Eta

end TranscendentalSyntax.MLL.CaseTyped
