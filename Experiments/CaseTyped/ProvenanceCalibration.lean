import Experiments.CaseTyped.CompositionCalibration

/-!
# R_c⁺: provenance in composites, a calibration (HD3d and HD3e of #58's H-track)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean two hand fixtures of the H-track's
HD3 record (#58 comment 7327598315), as its "Next formalisation priorities", item 1, asks: "Small
fixture of HD3d/e using actual #496 execution coverage and star relations: counts 1 vs 3, failed
split condition, presentation-relative collapse". They are negative fixtures and regressions for
the composition of `CaseTyped.Composition` (#496), at the generated types `1` and `2 = 1 + 1`, `a`
and `b` being the values `inl ⋆` and `inr ⋆` of `2` (`genValues_two`). After the review of #501, it
also checks, through the per-star composition of #503 (`composite_perStarArrows`), HD3d's raw right
continuation and one bundled HD3d statement (its item 5), and HD3e's corollary that the two
composites are not `≃_c` (its item 2); and its occurrence lemmas are proved through that API (its
item 3).

**What it proves.** Every statement about a composite is for every execution (every
`CompositeExecution`; for the classes, every representative family that `IsExecution` admits), with
an execution's existence under `HMGU` a separate clause, so that nothing holds by vacuity; and it
counts actual occurrences (`E.Occurrence`), not shadows or distinct residual terms.
- *HD3d: whether a composite is admissible depends on its bracketing.* The factors
  `f = [+i(⋆), −o(a)]` at `1 → 2` (`calConstInl`), `g = [+i(a), −o(a)] ⊎ [+i(b), −o(v)]` at
  `2 → 2` with `v : 2` fresh (`calSplitFresh`), and `h = [+i(a), −o(⋆)] ⊎ [+i(b), −o(⋆)]` at
  `2 → 1` (`calCollapseSplit`) are non-empty R_c-shaped members of their sequents; `f` and `h` are
  functional case-defined arrows, and `g` is neither functional nor determinate
  (`calBracketing_factors`).
  - *The left bracketing `h ∘ (g ∘ f)` stays within case-defined arrows*: every composite `E₁` of
    `f` then `g` has one occurrence and is a case-defined arrow with relation `{(⋆, a)}`
    (`calConstInlSplitFresh_composite`, through `composite_execution_shaped`, `f` being
    functional), and every composite of `E₁` then `h` has one occurrence and is a case-defined
    arrow with relation `{(⋆, ⋆)}` (`calBracketing_left`, through Lemma A).
  - *The right bracketing's intermediate `h ∘ g`* has exactly three occurrences, through
    `(g_a, h_a)`, `(g_b, h_a)` and `(g_b, h_b)`, and none through `(g_a, h_b)`
    (`calSplitFreshCollapse_classes`). Two of them have the guard `b`, so it is neither R_c-shaped
    nor a member, though it keeps the arrow shape, typing, finite support and the relation
    `R_h ∘ R_g = V_2 × {⋆}` (`calBracketing_right`). The two bracketings agree as relations
    (`calBracketing_relations`).
  - *The raw right continuation `f` then `h ∘ g` executes* (`calBracketing_rightContinuation`):
    every composite `E₂` of `g` then `h` is a per-star arrow, the solvable pairs of `f` and `E₂` are
    `f`'s star with the one star of `E₂` that admits `a` (`solvablePair_iff_intermediateValue`), a
    composite exists under `HMGU`, and every composite has one occurrence, relating exactly `⋆` to
    `⋆`, and is R_c-shaped and a member.
  - *Bundled* (`calBracketing`): nonempty execution at both trees; left admissibility; the right
    intermediate's failure; exactly one occurrence at each final node, one and three at the
    intermediates; and each occurrence's key under `composite_perStarArrows`' bijections with its
    relation, both final occurrences having the flat key `(f, g_a, h_a)`.
- *HD3e: what a composite records depends on its second factor's presentation.* With
  `f = calFreshOutput = [+i(x), −o(y)]` at `1 → 2` (`CaseTyped.CompositionCalibration`), the
  collapses `g_gen = [+i(w), −o(⋆)]` (`calCollapseGeneric`) and `g_split = h` at `2 → 1` are
  case-defined arrows, and `g_gen ≃_c g_split` (`calCollapse_equivC`, D1-b). Every composite of `f`
  then `g_gen` has one occurrence and is a case-defined arrow with relation `{(⋆, ⋆)}`
  (`calFreshCollapseGeneric_composite`). Every composite of `f` then `g_split` has exactly two
  occurrences, one through each star of `g_split` (`calFreshCollapseSplit_classes`), whose guards
  unify, so it is neither R_c-shaped nor a member, with the same relation
  (`calFreshCollapseSplit_composite`). Together: `calCollapse_presentations`.
  - *The two composites are not `≃_c`* (`calCollapse_not_equivC`): `f` is a member whose relation
    is not functional; every composite with `g_gen` is a member and every composite with `g_split`
    is not, and `≃_c` to a member is a member (`arrowSequent_of_equivC`). So `≃_c` congruence in
    the second factor fails on the members whose relations need not be functional; it holds on
    case-defined arrows (`compositionCongr_holds`) and on the functional members
    (`composite_functionalMembers`, #497).
- *General support for the composites of R_c-shaped factors*, needing neither a functional nor a
  determinate factor, each proved through #503's per-star API (each R_c-shaped factor a per-star
  arrow, `perStarArrow_of_rcShaped`): the pair of stars of each occurrence's class, the unification
  of its cut payloads and the closed payloads that its star keeps (`composite_occurrence_class`,
  `composite_class_eq`); the arrow shape, typing, finite support and relation `R_g ∘ R_f` of every
  execution (`composite_execution_arrowRel`, the part of `composite_execution_shaped` that does not
  use a functional `R_f`, from `composite_execution_perStarArrow`); `calEtaTwo_two_occurrences`
  generalised to any split over the values of `2` and to any star of the first factor
  (`groundSplitTwo_two_occurrences`); a ground split's guards, outputs, determinacy and star
  relations (`eq_guard_of_rayRef_groundSplit`, `eq_output_of_rayRef_groundSplit`,
  `determinate_groundSplit`, `starJointRel_groundSplit_iff`); and determinacy from closed outputs
  (`determinate_of_ground_outputs`).

**HD3d's raw continuation, `f` then `h ∘ g`, through the per-star composition.** The R_c-shaped
composition lemmas take `RcShaped κ (arrowPlacement b c) g` of their second factor, and
`E₂ = h ∘ g` is not R_c-shaped (`calBracketing_right`). #503's per-star forms
(`composite_perStarArrows`) ask only a per-star arrow with a star, which `E₂` is: the arrow shape,
typing and finite support of `calBracketing_right`. With them, `calBracketing_rightContinuation`
proves HD3d's hand claim: for every composite `E₂`, `f` then `E₂` has a composite under `HMGU`,
and every one has one occurrence and the relation `{(⋆, ⋆)}`. Its solvable pairs are read by their
closed intermediate values (`solvablePair_iff_intermediateValue`): `f`'s one value `a` is admitted
by `E₂`'s occurrence of key `(g_a, h_a)` alone. `calBracketing_relations` stays the relational
comparison; `calBracketing` compares the bracketings by flat keys.

**Source contract.**
- HD3, #58 comment 7327598315: §HD3d, ll. 27–35 of its body (l. 29: "f:1→2 is the constant a,
  g:2→2 has stars [ +i(a), −o(a) ] and [ +i(b), −o(v) ] for fresh v:2; h:2→1 has two CLOSED guard
  stars [ +i(a), −o(⋆) ], [ +i(b), −o(⋆) ]"; l. 33, the right tree's three classes: "This is
  failure of closure of an intermediate domain, NOT a proof that raw execution cannot continue";
  l. 35: "It does not refute #496, whose associativity assumes CaseArrow"); §HD3e, ll. 37–39 (l. 39:
  "compare two representatives of the SAME functional collapse g:2→1: g_gen=[+i(w),−o(⋆)] with
  generic w:2, versus g_split with distinct closed guards a,b"); "Next formalisation priorities",
  item 1, l. 45.
- H3c/HD2e, #58 comment 7327471280, HD2e.2, l. 39: "Take f:1→2 = [+i(⋆),−o(v)] (v:2 fresh),
  g:2→1 = [+i(w),−o(⋆)] (w:2) … There is exactly one solvable three-slot diagram class".
- HD7, #58 comment 7328195411, §D, item 1, l. 31: "finish outstanding Lean negative fixtures".
- The review of #497, "Next": "Then prioritize H3c/HD3–HD4 operational context and empty-fibre
  counterexamples".
- The review of #501 (a comment on #501): item 2, "the outputs are not EquivC: one is a member and
  the other is not … Please consider exposing this as an explicit corollary of
  calCollapse_presentations. This would state the actual failure of right-factor EquivC congruence
  on the larger nonfunctional-member composition domain; not on CaseArrow nor on #497's
  functional-member subdomain"; item 3, "Reprove existing stronger shape/closure lemmas via that
  API"; item 5, "finish HF4's raw continuation, and make a single bundled HD3d statement of
  nonempty execution at both trees, left admissibility and right intermediate failure, exact final
  counts and per-key relations … Compare bracketings at fixed presentations via flat keys, not
  naked occurrence numbers".

**What is not claimed.**
- Nothing on flat chains, flattening or coherence (HD3a–HD3c). HD3d's flat five-slot cut, with its
  one compatible triple, needs HD3a's flat n-factor union, which has no definition in the
  repository; HD3a's flat compatibility and sorted residual lifting are separate work. The flat
  keys of `calBracketing` are the triples that the binary keys spell, compared at these fixed
  presentations: a comparison of labelled keys, not a coherence theorem or a higher cell.
- No higher cells, identities or paths, nothing about HoTT, and no reduced witness records (HD2).
- No new execution definition, no change to `RcShaped`, `CaseArrow`, `EquivC`, `IsExecution`,
  `CompositeExecution`, `PerStarArrow` or `SolvablePair`, and no target statement.
- HD3d does not refute #496: its associativity (`compositionAssoc`) is for case-defined arrows,
  and `g` is not one. The fixture shows that the R_c-shaped members of the arrows' sequents are not
  closed under every bracketing of execution, not that the composition of case-defined arrows
  fails; the raw continuation executes all the same.
- HD3e's corollary is no failure of `≃_c` congruence on case-defined arrows or on the members with
  functional relations: the first factor, `calFreshOutput`, is in neither domain.
- Presentations up to `~ps`; and the composites' stars beyond their guards, outputs and
  relations.

**Choices made here.**
- *The typing* is `CaseTyped.CompositionCalibration`'s: any atoms `a`, `b`, `c` with `κ a = 1`,
  `κ b = 2` and `κ c = 1`, every cut being at `b`; `c` may be `a`.
- *The constellations are ground splits* (`groundSplit`), each guard with its output. `g`'s outputs
  are given by the guard's head symbol (`calSplitFreshOutput`), which is decidable, so that no
  choice enters the definition. `g`'s fresh `v` is the variable `1`, typed `2` by `calFreshCtx 2 2`;
  `g_gen`'s guard `w` is the variable `0`, typed `2` by `calFreshCtx 2 1`.
- *HD3e's `f` is `calFreshOutput`*, whose guard is the variable `x : 1`, where HD2e.2 writes `⋆`.
  The counts and relations are the same; the composite with `g_split` then has guards that are
  images of `x`, terms of `T_1` that unify, where HD3e has "duplicate closed input guards" `⋆`.
- *An occurrence goes through a pair of stars* when its representative's class has `f`'s star `k`
  in its first slot and `g`'s star `j` in its third, at the cut union's indices `4k` and `2j + 1`.
  This is a property of the representative family, so the pairs are stated for every family that
  `IsExecution` admits (`calSplitFreshCollapse_classes`, `calFreshCollapseSplit_classes`); the
  theorems about `CompositeExecution` state what the composites' own stars show, their guards and
  outputs.
- *An occurrence's key*, in the theorems through the per-star API, is its pair under the bijection
  of `composite_perStarArrows` with the solvable pairs, which exists for some representative
  family; the statements quantify it existentially with the bijection. A *flat key* is the triple of
  `f`'s, `g`'s and `h`'s stars that two nested keys spell.
- *The factors' star relations* come from a ground split's star relation
  (`starJointRel_groundSplit_iff`) and each split's relation; the helpers that compute them, and the
  factors' solvable pairs, are private.
- *Exactly `n` occurrences* is `n` pairwise distinct occurrences that every occurrence equals.

**Choice.** `Classical.choice` is used through the cut union's relocations
(`SiteRelocation.colourMap`) and `freezeRay` by every statement about a composite, and through the
choice of each occurrence's pair by those through `composite_perStarArrows`:
`composite_class_eq`, `composite_occurrence_class`, `composite_execution_arrowRel`,
`groundSplitTwo_two_occurrences`, `calConstInlSplitFresh_composite`, `calBracketing_left`,
`calSplitFreshCollapse_classes`, `calBracketing_right`, `calBracketing_relations`,
`calBracketing_rightContinuation`, `calBracketing`, `calFreshCollapseGeneric_composite`,
`calFreshCollapseSplit_classes`, `calFreshCollapseSplit_composite`, `calCollapse_presentations` and
`calCollapse_not_equivC`; and through IC6 and D1-b by the membership facts and what rests on them:
`calConstInl_arrowSequent`, `calConstInl_caseArrow`, `calSplitFresh_arrowSequent`,
`calCollapseSplit_arrowSequent`, `calCollapseSplit_caseArrow`, `calCollapseGeneric_arrowSequent`,
`calCollapseGeneric_caseArrow`, `calCollapse_equivC` and `calBracketing_factors`: 25 of the 57
public declarations. The constellations, their shape, typing, relations and determinacy or its
failure, and the general lemmas on ground splits and determinacy, `starJointRel_groundSplit_iff`
among them, use none.

**Ledger** (plan §4). Scope: base. Calibration: the constellations and the fixture theorems
(G1.comp; given S0.*, S1.wire and L.hMGU for the theorems that execute a wired cut and state an
existence clause under `HMGU`: `calConstInlSplitFresh_composite`, `calBracketing_left`,
`calBracketing_right`, `calBracketing_rightContinuation`, `calBracketing`,
`calFreshCollapseGeneric_composite`, `calFreshCollapseSplit_composite`, `calCollapse_presentations`
and `calCollapse_not_equivC`; S0.* for the others, the unconditional ones about executions
included). Support, proved: the general lemmas (S0.exec for the composites' classes, S0.sequent for
the ground splits' rays, star relations and determinacy, S0.universe for the typing, S0.pres for the
values of `2`, L.encoding for `inl ⋆ ≠ inr ⋆`). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.CompositionCalibration`, a calibration module, which the brief for these
fixtures allows (as `CaseTyped.ErasureCalibration` imports `CaseTyped.TreeCalibration`), for
`calFreshOutput`, `calFreshCtx`, `calFreshOutput_rayRef`, `calFreshOutput_rcShaped`,
`calFreshOutput_arrowRel`, `calFreshOutput_arrowSequent` and `genValues_two`; through it
`CaseTyped.Composition` (the composites: `composite_exists_occurrence`, `composite_execution_stars`,
`composite_exists_execution`, `composite_execution_shaped`, `composite_execution`; #503's per-star
API: `composite_perStarArrows`, `composite_execution_perStarArrow`, `composite_line_perStar`,
`composite_solvablePair_perStar`, `composite_outputStar_payloads_perStar`,
`compositeChainPerStar`, `solvablePair_iff_intermediateValue`), `CaseTyped.Members` (D1-a,
`rcShaped_of_arrowSequent`, and `arrowSequent_of_equivC`), `CaseTyped.Realisation` (`groundSplit`
and its lemmas), `CaseTyped.DeterminacyCriterion` (IC6 on R_c-shaped arrows,
`caseArrow_functional`), `CaseTyped.ArrowRelations` (D1-b), `CaseTyped.ArrowPlacement` (the shape
converse, `PerStarArrow` and `perStarArrow_of_rcShaped`), `CaseTyped.JointRelations`
(`jointRel_singleton_iff`) and `CaseTyped.ChainExecutions`. It imports no other calibration module,
and no proof module imports it; `CaseTyped.OccurrenceCalibration`, a calibration module, does, for
`calCollapseGeneric`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Ground splits: their guards, their outputs and their determinacy -/

section GroundSplit

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {dom : List (Term signature)} {u : Term signature → Term signature}

/-- **The guard of a ground split's star is its element of the domain** (support; ledger
S0.sequent): the `+` ray of the star `k` at the input carries `dom[k]`. `calEtaTwo_input` is its
instance at `η_2`. -/
theorem eq_guard_of_rayRef_groundSplit {k p : Nat} {π : Term signature}
    (h : (groundSplit dom u).rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) :
    dom[k]? = some π := by
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hc
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The output of a ground split's star is the output of its guard** (support; ledger
S0.sequent): the `−` ray of the star `k` at the output carries `u (dom[k])`. -/
theorem eq_output_of_rayRef_groundSplit {k q : Nat} {t : Term signature}
    (h : (groundSplit dom u).rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) :
    ∃ c, dom[k]? = some c ∧ t = u c := by
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · exact ⟨c, hc, (LocalisedStellar.siteRay_inj he).2.2⟩

/-- **A ground split is determinate when each output's variables occur in its guard** (support;
ledger S0.sequent; B19's determinacy): the star of `c` holds `c` at the input and `u c` at the
output, so every variable of the star occurs in its input payload `c`. With closed outputs the
condition is empty. -/
theorem determinate_groundSplit (h : ∀ c ∈ dom, ∀ x, (u c).HasVar x → c.HasVar x) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) (groundSplit dom u) := by
  intro k s hs Γ _ x τ i _ hxi
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  refine ⟨⟨0, Nat.zero_lt_two⟩, rootSite 0, c, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
  revert hxi
  show (if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) c
    else LocalisedStellar.siteRay false (rootSite 1) (u c)).HasVar x → c.HasVar x
  split
  · exact fun ⟨_, hx⟩ => hx
  · exact fun ⟨_, hx⟩ => h c (List.mem_of_getElem? hc) x hx

/-- **A star of a ground split with closed guards relates its guard as the split does** (support;
ledger S0.sequent; the per-star form of `arrowRel_groundSplit_iff`'s relation): the star `k` relates
`x` to `y` exactly when `x` is its guard `dom[k]` and the split relates `x` to `y`. A closed guard
is its only instance; and a star of the split that relates `x` has the guard `x`, so it is the star
`groundStar x (u x)`, the star `k`. -/
theorem starJointRel_groundSplit_iff {L : Location S} (hground : ∀ c ∈ dom, Term.Ground c)
    {k : Nat} {s : RawStar signature} (hs : groundSplit dom u k = some s) (x y : Term signature) :
    StarJointRel S L (rootSite 0) [rootSite 1] s (pairValues x y) ↔
      dom[k]? = some x ∧ ArrowRel S L (rootSite 0) (rootSite 1) (groundSplit dom u) x y := by
  have hguard : ∀ {c : Term signature}, c ∈ dom →
      StarJointRel S L (rootSite 0) [rootSite 1] (groundStar c (u c)) (pairValues x y) →
        c = x := by
    intro c hc h
    obtain ⟨_, _, σ, _, hin, _⟩ := h
    have h₀ := hin ⟨0, Nat.zero_lt_two⟩ c rfl
    rw [LocalisedStellar.subst_eq_self_of_ground (hground c hc)] at h₀
    exact h₀
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  constructor
  · intro h
    obtain rfl := hguard (List.mem_of_getElem? hc) h
    exact ⟨hc, (jointRel_singleton_iff arrowShape_groundSplit (pairValues c y)).mp ⟨k, _, hs, h⟩⟩
  · rintro ⟨hx, hxy⟩
    obtain rfl : c = x := Option.some.inj (hc.symm.trans hx)
    obtain ⟨k', s', hs', h'⟩ :=
      (jointRel_singleton_iff arrowShape_groundSplit (pairValues c y)).mpr hxy
    obtain ⟨c', hc', rfl⟩ := groundSplit_eq_some.mp hs'
    obtain rfl := hguard (List.mem_of_getElem? hc') h'
    exact h'

end GroundSplit

/-- **The values of `2`, as a membership** (support; ledger S0.pres): `inl ⋆` and `inr ⋆`
(`genValues_two`). -/
theorem mem_genValues_two {c : Term signature} :
    c ∈ genValues Fixtures.two ↔ c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  rw [genValues_two]
  simp

/-- **`inl ⋆ ≠ inr ⋆`** (support; ledger L.encoding): the two values of `2` have distinct
constructors. -/
theorem inlTerm_unit_ne_inrTerm_unit : inlTerm unitTerm ≠ inrTerm unitTerm :=
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)

/-! ## The constellations -/

/-- **`f = [+i(⋆), −o(a)]`, the constant `a = inl ⋆` at `1 → 2`** (calibration; ledger G1.comp;
HD3d, #58 comment 7327598315: "f:1→2 is the constant a"): the ground split of the one value of `1`,
with the output `a`. -/
def calConstInl : RawConstellation signature := groundSplit [unitTerm] fun _ => inlTerm unitTerm

/-- **The outputs of `g`** (calibration; ledger G1.comp): `a = inl ⋆` at a guard whose head is
`inl`'s symbol, the variable `v` (`Fixtures.varY`) at any other guard. Written by the guard's head
symbol, which is decidable, so that no choice decides an equality of terms. -/
def calSplitFreshOutput : Term signature → Term signature
  | .app (.plain f) _ => if f = GenCtor.inl.symbol then inlTerm unitTerm else Fixtures.varY
  | _ => Fixtures.varY

/-- **`g = [+i(a), −o(a)] ⊎ [+i(b), −o(v)]` at `2 → 2`, `v : 2` fresh** (calibration; ledger
G1.comp; HD3d: "g:2→2 has stars [ +i(a), −o(a) ] and [ +i(b), −o(v) ] for fresh v:2"): the ground
split of the values of `2`, in `genValues`' order, with the outputs `calSplitFreshOutput`. -/
def calSplitFresh : RawConstellation signature :=
  groundSplit (genValues Fixtures.two) calSplitFreshOutput

/-- **`h = [+i(a), −o(⋆)] ⊎ [+i(b), −o(⋆)]` at `2 → 1`, its guards closed** (calibration; ledger
G1.comp; HD3d: "h:2→1 has two CLOSED guard stars [ +i(a), −o(⋆) ], [ +i(b), −o(⋆) ]"; HD3e's
`g_split`, "g_split with distinct closed guards a,b"): the ground split of the values of `2`, each
sent to `⋆`. -/
def calCollapseSplit : RawConstellation signature :=
  groundSplit (genValues Fixtures.two) fun _ => unitTerm

/-- **`g_gen = [+i(w), −o(⋆)]` at `2 → 1`, its guard a variable** (calibration; ledger G1.comp;
HD3e, #58 comment 7327598315: "g_gen=[+i(w),−o(⋆)] with generic w:2"): one star, written as the
split of the one guard `w`, the variable `0` (`X`), with output `⋆`. -/
def calCollapseGeneric : RawConstellation signature := groundSplit [X] fun _ => unitTerm

/-! ## The factors -/

section Factors

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **`f`'s guard and output** (support; ledger S0.sequent): its one star has the guard `⋆` and the
output `a`, both closed. -/
theorem calConstInl_dom : ∀ d ∈ [unitTerm], IsValue genSignature .one d ∧
    InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) d) Fixtures.two
      (inlTerm unitTerm) := fun _ hd => by
  obtain rfl := List.mem_singleton.mp hd
  exact ⟨.unit, isValue_iff_inT_none.mp (.inl .unit)⟩

/-- **`f` is R_c-shaped** at `1 → 2` (calibration; ledger G1.comp): a ground split of `1`'s one
value (`rcShaped_groundSplit`). -/
theorem calConstInl_rcShaped (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    RcShaped κ (arrowPlacement a b) calConstInl :=
  rcShaped_groundSplit ha hb (List.cons_ne_nil _ _)
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) calConstInl_dom

/-- **The relation of `f` is `{(⋆, a)}`** (calibration; ledger G1.comp; `arrowRel_groundSplit_iff`).
-/
theorem calConstInl_arrowRel (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calConstInl x y ↔
      x = unitTerm ∧ y = inlTerm unitTerm := by
  have hv : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  refine (arrowRel_groundSplit_iff ha hb calConstInl_dom).trans ⟨fun ⟨hx, hy⟩ => ?_, ?_⟩
  · exact ⟨List.mem_singleton.mp hx, (instanceSet_value_iff hv).mp hy⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨List.mem_singleton.mpr rfl, (instanceSet_value_iff hv).mpr rfl⟩

/-- **`f` is a member of `⊢ 1^⊥, 2`** (calibration; ledger G1.comp): `⋆` is related, so `f` is
exhaustive, and IC6 on R_c-shaped arrows applies. -/
theorem calConstInl_arrowSequent (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    arrowSequent κ a b calConstInl := by
  have hrc := calConstInl_rcShaped ha hb
  exact (arrowSequent_iff_exhaustiveAt ha hb hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hrc)).mpr fun _ hx =>
      ⟨_, (calConstInl_arrowRel ha hb).mpr ⟨eq_unitTerm_of_isValue_one hx, rfl⟩⟩)

/-- **`f` is a case-defined arrow `1 → 2`** (calibration; ledger G1.comp): R_c-shaped, determinate,
its output being closed (`determinate_groundSplit`), and a member. -/
theorem calConstInl_caseArrow (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    CaseArrow κ a b calConstInl :=
  ⟨⟨calConstInl_rcShaped ha hb, determinate_groundSplit fun _ _ x hx =>
    absurd hx (Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)) x)⟩,
    calConstInl_arrowSequent ha hb⟩

/-- **`g`'s outputs at the values of `2`** (support; ledger S0.sequent): `a` at `a`. -/
theorem calSplitFreshOutput_inl : calSplitFreshOutput (inlTerm unitTerm) = inlTerm unitTerm := rfl

/-- **`g`'s outputs at the values of `2`** (support; ledger S0.sequent): `v` at `b`. -/
theorem calSplitFreshOutput_inr : calSplitFreshOutput (inrTerm unitTerm) = Fixtures.varY := rfl

/-- **The sort context of `g`'s stars** (support; ledger S0.universe): `v : 2`, the variable `1`,
under `calFreshCtx 2 2`, which also sorts the variable `0`, unused. -/
theorem calSplitFresh_dom : ∀ d ∈ genValues Fixtures.two, IsValue genSignature Fixtures.two d ∧
    InT genSignature ((fun _ => calFreshCtx Fixtures.two Fixtures.two :
      Term signature → SortCtx genSignature) d) Fixtures.two (calSplitFreshOutput d) := by
  intro d hd
  have hv : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  rcases mem_genValues_two.mp hd with rfl | rfl
  · refine ⟨hv, ?_⟩
    rw [calSplitFreshOutput_inl]
    exact InTWith.mono (fun _ _ h => h.elim) hv
  · refine ⟨.inr .unit, ?_⟩
    rw [calSplitFreshOutput_inr]
    exact .var ⟨rfl, sortInhabited_gen _⟩

/-- **`g` is R_c-shaped** at `2 → 2` (calibration; ledger G1.comp): a ground split of the two
distinct closed values of `2` (`rcShaped_groundSplit`), its guards apart although its second output
is a variable. -/
theorem calSplitFresh_rcShaped (hb : κ b = some Fixtures.two) :
    RcShaped κ (arrowPlacement b b) calSplitFresh :=
  rcShaped_groundSplit hb hb (by rw [genValues_two]; exact List.cons_ne_nil _ _)
    (genValues_nodup _) calSplitFresh_dom

/-- **The sorts that `calFreshCtx 2 2` gives** (support; ledger S0.universe): `2`. -/
theorem eq_two_of_calFreshCtx_two {x : Nat} {s : CaseSort genSignature.Base}
    (h : calFreshCtx Fixtures.two Fixtures.two x = some s) : s = Fixtures.two := by
  unfold calFreshCtx at h
  by_cases h0 : x = 0
  · rw [ite_eq_left h0] at h
    exact (Option.some.inj h).symm
  · rw [ite_eq_right h0] at h
    by_cases h1 : x = 1
    · rw [ite_eq_left h1] at h
      exact (Option.some.inj h).symm
    · rw [ite_eq_right h1] at h
      cases h

/-- **The relation of `g` is `{(a, a)} ∪ {b} × V_2`** (calibration; ledger G1.comp;
`arrowRel_groundSplit_iff`): `a` goes to `a`, and `b` to every value of `2`, through `v`. -/
theorem calSplitFresh_arrowRel (hb : κ b = some Fixtures.two) {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1) calSplitFresh x y ↔
      (x = inlTerm unitTerm ∧ y = inlTerm unitTerm) ∨
        (x = inrTerm unitTerm ∧ IsValue genSignature Fixtures.two y) := by
  refine (arrowRel_groundSplit_iff hb hb calSplitFresh_dom).trans ⟨?_, ?_⟩
  · rintro ⟨hx, θ, hθ, rfl⟩
    rcases mem_genValues_two.mp hx with rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      rw [calSplitFreshOutput_inl]
      exact LocalisedStellar.subst_eq_self_of_ground
        (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)) θ
    · refine .inr ⟨rfl, ?_⟩
      rw [calSplitFreshOutput_inr]
      exact hθ 1 _ rfl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hy⟩)
    · refine ⟨mem_genValues_two.mpr (.inl rfl), ?_⟩
      rw [calSplitFreshOutput_inl]
      exact instanceSet_self_of_value
        (show IsValue genSignature Fixtures.two (inlTerm unitTerm) from .inl .unit)
    · refine ⟨mem_genValues_two.mpr (.inr rfl), fun _ => y, fun _ s hs => ?_, ?_⟩
      · rw [eq_two_of_calFreshCtx_two hs]
        exact hy
      · rw [calSplitFreshOutput_inr]
        rfl

/-- **`g` is a member of `⊢ 2^⊥, 2`** (calibration; ledger G1.comp): both values of `2` are
related, so `g` is exhaustive, and IC6 on R_c-shaped arrows applies. -/
theorem calSplitFresh_arrowSequent (hb : κ b = some Fixtures.two) :
    arrowSequent κ b b calSplitFresh := by
  have hrc := calSplitFresh_rcShaped hb
  refine (arrowSequent_iff_exhaustiveAt hb hb hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hb hrc)).mpr fun x hx => ?_)
  rcases mem_genValues_two.mp (mem_genValues_iff.mpr hx) with rfl | rfl
  · exact ⟨_, (calSplitFresh_arrowRel hb).mpr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, (calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, .inr .unit⟩)⟩

/-- **The relation of `g` is not functional** (calibration; ledger G1.comp): `b` goes to `a` and to
`b`. -/
theorem not_functional_calSplitFresh (hb : κ b = some Fixtures.two) :
    ¬ ∀ x y y', ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1)
        calSplitFresh x y →
      ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1) calSplitFresh x y' →
        y = y' := fun h =>
  inlTerm_unit_ne_inrTerm_unit (h (inrTerm unitTerm) _ _
    ((calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, .inl .unit⟩))
    ((calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, .inr .unit⟩)))

/-- **`g` is not determinate** (calibration; ledger G1.comp; HD3d: "f,h functional, g not"): its
second star's output variable `v`, sorted `2`, does not occur in its closed guard `b`. -/
theorem not_determinate_calSplitFresh (hb : κ b = some Fixtures.two) :
    ¬ Determinate (arrowLocation κ b b) (arrowPlacement b b) calSplitFresh := by
  intro hdet
  obtain ⟨p, ℓ, t, hℓ, hp, ht⟩ := hdet 1 (groundStar (inrTerm unitTerm) Fixtures.varY) rfl
    (calFreshCtx Fixtures.two Fixtures.two)
    (rayTyped_groundStar hb hb (.inr .unit) (.var ⟨rfl, sortInhabited_gen _⟩)) 1 Fixtures.two
    ⟨1, Nat.one_lt_two⟩ rfl
    (hasVar_siteRay (show (Term.var 1 : Term signature).HasVar 1 from rfl))
  obtain rfl := inputSite_arrow_iff.mp hℓ
  match p, hp with
  | ⟨0, _⟩, hp =>
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hp
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inr .unit)) 1 ht
  | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)

/-- **`g` is no case-defined arrow** (calibration; ledger G1.comp): it is not determinate. -/
theorem not_caseArrow_calSplitFresh (hb : κ b = some Fixtures.two) :
    ¬ CaseArrow κ b b calSplitFresh :=
  fun h => not_determinate_calSplitFresh hb h.1.determinate

/-- **`h`'s guards and outputs** (support; ledger S0.sequent): the values of `2`, each sent to
`⋆`. -/
theorem calCollapseSplit_dom : ∀ d ∈ genValues Fixtures.two,
    IsValue genSignature Fixtures.two d ∧
      InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) d) .one
        unitTerm :=
  fun _ hd => ⟨mem_genValues_iff.mp hd, isValue_iff_inT_none.mp .unit⟩

/-- **`h` is R_c-shaped** at `2 → 1` (calibration; ledger G1.comp; `rcShaped_groundSplit`). -/
theorem calCollapseSplit_rcShaped (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    RcShaped κ (arrowPlacement b c) calCollapseSplit :=
  rcShaped_groundSplit hb hc (by rw [genValues_two]; exact List.cons_ne_nil _ _)
    (genValues_nodup _) calCollapseSplit_dom

/-- **The relation of `h` is `V_2 × {⋆}`** (calibration; ledger G1.comp;
`arrowRel_groundSplit_iff`). -/
theorem calCollapseSplit_arrowRel (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) calCollapseSplit x y ↔
      IsValue genSignature Fixtures.two x ∧ y = unitTerm :=
  (arrowRel_groundSplit_iff hb hc calCollapseSplit_dom).trans
    (and_congr mem_genValues_iff (instanceSet_value_iff .unit))

/-- **`h` is a member of `⊢ 2^⊥, 1`** (calibration; ledger G1.comp): exhaustive, so IC6 on
R_c-shaped arrows applies. -/
theorem calCollapseSplit_arrowSequent (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    arrowSequent κ b c calCollapseSplit := by
  have hrc := calCollapseSplit_rcShaped hb hc
  exact (arrowSequent_iff_exhaustiveAt hb hc hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hc hrc)).mpr fun _ hx =>
      ⟨_, (calCollapseSplit_arrowRel hb hc).mpr ⟨hx, rfl⟩⟩)

/-- **`h` is a case-defined arrow `2 → 1`** (calibration; ledger G1.comp): R_c-shaped, determinate,
its outputs being closed (`determinate_groundSplit`), and a member. -/
theorem calCollapseSplit_caseArrow (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    CaseArrow κ b c calCollapseSplit :=
  ⟨⟨calCollapseSplit_rcShaped hb hc, determinate_groundSplit fun _ _ x hx =>
    absurd hx (Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := .one) .unit) x)⟩,
    calCollapseSplit_arrowSequent hb hc⟩

/-- **The rays of `g_gen = [+i(w), −o(⋆)]`** (support; ledger S0.sequent): its one star, at `0`,
has `+i(w)` at `0` and `−o(⋆)` at `1`. -/
theorem calCollapseGeneric_rayRef {k p : Nat} {r : Term signature}
    (h : calCollapseGeneric.rayRef k p = some r) :
    k = 0 ∧ ((p = 0 ∧ r = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ r = LocalisedStellar.siteRay false (rootSite 1) unitTerm)) := by
  obtain ⟨d, hd, hr⟩ := (rayRef_groundSplit (dom := [X]) (u := fun _ => unitTerm)).mp h
  match k, hd with
  | 0, hd =>
      obtain rfl : X = d := Option.some.inj hd
      exact ⟨rfl, hr⟩
  | k + 1, hd => simp at hd

/-- **The star of `g_gen` is typed** at `2 → 1` under `w : 2` (support; ledger S0.universe), the
context `calFreshCtx 2 1`, which also sorts the variable `1`, unused. -/
theorem calCollapseGenericStar_rayTyped (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    (j : Fin (groundStar X unitTerm).1) :
    RayTyped genSignature (arrowLocation κ b c) (calFreshCtx Fixtures.two .one)
      ((groundStar X unitTerm).2 j) := by
  show RayTyped genSignature _ _ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨Fixtures.two, arrowLocation_sortAt_input.trans hb, .var ⟨rfl, sortInhabited_gen _⟩⟩⟩
  · exact .inl ⟨false, rootSite 1, unitTerm, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨.one, arrowLocation_sortAt_output.trans hc, .unit⟩⟩

/-- **`g_gen` is R_c-shaped** at `2 → 1` (calibration; ledger G1.comp), by the shape converse
`rcShaped_of_arrowShape`: one star of the arrow shape, typed; its guard, a variable, is no closed
value, so `rcShaped_groundSplit` does not apply. -/
theorem calCollapseGeneric_rcShaped (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    RcShaped κ (arrowPlacement b c) calCollapseGeneric := by
  refine rcShaped_of_arrowShape hb hc arrowShape_groundSplit (fun k s hs => ?_)
    ⟨_, supportBelow_groundSplit⟩ ⟨0, rfl⟩ fun hne h h' =>
      absurd ((calCollapseGeneric_rayRef h).1.trans (calCollapseGeneric_rayRef h').1.symm) hne
  obtain ⟨d, hd, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => unitTerm)).mp hs
  match k, hd with
  | 0, hd =>
      obtain rfl : X = d := Option.some.inj hd
      exact ⟨calFreshCtx Fixtures.two .one, calCollapseGenericStar_rayTyped hb hc⟩
  | k + 1, hd => simp at hd

/-- **The relation of `g_gen` is `V_2 × {⋆}`** (calibration; ledger G1.comp): `w` takes every value
of `2`, and the output is `⋆`. -/
theorem calCollapseGeneric_arrowRel (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) calCollapseGeneric x y ↔
      IsValue genSignature Fixtures.two x ∧ y = unitTerm := by
  refine ⟨fun h => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · obtain ⟨hx, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans hb)
      (arrowLocation_sortAt_output.trans hc) h
    exact ⟨hx, eq_unitTerm_of_isValue_one hy⟩
  · subst hy
    refine ⟨0, groundStar X unitTerm, calFreshCtx Fixtures.two .one, rfl,
      calCollapseGenericStar_rayTyped hb hc, ⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, X, unitTerm,
      rfl, rfl, fun z => if z = 0 then x else unitTerm, fun z s hz => ?_, rfl,
      LocalisedStellar.subst_eq_self_of_ground
        (ground_of_isValue (S := genSignature) (τ := .one) .unit) _⟩
    unfold calFreshCtx at hz
    by_cases h0 : z = 0
    · rw [ite_eq_left h0] at hz
      cases hz
      show IsValue genSignature _ (if z = 0 then x else unitTerm)
      rw [ite_eq_left h0]
      exact hx
    · rw [ite_eq_right h0] at hz
      by_cases h1 : z = 1
      · rw [ite_eq_left h1] at hz
        cases hz
        show IsValue genSignature _ (if z = 0 then x else unitTerm)
        rw [ite_eq_right h0]
        exact .unit
      · rw [ite_eq_right h1] at hz
        cases hz

/-- **`g_gen` is a member of `⊢ 2^⊥, 1`** (calibration; ledger G1.comp): exhaustive, so IC6 on
R_c-shaped arrows applies. -/
theorem calCollapseGeneric_arrowSequent (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    arrowSequent κ b c calCollapseGeneric := by
  have hrc := calCollapseGeneric_rcShaped hb hc
  exact (arrowSequent_iff_exhaustiveAt hb hc hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hc hrc)).mpr fun _ hx =>
      ⟨_, (calCollapseGeneric_arrowRel hb hc).mpr ⟨hx, rfl⟩⟩)

/-- **`g_gen` is a case-defined arrow `2 → 1`** (calibration; ledger G1.comp): R_c-shaped,
determinate, its output being closed (`determinate_groundSplit`), and a member. -/
theorem calCollapseGeneric_caseArrow (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    CaseArrow κ b c calCollapseGeneric :=
  ⟨⟨calCollapseGeneric_rcShaped hb hc, determinate_groundSplit fun _ _ x hx =>
    absurd hx (Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := .one) .unit) x)⟩,
    calCollapseGeneric_arrowSequent hb hc⟩

/-- **`g_gen ≃_c g_split`** (calibration; ledger G1.comp; HD3e: "D1-b proves g_gen ≃c g_split"):
both relations are `V_2 × {⋆}`, and D1-b (`equivC_iff_arrowRel`) applies. -/
theorem calCollapse_equivC (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    EquivC (arrowLocation κ b c) calCollapseGeneric calCollapseSplit :=
  (equivC_iff_arrowRel SortOracle.gen hb hc (calCollapseGeneric_rcShaped hb hc)
    (calCollapseSplit_rcShaped hb hc) ⟨0, rfl⟩ ⟨0, rfl⟩).mpr fun _ _ => by
    rw [calCollapseGeneric_arrowRel hb hc, calCollapseSplit_arrowRel hb hc]

end Factors

/-! ## Composites: the class of each occurrence, what its star keeps, and the relation -/

/-- **A ray of a constellation is a ray of its occurrence's star** (support; ledger S0.exec). -/
theorem exists_starAt_ray_of_rayRef {E : RawConstellation signature} {k p : Nat}
    {r : Term signature} (h : E.rayRef k p = some r) :
    ∃ (hk : (E k).isSome = true) (i : Fin (E.starAt ⟨k, hk⟩).1), (E.starAt ⟨k, hk⟩).2 i = r := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hs : E k = some (E.starAt ⟨k, hk⟩) := (Option.some_get hk).symm
  rw [rayRef_eq_rayAt hs] at h
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt h
  exact ⟨hk, i, hi⟩

/-- **An arrow-shaped constellation whose outputs are closed is determinate** (support; ledger
S0.sequent; B19's determinacy): a variable of a star sits in its input payload, in a closed output
payload it cannot, and a pad holds no sorted variable (B3). -/
theorem determinate_of_ground_outputs {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a c : Nat} {E : RawConstellation signature} (hE : ArrowShape (rootSite 0) (rootSite 1) E)
    (hout : ∀ k p t, E.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.Ground t) :
    Determinate (arrowLocation κ a c) (arrowPlacement a c) E := by
  intro k s hk Γ hΓ x τ i hx hxi
  rcases hΓ i with ⟨cc, ℓ, t, hti, -, -⟩ | hpad
  · rw [hti] at hxi
    obtain ⟨_, hxt⟩ := hxi
    have hr : E.rayRef k i.val = some (LocalisedStellar.siteRay cc ℓ t) := by
      rw [rayRef_eq_rayAt hk, starRayAt_val, hti]
    rcases hE.sign hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, rootSite 0, t, inputSite_arrow_iff.mpr rfl, hti, hxt⟩
    · exact absurd hxt (Term.ground_iff_forall_not_hasVar.mp (hout k i.val t hr) x)
  · rw [hpad.2.1 x hxi] at hx
    cases hx

section Composites

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **A class of a composite passes through one star of each factor** (support; ledger S0.exec): in
a saturated diagram of a composite, one vertex is in each slot of the per-star chain
(`compositeChainPerStar`, `SiteChain.vertex_eq_of_slot`), so the star of `f` and the star of `g`
that it passes through are fixed. Proved through #503's per-star API, each R_c-shaped factor being
a per-star arrow (`perStarArrow_of_rcShaped`). -/
theorem composite_class_eq (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated)
    {v₀ v₂ w₀ w₂ : Fin δ.graph.vertexCount} {k j k' j' : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hw₀ : δ.map.vertex w₀ = 4 * k')
    (hw₂ : δ.map.vertex w₂ = 2 * j' + 1) : k = k' ∧ j = j' := by
  let C := compositeChainPerStar hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne
  have e₀ : v₀ = w₀ := C.vertex_eq_of_slot hsat
    (show oneCutSlot _ = oneCutSlot _ by rw [hv₀, hw₀, oneCutSlot_arrow, oneCutSlot_arrow])
  have e₂ : v₂ = w₂ := C.vertex_eq_of_slot hsat
    (show oneCutSlot _ = oneCutSlot _ by rw [hv₂, hw₂, oneCutSlot_second, oneCutSlot_second])
  subst e₀ e₂
  exact ⟨by omega, by omega⟩

/-- **The class of an occurrence of a composite, and what its star keeps** (support; ledger
S0.exec; H's T3 (a) and (b)): for every representative and principal solution that `IsExecution`
admits, the class of an occurrence passes through a star `k` of `f` and a star `j` of `g`
(`composite_line_perStar`); they form a solvable pair (`composite_solvablePair_perStar`), so `f`'s
output there and `g`'s input unify, each the star's one payload at its signed site
(`ArrowShape.payload_eq`); and the occurrence's star, a variant of the class's output star
(`composite_outputStar_payloads_perStar`), carries `f`'s input payload and `g`'s output payload
unchanged when they are closed. Neither factor need be functional or determinate. Proved through
#503's per-star API, each R_c-shaped factor being a per-star arrow (`perStarArrow_of_rcShaped`). -/
theorem composite_occurrence_class (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))))
    (o : E.Occurrence) :
    ∃ (v₀ v₂ : Fin (rep o).graph.vertexCount) (k j : Nat),
      (rep o).map.vertex v₀ = 4 * k ∧ (f k).isSome = true ∧
      (rep o).map.vertex v₂ = 2 * j + 1 ∧ (g j).isSome = true ∧
      (∀ q p t u, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        g.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) u) →
        LocalisedStellar.Unifiable t u) ∧
      (∀ p π₀ i π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π₀) →
        Term.Ground π₀ → (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
          π = π₀) ∧
      ∀ q s₀ i s, g.rayRef j q = some (LocalisedStellar.siteRay false (rootSite 1) s₀) →
        Term.Ground s₀ → (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) s →
          s = s₀ := by
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  have hfp := perStarArrow_of_rcShaped hA hf
  have hgp := perStarArrow_of_rcShaped hB hg
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hfp hfne hgp hgne (hcs o).2
  obtain ⟨q₀, t₀, q₀', u₀, hq₀, hq₀', hunif⟩ :=
    composite_solvablePair_perStar hρ hfp hfne hgp hgne (hcs o) hv₀ hv₂
  obtain ⟨u, π, ρ, hρ'⟩ := hvar o
  -- a ray of the occurrence's star, renamed, is the output star's ray at the matching position
  have hO : ∀ i bb ℓ t, (E.starAt o).2 i = LocalisedStellar.siteRay bb ℓ t →
      ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 (π.forward i) =
        LocalisedStellar.siteRay bb ℓ (Term.rename ρ.forward t) := fun i bb ℓ t hi => by
    rw [← hρ' i, hi]
    rfl
  -- a closed payload, renamed back, is itself
  have hback : ∀ {t t₀ : Term signature}, Term.Ground t₀ → Term.rename ρ.forward t = t₀ →
      t = t₀ := fun {t t₀} hg₀ h => by
    rw [← Term.rename_backward_forward ρ t, h, LocalisedStellar.rename_eq_self_of_ground hg₀]
  refine ⟨v₀, v₂, k, j, hv₀, hk, hv₂, hj, fun q p t u' hq hp => ?_,
    fun p π₀ i π' hp hg₀ hi => ?_, fun q s₀ i s hq hg₀ hi => ?_⟩
  · rw [hfp.shape.payload_eq hq hq₀, hgp.shape.payload_eq hp hq₀']
    exact hunif
  · obtain ⟨q₁, s₁, hq₁⟩ := hgp.shape.output _ hj
    obtain ⟨hOin, -⟩ := composite_outputStar_payloads_perStar hρ hfp hfne hB hgp hgne (hcs o) u
      hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hp hq₁
    refine hback hg₀ ?_
    rw [hOin _ _ (hO i true _ π' hi), LocalisedStellar.subst_eq_self_of_ground hg₀]
  · obtain ⟨p₀, π₀, hp₀⟩ := hfp.shape.input _ hk
    obtain ⟨-, hOout⟩ := composite_outputStar_payloads_perStar hρ hfp hfne hB hgp hgne (hcs o) u
      hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq
    refine hback hg₀ ?_
    rw [hOout _ _ (hO i false _ s hi), LocalisedStellar.subst_eq_self_of_ground hg₀]

/-- **The shape, typing, support and relation of every execution of a composite** (support; ledger
S0.exec; the part of `composite_execution_shaped` that needs neither membership nor a functional
`R_f`): for R_c-shaped `f : A → B` and `g : B → C`, every execution of the wired cut, for every
representative and principal solution that `IsExecution` admits, has the arrow shape, is typed at
`⊢ A^⊥, C`, has finite support, and has the relation `R_g ∘ R_f`: it is a per-star arrow with that
relation (`composite_execution_perStarArrow`, #503's per-star closure, each R_c-shaped factor being
a per-star arrow). Its guards need not be apart: that is the step of `composite_execution_shaped`
that uses a functional `R_f`. -/
theorem composite_execution_arrowRel (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hfs : RcShaped κ (arrowPlacement a b) f)
    (hgs : RcShaped κ (arrowPlacement b c) g) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    ArrowShape (rootSite 0) (rootSite 1) E ∧ Typed genSignature (arrowLocation κ a c) E ∧
      (∃ n, E.SupportBelow n) ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z := by
  obtain ⟨hp, hrel⟩ := composite_execution_perStarArrow hρ ha hb hc
    (perStarArrow_of_rcShaped ha hfs) (exists_occurs_of_rcShaped hfs)
    (perStarArrow_of_rcShaped hb hgs) (exists_occurs_of_rcShaped hgs) hE
  exact ⟨hp.shape, hp.typed, hp.support, hrel⟩

/-- **Against a split over the values of `2`, a variable output meets both guards** (support; ledger
S0.exec; `calEtaTwo_two_occurrences`, generalised from `η_2` to every ground split over `genValues 2`
and from the star `0` to any star `k` of the first factor): for an R_c-shaped first factor whose
star `k` has a variable as its output payload, every execution of its composite with such a split
has two distinct occurrences, both through the star `k`, one through each star of the split
(`composite_exists_occurrence`): their classes pass through different stars of the split, so they
are not one (`composite_class_eq`). -/
theorem groundSplitTwo_two_occurrences {u : Term signature → Term signature}
    (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A) (hb : κ b = some Fixtures.two)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} (hk : (f k).isSome = true)
    (hout : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∃ n, t = .var n)
    (hgs : RcShaped κ (arrowPlacement b c) (groundSplit (genValues Fixtures.two) u))
    {E : RawConstellation signature}
    {rep : E.Occurrence →
      LinkDiagram (compositeUnion b ρ₀ ρ₁ f (groundSplit (genValues Fixtures.two) u)) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f (groundSplit (genValues Fixtures.two) u))
      DualD, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o)) :
    ∃ (o₀ o₁ : E.Occurrence) (v₀ w₀ : Fin (rep o₀).graph.vertexCount)
      (v₁ w₁ : Fin (rep o₁).graph.vertexCount),
      (rep o₀).map.vertex v₀ = 4 * k ∧ (rep o₀).map.vertex w₀ = 2 * 0 + 1 ∧
      (rep o₁).map.vertex v₁ = 4 * k ∧ (rep o₁).map.vertex w₁ = 2 * 1 + 1 ∧ o₀ ≠ o₁ := by
  have hfne : ∃ k, (f k).isSome = true := ⟨k, hk⟩
  have hgne : ∃ j, (groundSplit (genValues Fixtures.two) u j).isSome = true := ⟨0, rfl⟩
  have hθf : ∀ y q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst (fun _ => y) t = y := fun y q t h => by
    obtain ⟨n, rfl⟩ := hout q t h
    rfl
  have hθg : ∀ j d, (genValues Fixtures.two)[j]? = some d → ∀ q u',
      (groundSplit (genValues Fixtures.two) u).rayRef j q =
        some (LocalisedStellar.siteRay true (rootSite 0) u') →
      Term.subst (fun z => .var z) u' = d := fun j d hd q u' h => by
    rw [Term.subst_var]
    have h' := eq_guard_of_rayRef_groundSplit h
    rw [hd] at h'
    exact (Option.some.inj h').symm
  obtain ⟨o₀, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hρ ha hf hfne hb hgs hgne hcs hcov
    (k := k) (j := 0) hk rfl (hθf (inlTerm unitTerm)) (hθg 0 _ rfl)
  obtain ⟨o₁, v₁, w₁, hv₁, hw₁⟩ := composite_exists_occurrence hρ ha hf hfne hb hgs hgne hcs hcov
    (k := k) (j := 1) hk rfl (hθf (inrTerm unitTerm)) (hθg 1 _ rfl)
  refine ⟨o₀, o₁, v₀, w₀, v₁, w₁, hv₀, hw₀, hv₁, hw₁, fun h => ?_⟩
  subst h
  exact absurd (composite_class_eq hρ ha hf hfne hb hgs hgne (hcs o₀).2 hv₀ hw₀ hv₁ hw₁).2
    (by decide)

end Composites

/-! ## HD3d: whether a composite is admissible depends on its bracketing -/

section Bracketing

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **HD3d's factors** (calibration; ledger G1.comp; HD3d, #58 comment 7327598315: "All three are
nonempty RcShaped exhaustive members; f,h functional, g not. These are direct fixtures of
arrowShape/shape converse + IC6"): at `1 → 2`, `2 → 2` and `2 → 1`, `f`, `g` and `h` are R_c-shaped
(`rcShaped_groundSplit`, the shape converse), each with a star, and members of their sequents (IC6
on R_c-shaped arrows); `f` and `h` have functional relations and are case-defined arrows, their
outputs closed; `g` is neither functional nor determinate, its fresh output `v` occurring in no
guard, so it is no case-defined arrow. -/
theorem calBracketing_factors (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (RcShaped κ (arrowPlacement a b) calConstInl ∧ (∃ k, (calConstInl k).isSome = true) ∧
        arrowSequent κ a b calConstInl) ∧
      (RcShaped κ (arrowPlacement b b) calSplitFresh ∧ (∃ k, (calSplitFresh k).isSome = true) ∧
        arrowSequent κ b b calSplitFresh) ∧
      (RcShaped κ (arrowPlacement b c) calCollapseSplit ∧
        (∃ k, (calCollapseSplit k).isSome = true) ∧ arrowSequent κ b c calCollapseSplit) ∧
      ((∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          calConstInl x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calConstInl x y' →
          y = y') ∧ CaseArrow κ a b calConstInl) ∧
      ((∀ x y y', ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1)
          calCollapseSplit x y →
        ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) calCollapseSplit x y' →
          y = y') ∧ CaseArrow κ b c calCollapseSplit) ∧
      (¬ (∀ x y y', ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1)
          calSplitFresh x y →
        ArrowRel genSignature (arrowLocation κ b b) (rootSite 0) (rootSite 1) calSplitFresh x y' →
          y = y') ∧
        ¬ Determinate (arrowLocation κ b b) (arrowPlacement b b) calSplitFresh ∧
        ¬ CaseArrow κ b b calSplitFresh) :=
  ⟨⟨calConstInl_rcShaped ha hb, ⟨0, rfl⟩, calConstInl_arrowSequent ha hb⟩,
    ⟨calSplitFresh_rcShaped hb, ⟨0, rfl⟩, calSplitFresh_arrowSequent hb⟩,
    ⟨calCollapseSplit_rcShaped hb hc, ⟨0, rfl⟩, calCollapseSplit_arrowSequent hb hc⟩,
    ⟨(caseArrow_functional ha hb (calConstInl_caseArrow ha hb)).2.2, calConstInl_caseArrow ha hb⟩,
    ⟨(caseArrow_functional hb hc (calCollapseSplit_caseArrow hb hc)).2.2,
      calCollapseSplit_caseArrow hb hc⟩,
    ⟨not_functional_calSplitFresh hb, not_determinate_calSplitFresh hb,
      not_caseArrow_calSplitFresh hb⟩⟩

/-- **`f` then `g`: one occurrence, a case-defined arrow** (calibration; ledger G1.comp; HD3d: "Left
tree: g∘f has exactly one compatible pair, residual [ +i(⋆), −o(a) ], hence shaped and
functional"): at `1 → 2 → 2`, with principal unifiers the composite of `f` and `g` has an
execution; and every execution `E₁` has exactly one occurrence. Its class passes through `f`'s star
and `g`'s first star `[+i(a), −o(a)]` (`composite_exists_occurrence`); none passes through `g`'s
second star, whose guard `b` does not unify with `f`'s output `a` (`composite_occurrence_class`).
Its star carries the input `⋆` and the output `a`. `E₁` is an R_c-shaped member with the relation
`{(⋆, a)}` (`composite_execution_shaped`, `f` being functional), and determinate, its output being
closed, so a case-defined arrow, although `g` is not. -/
theorem calConstInlSplitFresh_composite (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    (HMGU → ∃ E₁, CompositeExecution b calConstInl calSplitFresh E₁) ∧
    ∀ E₁, CompositeExecution b calConstInl calSplitFresh E₁ →
      (∃ o₀ : E₁.Occurrence, (∀ o, o = o₀) ∧
        (∀ i π, (E₁.starAt o₀).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
          π = unitTerm) ∧
        ∀ i s, (E₁.starAt o₀).2 i = LocalisedStellar.siteRay false (rootSite 1) s →
          s = inlTerm unitTerm) ∧
      CaseArrow κ a b E₁ ∧
      ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) E₁ x y ↔
        x = unitTerm ∧ y = inlTerm unitTerm := by
  have hfs := calConstInl_rcShaped (κ := κ) ha hb
  have hgs := calSplitFresh_rcShaped (κ := κ) hb
  have hfne : ∃ k, (calConstInl k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calSplitFresh j).isSome = true := ⟨0, rfl⟩
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hvb : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  -- the rays of the factors that the classes meet
  have hf_in : calConstInl.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) unitTerm) :=
    (rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mpr
      ⟨unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩
  have hf_out : calConstInl.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (inlTerm unitTerm)) :=
    (rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mpr
      ⟨unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩
  have hg_in : ∀ j d, (genValues Fixtures.two)[j]? = some d →
      calSplitFresh.rayRef j 0 = some (LocalisedStellar.siteRay true (rootSite 0) d) :=
    fun _ d hd => (rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := calSplitFreshOutput)).mpr ⟨d, hd, .inl ⟨rfl, rfl⟩⟩
  have hg_out : calSplitFresh.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (inlTerm unitTerm)) :=
    (rayRef_groundSplit (dom := genValues Fixtures.two) (u := calSplitFreshOutput)).mpr
      ⟨inlTerm unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩
  refine ⟨fun hMGU => ?_, fun E₁ hE₁ => ?_⟩
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root ha hfs hfne hb hgs
      hgne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨σ₀, σ₁, hσ, hE⟩ := hE₁
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨-, uniq⟩ := composite_execution_stars hσ ha hfs hfne hb hgs hgne hb hcs hiso hvar
  -- the class through `f`'s star and `g`'s first star
  obtain ⟨o₀, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hσ ha hfs hfne hb hgs hgne hcs hcov
    (k := 0) (j := 0) rfl rfl (y := inlTerm unitTerm) (θf := fun z => .var z)
    (θg := fun z => .var z)
    (fun q t hq => by
      obtain ⟨d, -, rfl⟩ := eq_output_of_rayRef_groundSplit (dom := [unitTerm])
        (u := fun _ => inlTerm unitTerm) hq
      exact Term.subst_var _)
    (fun q u hq => by
      have h' := eq_guard_of_rayRef_groundSplit (dom := genValues Fixtures.two)
        (u := calSplitFreshOutput) hq
      rw [Term.subst_var]
      exact (Option.some.inj h').symm)
  -- every occurrence is that one, and keeps `f`'s input and `g`'s first output
  have hclass : ∀ o : E₁.Occurrence, o = o₀ ∧
      (∀ i π, (E₁.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) π → π = unitTerm) ∧
      ∀ i s, (E₁.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) s →
        s = inlTerm unitTerm := by
    intro o
    obtain ⟨v₀', v₂', k, j, hv₀', hk, hv₂', hj, hunif, hin, hout⟩ :=
      composite_occurrence_class hσ ha hfs hfne hb hgs hgne hcs hvar o
    obtain rfl : k = 0 := by
      have h' := (occurs_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mp hk
      simp only [List.length_cons, List.length_nil] at h'
      omega
    obtain rfl : j = 0 := by
      have h' := (occurs_groundSplit (dom := genValues Fixtures.two)
        (u := calSplitFreshOutput)).mp hj
      rw [genValues_two] at h'
      simp only [List.length_cons, List.length_nil] at h'
      rcases (show j = 0 ∨ j = 1 by omega) with h | rfl
      · exact h
      · exact absurd (eq_of_unifiable_values hva hvb (hunif 1 0 _ _ hf_out (hg_in 1 _ rfl)))
          inlTerm_unit_ne_inrTerm_unit
    exact ⟨uniq o o₀ 0 0 v₀' v₂' v₀ w₀ hv₀' hv₂' hv₀ hw₀,
      fun i π hi => hin 0 _ i π hf_in (ground_of_isValue (S := genSignature) (τ := .one) .unit) hi,
      fun i s hi => hout 1 _ i s hg_out (ground_of_isValue hva) hi⟩
  -- shape, membership and relation: `f` is functional (`composite_execution_shaped`)
  obtain ⟨hEs, hEm, hErel⟩ := composite_execution_shaped hσ ha hb hb hfs
    (calConstInl_arrowSequent ha hb) (caseArrow_functional ha hb (calConstInl_caseArrow ha hb)).2.2
    hgs (calSplitFresh_arrowSequent hb) hE
  -- determinacy: the output is closed
  have hdet : Determinate (arrowLocation κ a b) (arrowPlacement a b) E₁ :=
    determinate_of_ground_outputs (arrowShape_of_rcShaped ha hb hEs) fun k _ t h => by
      obtain ⟨hk, i, hi⟩ := exists_starAt_ray_of_rayRef h
      rw [(hclass ⟨k, hk⟩).2.2 i t hi]
      exact ground_of_isValue hva
  refine ⟨⟨o₀, fun o => (hclass o).1, (hclass o₀).2.1, (hclass o₀).2.2⟩, ⟨⟨hEs, hdet⟩, hEm⟩,
    fun x y => (hErel x y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y', hxy, hyz⟩
    obtain ⟨rfl, rfl⟩ := (calConstInl_arrowRel ha hb).mp hxy
    rcases (calSplitFresh_arrowRel hb).mp hyz with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h inlTerm_unit_ne_inrTerm_unit
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (calConstInl_arrowRel ha hb).mpr ⟨rfl, rfl⟩,
      (calSplitFresh_arrowRel hb).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- **The left bracketing `h ∘ (g ∘ f)` stays within case-defined arrows** (calibration; ledger
G1.comp; HD3d: "h∘(g∘f) similarly has exactly one pair and residual [ +i(⋆), −o(⋆) ]; both nodes
are admitted CaseArrows"): with principal unifiers `f` then `g` has a composite; every composite
`E₁` has one occurrence and is a case-defined arrow `1 → 2` with relation `{(⋆, a)}`
(`calConstInlSplitFresh_composite`); then, for every such `E₁`, `E₁` then `h` has a composite with
principal unifiers, and every composite `E` has one occurrence, its class through `E₁`'s star and
`h`'s first star (`E₁`'s output `a` does not unify with `h`'s second guard `b`), its star carrying
`⋆` and `⋆`, and is a case-defined arrow `1 → 1` with relation `{(⋆, ⋆)}` (Lemma A,
`composite_execution`, both factors being case-defined). -/
theorem calBracketing_left (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (HMGU → ∃ E₁, CompositeExecution b calConstInl calSplitFresh E₁) ∧
    ∀ E₁, CompositeExecution b calConstInl calSplitFresh E₁ →
      (∃ o₀ : E₁.Occurrence, ∀ o, o = o₀) ∧ CaseArrow κ a b E₁ ∧
      (∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) E₁ x y ↔
        x = unitTerm ∧ y = inlTerm unitTerm) ∧
      (HMGU → ∃ E, CompositeExecution b E₁ calCollapseSplit E) ∧
      ∀ E, CompositeExecution b E₁ calCollapseSplit E →
        (∃ o₀ : E.Occurrence, (∀ o, o = o₀) ∧
          (∀ i π, (E.starAt o₀).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
            π = unitTerm) ∧
          ∀ i s, (E.starAt o₀).2 i = LocalisedStellar.siteRay false (rootSite 1) s →
            s = unitTerm) ∧
        CaseArrow κ a c E ∧
        ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          x = unitTerm ∧ z = unitTerm := by
  obtain ⟨hex₁, hall₁⟩ := calConstInlSplitFresh_composite (κ := κ) ha hb
  have hhs := calCollapseSplit_rcShaped (κ := κ) hb hc
  have hhne : ∃ j, (calCollapseSplit j).isSome = true := ⟨0, rfl⟩
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hvb : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hh_in : ∀ j d, (genValues Fixtures.two)[j]? = some d →
      calCollapseSplit.rayRef j 0 = some (LocalisedStellar.siteRay true (rootSite 0) d) :=
    fun _ d hd => (rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := fun _ => unitTerm)).mpr ⟨d, hd, .inl ⟨rfl, rfl⟩⟩
  have hh_out : calCollapseSplit.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) :=
    (rayRef_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mpr
      ⟨inlTerm unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩
  refine ⟨hex₁, fun E₁ hE₁ => ?_⟩
  obtain ⟨⟨o₀, hone, hin₁, hout₁⟩, hE₁c, hrel₁⟩ := hall₁ E₁ hE₁
  have hE₁s : RcShaped κ (arrowPlacement a b) E₁ := hE₁c.1.toRcShaped
  have hE₁ne : ∃ k, (E₁ k).isSome = true := ⟨o₀.val, o₀.property⟩
  -- `E₁`'s rays at its one star: the input `⋆` and the output `a`
  have hE₁in : ∀ p π, E₁.rayRef o₀.val p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      π = unitTerm := fun _ π h => by
    obtain ⟨_, i, hi⟩ := exists_starAt_ray_of_rayRef h
    exact hin₁ i π hi
  have hE₁out : ∀ q t, E₁.rayRef o₀.val q =
      some (LocalisedStellar.siteRay false (rootSite 1) t) → t = inlTerm unitTerm :=
    fun _ t h => by
      obtain ⟨_, i, hi⟩ := exists_starAt_ray_of_rayRef h
      exact hout₁ i t hi
  refine ⟨⟨o₀, hone⟩, hE₁c, hrel₁, fun hMGU => ?_, fun E hE' => ?_⟩
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root ha hE₁s hE₁ne hb
      hhs hhne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨τ₀, τ₁, hτ, hE⟩ := hE'
  obtain ⟨hEc, hErel⟩ := composite_execution hτ ha hb hc hE₁c (calCollapseSplit_caseArrow hb hc) hE
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨-, uniq⟩ := composite_execution_stars hτ ha hE₁s hE₁ne hb hhs hhne hc hcs hiso hvar
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists ha hE₁s o₀.property
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists ha hE₁s o₀.property
  have hπ₀ := hE₁in p₀ π₀ hp₀
  subst hπ₀
  -- the class through `E₁`'s star and `h`'s first star
  obtain ⟨e₀, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hτ ha hE₁s hE₁ne hb hhs hhne hcs hcov
    (k := o₀.val) (j := 0) o₀.property rfl (y := inlTerm unitTerm) (θf := fun z => .var z)
    (θg := fun z => .var z)
    (fun q t hq => by rw [Term.subst_var]; exact hE₁out q t hq)
    (fun q u hq => by
      have h' := eq_guard_of_rayRef_groundSplit (dom := genValues Fixtures.two)
        (u := fun _ => unitTerm) hq
      rw [Term.subst_var]
      exact (Option.some.inj h').symm)
  -- every occurrence is that one, and keeps `E₁`'s input and `h`'s output
  have hclass : ∀ e : E.Occurrence, e = e₀ ∧
      (∀ i π, (E.starAt e).2 i = LocalisedStellar.siteRay true (rootSite 0) π → π = unitTerm) ∧
      ∀ i s, (E.starAt e).2 i = LocalisedStellar.siteRay false (rootSite 1) s → s = unitTerm := by
    intro e
    obtain ⟨v₀', v₂', k, j, hv₀', hk, hv₂', hj, hunif, hin, hout⟩ :=
      composite_occurrence_class hτ ha hE₁s hE₁ne hb hhs hhne hcs hvar e
    obtain rfl : k = o₀.val := congrArg Subtype.val (hone ⟨k, hk⟩)
    obtain rfl : j = 0 := by
      have h' := (occurs_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mp hj
      rw [genValues_two] at h'
      simp only [List.length_cons, List.length_nil] at h'
      rcases (show j = 0 ∨ j = 1 by omega) with h | rfl
      · exact h
      · have hu := hunif q₀ 0 t₀ _ hq₀ (hh_in 1 _ rfl)
        rw [hE₁out q₀ t₀ hq₀] at hu
        exact absurd (eq_of_unifiable_values hva hvb hu) inlTerm_unit_ne_inrTerm_unit
    exact ⟨uniq e e₀ _ 0 v₀' v₂' v₀ w₀ hv₀' hv₂' hv₀ hw₀,
      fun i π hi => hin p₀ _ i π hp₀ (ground_of_isValue (S := genSignature) (τ := .one) .unit) hi,
      fun i s hi => hout 1 _ i s hh_out
        (ground_of_isValue (S := genSignature) (τ := .one) .unit) hi⟩
  refine ⟨⟨e₀, fun e => (hclass e).1, (hclass e₀).2.1, (hclass e₀).2.2⟩, hEc, fun x z =>
    (hErel x z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨((hrel₁ x y).mp hxy).1, ((calCollapseSplit_arrowRel hb hc).mp hyz).2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hrel₁ _ _).mpr ⟨rfl, rfl⟩, (calCollapseSplit_arrowRel hb hc).mpr ⟨hva, rfl⟩⟩

/-- **The classes of `h ∘ g`: three, through `(g_a, h_a)`, `(g_b, h_a)` and `(g_b, h_b)`**
(calibration; ledger G1.comp; HD3d: "Right tree: h∘g has three correct saturated diagram classes,
one (g_a,h_a), two (g_b,h_a) and (g_b,h_b)"): at `2 → 2 → 1`, for every relocations of the
composite and every representative family and principal solutions that `IsExecution` admits, the
execution has exactly three occurrences, whose classes pass through `g`'s first star and `h`'s first
star, `g`'s second star and `h`'s first, and `g`'s second star and `h`'s second
(`composite_exists_occurrence`, `groundSplitTwo_two_occurrences`); no class passes through `g`'s
first star and `h`'s second, `g`'s output `a` not unifying with `h`'s guard `b`
(`composite_occurrence_class`). The three stars carry the guards `a`, `b` and `b`, and the output
`⋆`. -/
theorem calSplitFreshCollapse_classes {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁)
    (hb : κ b = some Fixtures.two) (hc : κ c = some .one) {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ calSplitFresh calCollapseSplit) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ calSplitFresh calCollapseSplit) DualD,
      δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o))
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    ∃ o₁ o₂ o₃ : E.Occurrence, o₁ ≠ o₂ ∧ o₁ ≠ o₃ ∧ o₂ ≠ o₃ ∧ (∀ o, o = o₁ ∨ o = o₂ ∨ o = o₃) ∧
      (∃ v₀ v₂ : Fin (rep o₁).graph.vertexCount,
        (rep o₁).map.vertex v₀ = 4 * 0 ∧ (rep o₁).map.vertex v₂ = 2 * 0 + 1) ∧
      (∃ v₀ v₂ : Fin (rep o₂).graph.vertexCount,
        (rep o₂).map.vertex v₀ = 4 * 1 ∧ (rep o₂).map.vertex v₂ = 2 * 0 + 1) ∧
      (∃ v₀ v₂ : Fin (rep o₃).graph.vertexCount,
        (rep o₃).map.vertex v₀ = 4 * 1 ∧ (rep o₃).map.vertex v₂ = 2 * 1 + 1) ∧
      (∀ o (v₀ v₂ : Fin (rep o).graph.vertexCount), (rep o).map.vertex v₀ = 4 * 0 →
        (rep o).map.vertex v₂ ≠ 2 * 1 + 1) ∧
      (∀ i π, (E.starAt o₁).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
        π = inlTerm unitTerm) ∧
      (∀ i π, (E.starAt o₂).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
        π = inrTerm unitTerm) ∧
      (∀ i π, (E.starAt o₃).2 i = LocalisedStellar.siteRay true (rootSite 0) π →
        π = inrTerm unitTerm) ∧
      ∀ o i s, (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) s → s = unitTerm := by
  have hgs := calSplitFresh_rcShaped (κ := κ) hb
  have hhs := calCollapseSplit_rcShaped (κ := κ) hb hc
  have hgne : ∃ k, (calSplitFresh k).isSome = true := ⟨0, rfl⟩
  have hhne : ∃ j, (calCollapseSplit j).isSome = true := ⟨0, rfl⟩
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hvb : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hg_in : ∀ j d, (genValues Fixtures.two)[j]? = some d →
      calSplitFresh.rayRef j 0 = some (LocalisedStellar.siteRay true (rootSite 0) d) :=
    fun _ d hd => (rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := calSplitFreshOutput)).mpr ⟨d, hd, .inl ⟨rfl, rfl⟩⟩
  have hg_out : calSplitFresh.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (inlTerm unitTerm)) :=
    (rayRef_groundSplit (dom := genValues Fixtures.two) (u := calSplitFreshOutput)).mpr
      ⟨inlTerm unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩
  have hh_in : ∀ j d, (genValues Fixtures.two)[j]? = some d →
      calCollapseSplit.rayRef j 0 = some (LocalisedStellar.siteRay true (rootSite 0) d) :=
    fun _ d hd => (rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := fun _ => unitTerm)).mpr ⟨d, hd, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨-, uniq⟩ := composite_execution_stars hρ hb hgs hgne hb hhs hhne hc hcs hiso hvar
  have hclass := composite_occurrence_class hρ hb hgs hgne hb hhs hhne hcs hvar
  -- the class through `g_a` and `h_a`
  obtain ⟨o₁, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hρ hb hgs hgne hb hhs hhne hcs hcov
    (k := 0) (j := 0) rfl rfl (y := inlTerm unitTerm) (θf := fun z => .var z)
    (θg := fun z => .var z)
    (fun q t hq => by
      obtain ⟨d, hd, rfl⟩ := eq_output_of_rayRef_groundSplit (dom := genValues Fixtures.two)
        (u := calSplitFreshOutput) hq
      obtain rfl : inlTerm unitTerm = d := Option.some.inj hd
      exact Term.subst_var _)
    (fun q u hq => by
      have h' := eq_guard_of_rayRef_groundSplit (dom := genValues Fixtures.two)
        (u := fun _ => unitTerm) hq
      rw [Term.subst_var]
      exact (Option.some.inj h').symm)
  -- the classes through `g_b` and each star of `h`
  obtain ⟨o₂, o₃, v₂, w₂, v₃, w₃, hv₂, hw₂, hv₃, hw₃, h23⟩ :=
    groundSplitTwo_two_occurrences (u := fun _ => unitTerm) hρ hb hb hgs (k := 1) rfl
      (fun q t hq => by
        obtain ⟨d, hd, rfl⟩ := eq_output_of_rayRef_groundSplit (dom := genValues Fixtures.two)
          (u := calSplitFreshOutput) hq
        obtain rfl : inrTerm unitTerm = d := Option.some.inj hd
        exact ⟨1, rfl⟩) hhs hcs hcov
  have h12 : o₁ ≠ o₂ := fun h => by
    subst h
    exact absurd (composite_class_eq hρ hb hgs hgne hb hhs hhne (hcs o₁).2 hv₀ hw₀ hv₂ hw₂).1
      (by decide)
  have h13 : o₁ ≠ o₃ := fun h => by
    subst h
    exact absurd (composite_class_eq hρ hb hgs hgne hb hhs hhne (hcs o₁).2 hv₀ hw₀ hv₃ hw₃).1
      (by decide)
  -- no class through `g_a` and `h_b`: `a` does not unify with `b`
  have hno : ∀ o (v₀ v₂ : Fin (rep o).graph.vertexCount), (rep o).map.vertex v₀ = 4 * 0 →
      (rep o).map.vertex v₂ ≠ 2 * 1 + 1 := fun o _ _ h0 h1 => by
    obtain ⟨v₀'', v₂'', k, j, hv₀'', -, hv₂'', -, hunif, -, -⟩ := hclass o
    obtain ⟨rfl, rfl⟩ := composite_class_eq hρ hb hgs hgne hb hhs hhne (hcs o).2 hv₀'' hv₂'' h0 h1
    exact inlTerm_unit_ne_inrTerm_unit
      (eq_of_unifiable_values hva hvb (hunif 1 0 _ _ hg_out (hh_in 1 _ rfl)))
  -- the guard of a class through `g`'s star `k` is `g`'s guard there
  have hguard : ∀ o (v₀ v₂ : Fin (rep o).graph.vertexCount) (k j : Nat) (d : Term signature),
      (rep o).map.vertex v₀ = 4 * k → (rep o).map.vertex v₂ = 2 * j + 1 →
      (genValues Fixtures.two)[k]? = some d →
      ∀ i π, (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) π → π = d := by
    intro o _ _ k j d h0 h2 hd i π hi
    obtain ⟨v₀'', v₂'', k', j', hv₀'', -, hv₂'', -, -, hin, -⟩ := hclass o
    obtain ⟨rfl, rfl⟩ := composite_class_eq hρ hb hgs hgne hb hhs hhne (hcs o).2 hv₀'' hv₂'' h0 h2
    exact hin 0 d i π (hg_in _ d hd)
      (ground_of_isValue (mem_genValues_iff.mp (List.mem_of_getElem? hd))) hi
  refine ⟨o₁, o₂, o₃, h12, h13, h23, fun o => ?_, ⟨v₀, w₀, hv₀, hw₀⟩, ⟨v₂, w₂, hv₂, hw₂⟩,
    ⟨v₃, w₃, hv₃, hw₃⟩, hno, hguard o₁ v₀ w₀ 0 0 _ hv₀ hw₀ rfl, hguard o₂ v₂ w₂ 1 0 _ hv₂ hw₂ rfl,
    hguard o₃ v₃ w₃ 1 1 _ hv₃ hw₃ rfl, fun o i s hi => ?_⟩
  · obtain ⟨v₀', v₂', k, j, hv₀', hk, hv₂', hj, -, -, -⟩ := hclass o
    have hk2 := (occurs_groundSplit (dom := genValues Fixtures.two)
      (u := calSplitFreshOutput)).mp hk
    have hj2 := (occurs_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mp hj
    rw [genValues_two] at hk2 hj2
    simp only [List.length_cons, List.length_nil] at hk2 hj2
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact .inl (uniq o o₁ 0 0 v₀' v₂' v₀ w₀ hv₀' hv₂' hv₀ hw₀)
    · exact absurd hv₂' (hno o v₀' v₂' hv₀')
    · exact .inr (.inl (uniq o o₂ 1 0 v₀' v₂' v₂ w₂ hv₀' hv₂' hv₂ hw₂))
    · exact .inr (.inr (uniq o o₃ 1 1 v₀' v₂' v₃ w₃ hv₀' hv₂' hv₃ hw₃))
  · obtain ⟨-, -, -, j, -, -, -, hj, -, -, hout⟩ := hclass o
    obtain ⟨q₁, s₁, hq₁⟩ := arrow_output_exists hb hhs hj
    obtain ⟨d, -, rfl⟩ := eq_output_of_rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := fun _ => unitTerm) hq₁
    exact hout q₁ _ i s hq₁ (ground_of_isValue (S := genSignature) (τ := .one) .unit) hi

/-- **The right bracketing's intermediate `h ∘ g` is not R_c-shaped** (calibration; ledger G1.comp;
HD3d: "The last two occurrences are distinct by coverage and distinct representative labels; same
b guard violates split-disjointness. Every such execution fails RcShaped"): at `2 → 2 → 1`, with
principal unifiers `g` then `h` has a composite; and every composite `E₂` has exactly three
occurrences (`calSplitFreshCollapse_classes`), with the guards `a`, `b` and `b`. The last two are
distinct occurrences whose guards unify, so `E₂` is not R_c-shaped (`arrow_guards_apart`) and not a
member (D1-a). It has every other premise of the shape converse `rcShaped_of_arrowShape`: the
arrow shape, typing and finite support (`composite_execution_arrowRel`), and a star. Its relation is
still `R_h ∘ R_g = V_2 × {⋆}`. -/
theorem calBracketing_right (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    (HMGU → ∃ E₂, CompositeExecution b calSplitFresh calCollapseSplit E₂) ∧
    ∀ E₂, CompositeExecution b calSplitFresh calCollapseSplit E₂ →
      (∃ o₁ o₂ o₃ : E₂.Occurrence, o₁ ≠ o₂ ∧ o₁ ≠ o₃ ∧ o₂ ≠ o₃ ∧
        (∀ o, o = o₁ ∨ o = o₂ ∨ o = o₃) ∧
        (∃ p, E₂.rayRef o₁.val p =
          some (LocalisedStellar.siteRay true (rootSite 0) (inlTerm unitTerm))) ∧
        (∃ p, E₂.rayRef o₂.val p =
          some (LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm))) ∧
        ∃ p, E₂.rayRef o₃.val p =
          some (LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm))) ∧
      ArrowShape (rootSite 0) (rootSite 1) E₂ ∧ Typed genSignature (arrowLocation κ b c) E₂ ∧
      (∃ n, E₂.SupportBelow n) ∧
      ¬ RcShaped κ (arrowPlacement b c) E₂ ∧ ¬ arrowSequent κ b c E₂ ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) E₂ x z ↔
        IsValue genSignature Fixtures.two x ∧ z = unitTerm := by
  have hgs := calSplitFresh_rcShaped (κ := κ) hb
  have hhs := calCollapseSplit_rcShaped (κ := κ) hb hc
  have hgne : ∃ k, (calSplitFresh k).isSome = true := ⟨0, rfl⟩
  have hhne : ∃ j, (calCollapseSplit j).isSome = true := ⟨0, rfl⟩
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  refine ⟨fun hMGU => ?_, fun E₂ hE₂ => ?_⟩
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root hb hgs hgne hb hhs
      hhne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨σ₀, σ₁, hσ, hE⟩ := hE₂
  obtain ⟨hAS, hET, hsupp, hrel⟩ := composite_execution_arrowRel hσ hb hb hc hgs hhs hE
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨o₁, o₂, o₃, h12, h13, h23, hcover, -, -, -, -, hg₁, hg₂, hg₃, -⟩ :=
    calSplitFreshCollapse_classes hσ hb hc hcs hiso hcov hvar
  -- the guard of each occurrence, as a ray of `E₂`
  have hguard : ∀ (o : E₂.Occurrence) (d : Term signature),
      (∀ i π, (E₂.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) π → π = d) →
      ∃ p, E₂.rayRef o.val p = some (LocalisedStellar.siteRay true (rootSite 0) d) := by
    intro o d h
    obtain ⟨p, π, hp⟩ := hAS.input o.val o.property
    obtain ⟨_, i, hi⟩ := exists_starAt_ray_of_rayRef hp
    exact ⟨p, by rw [hp, h i π hi]⟩
  obtain ⟨p₂, hp₂⟩ := hguard o₂ _ hg₂
  obtain ⟨p₃, hp₃⟩ := hguard o₃ _ hg₃
  have hnot : ¬ RcShaped κ (arrowPlacement b c) E₂ := fun hEs =>
    arrow_guards_apart hb hEs (fun h => h23 (Subtype.ext h)) hp₂ hp₃
      ⟨fun z => .var z, fun z => .var z, rfl⟩
  refine ⟨⟨o₁, o₂, o₃, h12, h13, h23, hcover, hguard o₁ _ hg₁, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩⟩, hAS, hET,
    hsupp, hnot, fun hEm => hnot (rcShaped_of_arrowSequent hb hc hEm), fun x z =>
      (hrel x z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨-, rfl⟩ := (calCollapseSplit_arrowRel hb hc).mp hyz
    refine ⟨?_, rfl⟩
    rcases (calSplitFresh_arrowRel hb).mp hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl .unit
    · exact .inr .unit
  · rintro ⟨hx, rfl⟩
    refine ⟨inlTerm unitTerm, ?_, (calCollapseSplit_arrowRel hb hc).mpr ⟨hva, rfl⟩⟩
    rcases mem_genValues_two.mp (mem_genValues_iff.mpr hx) with rfl | rfl
    · exact (calSplitFresh_arrowRel hb).mpr (.inl ⟨rfl, rfl⟩)
    · exact (calSplitFresh_arrowRel hb).mpr (.inr ⟨rfl, hva⟩)

/-- **The two bracketings agree as relations** (calibration; ledger G1.comp; HD3d: "both ordinary
relational bracketings agree"): for every composite `E₁` of `f` then `g`, every composite `E` of
`E₁` then `h`, and every composite `E₂` of `g` then `h`, the relation of `E` is `R_{E₂} ∘ R_f`,
both being `{(⋆, ⋆)}` (`calBracketing_left`, `calBracketing_right`). This is relational only: it
does not say that `f` then `E₂` has an execution, which the R_c-shaped composition lemmas do not
give; the per-star composition does (`calBracketing_rightContinuation`), and `calBracketing`
compares the two bracketings by flat keys. -/
theorem calBracketing_relations (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) {E₁ E E₂ : RawConstellation signature}
    (hE₁ : CompositeExecution b calConstInl calSplitFresh E₁)
    (hE : CompositeExecution b E₁ calCollapseSplit E)
    (hE₂ : CompositeExecution b calSplitFresh calCollapseSplit E₂) (x z : Term signature) :
    ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
      ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calConstInl x y ∧
        ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) E₂ y z := by
  obtain ⟨-, -, -, -, hall⟩ := (calBracketing_left ha hb hc).2 E₁ hE₁
  obtain ⟨-, -, hrel⟩ := hall E hE
  obtain ⟨-, -, -, -, -, -, hrel₂⟩ := (calBracketing_right hb hc).2 E₂ hE₂
  rw [hrel x z]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (calConstInl_arrowRel ha hb).mpr ⟨rfl, rfl⟩, (hrel₂ _ _).mpr ⟨.inl .unit, rfl⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨((calConstInl_arrowRel ha hb).mp hxy).1, ((hrel₂ y z).mp hyz).2⟩

/-! ### The raw right continuation and the two bracketings by flat keys

The per-star composition of `CaseTyped.Composition` (`composite_perStarArrows`) takes `E₂ = h ∘ g`
as a second factor, which the R_c-shaped lemmas cannot: each occurrence of a composite is a
solvable pair of stars, with the joined relation. The helpers below compute the factors' star
relations and solvable pairs. -/

/-- **The values of `2` by position** (support; private, S0.pres): `a` at `0`, `b` at `1`. -/
private theorem getElem?_genValues_two {k : Nat} {y : Term signature} :
    (genValues Fixtures.two)[k]? = some y ↔
      (k = 0 ∧ y = inlTerm unitTerm) ∨ (k = 1 ∧ y = inrTerm unitTerm) := by
  constructor
  · intro h
    match k, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | k + 2, h => simp [genValues_two] at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

/-- **The only star of a constellation with one occurrence has its relation** (support; private,
S0.sequent). -/
private theorem starJointRel_iff_jointRel_of_unique {S : SortSignature} {L : Location S}
    {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature} (o₀ : Φ.Occurrence)
    (hone : ∀ o, o = o₀) {k : Nat} {s : RawStar signature} (hs : Φ k = some s)
    (v : Nat → Term signature) :
    StarJointRel S L i os s v ↔ JointRel S L i os Φ v := by
  refine ⟨fun h => ⟨k, s, hs, h⟩, fun ⟨k', s', hs', h⟩ => ?_⟩
  have hk : (Φ k).isSome = true := by rw [hs]; rfl
  have hk' : (Φ k').isSome = true := by rw [hs']; rfl
  have e : k' = k := congrArg Subtype.val ((hone ⟨k', hk'⟩).trans (hone ⟨k, hk⟩).symm)
  subst e
  rw [hs] at hs'
  cases hs'
  exact h

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **The relation of `f`'s star** (support; private, S0.sequent): `⋆` to `a`. -/
private theorem starJointRel_calConstInl (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    {k : Nat} {s : RawStar signature} (hs : calConstInl k = some s) (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues x y) ↔
      x = unitTerm ∧ y = inlTerm unitTerm := by
  refine (starJointRel_groundSplit_iff (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)
    (fun d hd => by
      obtain rfl := List.mem_singleton.mp hd
      exact ground_of_isValue (S := genSignature) (τ := .one) .unit) hs x y).trans ?_
  refine (and_congr Iff.rfl (calConstInl_arrowRel ha hb)).trans ⟨fun ⟨_, h⟩ => h, ?_⟩
  rintro ⟨rfl, rfl⟩
  have hk : (calConstInl k).isSome = true := by rw [hs]; rfl
  have h' := (occurs_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mp hk
  simp only [List.length_cons, List.length_nil] at h'
  obtain rfl : k = 0 := by omega
  exact ⟨rfl, rfl, rfl⟩

/-- **The relations of `g`'s stars** (support; private, S0.sequent): the star `0` relates `a` to
`a`, the star `1` relates `b` to every value of `2`. -/
private theorem starJointRel_calSplitFresh (hb : κ b = some Fixtures.two) {k : Nat}
    {s : RawStar signature} (hs : calSplitFresh k = some s) (y m : Term signature) :
    StarJointRel genSignature (arrowLocation κ b b) (rootSite 0) [rootSite 1] s (pairValues y m) ↔
      (k = 0 ∧ y = inlTerm unitTerm ∧ m = inlTerm unitTerm) ∨
        (k = 1 ∧ y = inrTerm unitTerm ∧ IsValue genSignature Fixtures.two m) := by
  refine (starJointRel_groundSplit_iff (dom := genValues Fixtures.two) (u := calSplitFreshOutput)
    (fun d hd => ground_of_isValue (mem_genValues_iff.mp hd)) hs y m).trans ?_
  refine (and_congr getElem?_genValues_two (calSplitFresh_arrowRel hb)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
    · rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact absurd h inlTerm_unit_ne_inrTerm_unit
    · rcases h with ⟨h, -⟩ | ⟨-, hm⟩
      · exact absurd h.symm inlTerm_unit_ne_inrTerm_unit
      · exact .inr ⟨rfl, rfl, hm⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hm⟩)
    · exact ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inr ⟨rfl, rfl⟩, .inr ⟨rfl, hm⟩⟩

/-- **The relations of `h`'s stars** (support; private, S0.sequent): the star `0` relates `a` to
`⋆`, the star `1` relates `b` to `⋆`. -/
private theorem starJointRel_calCollapseSplit (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) {l : Nat} {s : RawStar signature} (hs : calCollapseSplit l = some s)
    (m z : Term signature) :
    StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] s (pairValues m z) ↔
      ((l = 0 ∧ m = inlTerm unitTerm) ∨ (l = 1 ∧ m = inrTerm unitTerm)) ∧ z = unitTerm := by
  refine (starJointRel_groundSplit_iff (dom := genValues Fixtures.two) (u := fun _ => unitTerm)
    (fun d hd => ground_of_isValue (mem_genValues_iff.mp hd)) hs m z).trans ?_
  refine (and_congr getElem?_genValues_two (calCollapseSplit_arrowRel hb hc)).trans
    ⟨fun ⟨h, _, hz⟩ => ⟨h, hz⟩, fun ⟨h, hz⟩ => ⟨h, ?_, hz⟩⟩
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl .unit
  · exact .inr .unit

/-- **The solvable pairs of `f` then `g`** (support; private, S0.exec): `f`'s star with `g`'s first,
`a` meeting `a`; `a` does not unify with `b`. -/
private theorem solvablePair_calConstInl_calSplitFresh {k j : Nat} :
    SolvablePair calConstInl calSplitFresh k j ↔ k = 0 ∧ j = 0 := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', hu⟩
    obtain ⟨d, hd, rfl⟩ := eq_output_of_rayRef_groundSplit (dom := [unitTerm])
      (u := fun _ => inlTerm unitTerm) hq
    have hu' := eq_guard_of_rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := calSplitFreshOutput) hq'
    have hk : k = 0 := by
      match k, hd with
      | 0, _ => rfl
      | k + 1, hd => simp at hd
    refine ⟨hk, ?_⟩
    rcases getElem?_genValues_two.mp hu' with ⟨hj, -⟩ | ⟨-, rfl⟩
    · exact hj
    · exact absurd (eq_of_unifiable_values (S := genSignature) (τ := Fixtures.two)
        (τ' := Fixtures.two) (.inl .unit) (.inr .unit) hu) inlTerm_unit_ne_inrTerm_unit
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, inlTerm unitTerm, 0, inlTerm unitTerm,
      (rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mpr
        ⟨unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩,
      (rayRef_groundSplit (dom := genValues Fixtures.two) (u := calSplitFreshOutput)).mpr
        ⟨inlTerm unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩,
      fun z => .var z, fun z => .var z, rfl⟩

/-- **The solvable pairs of `g` then `h`** (support; private, S0.exec): `(g_a, h_a)`, `(g_b, h_a)`
and `(g_b, h_b)`; `g`'s output `a` does not unify with `h`'s guard `b`, and its output `v` unifies
with both guards. -/
private theorem solvablePair_calSplitFresh_calCollapseSplit {k l : Nat} :
    SolvablePair calSplitFresh calCollapseSplit k l ↔
      (k = 0 ∧ l = 0) ∨ (k = 1 ∧ (l = 0 ∨ l = 1)) := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', hu⟩
    obtain ⟨d, hd, rfl⟩ := eq_output_of_rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := calSplitFreshOutput) hq
    have hu' := eq_guard_of_rayRef_groundSplit (dom := genValues Fixtures.two)
      (u := fun _ => unitTerm) hq'
    rcases getElem?_genValues_two.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [calSplitFreshOutput_inl] at hu
      rcases getElem?_genValues_two.mp hu' with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact absurd (eq_of_unifiable_values (S := genSignature) (τ := Fixtures.two)
          (τ' := Fixtures.two) (.inl .unit) (.inr .unit) hu) inlTerm_unit_ne_inrTerm_unit
    · rcases getElem?_genValues_two.mp hu' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inr ⟨rfl, .inl rfl⟩
      · exact .inr ⟨rfl, .inr rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact ⟨1, _, 0, _,
        (rayRef_groundSplit (dom := genValues Fixtures.two) (u := calSplitFreshOutput)).mpr
          ⟨inlTerm unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩,
        (rayRef_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mpr
          ⟨inlTerm unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩,
        fun z => .var z, fun z => .var z, rfl⟩
    · exact ⟨1, _, 0, _,
        (rayRef_groundSplit (dom := genValues Fixtures.two) (u := calSplitFreshOutput)).mpr
          ⟨inrTerm unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩,
        (rayRef_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mpr
          ⟨inlTerm unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩,
        fun _ => inlTerm unitTerm, fun z => .var z, (Term.subst_var _).symm⟩
    · exact ⟨1, _, 0, _,
        (rayRef_groundSplit (dom := genValues Fixtures.two) (u := calSplitFreshOutput)).mpr
          ⟨inrTerm unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩,
        (rayRef_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mpr
          ⟨inrTerm unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩,
        fun _ => inrTerm unitTerm, fun z => .var z, (Term.subst_var _).symm⟩

/-- **The right bracketing's intermediate by keys** (support; private, S0.exec): for every
composite `E₂` of `g` then `h`, the bijection of `composite_perStarArrows` sends its three
occurrences to the three solvable pairs, and each occurrence's relation is its pair's join:
`{(a, ⋆)}` for `(g_a, h_a)`, `{(b, ⋆)}` for `(g_b, h_a)` and for `(g_b, h_b)`. -/
private theorem calSplitFreshCollapse_keys (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    {E₂ : RawConstellation signature}
    (hE₂ : CompositeExecution b calSplitFresh calCollapseSplit E₂) :
    ∃ (o₁ o₂ o₃ : E₂.Occurrence) (pair₂ : E₂.Occurrence → Nat × Nat),
      o₁ ≠ o₂ ∧ o₁ ≠ o₃ ∧ o₂ ≠ o₃ ∧ (∀ o, o = o₁ ∨ o = o₂ ∨ o = o₃) ∧
      (∀ k l, SolvablePair calSplitFresh calCollapseSplit k l ↔ ∃ o, pair₂ o = (k, l)) ∧
      pair₂ o₁ = (0, 0) ∧ pair₂ o₂ = (1, 0) ∧ pair₂ o₃ = (1, 1) ∧
      (∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
        (E₂.starAt o₁) (pairValues y z) ↔ y = inlTerm unitTerm ∧ z = unitTerm) ∧
      (∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
        (E₂.starAt o₂) (pairValues y z) ↔ y = inrTerm unitTerm ∧ z = unitTerm) ∧
      ∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
        (E₂.starAt o₃) (pairValues y z) ↔ y = inrTerm unitTerm ∧ z = unitTerm := by
  have hg := perStarArrow_of_rcShaped hb (calSplitFresh_rcShaped (κ := κ) hb)
  have hh := perStarArrow_of_rcShaped hb (calCollapseSplit_rcShaped (κ := κ) hb hc)
  obtain ⟨-, hall⟩ := composite_perStarArrows hb hb hc hg ⟨0, rfl⟩ hh ⟨0, rfl⟩
  obtain ⟨-, -, pair₂, hinj, hsolv, hrels⟩ := hall E₂ hE₂
  obtain ⟨o₁, h₁⟩ := (hsolv 0 0).mp
    (solvablePair_calSplitFresh_calCollapseSplit.mpr (.inl ⟨rfl, rfl⟩))
  obtain ⟨o₂, h₂⟩ := (hsolv 1 0).mp
    (solvablePair_calSplitFresh_calCollapseSplit.mpr (.inr ⟨rfl, .inl rfl⟩))
  obtain ⟨o₃, h₃⟩ := (hsolv 1 1).mp
    (solvablePair_calSplitFresh_calCollapseSplit.mpr (.inr ⟨rfl, .inr rfl⟩))
  -- each occurrence's relation, the join of its pair's star relations
  have hrel : ∀ o k l, pair₂ o = (k, l) → ∀ y z,
      StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] (E₂.starAt o)
          (pairValues y z) ↔
        ∃ m, ((k = 0 ∧ y = inlTerm unitTerm ∧ m = inlTerm unitTerm) ∨
            (k = 1 ∧ y = inrTerm unitTerm ∧ IsValue genSignature Fixtures.two m)) ∧
          ((l = 0 ∧ m = inlTerm unitTerm) ∨ (l = 1 ∧ m = inrTerm unitTerm)) ∧ z = unitTerm := by
    intro o k l ho y z
    obtain ⟨sf, sg, hsf, hsg, h⟩ := hrels o
    rw [ho] at hsf hsg
    exact (h (pairValues y z)).trans (exists_congr fun m => and_congr
      (starJointRel_calSplitFresh hb hsf y m) (starJointRel_calCollapseSplit hb hc hsg m z))
  refine ⟨o₁, o₂, o₃, pair₂, fun h => ?_, fun h => ?_, fun h => ?_, fun o => ?_, hsolv, h₁, h₂, h₃,
    fun y z => (hrel o₁ 0 0 h₁ y z).trans ⟨?_, ?_⟩, fun y z => (hrel o₂ 1 0 h₂ y z).trans ⟨?_, ?_⟩,
    fun y z => (hrel o₃ 1 1 h₃ y z).trans ⟨?_, ?_⟩⟩
  · rw [h, h₂] at h₁
    cases h₁
  · rw [h, h₃] at h₁
    cases h₁
  · rw [h, h₃] at h₂
    cases h₂
  · rcases solvablePair_calSplitFresh_calCollapseSplit.mp ((hsolv _ _).mpr ⟨o, rfl⟩) with
      ⟨hk, hl⟩ | ⟨hk, hl | hl⟩
    · exact .inl (hinj o o₁ (by rw [h₁]; exact Prod.ext hk hl))
    · exact .inr (.inl (hinj o o₂ (by rw [h₂]; exact Prod.ext hk hl)))
    · exact .inr (.inr (hinj o o₃ (by rw [h₃]; exact Prod.ext hk hl)))
  · rintro ⟨m, ⟨-, rfl, -⟩ | ⟨h, -⟩, -, hz⟩
    · exact ⟨rfl, hz⟩
    · exact absurd h (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨m, ⟨h, -⟩ | ⟨-, rfl, -⟩, -, hz⟩
    · exact absurd h (by decide)
    · exact ⟨rfl, hz⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, .inr ⟨rfl, rfl, .inl .unit⟩, .inl ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨m, ⟨h, -⟩ | ⟨-, rfl, -⟩, -, hz⟩
    · exact absurd h (by decide)
    · exact ⟨rfl, hz⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, .inr ⟨rfl, rfl, .inr .unit⟩, .inr ⟨rfl, rfl⟩, rfl⟩

/-- **HD3d's raw right continuation: `f` then `h ∘ g` executes** (calibration; ledger G1.comp; the
review of #501, item 5: "calBracketing_relations is a relational comparison, not a theorem that the
right-associated execution exists … finish HF4's raw continuation"; HD3d, #58 comment 7327598315:
"This is failure of closure of an intermediate domain, NOT a proof that raw execution cannot
continue"): at `1 → 2 → 1`, for every composite `E₂` of `g` then `h`,
- `E₂` is a per-star arrow `2 → 1` (`calBracketing_right`), though not R_c-shaped;
- the solvable pairs of `f` and `E₂` are `f`'s star with one star `j` of `E₂`, the one whose
  relation is exactly `{(a, ⋆)}`, its key `(g_a, h_a)`: by `solvablePair_iff_intermediateValue`,
  `f`'s one intermediate value `a` is admitted by that star alone, the two others admitting `b`;
- with principal unifiers, `f` then `E₂` has a composite (`composite_perStarArrows`, `E₂` as the
  second factor);
- every composite `E` of `f` then `E₂` has exactly one occurrence, which relates exactly `⋆` to
  `⋆`, the join of `f`'s star and the star `j`; `E` has the relation `{(⋆, ⋆)}`, and, with one
  star, is R_c-shaped (the shape converse) and a member (IC6).
So raw execution continues past an intermediate that is no R_c-shaped member: `f` then `h ∘ g`
executes, with one occurrence and the left bracketing's relation. The intermediate stays outside
the R_c-shaped members (`calBracketing_right`); nothing here claims a failure of `CaseArrow`
associativity, `g` being no case-defined arrow. -/
theorem calBracketing_rightContinuation (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    ∀ E₂, CompositeExecution b calSplitFresh calCollapseSplit E₂ →
      PerStarArrow κ b c E₂ ∧ ¬ RcShaped κ (arrowPlacement b c) E₂ ∧
      (∃ j s, E₂ j = some s ∧
        (∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] s
          (pairValues y z) ↔ y = inlTerm unitTerm ∧ z = unitTerm) ∧
        ∀ k j', SolvablePair calConstInl E₂ k j' ↔ k = 0 ∧ j' = j) ∧
      (HMGU → ∃ E, CompositeExecution b calConstInl E₂ E) ∧
      ∀ E, CompositeExecution b calConstInl E₂ E →
        (∃ o₀ : E.Occurrence, ∀ o, o = o₀) ∧
        (∀ o x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
        (∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          x = unitTerm ∧ z = unitTerm) ∧
        RcShaped κ (arrowPlacement a c) E ∧ arrowSequent κ a c E := by
  intro E₂ hE₂
  obtain ⟨-, hall₂⟩ := calBracketing_right (κ := κ) hb hc
  obtain ⟨⟨o', -⟩, hAS, hET, hsupp, hnot, -, hrel₂⟩ := hall₂ E₂ hE₂
  have hE₂p : PerStarArrow κ b c E₂ := ⟨hsupp, hET, hAS⟩
  obtain ⟨o₁, o₂, o₃, -, -, -, -, hcov, -, -, -, -, hR₁, hR₂, hR₃⟩ :=
    calSplitFreshCollapse_keys (κ := κ) hb hc hE₂
  have hf := perStarArrow_of_rcShaped ha (calConstInl_rcShaped (κ := κ) ha hb)
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  -- the solvable pairs of `f` and `E₂`, by their intermediate values
  have hsolvf : ∀ k j', SolvablePair calConstInl E₂ k j' ↔ k = 0 ∧ j' = o₁.val := by
    intro k j'
    rw [solvablePair_iff_intermediateValue hb hf hE₂p]
    constructor
    · rintro ⟨sf, sg, hsf, hsg, y, -, ⟨x, hxy⟩, z, hyz⟩
      obtain ⟨-, rfl⟩ := (starJointRel_calConstInl ha hb hsf x y).mp hxy
      have hk : (calConstInl k).isSome = true := by rw [hsf]; rfl
      have h' := (occurs_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mp hk
      simp only [List.length_cons, List.length_nil] at h'
      have hj : (E₂ j').isSome = true := by rw [hsg]; rfl
      have hsj : E₂.starAt ⟨j', hj⟩ = sg := starAt_eq_of_eq_some hsg
      refine ⟨by omega, ?_⟩
      rcases hcov ⟨j', hj⟩ with h | h | h
      · exact congrArg Subtype.val h
      · rw [h] at hsj
        subst hsj
        exact absurd ((hR₂ _ _).mp hyz).1 inlTerm_unit_ne_inrTerm_unit
      · rw [h] at hsj
        subst hsj
        exact absurd ((hR₃ _ _).mp hyz).1 inlTerm_unit_ne_inrTerm_unit
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, rfl, (Option.some_get o₁.property).symm, inlTerm unitTerm, hva,
        ⟨unitTerm, (starJointRel_calConstInl (k := 0) ha hb rfl _ _).mpr ⟨rfl, rfl⟩⟩,
        ⟨unitTerm, (hR₁ _ _).mpr ⟨rfl, rfl⟩⟩⟩
  obtain ⟨hex, hall⟩ := composite_perStarArrows ha hb hc hf ⟨0, rfl⟩ hE₂p ⟨o'.val, o'.property⟩
  refine ⟨hE₂p, hnot, ⟨o₁.val, E₂.starAt o₁, (Option.some_get o₁.property).symm, hR₁, hsolvf⟩,
    fun hMGU => ?_, fun E hE => ?_⟩
  · obtain ⟨E, hE⟩ := hex hMGU _ _ compositeRelocations_root
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨hEp, hrel, pair, hinj, hsolv, hrels⟩ := hall E hE
  obtain ⟨o₀, h₀⟩ := (hsolv 0 o₁.val).mp ((hsolvf 0 o₁.val).mpr ⟨rfl, rfl⟩)
  have hone : ∀ o, o = o₀ := fun o => hinj o o₀ (by
    obtain ⟨hk, hj⟩ := (hsolvf _ _).mp ((hsolv _ _).mpr ⟨o, rfl⟩)
    rw [h₀]
    exact Prod.ext hk hj)
  -- the relation: `f` relates `⋆` to `a` only, and `E₂` relates every value of `2` to `⋆`
  have hrelE : ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
      x = unitTerm ∧ z = unitTerm := fun x z => (hrel x z).trans ⟨fun ⟨y, hxy, hyz⟩ =>
    ⟨((calConstInl_arrowRel ha hb).mp hxy).1, ((hrel₂ y z).mp hyz).2⟩, by
    rintro ⟨rfl, rfl⟩
    exact ⟨_, (calConstInl_arrowRel ha hb).mpr ⟨rfl, rfl⟩, (hrel₂ _ _).mpr ⟨hva, rfl⟩⟩⟩
  -- each occurrence's star: the join of `f`'s star and `E₂`'s star `o₁`
  have hrelo : ∀ o x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
      (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := fun o x z => by
    obtain ⟨sf, sg, hsf, hsg, h⟩ := hrels o
    obtain ⟨-, hj⟩ := (hsolvf _ _).mp ((hsolv _ _).mpr ⟨o, rfl⟩)
    rw [hj] at hsg
    obtain rfl : sg = E₂.starAt o₁ :=
      Option.some.inj (hsg.symm.trans (Option.some_get o₁.property).symm)
    refine (h (pairValues x z)).trans ⟨fun ⟨y, hxy, hyz⟩ =>
      ⟨((starJointRel_calConstInl ha hb hsf _ _).mp hxy).1, ((hR₁ _ _).mp hyz).2⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact ⟨inlTerm unitTerm, (starJointRel_calConstInl ha hb hsf _ _).mpr ⟨rfl, rfl⟩,
      (hR₁ _ _).mpr ⟨rfl, rfl⟩⟩
  -- one star: R_c-shaped, and exhaustive at `1`
  have hEs : RcShaped κ (arrowPlacement a c) E :=
    rcShaped_of_arrowShape ha hc hEp.shape hEp.typed hEp.support ⟨o₀.val, o₀.property⟩
      fun hne h h' => absurd (congrArg Subtype.val
        ((hone ⟨_, RawConstellation.isSome_of_rayRef h⟩).trans
          (hone ⟨_, RawConstellation.isSome_of_rayRef h'⟩).symm)) hne
  exact ⟨⟨o₀, hone⟩, hrelo, hrelE, hEs, (arrowSequent_iff_exhaustiveAt ha hc hEs).mpr
    ((exhaustiveAt_iff_arrowRel hEp.shape).mpr fun _ hx =>
      ⟨unitTerm, (hrelE _ _).mpr ⟨eq_unitTerm_of_isValue_one hx, rfl⟩⟩)⟩

/-- **HD3d bundled: both bracketings execute, compared by flat keys** (calibration; ledger G1.comp;
the review of #501, item 5: "make a single bundled HD3d statement of nonempty execution at both
trees, left admissibility and right intermediate failure, exact final counts and per-key relations …
Compare bracketings at fixed presentations via flat keys, not naked occurrence numbers"; HD3d, #58
comment 7327598315): at `1 → 2 → 2 → 1`, for `f = [+i(⋆), −o(a)]`, `g = [+i(a), −o(a)] ⊎ [+i(b),
−o(v)]` and `h = [+i(a), −o(⋆)] ⊎ [+i(b), −o(⋆)]`,
- *nonempty execution at both trees*: with principal unifiers, `f` then `g` has a composite `E₁`
  and `E₁` then `h` one, and `g` then `h` has a composite `E₂` and `f` then `E₂` one;
- *the left tree, for every execution*: `E₁` and `E` are case-defined arrows (left admissibility,
  `calBracketing_left`), each with exactly one occurrence; under the bijections of
  `composite_perStarArrows`, `E₁`'s occurrence has the key `(f, g_a)` and relates exactly `⋆` to
  `a`, and `E`'s the key `(E₁'s occurrence, h_a)` and relates exactly `⋆` to `⋆`;
- *the right tree, for every execution*: `E₂` is neither R_c-shaped nor a member (the right
  intermediate's failure, `calBracketing_right`) and has exactly three occurrences, with the keys
  `(g_a, h_a)`, `(g_b, h_a)` and `(g_b, h_b)` and the relations `{(a, ⋆)}`, `{(b, ⋆)}` and
  `{(b, ⋆)}`; and `E` has exactly one occurrence (`calBracketing_rightContinuation`), with the key
  `(f, E₂'s occurrence of key (g_a, h_a))`, relating exactly `⋆` to `⋆`.
Both final occurrences have the flat key `(f, g_a, h_a)`, the stars `(0, 0, 0)` of `f`, `g` and
`h`: the left one through `((0, 0), 0)`, the right one through `(0, (0, 0))`. The keys are those of
the per-star bijections, for some representative family, as `IsExecution` admits several; the
comparison is of these labelled keys at the fixed presentations, not of occurrence numbers, and
not a coherence or higher-cell claim. -/
theorem calBracketing (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (HMGU → (∃ E₁ E, CompositeExecution b calConstInl calSplitFresh E₁ ∧
        CompositeExecution b E₁ calCollapseSplit E) ∧
      ∃ E₂ E, CompositeExecution b calSplitFresh calCollapseSplit E₂ ∧
        CompositeExecution b calConstInl E₂ E) ∧
    (∀ E₁ E, CompositeExecution b calConstInl calSplitFresh E₁ →
      CompositeExecution b E₁ calCollapseSplit E →
      CaseArrow κ a b E₁ ∧ CaseArrow κ a c E ∧
      ∃ (o₁ : E₁.Occurrence) (o : E.Occurrence) (pair₁ : E₁.Occurrence → Nat × Nat)
        (pair : E.Occurrence → Nat × Nat), (∀ o', o' = o₁) ∧ (∀ o', o' = o) ∧
        (∀ k j, SolvablePair calConstInl calSplitFresh k j ↔ ∃ o', pair₁ o' = (k, j)) ∧
        (∀ k j, SolvablePair E₁ calCollapseSplit k j ↔ ∃ o', pair o' = (k, j)) ∧
        pair₁ o₁ = (0, 0) ∧ pair o = (o₁.val, 0) ∧
        (∀ x y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1]
          (E₁.starAt o₁) (pairValues x y) ↔ x = unitTerm ∧ y = inlTerm unitTerm) ∧
        ∀ x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
    ∀ E₂ E, CompositeExecution b calSplitFresh calCollapseSplit E₂ →
      CompositeExecution b calConstInl E₂ E →
      ¬ RcShaped κ (arrowPlacement b c) E₂ ∧ ¬ arrowSequent κ b c E₂ ∧
      ∃ (o₁ o₂ o₃ : E₂.Occurrence) (o : E.Occurrence) (pair₂ : E₂.Occurrence → Nat × Nat)
        (pair : E.Occurrence → Nat × Nat),
        o₁ ≠ o₂ ∧ o₁ ≠ o₃ ∧ o₂ ≠ o₃ ∧ (∀ o', o' = o₁ ∨ o' = o₂ ∨ o' = o₃) ∧ (∀ o', o' = o) ∧
        (∀ k l, SolvablePair calSplitFresh calCollapseSplit k l ↔ ∃ o', pair₂ o' = (k, l)) ∧
        (∀ k j, SolvablePair calConstInl E₂ k j ↔ ∃ o', pair o' = (k, j)) ∧
        pair₂ o₁ = (0, 0) ∧ pair₂ o₂ = (1, 0) ∧ pair₂ o₃ = (1, 1) ∧ pair o = (0, o₁.val) ∧
        (∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
          (E₂.starAt o₁) (pairValues y z) ↔ y = inlTerm unitTerm ∧ z = unitTerm) ∧
        (∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
          (E₂.starAt o₂) (pairValues y z) ↔ y = inrTerm unitTerm ∧ z = unitTerm) ∧
        (∀ y z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
          (E₂.starAt o₃) (pairValues y z) ↔ y = inrTerm unitTerm ∧ z = unitTerm) ∧
        ∀ x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := by
  have hf := perStarArrow_of_rcShaped ha (calConstInl_rcShaped (κ := κ) ha hb)
  have hg := perStarArrow_of_rcShaped hb (calSplitFresh_rcShaped (κ := κ) hb)
  have hh := perStarArrow_of_rcShaped hb (calCollapseSplit_rcShaped (κ := κ) hb hc)
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  obtain ⟨hexL, hallL⟩ := calBracketing_left (κ := κ) ha hb hc
  obtain ⟨hexR, -⟩ := calBracketing_right (κ := κ) hb hc
  refine ⟨fun hMGU => ⟨?_, ?_⟩, fun E₁ E hE₁ hE => ?_, fun E₂ E hE₂ hE => ?_⟩
  · obtain ⟨E₁, hE₁⟩ := hexL hMGU
    obtain ⟨E, hE⟩ := ((hallL E₁ hE₁).2.2.2.1) hMGU
    exact ⟨E₁, E, hE₁, hE⟩
  · obtain ⟨E₂, hE₂⟩ := hexR hMGU
    obtain ⟨E, hE⟩ := (calBracketing_rightContinuation ha hb hc E₂ hE₂).2.2.2.1 hMGU
    exact ⟨E₂, E, hE₂, hE⟩
  · -- the left tree
    obtain ⟨⟨o₁, hone₁⟩, hE₁c, hrel₁, -, hallE⟩ := hallL E₁ hE₁
    obtain ⟨⟨o, hone, -, -⟩, hEc, hrelE⟩ := hallE E hE
    have hE₁p := perStarArrow_of_rcShaped ha hE₁c.1.toRcShaped
    -- the star of `E₁` relates `⋆` to `a`, as `E₁` does
    have hR₁ : ∀ {k s}, E₁ k = some s → ∀ x y,
        StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
          (pairValues x y) ↔ x = unitTerm ∧ y = inlTerm unitTerm := fun hs x y =>
      (starJointRel_iff_jointRel_of_unique o₁ hone₁ hs _).trans
        ((jointRel_singleton_iff hE₁p.shape _).trans (hrel₁ x y))
    -- the keys of `E₁`
    obtain ⟨-, hall₁⟩ := composite_perStarArrows ha hb hb hf ⟨0, rfl⟩ hg ⟨0, rfl⟩
    obtain ⟨-, -, pair₁, -, hsolv₁, -⟩ := hall₁ E₁ hE₁
    have hp₁ : pair₁ o₁ = (0, 0) := by
      obtain ⟨hk, hj⟩ :=
        solvablePair_calConstInl_calSplitFresh.mp ((hsolv₁ _ _).mpr ⟨o₁, rfl⟩)
      exact Prod.ext hk hj
    -- the keys of `E`: `E₁`'s star with `h`'s first, the intermediate value `a`
    have hsolvE : ∀ k j, SolvablePair E₁ calCollapseSplit k j ↔ k = o₁.val ∧ j = 0 := by
      intro k j
      rw [solvablePair_iff_intermediateValue hb hE₁p hh]
      constructor
      · rintro ⟨sf, sg, hsf, hsg, y, -, ⟨x, hxy⟩, z, hyz⟩
        obtain ⟨-, rfl⟩ := (hR₁ hsf x y).mp hxy
        have hk : (E₁ k).isSome = true := by rw [hsf]; rfl
        refine ⟨congrArg Subtype.val (hone₁ ⟨k, hk⟩), ?_⟩
        rcases ((starJointRel_calCollapseSplit hb hc hsg _ _).mp hyz).1 with ⟨hj, -⟩ | ⟨-, h⟩
        · exact hj
        · exact absurd h inlTerm_unit_ne_inrTerm_unit
      · rintro ⟨rfl, rfl⟩
        exact ⟨_, _, (Option.some_get o₁.property).symm, rfl, inlTerm unitTerm, hva,
          ⟨unitTerm, (hR₁ (Option.some_get o₁.property).symm _ _).mpr ⟨rfl, rfl⟩⟩,
          ⟨unitTerm, (starJointRel_calCollapseSplit (l := 0) hb hc rfl _ _).mpr
            ⟨.inl ⟨rfl, rfl⟩, rfl⟩⟩⟩
    obtain ⟨-, hallE'⟩ := composite_perStarArrows ha hb hc hE₁p ⟨o₁.val, o₁.property⟩ hh ⟨0, rfl⟩
    obtain ⟨-, -, pair, -, hsolv, -⟩ := hallE' E hE
    have hp : pair o = (o₁.val, 0) := by
      obtain ⟨hk, hj⟩ := (hsolvE _ _).mp ((hsolv _ _).mpr ⟨o, rfl⟩)
      exact Prod.ext hk hj
    have hEp := perStarArrow_of_rcShaped ha hEc.1.toRcShaped
    exact ⟨hE₁c, hEc, o₁, o, pair₁, pair, hone₁, hone, hsolv₁, hsolv, hp₁, hp,
      hR₁ (Option.some_get o₁.property).symm,
      fun x z => (starJointRel_iff_jointRel_of_unique o hone
        (Option.some_get o.property).symm _).trans
          ((jointRel_singleton_iff hEp.shape _).trans (hrelE x z))⟩
  · -- the right tree
    obtain ⟨-, hallR⟩ := calBracketing_right (κ := κ) hb hc
    obtain ⟨-, -, -, -, hnot, hnotm, -⟩ := hallR E₂ hE₂
    obtain ⟨o₁, o₂, o₃, pair₂, h12, h13, h23, hcov, hsolv₂, hp₁, hp₂, hp₃, hR₁, hR₂, hR₃⟩ :=
      calSplitFreshCollapse_keys (κ := κ) hb hc hE₂
    obtain ⟨hE₂p, -, ⟨j, s, hs, hRs, hsolvf⟩, -, hallE⟩ :=
      calBracketing_rightContinuation ha hb hc E₂ hE₂
    obtain ⟨⟨o, hone⟩, hrelo, -⟩ := hallE E hE
    -- the star `j` is `E₂`'s occurrence `o₁`, the one that admits `a`
    have hj₁ : j = o₁.val := by
      have hj : (E₂ j).isSome = true := by rw [hs]; rfl
      have hsj : E₂.starAt ⟨j, hj⟩ = s := starAt_eq_of_eq_some hs
      have ha' := (hRs (inlTerm unitTerm) unitTerm).mpr ⟨rfl, rfl⟩
      rcases hcov ⟨j, hj⟩ with h | h | h
      · exact congrArg Subtype.val h
      · rw [h] at hsj
        subst hsj
        exact absurd ((hR₂ _ _).mp ha').1 inlTerm_unit_ne_inrTerm_unit
      · rw [h] at hsj
        subst hsj
        exact absurd ((hR₃ _ _).mp ha').1 inlTerm_unit_ne_inrTerm_unit
    subst hj₁
    obtain ⟨-, hallF⟩ := composite_perStarArrows ha hb hc hf ⟨0, rfl⟩ hE₂p ⟨o₁.val, o₁.property⟩
    obtain ⟨-, -, pair, -, hsolv, -⟩ := hallF E hE
    have hp : pair o = (0, o₁.val) := by
      obtain ⟨hk, hj⟩ := (hsolvf _ _).mp ((hsolv _ _).mpr ⟨o, rfl⟩)
      exact Prod.ext hk hj
    exact ⟨hnot, hnotm, o₁, o₂, o₃, o, pair₂, pair, h12, h13, h23, hcov, hone, hsolv₂, hsolv, hp₁,
      hp₂, hp₃, hp, hR₁, hR₂, hR₃, hrelo o⟩

end Bracketing

/-! ## HD3e: what a composite records depends on its second factor's presentation -/

section Presentation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **`f` then `g_gen`: one occurrence, a case-defined arrow** (calibration; ledger G1.comp; HD3e,
#58 comment 7327598315: "With g_gen the two ground histories map to one residual occurrence, as in
HD2e"; HD2e.2, #58 comment 7327471280: "There is exactly one solvable three-slot diagram class …
E is therefore shaped, determinate and functional, even though f is not"): at `1 → 2 → 1`, with
`f = calFreshOutput = [+i(x), −o(y)]`, whose guard is the variable `x : 1` where HD2e.2 writes
`⋆`, with principal unifiers `f` then `g_gen` has a composite; and every composite has exactly one
occurrence, both factors having one star, whose output is `⋆`. `f` is not functional, so
`composite_execution_shaped` and `composite_functionalMembers` do not apply: the argument goes
through the one class. Its relation is `{(⋆, ⋆)}` (`composite_execution_arrowRel`); with one star its
guards are apart, so it is R_c-shaped (the shape converse), a member (IC6), and, its output being
closed, determinate: a case-defined arrow. -/
theorem calFreshCollapseGeneric_composite (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (HMGU → ∃ E, CompositeExecution b calFreshOutput calCollapseGeneric E) ∧
    ∀ E, CompositeExecution b calFreshOutput calCollapseGeneric E →
      (∃ o₀ : E.Occurrence, (∀ o, o = o₀) ∧
        ∀ i s, (E.starAt o₀).2 i = LocalisedStellar.siteRay false (rootSite 1) s → s = unitTerm) ∧
      RcShaped κ (arrowPlacement a c) E ∧ arrowSequent κ a c E ∧
      (∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        x = unitTerm ∧ z = unitTerm) ∧
      CaseArrow κ a c E := by
  have hfs := calFreshOutput_rcShaped (κ := κ) ha hb
  have hgs := calCollapseGeneric_rcShaped (κ := κ) hb hc
  have hfne : ∃ k, (calFreshOutput k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calCollapseGeneric j).isSome = true := ⟨0, rfl⟩
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hg_out : calCollapseGeneric.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) :=
    (rayRef_groundSplit (dom := [X]) (u := fun _ => unitTerm)).mpr ⟨X, rfl, .inr ⟨rfl, rfl⟩⟩
  refine ⟨fun hMGU => ?_, fun E hE' => ?_⟩
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root ha hfs hfne hb hgs
      hgne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨σ₀, σ₁, hσ, hE⟩ := hE'
  obtain ⟨hAS, hET, hsupp, hrel⟩ := composite_execution_arrowRel hσ ha hb hc hfs hgs hE
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨-, uniq⟩ := composite_execution_stars hσ ha hfs hfne hb hgs hgne hc hcs hiso hvar
  -- the one class: `y` and `w` both take any value, here `a`
  obtain ⟨o₀, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hσ ha hfs hfne hb hgs hgne hcs hcov
    (k := 0) (j := 0) rfl rfl (y := inlTerm unitTerm) (θf := fun _ => inlTerm unitTerm)
    (θg := fun _ => inlTerm unitTerm)
    (fun q t hq => by
      rcases (calFreshOutput_rayRef hq).2 with ⟨-, he⟩ | ⟨-, he⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        rfl)
    (fun q u hq => by
      rcases (calCollapseGeneric_rayRef hq).2 with ⟨-, he⟩ | ⟨-, he⟩
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        rfl
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide))
  -- every occurrence is that one, and keeps `g_gen`'s output `⋆`
  have hclass : ∀ o : E.Occurrence, o = o₀ ∧
      ∀ i s, (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) s → s = unitTerm := by
    intro o
    obtain ⟨v₀', v₂', k, j, hv₀', hk, hv₂', hj, -, -, hout⟩ :=
      composite_occurrence_class hσ ha hfs hfne hb hgs hgne hcs hvar o
    obtain rfl : k = 0 := by
      have h' := (occurs_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mp hk
      simp only [List.length_cons, List.length_nil] at h'
      omega
    obtain rfl : j = 0 := by
      have h' := (occurs_groundSplit (dom := [X]) (u := fun _ => unitTerm)).mp hj
      simp only [List.length_cons, List.length_nil] at h'
      omega
    exact ⟨uniq o o₀ 0 0 v₀' v₂' v₀ w₀ hv₀' hv₂' hv₀ hw₀, fun i s hi =>
      hout 1 _ i s hg_out (ground_of_isValue (S := genSignature) (τ := .one) .unit) hi⟩
  -- one star: its guards are apart, vacuously
  have hEs : RcShaped κ (arrowPlacement a c) E :=
    rcShaped_of_arrowShape ha hc hAS hET hsupp ⟨o₀.val, o₀.property⟩ fun hne h h' =>
      absurd (congrArg Subtype.val ((hclass ⟨_, RawConstellation.isSome_of_rayRef h⟩).1.trans
        (hclass ⟨_, RawConstellation.isSome_of_rayRef h'⟩).1.symm)) hne
  have hrel' : ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
      x = unitTerm ∧ z = unitTerm := fun x z => (hrel x z).trans ⟨fun ⟨_, hxy, hyz⟩ =>
    ⟨eq_unitTerm_of_isValue_one ((calFreshOutput_arrowRel ha hb).mp hxy).1,
      ((calCollapseGeneric_arrowRel hb hc).mp hyz).2⟩, by
    rintro ⟨rfl, rfl⟩
    exact ⟨_, (calFreshOutput_arrowRel ha hb).mpr ⟨.unit, hva⟩,
      (calCollapseGeneric_arrowRel hb hc).mpr ⟨hva, rfl⟩⟩⟩
  have hEm : arrowSequent κ a c E :=
    (arrowSequent_iff_exhaustiveAt ha hc hEs).mpr ((exhaustiveAt_iff_arrowRel hAS).mpr fun _ hx =>
      ⟨unitTerm, (hrel' _ _).mpr ⟨eq_unitTerm_of_isValue_one hx, rfl⟩⟩)
  have hdet : Determinate (arrowLocation κ a c) (arrowPlacement a c) E :=
    determinate_of_ground_outputs hAS fun k _ t h => by
      obtain ⟨hk, i, hi⟩ := exists_starAt_ray_of_rayRef h
      rw [(hclass ⟨k, hk⟩).2 i t hi]
      exact ground_of_isValue (S := genSignature) (τ := .one) .unit
  exact ⟨⟨o₀, fun o => (hclass o).1, (hclass o₀).2⟩, hEs, hEm, hrel', ⟨⟨hEs, hdet⟩, hEm⟩⟩

/-- **The classes of `g_split ∘ f`: two, through `g_split`'s two stars** (calibration; ledger
G1.comp; HD3e: "With g_split the two histories map to different occurrences"): at `1 → 2 → 1`,
with `f = calFreshOutput`, for every relocations of the composite and every representative family
and principal solutions that `IsExecution` admits, the execution has exactly two occurrences, both
through `f`'s one star, one through each star of `g_split`: `f`'s variable output `y` meets both
closed guards (`groundSplitTwo_two_occurrences`). -/
theorem calFreshCollapseSplit_classes {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁)
    (ha : κ a = some .one) (hb : κ b = some Fixtures.two) (hc : κ c = some .one)
    {E : RawConstellation signature}
    {rep : E.Occurrence →
      LinkDiagram (compositeUnion b ρ₀ ρ₁ calFreshOutput calCollapseSplit) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ calFreshOutput calCollapseSplit) DualD,
      δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o))
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    ∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ (∀ o, o = o₀ ∨ o = o₁) ∧
      (∃ v₀ v₂ : Fin (rep o₀).graph.vertexCount,
        (rep o₀).map.vertex v₀ = 4 * 0 ∧ (rep o₀).map.vertex v₂ = 2 * 0 + 1) ∧
      ∃ v₀ v₂ : Fin (rep o₁).graph.vertexCount,
        (rep o₁).map.vertex v₀ = 4 * 0 ∧ (rep o₁).map.vertex v₂ = 2 * 1 + 1 := by
  have hfs := calFreshOutput_rcShaped (κ := κ) ha hb
  have hhs := calCollapseSplit_rcShaped (κ := κ) hb hc
  have hfne : ∃ k, (calFreshOutput k).isSome = true := ⟨0, rfl⟩
  have hhne : ∃ j, (calCollapseSplit j).isSome = true := ⟨0, rfl⟩
  obtain ⟨-, uniq⟩ := composite_execution_stars hρ ha hfs hfne hb hhs hhne hc hcs hiso hvar
  obtain ⟨o₀, o₁, v₀, w₀, v₁, w₁, hv₀, hw₀, hv₁, hw₁, hne⟩ :=
    groundSplitTwo_two_occurrences (u := fun _ => unitTerm) hρ ha hb hfs (k := 0) rfl
      (fun q t h => by
        rcases (calFreshOutput_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
        · exact ⟨1, (LocalisedStellar.siteRay_inj he).2.2⟩) hhs hcs hcov
  refine ⟨o₀, o₁, hne, fun o => ?_, ⟨v₀, w₀, hv₀, hw₀⟩, ⟨v₁, w₁, hv₁, hw₁⟩⟩
  obtain ⟨v₀', v₂', k, j, hv₀', hk, hv₂', hj, -, -, -⟩ :=
    composite_occurrence_class hρ ha hfs hfne hb hhs hhne hcs hvar o
  obtain rfl : k = 0 := by
    have h' := (occurs_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mp hk
    simp only [List.length_cons, List.length_nil] at h'
    omega
  have hj2 := (occurs_groundSplit (dom := genValues Fixtures.two) (u := fun _ => unitTerm)).mp hj
  rw [genValues_two] at hj2
  simp only [List.length_cons, List.length_nil] at hj2
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact .inl (uniq o o₀ 0 0 v₀' v₂' v₀ w₀ hv₀' hv₂' hv₀ hw₀)
  · exact .inr (uniq o o₁ 0 1 v₀' v₂' v₁ w₁ hv₀' hv₂' hv₁ hw₁)

/-- **`f` then `g_split`: two occurrences whose guards unify** (calibration; ledger G1.comp; HD3e:
"the residual has duplicate closed input guards and is not RcShaped"): at `1 → 2 → 1`, with
`f = calFreshOutput`, with principal unifiers `f` then `g_split` has a composite; and every
composite has exactly two occurrences (`calFreshCollapseSplit_classes`). Their guards, images of
`f`'s guard `x`, are terms of `T_1` with `⋆` among their instances, so they unify: no composite is
R_c-shaped (`arrow_guards_apart`) or a member (D1-a), although its relation is `{(⋆, ⋆)}`, as with
`g_gen`. HD2e.2's guard `⋆` would make both guards `⋆`, HD3e's "duplicate closed input guards";
with `f`'s variable guard they are images of `x`, which unify all the same. -/
theorem calFreshCollapseSplit_composite (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (HMGU → ∃ E, CompositeExecution b calFreshOutput calCollapseSplit E) ∧
    ∀ E, CompositeExecution b calFreshOutput calCollapseSplit E →
      (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ (∀ o, o = o₀ ∨ o = o₁) ∧
        ∃ p p' π π', E.rayRef o₀.val p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
          E.rayRef o₁.val p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
          LocalisedStellar.Unifiable π π') ∧
      ¬ RcShaped κ (arrowPlacement a c) E ∧ ¬ arrowSequent κ a c E ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        x = unitTerm ∧ z = unitTerm := by
  have hfs := calFreshOutput_rcShaped (κ := κ) ha hb
  have hhs := calCollapseSplit_rcShaped (κ := κ) hb hc
  have hfne : ∃ k, (calFreshOutput k).isSome = true := ⟨0, rfl⟩
  have hhne : ∃ j, (calCollapseSplit j).isSome = true := ⟨0, rfl⟩
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  refine ⟨fun hMGU => ?_, fun E hE' => ?_⟩
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root ha hfs hfne hb hhs
      hhne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨σ₀, σ₁, hσ, hE⟩ := hE'
  obtain ⟨hAS, hET, -, hrel⟩ := composite_execution_arrowRel hσ ha hb hc hfs hhs hE
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨o₀, o₁, hne, hcover, -, -⟩ := calFreshCollapseSplit_classes hσ ha hb hc hcs hiso hcov hvar
  -- each guard is a term of `T_1`, with `⋆` among its instances
  have hguard : ∀ o : E.Occurrence, ∃ p π,
      E.rayRef o.val p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        ∃ θ, Term.subst θ π = unitTerm := fun o => by
    obtain ⟨p, π, hp⟩ := hAS.input o.val o.property
    obtain ⟨Γ, hΓ⟩ := hET.rayTyped hp
    have hπ : InT genSignature Γ .one π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) hΓ
    exact ⟨p, π, hp, SortOracle.gen.sortedGrounding Γ (fun z => .var z),
      eq_unitTerm_of_isValue_one (isValue_subst_of_closedSorted
        (SortOracle.gen.closedSorted_sortedGrounding (fun _ s _ => sortInhabited_gen s) _) hπ)⟩
  obtain ⟨p₀, π₀, hp₀, α, hα⟩ := hguard o₀
  obtain ⟨p₁, π₁, hp₁, β, hβ⟩ := hguard o₁
  have hu : LocalisedStellar.Unifiable π₀ π₁ := ⟨α, β, hα.trans hβ.symm⟩
  have hnot : ¬ RcShaped κ (arrowPlacement a c) E := fun hEs =>
    arrow_guards_apart ha hEs (fun h => hne (Subtype.ext h)) hp₀ hp₁ hu
  refine ⟨⟨o₀, o₁, hne, hcover, p₀, p₁, π₀, π₁, hp₀, hp₁, hu⟩, hnot,
    fun hEm => hnot (rcShaped_of_arrowSequent ha hc hEm), fun x z => (hrel x z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨eq_unitTerm_of_isValue_one ((calFreshOutput_arrowRel ha hb).mp hxy).1,
      ((calCollapseSplit_arrowRel hb hc).mp hyz).2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (calFreshOutput_arrowRel ha hb).mpr ⟨.unit, hva⟩,
      (calCollapseSplit_arrowRel hb hc).mpr ⟨hva, rfl⟩⟩

/-- **Provenance is presentation-relative** (calibration; ledger G1.comp; HD3e: "the exact key
quotient, and even closure of raw cut on general members, depend on presentation of an
observationally identical functional factor"): at `1 → 2 → 1`, `g_gen` and `g_split` are
case-defined arrows and `g_gen ≃_c g_split` (D1-b); with principal unifiers both composites with
`f = calFreshOutput` exist; and for every composite `E` with `g_gen` and every composite `E'` with
`g_split`, `E` has one occurrence and is R_c-shaped, `E'` has two and is not, and their relations
are the same. So the number of occurrences of a composite, and whether it is R_c-shaped, are not
invariants of the `≃_c`-class of its second factor. -/
theorem calCollapse_presentations (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (CaseArrow κ b c calCollapseGeneric ∧ CaseArrow κ b c calCollapseSplit ∧
      EquivC (arrowLocation κ b c) calCollapseGeneric calCollapseSplit) ∧
    (HMGU → (∃ E, CompositeExecution b calFreshOutput calCollapseGeneric E) ∧
      ∃ E', CompositeExecution b calFreshOutput calCollapseSplit E') ∧
    ∀ E E', CompositeExecution b calFreshOutput calCollapseGeneric E →
      CompositeExecution b calFreshOutput calCollapseSplit E' →
        ((∃ o₀ : E.Occurrence, ∀ o, o = o₀) ∧ RcShaped κ (arrowPlacement a c) E) ∧
        ((∃ o₀ o₁ : E'.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
          ¬ RcShaped κ (arrowPlacement a c) E') ∧
        ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E' x z := by
  obtain ⟨hex, hall⟩ := calFreshCollapseGeneric_composite (κ := κ) ha hb hc
  obtain ⟨hex', hall'⟩ := calFreshCollapseSplit_composite (κ := κ) ha hb hc
  refine ⟨⟨calCollapseGeneric_caseArrow hb hc, calCollapseSplit_caseArrow hb hc,
    calCollapse_equivC hb hc⟩, fun hMGU => ⟨hex hMGU, hex' hMGU⟩, fun E E' hE hE' => ?_⟩
  obtain ⟨⟨o₀, hone, -⟩, hEs, -, hrel, -⟩ := hall E hE
  obtain ⟨⟨o₀', o₁', hne, hcover, -⟩, hnot, -, hrel'⟩ := hall' E' hE'
  exact ⟨⟨⟨o₀, hone⟩, hEs⟩, ⟨⟨o₀', o₁', hne, hcover⟩, hnot⟩, fun x z =>
    (hrel x z).trans (hrel' x z).symm⟩

/-- **The two presentations' composites are not `≃_c`** (calibration; ledger G1.comp; the review of
#501, item 2: "the outputs are not EquivC: one is a member and the other is not, and membership in
the same sequent is invariant under EquivC for universe members … This would state the actual
failure of right-factor EquivC congruence on the larger nonfunctional-member composition domain;
not on CaseArrow nor on #497's functional-member subdomain"): at `1 → 2 → 1`,
- `f = calFreshOutput` is a member of `⊢ 1^⊥, 2` whose relation is not functional, `⋆` going to
  both `a` and `b`; `g_gen` and `g_split` are case-defined arrows, and `g_gen ≃_c g_split` (D1-b);
- with principal unifiers, both composites exist;
- for every composite `E` of `f` then `g_gen` and every composite `E'` of `f` then `g_split`, `E`
  is a member of `⊢ 1^⊥, 1` and `E'` is not (`calFreshCollapseGeneric_composite`,
  `calFreshCollapseSplit_composite`), so `E` and `E'` are not `≃_c`: `≃_c` to a member is a member
  (`arrowSequent_of_equivC`).
So `≃_c` is not a congruence in the second factor of composition by execution on the larger domain
of members whose relations need not be functional: the first factor `f` is such a member. This is
not a failure on case-defined arrows, where it is a congruence (`compositionCongr_holds`), nor on
the members with functional relations (`composite_functionalMembers`, #497): `f` is in neither. -/
theorem calCollapse_not_equivC (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (arrowSequent κ a b calFreshOutput ∧
      (¬ ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          calFreshOutput x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput x y' →
          y = y') ∧
      CaseArrow κ b c calCollapseGeneric ∧ CaseArrow κ b c calCollapseSplit ∧
      EquivC (arrowLocation κ b c) calCollapseGeneric calCollapseSplit) ∧
    (HMGU → (∃ E, CompositeExecution b calFreshOutput calCollapseGeneric E) ∧
      ∃ E', CompositeExecution b calFreshOutput calCollapseSplit E') ∧
    ∀ E E', CompositeExecution b calFreshOutput calCollapseGeneric E →
      CompositeExecution b calFreshOutput calCollapseSplit E' →
        arrowSequent κ a c E ∧ ¬ arrowSequent κ a c E' ∧ ¬ EquivC (arrowLocation κ a c) E E' := by
  obtain ⟨hfac, hex, -⟩ := calCollapse_presentations (κ := κ) ha hb hc
  obtain ⟨-, hall⟩ := calFreshCollapseGeneric_composite (κ := κ) ha hb hc
  obtain ⟨-, hall'⟩ := calFreshCollapseSplit_composite (κ := κ) ha hb hc
  refine ⟨⟨calFreshOutput_arrowSequent ha hb, fun h => inlTerm_unit_ne_inrTerm_unit
      (h unitTerm _ _ ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, .inl .unit⟩)
        ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, .inr .unit⟩)), hfac⟩, hex,
    fun E E' hE hE' => ?_⟩
  obtain ⟨-, -, hEm, -⟩ := hall E hE
  obtain ⟨-, -, hE'm, -⟩ := hall' E' hE'
  exact ⟨hEm, hE'm, fun h => hE'm (arrowSequent_of_equivC ha hc hEm h.symm)⟩

end Presentation

end TranscendentalSyntax.MLL.CaseTyped
