import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.HubChains
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺: the terminal object of the case-defined arrows

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the first half of what the review of #519 sets
next in its item 9: "Next R7: terminal unit with actual discard-to-unit arrow and uniqueness, and
sum coproduct with supplied injections/copairing … then bundled IsCoprod/IsTerminal and independent
comparison. Distinguish terminal arrow A→1 from the co-point discard with no output." The unit type
`1` is a terminal object of #498's bundled category of case-defined arrows up to `≃_c`
(`CaseTyped.ArrowCategory`), read as `LocalisedStellar.CategoryData`; the coproducts are
`CaseTyped.Coproducts`'. The scope is the review's, for products: "the case-defined EquivC quotient
of inhabited generated types under HMGU, not all members or Ex_sl, not initial/empty objects, not
cartesian closure".

**What it proves.**
- *One-star arrows* (`twoRayStar_apply`, `arrowShape_twoRayStar`, `twoRayStar_rayTyped`,
  `arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`, `caseArrow_twoRayStar`): a constellation
  `[+i(s), −o(t)]` (`CaseTyped.HubChains`' `twoRayStar`) is a case-defined arrow `A → B` as soon as
  its star is typed, the variables of `t` occur in `s`, and every closed value of `A` is an
  instance of `s`; its relation holds the pairs of instances of `s` and `t` under one substitution.
  The arrow `A → 1` here and the injections of `CaseTyped.Coproducts` are its instances.
- *The arrow `A → 1`* (`toUnitArrow`, supplied): the one star `[+(0)(x), −(1)(⋆)]`, whose guard is
  a variable and whose output is `⋆` (`toUnitArrow_eq_listStar`). It is a case-defined arrow
  `A → 1` at every generated type `A` (`caseArrow_toUnitArrow`), and its relation relates every
  closed value of `A` to `⋆` and nothing else (`arrowRel_toUnitArrow`): an equality of relations.
- *Uniqueness, up to `≃_c`* (`equivC_toUnitArrow`): every case-defined arrow `A → 1` is `≃_c` to
  it. It rests on three results: a case-defined arrow's relation is a function `V_A → V_1`
  (`valueFunction_arrowRel`: its pairs are values, and it is total, a member being exhaustive by
  IC6); `V_1` has the one value `⋆` (`eq_unitTerm_of_isValue_one`), so every such relation is
  `{(x, ⋆)}` (`arrowRel_of_caseArrow_one`); and D1-b, `≃_c` is equality of the relations
  (`equivC_iff_arrowRel_arrowTyping`). Determinacy is not used: totality and the one value of `1`
  give the relation. At every typing of `⊢ A^⊥, 1` it is P3's `Naturals.terminalNat` read at the
  generated types (`toUnitArrow_terminal_at`).
- *Uniqueness at every member, up to `≃_c`* (`equivC_toUnitArrow_of_member`,
  `equivC_toUnitArrow_of_member_at`; the review of #529, item 1): every member of `⊢ A^⊥, 1`,
  determinate or not, is `≃_c` to the arrow `A → 1`. A member is R_c-shaped (D1-a,
  `arrowMembersRcShaped_holds`) and exhaustive (IC6, `arrowSequent_iff_exhaustiveAt`), so its
  relation is `{(x, ⋆)}`, and D1-b for R_c-shaped arrows (`equivC_iff_arrowRel`) gives `≃_c`. It is
  the statement `CoproductContexts.unitUniquenessMembers` of `CaseTyped.CoproductContexts`. It is
  about `≃_c` only: under #526's `ContextEquiv` it fails, at the copairing of the two restrictions
  of the arrow `2 → 1` (`CaseTyped.CoproductContextCalibration`).
- *Composition* (`composite_toUnitArrow`): for a case-defined `f : A → B`, every composite of `f`
  with the arrow `B → 1`, by execution (`CompositeExecution`), is `≃_c` to the arrow `A → 1`: it
  is a case-defined arrow `A → 1` (Lemma A, `composite_arrowTyping`), so uniqueness applies. No
  `HMGU`. Existence is apart, under `HMGU` (`exists_composite_toUnitArrow`).
- *The contrast with the co-point discard* (`toUnitArrow_discardStar_contrast`). The arrow `A → 1`
  is a constellation at `⊢ A^⊥, 1`, the location `{(0, []) : A, (1, []) : 1}`: it has an output ray,
  `−(1)(⋆)`, at the output site `(1, [])`, of sort `1`, and it is no co-point of `A`. The co-point
  discard `ε_A` (`discardStar`, Gate 0's supplied `[+(0)(x)]`) is a test at `{(0, []) : A}`, a
  location with no output site: it is a co-point of `A` (`discardStar_coPoints`), its one ray is
  `+(0)(x)`, and it is no member of `⊢ A^⊥, 1`, every member having an output ray (D1-a,
  `arrowMembersRcShaped_holds`). So neither is the other, and they are not identified. What links
  them is D-4's discard law, already proved (`CaseTyped.CopyLaw`'s `discard_law`): cut against the
  co-point discard of its output, an exhaustive arrow gives the co-point discard of its input.
- *The bundle* (`CaseArrowRep.toUnit`, `CaseHom.toUnit`, `CaseHom.eq_toUnit`,
  `CaseHom.comp_toUnit`, `caseArrowCategory_isTerminal`): the class of the arrow `A → 1` is the
  only class `A → 1`, so `1` is a terminal object of the bundled category, relative to every object
  (`LocalisedStellar.CategoryData`'s `IsTerminal` with every object in the class).
- *The independent comparison, through FinSet* (`valueUnit`, `valueSet_one_eq`,
  `CaseHom.toFun_toUnit`, `caseArrowCategory_isTerminal_of_toFun`): the same property, derived
  without the arrow `A → 1`, from FinSet's one-element set through #498's comparison of hom-types
  with functions of values: the comparison is full (`CaseHom.toFun_surjective`), so some class has
  the constant function, and faithful (`CaseHom.toFun_injective`), so two classes into `1` are
  one, `V_1` having one element. The class it finds is the arrow's (`CaseHom.toFun_toUnit`).

**Source contract.** The #58 records by comment id, and the reports of the Gate 0 notes, cited by
the plan's labels (§0).
- TFb's record 7230026267, §2, ll. 57–59: "The universal properties: product, coproduct, terminal
  1. Existence is by membership, and uniqueness by separation. The constructions themselves
  (projections, pairing, injections, copairing, !) are written down as syntax, so they are
  supplied"; §3, l. 103: "uniqueness, terminality and M_c^gen ≃ FinSet_{≠∅}, by separation, with
  FinSet as an oracle only".
- TS's record 7229504670, l. 27: "D, separation: f ≃_c g iff f̄ = ḡ. Hence 1 is terminal".
- IK's report, ll. 332–334: "1 is terminal"; "existence by membership (A1); … uniqueness by S";
  DG's record 7283809000, l. 66: "!_A = [+i(x), −o(⋆)] is a pad-free PM arrow". P3's target
  `Naturals.terminalNat` and P1b's `Sliced.slicedTerminalCoproduct` write the same star out.
- GC's report, l. 252: "!∘f ≃ ! always", there among members under `Ex_sl`; here for case-defined
  `f` under plain execution only.
- The discard: TFa's record 7230024791 §1, the generic consumer `ε`; DT's report §1.9,
  ll. 307–318, D3, the discard law, "Location and equality: {i}; ≃_c".
- The review of #519 (6156069189), item 9, quoted above; item 7 for the bundled category's owner;
  the review of #500 (7338860782) for the boundary at empty types.
- The review of #529 (6164738061), item 1: "Uniqueness via D1-b and totality into the singleton
  does not require the determinacy property mathematically … A named extension of unit uniqueness
  to arbitrary members via D1-a/IC6/D1-b is a useful nonblocking corollary".

**What is not claimed.**
- An initial object, or anything about empty types: every generated type has a closed value, and
  the review of #500 fixes that boundary (`CaseTyped.EmptyTypeCalibration`).
- Terminality among all the members of `⊢ A^⊥, 1`, or under GC's `Ex_sl`: the arrows are the
  classes of case-defined arrows. Every member is `≃_c` to the arrow `A → 1`
  (`equivC_toUnitArrow_of_member`), the uniqueness proof reading only totality, but no category of
  members is asserted here, and no terminal object among members.
- That the arrow `A → 1` is the co-point discard, or that either computes the other without a
  cut: they are different constellations at different locations.
- Coproducts, which are `CaseTyped.Coproducts`'; naturality, an associator or a symmetry; a
  monoidal or Markov-category structure; anything unconditional or univalent. The bundled
  category takes `HMGU` as its parameter, the existence of composites.

**Choices made here.**
- *The arrow `A → 1` is written with `X`*, the variable `0`, as P3's and P1b's statements write it;
  its sort is the star's own, `A`, sorts being per star.
- *The fixed typing* `arrowTyping A 1`, the bundled category's; `toUnitArrow_terminal_at` carries
  uniqueness to every typing (`caseArrow_arrowTyping_iff`).
- *The contrast is one theorem*, stating for each of the two what it is, where, and that it is not
  of the other's kind, rather than a fixture at one type: it holds at every generated type.
- *The discard law is cited, not restated*: `discard_law` is an iff under `HMGU`, and a law about
  every execution takes none here.
- *The one-star lemmas are stated once*, for any guard and output, and owned here, the first
  module that needs them with a second consumer (`CaseTyped.Coproducts`).
  `CaseTyped.ProductPairing`'s `caseArrow_projArrow` and `CaseTyped.Composition`'s
  `caseArrow_idArrow` are instances too, and are left as they are.
- *The check through FinSet is a second derivation*, as for products: through the comparison's
  fullness and faithfulness on the hom-types, not a transport along `arrowCategoryEquivFinSet`.

**Choice.** `Classical.choice` enters through IC6 and determinacy (`arrowSequent_iff_exhaustiveAt`,
`determinate_iff_outputs`' consumers), D1-b (`equivC_iff_arrowRel_arrowTyping`), D1-a
(`arrowMembersRcShaped_holds`), `CompositeExecution`, and #498's comparison (`CaseArrowRep.toFun`).
Its users here: `caseArrow_twoRayStar`, `caseArrow_toUnitArrow`, `arrowRel_of_caseArrow_one`,
`equivC_toUnitArrow`, `equivC_toUnitArrow_of_member`, `equivC_toUnitArrow_of_member_at`,
`toUnitArrow_terminal_at`, `composite_toUnitArrow`,
`exists_composite_toUnitArrow`, `toUnitArrow_discardStar_contrast`, `CaseArrowRep.toUnit`,
`CaseHom.toUnit`, `CaseHom.eq_toUnit`, `CaseHom.comp_toUnit`, `caseArrowCategory_isTerminal`,
`CaseHom.toFun_toUnit` and `caseArrowCategory_isTerminal_of_toFun`. Choice-free:
`twoRayStar_apply`, `arrowShape_twoRayStar`, `twoRayStar_rayTyped`, `arrowRel_twoRayStar`,
`arrowRel_twoRayStar_inv`, `toUnitArrow`, `toUnitArrow_eq_listStar`, `arrowRel_toUnitArrow`,
`valueUnit` and `valueSet_one_eq`.

**Ledger** (plan §4). Scope: base.
- Supplied here: `toUnitArrow` (S1.syntax; TFb record 7230026267 §2, l. 59).
- Generated here:
  - `caseArrow_twoRayStar` (G1.comp, given S0.*); `caseArrow_toUnitArrow`, `equivC_toUnitArrow`,
    `equivC_toUnitArrow_of_member`, `equivC_toUnitArrow_of_member_at` and
    `toUnitArrow_terminal_at` (G1.comp, given S0.* and S1.syntax);
  - `composite_toUnitArrow` (G1.comp, given S0.*, S1.syntax and S1.wire), and
    `exists_composite_toUnitArrow` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
  - `toUnitArrow_discardStar_contrast` and `CaseHom.eq_toUnit` (G1.comp, given S0.* and
    S1.syntax);
  - `CaseHom.comp_toUnit` and `caseArrowCategory_isTerminal` (G1.comp, given S0.*, S1.syntax,
    S1.wire and L.hMGU);
  - `CaseHom.toFun_toUnit` (G1.cmor, given S0.* and S1.syntax), and
    `caseArrowCategory_isTerminal_of_toFun` (G1.cmor, given S0.*, S1.wire and L.hMGU).
- Support, proved: `twoRayStar_apply` and `toUnitArrow_eq_listStar` (S1.syntax);
  `arrowShape_twoRayStar`, `arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`,
  `arrowRel_toUnitArrow` and `arrowRel_of_caseArrow_one` (S0.sequent); `twoRayStar_rayTyped`
  (S0.universe); `CaseArrowRep.toUnit` and `CaseHom.toUnit` (G1.comp); `valueUnit` and
  `valueSet_one_eq` (S0.pres).

**Imports.** `CaseTyped.ArrowCategory`, for #498's bundled category (`CaseArrowRep`, `CaseHom`,
`CaseHom.ofRep`, `CaseHom.comp`, `caseArrowCategory`, `ValueSet`, `CaseHom.toFun`,
`CaseArrowRep.toFun_eq_iff`, `CaseHom.toFun_injective`, `CaseHom.toFun_surjective`), the laws at
the fixed typing (`composite_arrowTyping`, `exists_composite_arrowTyping`,
`equivC_iff_arrowRel_arrowTyping`, `valueFunction_arrowRel`, `caseArrow_arrowTyping_iff`,
`arrowLocation_arrowTyping`, `arrowSequent_congr`) and `LocalisedStellar.CategoryData`'s
`IsTerminal`; through it `CaseTyped.Composition`, `CaseTyped.Members` (D1-a),
`CaseTyped.DeterminacyCriterion` (IC6 on R_c-shaped arrows), `CaseTyped.ArrowRelations`
(`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`, and D1-b for R_c-shaped arrows,
`equivC_iff_arrowRel`), `CaseTyped.ArrowPlacement` (`ArrowShape`, `rcShaped_of_arrowShape`,
`arrowShape_of_rcShaped`), `CaseTyped.PointBiorthogonals` (`eq_unitTerm_of_isValue_one`),
`CaseTyped.Roles` (`discardStar_coPoints`) and `CaseTyped.PointTests`
(`siteRay_of_typed_single`). `CaseTyped.LiteralCopyLaw`, for `determinate_iff_outputs`.
`CaseTyped.HubChains`, for `twoRayStar` and its rays. `CaseTyped.Exactness`, for the generic
point's context (`genericCtx`, `inT_genericPoint`, `instanceSet_genericPoint_iff`). No calibration
module is imported, and no foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## One-star arrows `[+i(s), −o(t)]` -/

section OneStar

variable {S : SortSignature} {s t : Term signature}

/-- **A one-star arrow has one star** (support; ledger S1.syntax): `[+i(s), −o(t)]`, at the index
`0`. No choice. -/
theorem twoRayStar_apply {i o : StableSite} {k : Nat} {st : RawStar signature}
    (h : twoRayStar i s o t k = some st) :
    k = 0 ∧
      st = listStar [LocalisedStellar.siteRay true i s, LocalisedStellar.siteRay false o t] := by
  match k, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | k + 1, h => simp [twoRayStar, RawConstellation.ofList] at h

/-- **A one-star arrow has the single-leaf arrow shape** (support; ledger S0.sequent): one `+` ray
at `i` and one `−` ray at `o`. No choice. -/
theorem arrowShape_twoRayStar {i o : StableSite} : ArrowShape i o (twoRayStar i s o t) :=
  ⟨fun {k p c ℓ u} h => by
      rcases (twoRayStar_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inl ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inr ⟨rfl, rfl⟩,
    fun k hk => by
      obtain rfl := twoRayStar_isSome hk
      exact ⟨0, _, twoRayStar_rayRef_zero⟩,
    fun k hk => by
      obtain rfl := twoRayStar_isSome hk
      exact ⟨1, _, twoRayStar_rayRef_one⟩,
    fun {k p p' c ℓ u u'} h h' => by
      rcases (twoRayStar_rayRef h).2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
        rcases (twoRayStar_rayRef h').2 with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
      · rfl
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · rfl⟩

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}

/-- **The star of a one-star arrow is typed at `⊢ A^⊥, B`** (support; ledger S0.universe), under a
sort context that puts its guard in `T_A` and its output in `T_B`. No choice. -/
theorem twoRayStar_rayTyped (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx S}
    (hs : InT S Γ A s) (ht : InT S Γ B t) :
    ∀ j, RayTyped S (arrowLocation κ a b) Γ
      ((listStar [LocalisedStellar.siteRay true (rootSite 0) s,
        LocalisedStellar.siteRay false (rootSite 1) t]).2 j)
  | ⟨0, _⟩ => .inl ⟨true, rootSite 0, _, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, hs⟩⟩
  | ⟨1, _⟩ => .inl ⟨false, rootSite 1, _, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, ht⟩⟩
  | ⟨n + 2, h⟩ => absurd h (by simp [listStar])

/-- **A one-star arrow relates the instances of its guard to those of its output** (support; ledger
S0.sequent): under a typing of its star and a closed sorted substitution. No choice. -/
theorem arrowRel_twoRayStar (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx S}
    (hs : InT S Γ A s) (ht : InT S Γ B t) {σ : Nat → Term signature}
    (hσ : ClosedSorted S Γ σ) :
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1)
      (twoRayStar (rootSite 0) s (rootSite 1) t) (Term.subst σ s) (Term.subst σ t) :=
  ⟨0, _, Γ, rfl, twoRayStar_rayTyped ha hb hs ht, ⟨0, by simp [listStar]⟩,
    ⟨1, by simp [listStar]⟩, _, _, rfl, rfl, σ, hσ, rfl, rfl⟩

/-- **Every pair of a one-star arrow's relation is a pair of instances** (support; ledger
S0.sequent): of its guard and of its output, under one substitution. No choice. -/
theorem arrowRel_twoRayStar_inv {L : Location S} {i o : StableSite} {x y : Term signature}
    (h : ArrowRel S L i o (twoRayStar i s o t) x y) :
    ∃ σ : Nat → Term signature, Term.subst σ s = x ∧ Term.subst σ t = y := by
  obtain ⟨k, st, Γ, hst, -, p, q, π, t', hp, hq, σ, -, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := twoRayStar_apply hst
  have hπ : π = s := by
    match p, hp with
    | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
    | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
    | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
  have ht : t' = t := by
    match q, hq with
    | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
    | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
    | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
  subst hπ ht
  exact ⟨σ, rfl, rfl⟩

end OneStar

section OneStarGen

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {s t : Term signature}

/-- **A one-star arrow `[+i(s), −o(t)]` is a case-defined arrow `A → B`** (generated; ledger
G1.comp, given S0.*), when its star is typed, with `s ∈ T_A` and `t ∈ T_B` under one sort context,
every variable of `t` occurs in `s`, and every closed value of `A` is an instance of `s`. It is
R_c-shaped, having the arrow shape and one star (`rcShaped_of_arrowShape`); determinate
(`determinate_iff_outputs`); and exhaustive, so a member (IC6 on R_c-shaped arrows,
`arrowSequent_iff_exhaustiveAt`). `CaseTyped.ProductPairing`'s `caseArrow_projArrow` and
`CaseTyped.Composition`'s `caseArrow_idArrow` are instances, proved before it and left as they
are. -/
theorem caseArrow_twoRayStar (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx genSignature}
    (hs : InT genSignature Γ A s) (ht : InT genSignature Γ B t)
    (hdet : ∀ x, t.HasVar x → s.HasVar x)
    (hexh : ∀ v, IsValue genSignature A v → InstanceSet genSignature Γ s v) :
    CaseArrow κ a b (twoRayStar (rootSite 0) s (rootSite 1) t) := by
  have hshape : ArrowShape (rootSite 0) (rootSite 1) (twoRayStar (rootSite 0) s (rootSite 1) t) :=
    arrowShape_twoRayStar
  have htyped : Typed genSignature (arrowLocation κ a b)
      (twoRayStar (rootSite 0) s (rootSite 1) t) := fun k st hst => by
    obtain ⟨rfl, rfl⟩ := twoRayStar_apply hst
    exact ⟨Γ, twoRayStar_rayTyped ha hb hs ht⟩
  have hshaped : RcShaped κ (arrowPlacement a b) (twoRayStar (rootSite 0) s (rootSite 1) t) :=
    rcShaped_of_arrowShape ha hb hshape htyped
      ⟨1, fun k hk => by rw [twoRayStar_isSome hk]; decide⟩ ⟨0, rfl⟩ fun hne h h' =>
        absurd ((twoRayStar_rayRef h).1.trans (twoRayStar_rayRef h').1.symm) hne
  refine ⟨⟨hshaped, ?_⟩, (arrowSequent_iff_exhaustiveAt ha hb hshaped).mpr
    ((exhaustiveAt_iff_arrowRel hshape).mpr fun v hv => ?_)⟩
  · refine (determinate_iff_outputs ha hb hshaped).mpr ?_
    intro k p q π u hp hq x hx
    rcases (twoRayStar_rayRef hp).2 with ⟨-, he⟩ | ⟨-, he⟩
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rcases (twoRayStar_rayRef hq).2 with ⟨-, he'⟩ | ⟨-, he'⟩
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        exact hdet x hx
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · obtain ⟨σ, hσ, rfl⟩ := hexh v hv
    exact ⟨_, arrowRel_twoRayStar ha hb hs ht hσ⟩

end OneStarGen

/-! ## The arrow `A → 1` -/

/-- **The arrow `A → 1`**, `!_A = [+(0)(x), −(1)(⋆)]` (supplied; ledger S1.syntax; TFb record
7230026267 §2, l. 59: "The constructions themselves (projections, pairing, injections, copairing,
!) are written down as syntax, so they are supplied"; DG record 7283809000, l. 66:
"!_A = [+i(x), −o(⋆)]"): the one star whose guard is a variable and whose output is `⋆`, at the
arrows' placement. Its variable takes the sort of the input, sorts being per star, so one
constellation serves every `A`. It has an output ray, at `(1, [])`: it is not the co-point discard
`discardStar`, which has none (`toUnitArrow_discardStar_contrast`). -/
def toUnitArrow : RawConstellation signature :=
  twoRayStar (rootSite 0) X (rootSite 1) unitTerm

/-- **The arrow `A → 1`, written out** (support; ledger S1.syntax), by definition: the form in
which P3's `Naturals.terminalNat` and P1b's `Sliced.slicedTerminalCoproduct` state it. No axiom. -/
theorem toUnitArrow_eq_listStar :
    toUnitArrow = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm]] :=
  rfl

section Terminal

variable {A B : CaseSort genSignature.Base} {f E : RawConstellation signature}

/-- **The arrow `A → 1` is a case-defined arrow** (generated; ledger G1.comp, given S0.* and
S1.syntax; TFb record 7230026267 §2, l. 58, "Existence is by membership"): a one-star arrow
(`caseArrow_twoRayStar`) whose guard `x` has every closed value of `A` as an instance
(`instanceSet_genericPoint_iff`) and whose output `⋆` has no variable. -/
theorem caseArrow_toUnitArrow : CaseArrow (arrowTyping A .one) 0 1 toUnitArrow :=
  caseArrow_twoRayStar rfl rfl (inT_genericPoint (sortInhabited_gen A)) InTWith.unit
    (fun _ hx => ((InTWith.unit (S := genSignature) (V := fun _ _ => False)).exists_of_hasVar
      hx).elim fun _ h => h.elim)
    fun v hv => (instanceSet_genericPoint_iff (sortInhabited_gen A) v).mpr hv

/-- **The relation of the arrow `A → 1`** (support; ledger S0.sequent): it relates every closed
value of `A` to `⋆`, and nothing else. An equality of relations. No choice. -/
theorem arrowRel_toUnitArrow (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A .one) 0 1) (rootSite 0) (rootSite 1)
        toUnitArrow x y ↔ IsValue genSignature A x ∧ y = unitTerm := by
  constructor
  · intro h
    have hv := isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) h
    exact ⟨hv.1, eq_unitTerm_of_isValue_one hv.2⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen A) x).mpr hx
    have h := arrowRel_twoRayStar (κ := arrowTyping A .one) (a := 0) (b := 1) rfl rfl
      (inT_genericPoint (sortInhabited_gen A)) InTWith.unit hσ
    rwa [subst_unitTerm] at h

/-- **Every case-defined arrow `A → 1` has the relation `{(x, ⋆)}`** (support; ledger S0.sequent):
its relation lies between `V_A` and `V_1` and is total, a member being exhaustive (IC6), and `V_1`
has the one value `⋆` (`eq_unitTerm_of_isValue_one`). Only the typing and totality parts of
`valueFunction_arrowRel` are used. Its third part, functionality, is where determinacy enters, and
it is not used. An equality of relations. -/
theorem arrowRel_of_caseArrow_one (hf : CaseArrow (arrowTyping A .one) 0 1 f)
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A .one) 0 1) (rootSite 0) (rootSite 1)
        f x y ↔ IsValue genSignature A x ∧ y = unitTerm := by
  have hvf := valueFunction_arrowRel hf
  constructor
  · intro h
    exact ⟨(hvf.1 x y h).1, eq_unitTerm_of_isValue_one (hvf.1 x y h).2⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨y, hy⟩ := hvf.2.1 x hx
    rwa [eq_unitTerm_of_isValue_one (hvf.1 x y hy).2] at hy

/-- **Uniqueness: every case-defined arrow `A → 1` is `≃_c` to the arrow `A → 1`** (generated;
ledger G1.comp, given S0.* and S1.syntax; TS record 7229504670, l. 27: "D, separation: f ≃_c g iff
f̄ = ḡ. Hence 1 is terminal"; TFb record 7230026267 §2, l. 58, "uniqueness by separation"): both
have the relation `{(x, ⋆)}` (`arrowRel_of_caseArrow_one`, `arrowRel_toUnitArrow`), and `≃_c` is
equality of the relations (D1-b, `equivC_iff_arrowRel_arrowTyping`). -/
theorem equivC_toUnitArrow (hf : CaseArrow (arrowTyping A .one) 0 1 f) :
    EquivC (arrowLocation (arrowTyping A .one) 0 1) f toUnitArrow :=
  (equivC_iff_arrowRel_arrowTyping hf caseArrow_toUnitArrow).mpr fun x y =>
    (arrowRel_of_caseArrow_one hf x y).trans (arrowRel_toUnitArrow x y).symm

/-- **Unit uniqueness at every member: every member of `⊢ A^⊥, 1` is `≃_c` to the arrow `A → 1`**
(generated; ledger G1.comp, given S0.* and S1.syntax; the review of #529, item 1: "A named
extension of unit uniqueness to arbitrary members via D1-a/IC6/D1-b is a useful nonblocking
corollary"; the statement `CoproductContexts.unitUniquenessMembers`, at the fixed typing): a
member is R_c-shaped (D1-a, `arrowMembersRcShaped_holds`) and exhaustive (IC6,
`arrowSequent_iff_exhaustiveAt`), so its relation, which lies between `V_A` and `V_1`
(`isValue_of_arrowRel`), relates every value of `A` to `⋆`, the one value of `1`
(`eq_unitTerm_of_isValue_one`), and nothing else: the relation of the arrow `A → 1`
(`arrowRel_toUnitArrow`). D1-b for R_c-shaped arrows (`equivC_iff_arrowRel`) gives `≃_c`.
Determinacy is neither asked nor used: the members that are no case-defined arrows are included,
and `equivC_toUnitArrow` is its instance at a case-defined arrow. About `≃_c` only: no category of
members is defined, no terminal object among members is claimed, and under #526's `ContextEquiv`
the statement fails (`CaseTyped.CoproductContextCalibration`). -/
theorem equivC_toUnitArrow_of_member (hf : arrowSequent (arrowTyping A .one) 0 1 f) :
    EquivC (arrowLocation (arrowTyping A .one) 0 1) f toUnitArrow := by
  obtain ⟨hfs, -⟩ := arrowMembersRcShaped_holds (arrowTyping A .one) 0 1 A .one rfl rfl f hf
  have hts := (caseArrow_toUnitArrow (A := A)).1.toRcShaped
  refine (equivC_iff_arrowRel SortOracle.gen rfl rfl hfs hts (exists_occurs_of_rcShaped hfs)
    (exists_occurs_of_rcShaped hts)).mpr fun x y => ?_
  rw [arrowRel_toUnitArrow]
  constructor
  · intro h
    have hv := isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) h
    exact ⟨hv.1, eq_unitTerm_of_isValue_one hv.2⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨d, hd⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped rfl rfl hfs)).mp
      ((arrowSequent_iff_exhaustiveAt rfl rfl hfs).mp hf) x hx
    have hv := isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) hd
    rwa [eq_unitTerm_of_isValue_one hv.2] at hd

/-- **Unit uniqueness at every member, at every typing of `⊢ A^⊥, 1`** (generated; ledger G1.comp,
given S0.* and S1.syntax; the review of #529, item 1; the statement
`CoproductContexts.unitUniquenessMembers`): at every assignment `κ` with `κ a = some A` and
`κ u = some 1`, every member of `⊢ A^⊥, 1` is `≃_c` to the arrow `A → 1`:
`equivC_toUnitArrow_of_member`, the members and the location being the fixed typing's
(`arrowSequent_congr`, `arrowLocation_arrowTyping`). `toUnitArrow_terminal_at`'s uniqueness is its
instance at the case-defined arrows. -/
theorem equivC_toUnitArrow_of_member_at {κ : Nat → Option (CaseSort genSignature.Base)}
    {a u : Nat} (ha : κ a = some A) (hu : κ u = some .one) {g : RawConstellation signature}
    (hg : arrowSequent κ a u g) : EquivC (arrowLocation κ a u) g toUnitArrow := by
  rw [arrowLocation_arrowTyping ha hu]
  exact equivC_toUnitArrow_of_member ((congrFun (arrowSequent_congr ha rfl hu rfl) g).mp hg)

/-- **`1` is terminal, at every typing of `⊢ A^⊥, 1`** (generated; ledger G1.comp, given S0.* and
S1.syntax; IK report l. 332, "1 is terminal"): P3's target `Naturals.terminalNat`, read at the
generated types. At every assignment `κ` with `κ a = some A` and `κ u = some 1`, the arrow `A → 1`
is a case-defined arrow, and every case-defined arrow there is `≃_c` to it
(`caseArrow_toUnitArrow`, `equivC_toUnitArrow`, carried by `caseArrow_arrowTyping_iff`). -/
theorem toUnitArrow_terminal_at {κ : Nat → Option (CaseSort genSignature.Base)} {a u : Nat}
    (ha : κ a = some A) (hu : κ u = some .one) :
    CaseArrow κ a u toUnitArrow ∧
      ∀ g, CaseArrow κ a u g → EquivC (arrowLocation κ a u) g toUnitArrow := by
  refine ⟨(caseArrow_arrowTyping_iff ha hu).mpr caseArrow_toUnitArrow, fun g hg => ?_⟩
  rw [arrowLocation_arrowTyping ha hu]
  exact equivC_toUnitArrow ((caseArrow_arrowTyping_iff ha hu).mp hg)

/-- **Composition into `1`: every composite of `f : A → B` with the arrow `B → 1` is `≃_c` to the
arrow `A → 1`** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; GC report l. 252,
"!∘f ≃ ! always", here for case-defined `f` and plain execution): the composite, by execution
(`CompositeExecution`), is a case-defined arrow `A → 1` (Lemma A, `composite_arrowTyping`), so
uniqueness applies (`equivC_toUnitArrow`). No global `HMGU` premise: a supplied execution still
contains its own principal solution. Existence is `exists_composite_toUnitArrow`. -/
theorem composite_toUnitArrow (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hE : CompositeExecution 1 f toUnitArrow E) :
    EquivC (arrowLocation (arrowTyping A .one) 0 1) E toUnitArrow :=
  equivC_toUnitArrow (composite_arrowTyping hf caseArrow_toUnitArrow hE).1

/-- **The composites into `1` exist, with principal unifiers** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): `exists_composite_arrowTyping` at the arrow `B → 1`, so
`composite_toUnitArrow`, quantified over every composite, does not hold by vacuity. `HMGU` enters
here only. -/
theorem exists_composite_toUnitArrow (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f) :
    ∃ E, CompositeExecution 1 f toUnitArrow E :=
  exists_composite_arrowTyping hMGU hf caseArrow_toUnitArrow

/-- **The arrow `A → 1` and the co-point discard are two things, at two locations** (generated;
ledger G1.comp, given S0.* and S1.syntax; the review of #519, item 9: "Distinguish terminal arrow
A→1 from the co-point discard with no output").
- *The arrow `A → 1`*, `toUnitArrow = [+(0)(x), −(1)(⋆)]`: a case-defined arrow at `⊢ A^⊥, 1`
  (`caseArrow_toUnitArrow`); its ray at the position `1` is the output `−(1)(⋆)`, at the site
  `(1, [])`, which the location of `⊢ A^⊥, 1` types at the sort `1`; and it is no co-point of `A` at
  `{(0, []) : A}`, where that ray is at no site.
- *The co-point discard* `ε_A`, `discardStar (0, []) = [+(0)(x)]` (Gate 0's supplied syntax): a
  co-point of `A` at `{(0, []) : A}` (`discardStar_coPoints`), a test; its one ray is `+(0)(x)`; the
  site `(1, [])` is not in its location; and it is no member of `⊢ A^⊥, 1`, every member having an
  output ray in each star (D1-a, `arrowMembersRcShaped_holds`).
So neither is of the other's kind, and nothing identifies them. A correspondence of what each is,
not an equivalence. -/
theorem toUnitArrow_discardStar_contrast (A : CaseSort genSignature.Base) :
    (CaseArrow (arrowTyping A .one) 0 1 toUnitArrow ∧
      toUnitArrow.rayRef 0 1 = some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∧
      (arrowLocation (arrowTyping A .one) 0 1).sortAt (rootSite 1) = some .one ∧
      ¬ coPoints A (rootSite 0) toUnitArrow) ∧
    (coPoints A (rootSite 0) (discardStar (rootSite 0)) ∧
      (∀ k p x, (discardStar (rootSite 0)).rayRef k p = some x →
        k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∧
      ¬ (Location.single (rootSite 0) A : Location genSignature).sites (rootSite 1) ∧
      ¬ arrowSequent (arrowTyping A .one) 0 1 (discardStar (rootSite 0))) := by
  refine ⟨⟨caseArrow_toUnitArrow, twoRayStar_rayRef_one, arrowLocation_sortAt_output.trans rfl,
    fun h => ?_⟩, discardStar_coPoints (sortInhabited_gen A),
    fun k p x hx => LocalisedStellar.oneRay_rayRef hx,
    fun h => absurd h (show rootSite 1 ≠ rootSite 0 by decide), fun h => ?_⟩
  · have hℓ := (siteRay_of_typed_single h.1.1.1 (twoRayStar_rayRef_one (a := rootSite 0)
      (s := X) (b := rootSite 1) (t := unitTerm))).1
    exact absurd hℓ (by decide)
  · obtain ⟨hshaped, -⟩ := arrowMembersRcShaped_holds (arrowTyping A .one) 0 1 A .one rfl rfl _ h
    obtain ⟨p, t, hp⟩ := (arrowShape_of_rcShaped rfl rfl hshaped).output 0 rfl
    exact absurd (LocalisedStellar.siteRay_inj (LocalisedStellar.oneRay_rayRef hp).2.2).1
      (by decide)

end Terminal

/-! ## The bundle: `1` is terminal in the bundled category -/

section Bundled

variable {A B : CaseSort genSignature.Base}

/-- **The arrow `A → 1`, as a representative** (support; ledger G1.comp): `toUnitArrow`, a
case-defined arrow `A → 1` (`caseArrow_toUnitArrow`), whose proof of membership uses
`Classical.choice` (IC6). -/
def CaseArrowRep.toUnit (A : CaseSort genSignature.Base) : CaseArrowRep A .one :=
  ⟨toUnitArrow, caseArrow_toUnitArrow⟩

namespace CaseHom

/-- **The class of the arrow `A → 1`** (support; ledger G1.comp). -/
def toUnit (A : CaseSort genSignature.Base) : CaseHom A .one :=
  ofRep (CaseArrowRep.toUnit A)

/-- **Every class `A → 1` is the class of the arrow `A → 1`** (generated; ledger G1.comp, given
S0.* and S1.syntax): `equivC_toUnitArrow` on a representative. An equation of classes, with no
`HMGU`: no composite enters. -/
theorem eq_toUnit (f : CaseHom A .one) : f = toUnit A :=
  Quotient.inductionOn f fun f => Quotient.sound (equivC_toUnitArrow f.2)

/-- **Composition into `1`, as an equation of classes: `!_B ∘ f = !_A`** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): the composite is a class `A → 1` (`eq_toUnit`). On
representatives, for every execution, it is `composite_toUnitArrow`. -/
theorem comp_toUnit (hMGU : HMGU) (f : CaseHom A B) : comp hMGU f (toUnit B) = toUnit A :=
  eq_toUnit _

end CaseHom

/-- **`1` is a terminal object of the bundled category** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; TFb record 7230026267 §2, l. 57: "The universal properties: product,
coproduct, terminal 1. Existence is by membership, and uniqueness by separation"; the review of
#519, item 9): every object `A` has the class of the arrow `A → 1` into `1`
(`CaseHom.toUnit`), and it is the only class `A → 1` (`CaseHom.eq_toUnit`): the category's
`IsTerminal`, relative to every object. `HMGU` is the category's parameter, the existence of its
composites; neither clause reads it. -/
theorem caseArrowCategory_isTerminal (hMGU : HMGU) :
    (caseArrowCategory hMGU).IsTerminal (fun _ => True) (.one : CaseSort genSignature.Base) :=
  ⟨trivial, fun Z _ => ⟨CaseHom.toUnit Z, fun f' => CaseHom.eq_toUnit f'⟩⟩

/-! ## The independent comparison: FinSet's one-element set, through #498's comparison -/

/-- **The one closed value of `1`, as an element of its value set** (support; ledger S0.pres):
`⋆`. No choice. -/
def valueUnit : ValueSet (.one : CaseSort genSignature.Base) :=
  ⟨unitTerm, InTWith.unit⟩

/-- **`V_1` is a one-element set** (support; ledger S0.pres): every value of `1` is `⋆`
(`eq_unitTerm_of_isValue_one`), FinSet's terminal object. No choice. -/
theorem valueSet_one_eq (v : ValueSet (.one : CaseSort genSignature.Base)) : v = valueUnit :=
  Subtype.ext (eq_unitTerm_of_isValue_one v.2)

/-- **The comparison sends the arrow `A → 1` to the constant function** (generated; ledger G1.cmor,
given S0.* and S1.syntax): its function sends every value of `A` to `⋆`, from its relation
(`arrowRel_toUnitArrow`). -/
theorem CaseHom.toFun_toUnit (x : ValueSet A) : CaseHom.toFun (CaseHom.toUnit A) x = valueUnit :=
  ((CaseArrowRep.toUnit A).toFun_eq_iff x valueUnit).mpr
    ((arrowRel_toUnitArrow x.1 unitTerm).mpr ⟨x.2, rfl⟩)

/-- **The independent check: `1` is terminal, through FinSet** (generated; ledger G1.cmor, given
S0.*, S1.wire and L.hMGU; TFb record 7230026267 §3, l. 103: "uniqueness, terminality and M_c^gen ≃
FinSet_{≠∅}, by separation, with FinSet as an oracle only"): the same property as
`caseArrowCategory_isTerminal`, derived without the arrow `A → 1`, from FinSet's one-element set
through #498's comparison: it is full (`CaseHom.toFun_surjective`), so some class `A → 1` has the
constant function, and faithful (`CaseHom.toFun_injective`), so every class `A → 1` is that one,
two functions into the one-element set `V_1` being equal (`valueSet_one_eq`). The class it finds is
that of the arrow `A → 1`, whose function is constant too (`CaseHom.toFun_toUnit`). A second
derivation, not the proof. -/
theorem caseArrowCategory_isTerminal_of_toFun (hMGU : HMGU) :
    (caseArrowCategory hMGU).IsTerminal (fun _ => True) (.one : CaseSort genSignature.Base) := by
  refine ⟨trivial, fun Z _ => ?_⟩
  obtain ⟨f, -⟩ := CaseHom.toFun_surjective (A := Z) (B := .one) fun _ => valueUnit
  exact ⟨f, fun f' => CaseHom.toFun_injective (funext fun x =>
    (valueSet_one_eq _).trans (valueSet_one_eq _).symm)⟩

end Bundled

end TranscendentalSyntax.MLL.CaseTyped
