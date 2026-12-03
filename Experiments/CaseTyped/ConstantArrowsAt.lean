import Experiments.CaseTyped.HubChains
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺: one-star arrows and constant arrows over any sort signature, and no initial type

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module owns, over any sort signature, the one-star arrows
`[+i(s), −o(t)]` and the constant arrows `constArrow v`: that they are case-defined arrows, their
relations, the separation of two constants, and the absence of an initial type that follows. It
is the lower common owner that the review of #538 asks (6169801694, item 6: "move the actual
definitions and both generic and old constant-arrow proofs into a lower common owner, rather than
entrenching a context dependency for initiality") and the review of #542 repeats (6171532939,
item 4: "Move the generic constant-arrow realization and separation to a lower common owner as
requested in #538; then initiality can depend only on that and the quotient"). It is a base
module: it imports no module of an extension, and none of `CaseTyped.CoproductContexts`,
`CaseTyped.ContextualCongruence`, `CaseTyped.ArrowCategory` or `CaseTyped.ArrowQuotientProofs`,
which imports it for the quotient owner's absence of an initial object
(`ArrowQuotientHom.exists_ne_two`, `ArrowQuotientHom.no_initial`).

**What it proves**, over a sort signature `S` with a value `d s` of each sort.
- *One-star arrows*: `[+i(s), −o(t)]` has one star (`twoRayStar_apply`) and the arrow shape
  (`arrowShape_twoRayStar`); its star is typed at `⊢ A^⊥, B` under a context that puts `s` in
  `T_A` and `t` in `T_B` (`twoRayStar_rayTyped`); its relation holds the pairs of instances of `s`
  and `t` under one substitution (`arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`). With every
  variable of `t` in `s` and every closed value of `A` an instance of `s`, it is a case-defined
  arrow `A → B` (`caseArrow_twoRayStar_at`), by IC6 on R_c-shaped arrows over any signature
  (`arrowSequent_iff_exhaustiveAt_at`).
- *Constant arrows* (`CoproductContexts.constArrow`, `CoproductContexts.caseArrow_constArrow_at`,
  `CoproductContexts.arrowRel_constArrow_at`, `CoproductContexts.constArrow_not_equivC_at`): for a
  closed value `v` of `B`, `constArrow v = [+(0)(x), −(1)(v)]` is a case-defined arrow `A → B` at
  every assignment of `A` and `B` to two atoms; its relation relates every closed value of `A` to
  `v`, and nothing else; and, with a sort oracle (D1-b), the constant arrows at two distinct
  values are not `≃_c`.
- *The two constant arrows into `2`* (`CoproductContexts.constArrowsApart_at`): at `inl ⋆` and at
  `inr ⋆`, which are values of `2 = 1 + 1` in every signature, they are case-defined and not `≃_c`.
- *No initial type* (`CoproductContexts.noInitialType_at`): no sort `I` has, at every typing and
  into every sort, a case-defined arrow to which every case-defined arrow is `≃_c`.

**Its declarations, and their instances, since the helpers' consolidation** (the review of #548,
6173764333, item 6). `CoproductContexts.constArrow` was `CaseTyped.CoproductContexts`', and the
five one-star lemmas `twoRayStar_apply`, `arrowShape_twoRayStar`, `twoRayStar_rayTyped`,
`arrowRel_twoRayStar` and `arrowRel_twoRayStar_inv` were `CaseTyped.TerminalObject`'s; each keeps
its name, its namespace and its statement, and both modules import this one. The forms at the
generated types are this module's theorems at `genSignature`, `isValue_genValue` and
`SortOracle.gen`, a line each: `caseArrow_twoRayStar` (`CaseTyped.TerminalObject`), and
`CoproductContexts.caseArrow_constArrow`, `CoproductContexts.arrowRel_constArrow`,
`CoproductContexts.constArrow_not_equivC`, `CoproductContexts.constArrowsApart_holds` and
`CoproductContexts.noInitialGeneratedType_holds` (`CaseTyped.NoInitialObject`). At N,
`Naturals.natConstArrowsApart` and `Naturals.noInitialObject_holds` are its theorems at N's
oracle and values (`CaseTyped.Naturals.NoInitialObject`).

**Its hypotheses, said.** *A value of each sort*, `d` with `∀ s, IsValue S s (d s)`: every sort
inhabited, which IC6 uses for its tests, and which gives the closed value of the source that the
two constant arrows send to two values. *A sort oracle*, `SortOracle S`, for
`constArrow_not_equivC_at` and what follows: D1-b's (`equivC_iff_arrowRel`). No finiteness of a
sort, and no enumeration of its values. The one-star lemmas but `caseArrow_twoRayStar_at` take
neither.

**Source contract.**
- IK's report, l. 335: "No initial object. Every type has a closed value, and const a ≄_c const b
  : I → 2"; l. 90: "Obstruction: there is no initial object". VIK's report, l. 185: "No initial
  object: const a ≠ const b out of any inhabited I". Read-only in the Gate 0 notes
  (reports/IK-final-report.md, reports/VIK-final-report.md).
- The review of #531 (6165264900), item 8: "P1 no-initial-object theorem via two distinct
  constants to 2 from any inhabited source"; the review of #529 (6164738061), item 9, for the
  base's form: "Separately prove no initial object among inhabited generated case-defined sorts
  (two distinct constant maps to 2 from any inhabited source)".
- The reviews of #538 (6169801694), item 6, and of #542 (6171532939), item 4, quoted above, for
  the placement; the review of #548 (6173764333), item 6: "move generic constant-arrow
  realization/separation … to lower owners".
- For the one-star arrows: TFb's record 7230026267, §2, l. 59: "The constructions themselves
  (projections, pairing, injections, copairing, !) are written down as syntax, so they are
  supplied"; `CaseTyped.TerminalObject` reads its arrow `A → 1` and `CaseTyped.Coproducts` its
  injections as one-star arrows.

**What is not claimed.**
- Anything at a signature with an uninhabited sort: the hypothesis `d` excludes it. An empty sort
  would be a source with no closed value, at which the two constant arrows have one relation, the
  empty one.
- An initial algebra, a natural-number object or recursion: this is about the initial *object*
  only. That `[z, s] : 1 + N → N` is no initial algebra is `Naturals.parityNoMember`'s, another
  result.
- A bundled category over a sort signature, or an `IsInitial` in
  `LocalisedStellar.CategoryData`: the classes are the quotient owner's (`CaseTyped.ArrowQuotient`),
  whose initiality theorems read this module's.
- A terminal object: the arrow `A → 1` is the constant arrow at `⋆`, and its uniqueness is
  `CaseTyped.TerminalObject`'s.
- Anything about `ContextEquiv`: the two constant arrows are apart for `≃_c` already.

**Choices made here.**
- *The lower owner keeps this module's name.* The module held the forms over any signature
  already; the consolidation moves it below the quotient owner's proofs, with the definition and
  the lemmas that it rested on, so the modules that import it keep their import lines.
- *Any typing.* The statements are at every assignment `κ` and atoms `a`, `b` with
  `κ a = some A` and `κ b = some B`, as P3's `Naturals.IsInitialType` quantifies them; the
  generated types' forms are at the fixed typing `arrowTyping A B`.
- *The witness typing of `noInitialType_at`* sends the atom `0` to `I` and every other atom to
  `2`.
- *Names.* The one-star lemmas are in the namespace `CaseTyped`, and the constant arrows' in
  `CoproductContexts`, with `constArrow`, as before the move. The forms over a signature end in
  `_at`, the generated types' names with the suffix that the signature-generic forms take.

**Choice.** `caseArrow_twoRayStar_at`, `CoproductContexts.caseArrow_constArrow_at`,
`CoproductContexts.constArrow_not_equivC_at`, `CoproductContexts.constArrowsApart_at` and
`CoproductContexts.noInitialType_at` use `Classical.choice`: through IC6
(`arrowSequent_iff_exhaustiveAt_at`) and D1-b (`equivC_iff_arrowRel`). The others rest on `propext`
and `Quot.sound` alone: `twoRayStar_apply`, `arrowShape_twoRayStar`, `twoRayStar_rayTyped`,
`arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`, `CoproductContexts.constArrow` and
`CoproductContexts.arrowRel_constArrow_at`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved (G1.comp, given
S0.*): `caseArrow_twoRayStar_at`, `CoproductContexts.caseArrow_constArrow_at`,
`CoproductContexts.constArrow_not_equivC_at`, `CoproductContexts.constArrowsApart_at` and
`CoproductContexts.noInitialType_at`. Support, proved: `twoRayStar_apply` (S1.syntax);
`arrowShape_twoRayStar`, `arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv` and
`CoproductContexts.arrowRel_constArrow_at` (S0.sequent); `twoRayStar_rayTyped` (S0.universe).
Support: `CoproductContexts.constArrow` (S0.sequent). The rows of the moved declarations keep
their values, with this module.

**Imports.** `CaseTyped.HubChains`, for `twoRayStar` and its rays (`twoRayStar_rayRef`,
`twoRayStar_isSome`, `twoRayStar_rayRef_zero`, `twoRayStar_rayRef_one`); `CaseTyped.LiteralCopyLaw`,
for `determinate_iff_outputs`; `CaseTyped.Exactness`, for the generic point (`inT_genericPoint`,
`instanceSet_genericPoint_iff`) and `inlTerm_ne_inrTerm`. Through them `CaseTyped.ArrowPlacement`
(`ArrowShape`, `rcShaped_of_arrowShape`), `CaseTyped.InternalCompleteness`
(`arrowSequent_iff_exhaustiveAt_at`), `CaseTyped.ArrowRelations` (`equivC_iff_arrowRel`,
`exhaustiveAt_iff_arrowRel`, `isValue_of_arrowRel`) and `CaseTyped.Grounding` (`SortOracle`,
`ground_of_isValue`). No module of an extension and no calibration module.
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

/-! ## One-star arrows are case-defined, over any sort signature -/

section OneStarAt

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {s t : Term signature} {d : CaseSort S.Base → Term signature}

/-- **A one-star arrow `[+i(s), −o(t)]` is a case-defined arrow `A → B`, over any sort signature
with a value `d s` of each sort** (generated; ledger G1.comp, given S0.*): when its star is typed,
with `s ∈ T_A` and `t ∈ T_B` under one context, every variable of `t` occurs in `s`, and every
closed value of `A` is an instance of `s`. It is R_c-shaped, having the arrow shape and one star
(`rcShaped_of_arrowShape`); determinate (`determinate_iff_outputs`); and exhaustive, so a member
(IC6 on R_c-shaped arrows over any signature, `arrowSequent_iff_exhaustiveAt_at`).
`CaseTyped.TerminalObject`'s `caseArrow_twoRayStar` is its instance at the generated types and
`isValue_genValue`. -/
theorem caseArrow_twoRayStar_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) {Γ : SortCtx S} (hs : InT S Γ A s) (ht : InT S Γ B t)
    (hdet : ∀ x, t.HasVar x → s.HasVar x)
    (hexh : ∀ v, IsValue S A v → InstanceSet S Γ s v) :
    CaseArrow κ a b (twoRayStar (rootSite 0) s (rootSite 1) t) := by
  have hshape : ArrowShape (rootSite 0) (rootSite 1) (twoRayStar (rootSite 0) s (rootSite 1) t) :=
    arrowShape_twoRayStar
  have htyped : Typed S (arrowLocation κ a b) (twoRayStar (rootSite 0) s (rootSite 1) t) :=
    fun k st hst => by
      obtain ⟨rfl, rfl⟩ := twoRayStar_apply hst
      exact ⟨Γ, twoRayStar_rayTyped ha hb hs ht⟩
  have hshaped : RcShaped κ (arrowPlacement a b) (twoRayStar (rootSite 0) s (rootSite 1) t) :=
    rcShaped_of_arrowShape ha hb hshape htyped
      ⟨1, fun k hk => by rw [twoRayStar_isSome hk]; decide⟩ ⟨0, rfl⟩ fun hne h h' =>
        absurd ((twoRayStar_rayRef h).1.trans (twoRayStar_rayRef h').1.symm) hne
  refine ⟨⟨hshaped, ?_⟩, (arrowSequent_iff_exhaustiveAt_at hd ha hb hshaped).mpr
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

end OneStarAt

namespace CoproductContexts

/-! ## Constant arrows, over any sort signature -/

/-- **The constant arrow at `v`**, `[+(0)(x), −(1)(v)]` (support; ledger S0.sequent; IK report
l. 335, "const a"): one generic star, whose guard is a variable and whose output is the term `v`.
For a closed value `v` of `B` it is a case-defined arrow `A → B` at every sort `A` of a signature
with a value of each sort (`caseArrow_constArrow_at`), its variable taking the sort of the input.
`CaseTyped.TerminalObject`'s arrow `A → 1`, `toUnitArrow`, is `constArrow unitTerm`. -/
def constArrow (v : Term signature) : RawConstellation signature :=
  twoRayStar (rootSite 0) X (rootSite 1) v

section ConstantArrowsAt

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {v w : Term signature} {d : CaseSort S.Base → Term signature}

/-- **The constant arrow at a closed value is a case-defined arrow, over any sort signature with a
value of each sort** (generated; ledger G1.comp, given S0.*; IK report l. 335, "const a"): for a
closed value `v` of `B`, `constArrow v = [+(0)(x), −(1)(v)]` is a case-defined arrow `A → B` at
every assignment of `A` and `B` to two atoms: a one-star arrow (`caseArrow_twoRayStar_at`) whose
guard `x` has every closed value of `A` as an instance, and whose output `v` has no variable.
`caseArrow_constArrow` (`CaseTyped.NoInitialObject`) is its instance at the generated types. -/
theorem caseArrow_constArrow_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hv : IsValue S B v) : CaseArrow κ a b (constArrow v) :=
  caseArrow_twoRayStar_at hd ha hb (inT_genericPoint ⟨d A, hd A⟩)
    (InTWith.mono (fun _ _ h => h.elim) hv)
    (fun _ hx => (hv.exists_of_hasVar hx).elim fun _ h => h.elim)
    fun u hu => (instanceSet_genericPoint_iff ⟨d A, hd A⟩ u).mpr hu

/-- **The relation of a constant arrow, over any sort signature** (support; ledger S0.sequent): at
an inhabited `A`, `constArrow v` relates every closed value of `A` to `v`, and nothing else. An
equality of relations. `arrowRel_constArrow` (`CaseTyped.NoInitialObject`) is its instance at the
generated types. No choice. -/
theorem arrowRel_constArrow_at (hA : SortInhabited S A) (ha : κ a = some A) (hb : κ b = some B)
    (hv : IsValue S B v) (x y : Term signature) :
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) (constArrow v) x y ↔
      IsValue S A x ∧ y = v := by
  constructor
  · intro h
    have hx := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) h).1
    obtain ⟨σ, rfl, rfl⟩ := arrowRel_twoRayStar_inv h
    exact ⟨hx, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) σ⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff hA x).mpr hx
    have h := arrowRel_twoRayStar (κ := κ) (a := a) (b := b) ha hb (inT_genericPoint hA)
      (InTWith.mono (fun _ _ h => h.elim) hv) hσ
    rwa [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) σ] at h

/-- **The constant arrows at two distinct values are not `≃_c`, over any sort signature with a
sort oracle and a value of each sort** (generated; ledger G1.comp, given S0.*; IK report l. 335:
"Every type has a closed value, and const a ≄_c const b"): for distinct closed values `v` and `w`
of `B`, `constArrow v` and `constArrow w` are not `≃_c` at `⊢ A^⊥, B`. `≃_c` is equality of the
relations (D1-b over any signature with a sort oracle, `equivC_iff_arrowRel`), and the closed
value `d A` of `A` is related to `v` by one and to `w` by the other
(`arrowRel_constArrow_at`). `constArrow_not_equivC` (`CaseTyped.NoInitialObject`) is its instance
at the generated types. -/
theorem constArrow_not_equivC_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (ha : κ a = some A) (hb : κ b = some B) (hv : IsValue S B v) (hw : IsValue S B w)
    (hne : v ≠ w) : ¬ EquivC (arrowLocation κ a b) (constArrow v) (constArrow w) := by
  intro h
  have hrel := (equivC_iff_arrowRel O ha hb (caseArrow_constArrow_at hd ha hb hv).1.toRcShaped
    (caseArrow_constArrow_at hd ha hb hw).1.toRcShaped ⟨0, rfl⟩ ⟨0, rfl⟩).mp h
  exact hne ((arrowRel_constArrow_at ⟨d A, hd A⟩ ha hb hw _ _).mp
    ((hrel (d A) v).mp ((arrowRel_constArrow_at ⟨d A, hd A⟩ ha hb hv _ _).mpr ⟨hd A, rfl⟩))).2

/-- **The two constant arrows into `2` are case-defined and not `≃_c`, over any sort signature
with a sort oracle and a value of each sort** (generated; ledger G1.comp, given S0.*; the review
of #531, 6165264900, item 8: "two distinct constants to 2 from any inhabited source"; IK report
l. 335): at every assignment of `A` and `2 = 1 + 1` to two atoms, `constArrow (inl ⋆)` and
`constArrow (inr ⋆)` are case-defined arrows `A → 2`, and they are not `≃_c`. `inl ⋆` and `inr ⋆`
are values of `2` in every signature, and distinct (`inlTerm_ne_inrTerm`).
`constArrowsApart_holds` (`CaseTyped.NoInitialObject`) is its instance at the generated types. -/
theorem constArrowsApart_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (ha : κ a = some A) (hb : κ b = some (.sum .one .one)) :
    CaseArrow κ a b (constArrow (inlTerm unitTerm)) ∧
      CaseArrow κ a b (constArrow (inrTerm unitTerm)) ∧
      ¬ EquivC (arrowLocation κ a b) (constArrow (inlTerm unitTerm))
        (constArrow (inrTerm unitTerm)) :=
  ⟨caseArrow_constArrow_at hd ha hb (.inl .unit), caseArrow_constArrow_at hd ha hb (.inr .unit),
    constArrow_not_equivC_at O hd ha hb (.inl .unit) (.inr .unit) inlTerm_ne_inrTerm⟩

end ConstantArrowsAt

/-! ## No initial type, over any sort signature -/

/-- **No sort is initial, over any sort signature with a sort oracle and a value of each sort**
(generated; ledger G1.comp, given S0.*; IK report l. 335, "No initial object. Every type has a
closed value, and const a ≄_c const b : I → 2"; the review of #531, 6165264900, item 8): no sort
`I` has, at every assignment of atoms and into every sort `B`, a case-defined arrow `I → B` to
which every case-defined arrow `I → B` is `≃_c`. At the typing that sends the atom `0` to `I` and
the others to `2`, the two constant arrows `I → 2` would be `≃_c` to it, hence to each other,
against `constArrowsApart_at`. The property refuted is P3's `Naturals.IsInitialType`, written out
over `S`; `noInitialGeneratedType_holds` (`CaseTyped.NoInitialObject`) is its instance at the
generated types. The initial *object*, not an initial algebra. -/
theorem noInitialType_at {S : SortSignature} (O : SortOracle S)
    {d : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s))
    (I : CaseSort S.Base) :
    ¬ ∀ (κ : Nat → Option (CaseSort S.Base)) (i b : Nat) (B : CaseSort S.Base),
      κ i = some I → κ b = some B →
        ∃ f, CaseArrow κ i b f ∧ ∀ g, CaseArrow κ i b g → EquivC (arrowLocation κ i b) g f := by
  intro h
  let κ : Nat → Option (CaseSort S.Base) := fun n => if n = 0 then some I else some (.sum .one .one)
  have h0 : κ 0 = some I := ite_eq_left rfl
  have h1 : κ 1 = some (.sum .one .one) := ite_eq_right (by decide)
  obtain ⟨f, -, hf⟩ := h κ 0 1 (.sum .one .one) h0 h1
  obtain ⟨hl, hr, hne⟩ := constArrowsApart_at O hd h0 h1
  exact hne ((hf _ hl).trans (hf _ hr).symm)

end CoproductContexts

end TranscendentalSyntax.MLL.CaseTyped
