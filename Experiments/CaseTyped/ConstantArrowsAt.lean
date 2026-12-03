import Experiments.CaseTyped.CoproductContexts

/-!
# R_c⁺: one-star arrows and constant arrows over any sort signature, and no initial type

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states over any sort signature what
`CaseTyped.TerminalObject` and `CaseTyped.NoInitialObject` prove at the generated types about
one-star arrows and constant arrows, for P3's target `Naturals.noInitialObject` (the review of
#531, 6165264900, item 8: "P1 no-initial-object theorem via two distinct constants to 2 from any
inhabited source"). It is a base module: it imports no module of an extension, and
`CaseTyped.Naturals.NoInitialObject` reads it at N's signature. No existing module is edited.

**What it proves**, over a sort signature `S` with a value `d s` of each sort.
- *One-star arrows* (`caseArrow_twoRayStar_at`): `[+i(s), −o(t)]` is a case-defined arrow `A → B`
  when its star is typed, with `s ∈ T_A` and `t ∈ T_B` under one context, every variable of `t`
  occurs in `s`, and every closed value of `A` is an instance of `s`. The general form of
  `CaseTyped.TerminalObject`'s `caseArrow_twoRayStar`, with IC6 on R_c-shaped arrows over any
  signature (`arrowSequent_iff_exhaustiveAt_at`) for its form at the generated types.
- *Constant arrows* (`CoproductContexts.caseArrow_constArrow_at`,
  `CoproductContexts.arrowRel_constArrow_at`, `CoproductContexts.constArrow_not_equivC_at`): for a
  closed value `v` of `B`, `constArrow v = [+(0)(x), −(1)(v)]` is a case-defined arrow `A → B` at
  every assignment of `A` and `B` to two atoms; its relation relates every closed value of `A` to
  `v`, and nothing else; and, with a sort oracle (D1-b), the constant arrows at two distinct
  values are not `≃_c`.
- *The two constant arrows into `2`* (`CoproductContexts.constArrowsApart_at`): at `inl ⋆` and at
  `inr ⋆`, which are values of `2 = 1 + 1` in every signature, they are case-defined and not `≃_c`.
- *No initial type* (`CoproductContexts.noInitialType_at`): no sort `I` has, at every typing and
  into every sort, a case-defined arrow to which every case-defined arrow is `≃_c`.

**Its hypotheses, said.** *A value of each sort*, `d` with `∀ s, IsValue S s (d s)`: every sort
inhabited, which IC6 uses for its tests, and which gives the closed value of the source that the
two constant arrows send to two values. *A sort oracle*, `SortOracle S`, for
`constArrow_not_equivC_at` and what follows: D1-b's (`equivC_iff_arrowRel`). No finiteness of a
sort, and no enumeration of its values.

**Which base theorems would be its instances.** At `genSignature`, with `isValue_genValue` and
`SortOracle.gen`: `caseArrow_twoRayStar` (`CaseTyped.TerminalObject`) is
`caseArrow_twoRayStar_at`; and `CoproductContexts.caseArrow_constArrow`,
`CoproductContexts.arrowRel_constArrow`, `CoproductContexts.constArrow_not_equivC`,
`CoproductContexts.constArrowsApart_holds` and `CoproductContexts.noInitialGeneratedType_holds`
(`CaseTyped.NoInitialObject`) are the five statements here, at the fixed typing
`arrowTyping A B` for the first four. Making them so is the consolidation's: neither module is
edited here.

**Source contract.**
- IK's report, l. 335: "No initial object. Every type has a closed value, and const a ≄_c const b
  : I → 2"; l. 90: "Obstruction: there is no initial object". VIK's report, l. 185: "No initial
  object: const a ≠ const b out of any inhabited I". Read-only in the Gate 0 notes
  (reports/IK-final-report.md, reports/VIK-final-report.md).
- The review of #531 (6165264900), item 8, quoted above; the review of #529 (6164738061), item 9,
  for the base's form: "Separately prove no initial object among inhabited generated case-defined
  sorts (two distinct constant maps to 2 from any inhabited source)".
- `CaseTyped.TerminalObject` and `CaseTyped.NoInitialObject`, whose statements these generalise,
  and `CaseTyped.CoproductContexts`' `constArrow`.

**What is not claimed.**
- Anything at a signature with an uninhabited sort: the hypothesis `d` excludes it. An empty sort
  would be a source with no closed value, at which the two constant arrows have one relation, the
  empty one.
- An initial algebra, a natural-number object or recursion: this is about the initial *object*
  only. That `[z, s] : 1 + N → N` is no initial algebra is `Naturals.parityNoMember`'s, another
  result.
- A bundled category over a sort signature, or an `IsInitial` in
  `LocalisedStellar.CategoryData`.
- Anything about `ContextEquiv`: the two constant arrows are apart for `≃_c` already.

**Choices made here.**
- *Any typing.* The statements are at every assignment `κ` and atoms `a`, `b` with
  `κ a = some A` and `κ b = some B`, as P3's `Naturals.IsInitialType` quantifies them; the base's
  are at the fixed typing `arrowTyping A B`.
- *The witness typing of `noInitialType_at`* sends the atom `0` to `I` and every other atom to
  `2`.
- *Names end in `_at`*, the base's names for the generated types with the suffix that the
  signature-generic forms take; the constant arrows' are in the namespace `CoproductContexts`,
  with `constArrow`.

**Choice.** Every theorem here but `CoproductContexts.arrowRel_constArrow_at` uses
`Classical.choice`: through IC6 (`arrowSequent_iff_exhaustiveAt_at`) and D1-b
(`equivC_iff_arrowRel`). `CoproductContexts.arrowRel_constArrow_at` rests on `propext` and
`Quot.sound` alone.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved (G1.comp, given
S0.*): `caseArrow_twoRayStar_at`, `CoproductContexts.caseArrow_constArrow_at`,
`CoproductContexts.constArrow_not_equivC_at`, `CoproductContexts.constArrowsApart_at` and
`CoproductContexts.noInitialType_at`. Support, proved:
`CoproductContexts.arrowRel_constArrow_at` (S0.sequent).

**Imports.** `CaseTyped.CoproductContexts`, for `constArrow`; through it
`CaseTyped.TerminalObject` (`twoRayStar_apply`, `arrowShape_twoRayStar`, `twoRayStar_rayTyped`,
`arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`), `CaseTyped.HubChains` (`twoRayStar` and its
rays), `CaseTyped.LiteralCopyLaw` (`determinate_iff_outputs`), `CaseTyped.ArrowPlacement`
(`rcShaped_of_arrowShape`), `CaseTyped.InternalCompleteness`
(`arrowSequent_iff_exhaustiveAt_at`), `CaseTyped.ArrowRelations` (`equivC_iff_arrowRel`,
`exhaustiveAt_iff_arrowRel`, `isValue_of_arrowRel`) and `CaseTyped.Exactness` (the generic point,
`inlTerm_ne_inrTerm`). No module of an extension, and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## One-star arrows, over any sort signature -/

section OneStarAt

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {s t : Term signature} {d : CaseSort S.Base → Term signature}

/-- **A one-star arrow `[+i(s), −o(t)]` is a case-defined arrow `A → B`, over any sort signature
with a value `d s` of each sort** (generated; ledger G1.comp, given S0.*): when its star is typed,
with `s ∈ T_A` and `t ∈ T_B` under one sort context, every variable of `t` occurs in `s`, and every
closed value of `A` is an instance of `s`. It is R_c-shaped, having the arrow shape and one star
(`rcShaped_of_arrowShape`); determinate (`determinate_iff_outputs`); and exhaustive, so a member
(IC6 on R_c-shaped arrows over any signature, `arrowSequent_iff_exhaustiveAt_at`). The general
form of `CaseTyped.TerminalObject`'s `caseArrow_twoRayStar`, which is its instance at the
generated types and `isValue_genValue`. -/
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

section ConstantArrowsAt

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {v w : Term signature} {d : CaseSort S.Base → Term signature}

/-- **The constant arrow at a closed value is a case-defined arrow, over any sort signature with a
value of each sort** (generated; ledger G1.comp, given S0.*; IK report l. 335, "const a"): for a
closed value `v` of `B`, `constArrow v = [+(0)(x), −(1)(v)]` is a case-defined arrow `A → B` at
every assignment of `A` and `B` to two atoms: a one-star arrow (`caseArrow_twoRayStar_at`) whose
guard `x` has every closed value of `A` as an instance, and whose output `v` has no variable. The
general form of `caseArrow_constArrow`. -/
theorem caseArrow_constArrow_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hv : IsValue S B v) : CaseArrow κ a b (constArrow v) :=
  caseArrow_twoRayStar_at hd ha hb (inT_genericPoint ⟨d A, hd A⟩)
    (InTWith.mono (fun _ _ h => h.elim) hv)
    (fun _ hx => (hv.exists_of_hasVar hx).elim fun _ h => h.elim)
    fun u hu => (instanceSet_genericPoint_iff ⟨d A, hd A⟩ u).mpr hu

/-- **The relation of a constant arrow, over any sort signature** (support; ledger S0.sequent): at
an inhabited `A`, `constArrow v` relates every closed value of `A` to `v`, and nothing else. An
equality of relations. The general form of `arrowRel_constArrow`. No choice. -/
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
(`arrowRel_constArrow_at`). The general form of `constArrow_not_equivC`. -/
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
are values of `2` in every signature, and distinct (`inlTerm_ne_inrTerm`). The general form of
`constArrowsApart_holds`. -/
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
over `S`; `noInitialGeneratedType_holds` is its instance at the generated types. The initial
*object*, not an initial algebra. -/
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
