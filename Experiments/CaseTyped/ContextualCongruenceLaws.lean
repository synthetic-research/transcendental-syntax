import Experiments.CaseTyped.ContextualCongruenceProofs

/-!
# R_c⁺: the contextual congruence of per-star arrows, its laws

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds the follow-ups that the review of #526 lists
for the contextual congruence track (`CaseTyped.ContextualCongruence`, with its proofs in
`CaseTyped.ContextualCongruenceProofs`), in its items 7, 8 and 9. Everything here is derived from
that track's theorems and the library's: no statement of the track's three modules changes, and no
pole, observation or execution is defined.
The calibrations are in `CaseTyped.ContextualCongruenceLawsCalibration`.

**What it proves.**
- *One bundled theorem* (`contextEquiv_greatestCongruence`; the review's item 7): on the per-star
  arrows between generated types, context equivalence lies inside `≃_c`, is reflexive, symmetric
  and, under `HMGU`, transitive; under `HMGU` composition by the selected execution respects it,
  one side at a time and both at once; it contains every relation inside `≃_c` that composition
  respects (`RespectedInsideEquivC`), with neither `HMGU` nor an atom of sort `1`; and the same
  capped hitting function gives it, with neither, and is equivalent to it under `HMGU` with an atom
  of sort `1`. Each clause carries the hypotheses it takes and no other. Under `HMGU`, context
  equivalence on those arrows (`PerStarContextEquiv`) is itself one of the relations that it
  contains, so it is the greatest of them there.
- *Associativity up to context equivalence* (`contextEquiv_bracketings`; item 7): any supplied
  selected executions of the two bracketings of three per-star arrows are context-equivalent, and
  have the same capped hitting function, with no `HMGU`.
- *The masked-branch lemma* (`contextEquiv_of_maskedBranch`, from `contextEquiv_of_maskedStar` and
  `pointCover_of_maskedStar`; item 8): a star each of whose pairs two distinct other stars relate
  can be added to a per-star arrow, or removed from it, without leaving its context-equivalence
  class; in particular a star whose relation lies inside those of two distinct other stars. T5,
  a further copy of a repeated star, and the track's third fixture are instances.
- *What the selection does* (`selected_perStar_cases`, `selected_eq_empty_iff`): the selected
  composites of two per-star arrows are the ordinary composites when each has a star, and the empty
  constellation alone otherwise; and a selected composite has no star iff no star of the first
  factor relates a value to one that a star of the second relates on.
- *Anti-unifiers up to their instances* (`IsAntiUnifier.instanceSet_iff`; item 2): two
  anti-unifiers of the same two values have the same instances. Nothing is said of their syntax.
- *Tables of typed rows* (`perStarArrow_rowTable`, `starRelates_rowTable_iff`,
  `starRelates_rowTable_value_iff`): H3c's `rowTable`, with rows that are typed patterns, is a
  per-star arrow whose stars' relations are read row by row. Unlike `groundSplit`, a table may
  give one guard two outputs, which the pair of the product-context note needs.

**Source contract.**
- The review of #526 (review 6164129859), whose follow-ups these are.
  - Item 7: "Recommend one bundled theorem restricted to typed PerStarArrow homs, combining
    equivalence, closure, inclusion in EquivC and greatestness; the current separate results
    suffice."
  - Item 1: "The iff needs HMGU and a unit atom; soundness does not. The greatest-congruence
    result itself does not need the unit atom. Keep these qualifications wherever the abstract
    result is summarized."
  - Item 7: "Also expose associativity up to ContextEquiv directly from pointCover_bracketings +
    contextEquiv_of_pointCover (no global HMGU for supplied bracketings)".
  - Item 8: "Add a general masked-branch lemma (T relation contained in two distinct existing
    stars)".
  - Item 3: "Empty-factor absorption is handled separately, and nonempty incompatible factors are
    allowed to have no output occurrence."
  - Item 2: "avoid claiming a unique syntactic normal form or a general syntactic MGU."
- The brief of this step (porter C1B, wave 6 of #58's C3 programme), which fixes the order and
  the wording of the items.
- The track's record on #58, the C1 note, 7355264998, l. 4: "what is the coarsest equivalence,
  finer than `≃_c`, that composition respects?"
- H3c.2, #58 record 7327471280, l. 19, for the two clauses of the selected execution ("on any cut
  with both nonempty per-star shaped factors every saturated diagram discharges, so selected
  execution and IsExecution have the same admissible outputs"), in `CaseTyped.CutDischarge`.
- The library facts used are named in each docstring.

**What is not claimed.**
- An identity type, a quotient type, a higher structure or a category, or anything about
  univalence. The bundled theorem is about one relation between raw constellations;
  `PerStarContextEquiv` restricts it and quotients nothing.
- Anything with pairing or products in the contexts. Contexts are per-star arrows on the left, on
  the right, or on both, as the track fixes them.
- A new pole or observation. `P_sh`, `≃_c`, `SelectedCompositeExecution`, Gate 0, the targets and
  every existing statement are unchanged; no class count enters a definition.
- A unique or syntactically normal anti-unifier: `IsAntiUnifier.instanceSet_iff` compares instance
  sets only.

**Choices made here.**
- *The bundled theorem's domain*: one assignment `κ`, and the per-star arrows between atoms that
  `κ` sorts. `PerStarContextEquiv` writes that restriction into the relation, so that it can be
  one of the relations of the greatest-relation clause, whose statement
  (`RespectedInsideEquivC`, the three hypotheses of `contextEquiv_of_respected`) asks nothing of
  the related constellations.
- *The description by the hitting function is in the bundle*, as its last two clauses, so that
  the one statement shows where an atom of sort `1` is taken: there, and nowhere in the four laws
  that the review names.
- *Associativity* concludes `ContextEquiv` and `SameHitting` together: both follow from the two
  covers, and the second needs no `HMGU` either.
- *A masked star* is stated pointwise: each pair that the star relates is related by two distinct
  other stars, which may depend on the pair. The review's form, one pair of stars for all pairs,
  is the corollary `contextEquiv_of_maskedBranch`. "Added or removed" is the two orientations of
  the conclusion; the new star stands at an index where the arrow has none, as in T5.
- *A table of typed rows* is taken to be a per-star arrow where a star's relation is read
  (`starRelates_rowTable_iff`), for its shape, which `perStarArrow_rowTable` gives.

**Choice.** `PerStarContextEquiv` and `RespectedInsideEquivC` mention a selected composite, whose
definition depends on `Classical.choice`, and `contextEquiv_greatestCongruence` uses it through
`CaseTyped.ContextualCongruenceProofs`.
So does `contextEquiv_bracketings`.
`contextEquiv_of_maskedStar` and `contextEquiv_of_maskedBranch` use it through
`contextEquiv_of_pointCover`; `SameHitting.symm` and `pointCover_of_maskedStar` use `propext` and
`Quot.sound` at most.
`selected_perStar_cases` and `selected_eq_empty_iff` use it through the selected execution;
`IsAntiUnifier.instanceSet_iff` uses none.
The tables' three lemmas use none.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`contextEquiv_greatestCongruence` (G1.comp, given S0.*, S1.wire and L.hMGU). Support, proved:
`PerStarContextEquiv` and `RespectedInsideEquivC` (S0.interface).
Generated, proved: `contextEquiv_bracketings` (G1.comp, given S0.* and S1.wire).
Generated, proved: `contextEquiv_of_maskedStar` and `contextEquiv_of_maskedBranch` (G1.comp, given
S0.* and S1.wire). Support, proved: `SameHitting.symm` and `pointCover_of_maskedStar`
(S0.sequent).
Support, proved: `selected_perStar_cases` and `selected_eq_empty_iff` (S0.exec);
`IsAntiUnifier.instanceSet_iff` (S0.pres).
Support, proved: `perStarArrow_rowTable`, `starRelates_rowTable_iff` and
`starRelates_rowTable_value_iff` (S0.sequent).

**Imports.** `CaseTyped.ContextualCongruenceProofs`, for the track's theorems; through it
`CaseTyped.ContextualCongruence`, for the statements and definitions.
Through it also `CaseTyped.CutDischarge` (`selectedConservativeNonempty_holds`,
`selectedEmptyAbsorbs_holds`, `PlainArrowShape.of_perStarArrow`).
`CaseTyped.CutDischarge` gives `rowTable` with its stars and rays too (`rowTable_apply`,
`occurs_rowTable`, `rayRef_rowTable`, `plainArrowShape_rowTable`).
No calibration module.
`CaseTyped.ContextualCongruenceLawsCalibration` imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The greatest relation inside `≃_c` that composition respects, as one statement -/

section Greatest

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **Context equivalence on the per-star arrows between generated types** (support; ledger
S0.interface; the review of #526, item 7: "restricted to typed PerStarArrow homs"): `F` and `F'`
are per-star arrows from `a` to `b`, atoms that `κ` sorts, and are context-equivalent. The
restriction is written into the relation so that it can be compared with the relations of
`RespectedInsideEquivC`, of which, under `HMGU`, it is the greatest among those that hold only
between such arrows (`contextEquiv_greatestCongruence`). A relation between raw constellations: no
quotient is taken. -/
def PerStarContextEquiv (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  (∃ A, κ a = some A) ∧ (∃ B, κ b = some B) ∧ PerStarArrow κ a b F ∧ PerStarArrow κ a b F' ∧
    ContextEquiv κ a b F F'

/-- **A relation inside `≃_c` that composition respects** (support; ledger S0.interface; the
track's question, in the C1 note, #58 record 7355264998, l. 4: "what is the coarsest equivalence,
finer than `≃_c`, that composition respects?"): a relation `R` between constellations, at each
pair of atoms, such that
- constellations that it relates are `≃_c` at the arrows' location;
- every selected composite with a per-star arrow on the left keeps it;
- every selected composite with a per-star arrow on the right keeps it.

The three hypotheses of `contextEquiv_of_respected`, named. Nothing is asked of the related
constellations, and `R` need not be an equivalence relation. Composition is the selected
execution, for every execution of each side. -/
def RespectedInsideEquivC
    (R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop) : Prop :=
  (∀ a b F F', R a b F F' → EquivC (arrowLocation κ a b) F F') ∧
    (∀ x a b X p F F' E E', κ x = some X → PerStarArrow κ x a p → R a b F F' →
      SelectedCompositeExecution a p F E → SelectedCompositeExecution a p F' E' → R x b E E') ∧
    ∀ a b c C g F F' E E', κ c = some C → PerStarArrow κ b c g → R a b F F' →
      SelectedCompositeExecution b F g E → SelectedCompositeExecution b F' g E' → R a c E E'

/-- **Context equivalence of per-star arrows is the greatest relation inside `≃_c` that
composition respects** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the review of
#526, item 7: "Recommend one bundled theorem restricted to typed PerStarArrow homs, combining
equivalence, closure, inclusion in EquivC and greatestness"; item 1: "The greatest-congruence
result itself does not need the unit atom"): for one assignment `κ` of generated types to atoms,
nine clauses, each with the hypotheses it takes and no other.
1. *Inside `≃_c`*: context-equivalent constellations are `≃_c`, by definition. No hypothesis.
2. *Reflexive* on the per-star arrows between generated types (`contextEquiv_refl`). No `HMGU`.
3. *Symmetric* (`contextEquiv_symm`). No hypothesis.
4. *Transitive* through a per-star arrow between generated types (`contextEquiv_trans`).
   **`HMGU`**: the middle arrow's composites must exist.
5. *Composition respects it, one side at a time*: restricted to the per-star arrows between
   generated types (`PerStarContextEquiv`), it is one of the relations of clause 7
   (`RespectedInsideEquivC`): inside `≃_c`, and kept by every selected composite with a per-star
   arrow on the left and on the right (`contextEquiv_selected_left`,
   `contextEquiv_selected_right`; the composites are per-star arrows by
   `keyedJoin_of_selected`). **`HMGU`**.
6. *Composition respects it, both sides at once* (`contextEquiv_selected`). **`HMGU`**.
7. *Greatest*: every relation inside `≃_c` that composition respects is inside it
   (`contextEquiv_of_respected`). Neither `HMGU` nor an atom of sort `1`, and nothing is asked of
   the constellations that the relation relates.
8. *The hitting function is sound*: per-star arrows between generated types with the same capped
   hitting function are context-equivalent (T6, `contextSoundnessHitting_holds`). Neither `HMGU`
   nor an atom of sort `1`.
9. *The hitting function is complete*: for such arrows, context equivalence is the same capped
   hitting function (`contextEquiv_iff_sameHitting`). **`HMGU` and an atom of sort `1`**: the
   separating contexts start from `1` and end at `1`, and their composites must exist.

So clauses 1, 2, 3, 7 and 8 take neither hypothesis; clauses 4, 5 and 6 take `HMGU` alone; and
clause 9 alone takes an atom of sort `1`, with `HMGU`. By 5 and 7, under `HMGU`, context
equivalence is the greatest relation of clause 7's kind on the per-star arrows between generated
types: one of them, and containing every other. Every clause about composites is for every
selected execution of each side; that they exist is `contextCompositesExist_holds`. The equality
is `ContextEquiv`, a relation between raw constellations: no quotient is taken, no category is
claimed, and the contexts hold no pairing. -/
theorem contextEquiv_greatestCongruence :
    (∀ a b F F', ContextEquiv κ a b F F' → EquivC (arrowLocation κ a b) F F') ∧
    (∀ a b A B F, κ a = some A → κ b = some B → PerStarArrow κ a b F →
      ContextEquiv κ a b F F) ∧
    (∀ a b F F', ContextEquiv κ a b F F' → ContextEquiv κ a b F' F) ∧
    (HMGU → ∀ a b A B F F' F'', κ a = some A → κ b = some B → PerStarArrow κ a b F' →
      ContextEquiv κ a b F F' → ContextEquiv κ a b F' F'' → ContextEquiv κ a b F F'') ∧
    (HMGU → RespectedInsideEquivC κ (PerStarContextEquiv κ)) ∧
    (HMGU → ∀ a b c A B C F F' G G' E E', κ a = some A → κ b = some B → κ c = some C →
      PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ b c G →
      PerStarArrow κ b c G' → ContextEquiv κ a b F F' → ContextEquiv κ b c G G' →
      SelectedCompositeExecution b F G E → SelectedCompositeExecution b F' G' E' →
        ContextEquiv κ a c E E') ∧
    (∀ R, RespectedInsideEquivC κ R → ∀ a b F F', R a b F F' → ContextEquiv κ a b F F') ∧
    (∀ a b A B F F', κ a = some A → κ b = some B → PerStarArrow κ a b F →
      PerStarArrow κ a b F' → SameHitting κ a b F F' → ContextEquiv κ a b F F') ∧
    (HMGU → ∀ u a b A B F F', κ u = some .one → κ a = some A → κ b = some B →
      PerStarArrow κ a b F → PerStarArrow κ a b F' →
        (ContextEquiv κ a b F F' ↔ SameHitting κ a b F F')) := by
  refine ⟨fun a b F F' h => h.1, fun a b A B F ha hb hF => contextEquiv_refl ha hb hF,
    fun a b F F' h => contextEquiv_symm h,
    fun hMGU a b A B F F' F'' ha hb hF' h₁ h₂ => contextEquiv_trans hMGU ha hb hF' h₁ h₂,
    fun hMGU => ⟨fun a b F F' h => h.2.2.2.2.1, ?_, ?_⟩,
    fun hMGU a b c A B C F F' G G' E E' ha hb hc hF hF' hG hG' hFF hGG hE hE' =>
      contextEquiv_selected hMGU ha hb hc hF hF' hG hG' hFF hGG hE hE',
    fun R hR a b F F' h => contextEquiv_of_respected hR.1 hR.2.1 hR.2.2 h,
    fun a b A B F F' ha hb hF hF' h => contextSoundnessHitting_holds κ a b A B ha hb F F' hF hF' h,
    fun hMGU u a b A B F F' hu ha hb hF hF' => contextEquiv_iff_sameHitting hMGU hu ha hb hF hF'⟩
  · rintro x a b X p F F' E E' hx hp ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hce⟩ hE hE'
    exact ⟨⟨X, hx⟩, ⟨B, hb⟩, (keyedJoin_of_selected hx ha hb hp hF hE).1,
      (keyedJoin_of_selected hx ha hb hp hF' hE').1,
      contextEquiv_selected_left hMGU hx ha hb hp hF hF' hce hE hE'⟩
  · rintro a b c C g F F' E E' hc hg ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hce⟩ hE hE'
    exact ⟨⟨A, ha⟩, ⟨C, hc⟩, (keyedJoin_of_selected ha hb hc hF hg hE).1,
      (keyedJoin_of_selected ha hb hc hF' hg hE').1,
      contextEquiv_selected_right hMGU ha hb hc hF hF' hg hce hE hE'⟩

end Greatest

/-! ## Associativity up to context equivalence -/

section Associativity

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {X A B C : CaseSort genSignature.Base} {p F h E E' E₁ E₂ : RawConstellation signature}

/-- **The two bracketings of three per-star arrows are context-equivalent** (generated; ledger
G1.comp, given S0.* and S1.wire; the review of #526, item 7: "expose associativity up to
ContextEquiv directly from pointCover_bracketings + contextEquiv_of_pointCover (no global HMGU for
supplied bracketings)"): for per-star arrows `p : X → A`, `F : A → B` and `h : B → C` between
generated types, with or without stars, and any supplied selected executions `E₁` of `p` then `F`,
`E` of `E₁` then `h`, `E₂` of `F` then `h` and `E'` of `p` then `E₂`, the two composites `E` and
`E'` are context-equivalent and have the same capped hitting function. Both are per-star arrows
that cover each other (`pointCover_bracketings`), which gives the first
(`contextEquiv_of_pointCover`) and the second (`sameHitting_of_pointCover`). No `HMGU`: the four
executions are supplied; that they exist under `HMGU` is T8's second clause
(`contextBracketing_holds`). T8 is this theorem's first component, `≃_c`. The equality proved is
`ContextEquiv`: nothing is said of the two constellations themselves, and no associativity of raw
execution is claimed. -/
theorem contextEquiv_bracketings (hx : κ x = some X) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hp : PerStarArrow κ x a p) (hF : PerStarArrow κ a b F)
    (hh : PerStarArrow κ b c h) (hE₁ : SelectedCompositeExecution a p F E₁)
    (hE : SelectedCompositeExecution b E₁ h E) (hE₂ : SelectedCompositeExecution b F h E₂)
    (hE' : SelectedCompositeExecution a p E₂ E') :
    ContextEquiv κ x c E E' ∧ SameHitting κ x c E E' := by
  obtain ⟨c₁, c₂, hpE, hpE'⟩ := pointCover_bracketings hx ha hb hc hp hF hh hE₁ hE hE₂ hE'
  exact ⟨contextEquiv_of_pointCover hx hc hpE hpE' c₁ c₂, sameHitting_of_pointCover c₁ c₂⟩

end Associativity

/-! ## A star inside two others

The track's third fixture, `(R, R, T)` against `(R, R)` with `T` inside `R`, in general: a star
that cannot be reached without reaching two other stars is not observable. -/

section Masked

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **Having the same capped hitting function is symmetric** (support; ledger S0.sequent): both
clauses of `SameHitting` are equivalences. -/
theorem SameHitting.symm (h : SameHitting κ a b F F') : SameHitting κ a b F' F :=
  fun A B ha hb ΓP P ΓQ Q hP hQ =>
    ⟨(h A B ha hb ΓP P ΓQ Q hP hQ).1.symm, (h A B ha hb ΓP P ΓQ Q hP hQ).2.symm⟩

/-- **An arrow and the same arrow with a masked star cover each other** (support; ledger
S0.sequent): let `F'` be `F` with the star `t` also at an index `n` where `F` has none, and let
each pair that this star relates be related by two distinct stars of `F`, which may depend on the
pair. Then `F'` covers `F`, by the same indices, and `F` covers `F'` (`PointCover`): a pair of the
new star goes to one of its two stars of `F`, and to the other one when the second star of a pair
of stars is the first. No typing and no shape is asked, and no choice is used. T5's proof is the
case where the two stars are two copies of `t`. -/
theorem pointCover_of_maskedStar {t : RawStar signature} {n : Nat} (hn : F n = none)
    (hF' : ∀ m, F' m = if m = n then some t else F m)
    (hmask : ∀ x z, StarRelates κ a b F' n x z →
      ∃ k₁ k₂, k₁ ≠ k₂ ∧ StarRelates κ a b F k₁ x z ∧ StarRelates κ a b F k₂ x z) :
    PointCover κ a b F F' ∧ PointCover κ a b F' F := by
  have hFm : ∀ m, m ≠ n → F' m = F m := fun m hm => by
    rw [hF' m]
    exact ite_eq_right hm
  have hne : ∀ {m : Nat} {x z : Term signature}, StarRelates κ a b F m x z → m ≠ n :=
    fun {m x z} h e => by
      obtain ⟨s', hs', -⟩ := h
      rw [e, hn] at hs'
      cases hs'
  have img : ∀ {m : Nat} {x z : Term signature}, m ≠ n → StarRelates κ a b F' m x z →
      StarRelates κ a b F m x z := fun hm h => (starRelates_congr (hFm _ hm) _ _).mp h
  refine ⟨⟨fun m x z h => ⟨m, (starRelates_congr (hFm m (hne h)) x z).mpr h⟩,
      fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ⟨m₁, m₂, hmm,
        (starRelates_congr (hFm m₁ (hne g₁)) x₁ z₁).mpr g₁,
        (starRelates_congr (hFm m₂ (hne g₂)) x₂ z₂).mpr g₂⟩⟩,
    ⟨fun m x z h => ?_, fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ?_⟩⟩
  · by_cases hm : m = n
    · rw [hm] at h
      obtain ⟨k₁, -, -, h₁, -⟩ := hmask x z h
      exact ⟨k₁, h₁⟩
    · exact ⟨m, img hm h⟩
  · by_cases hm₁ : m₁ = n
    · have hm₂ : m₂ ≠ n := fun e => hmm (hm₁.trans e.symm)
      rw [hm₁] at g₁
      obtain ⟨k₁, k₂, hkk, h₁, h₂⟩ := hmask x₁ z₁ g₁
      by_cases hk : k₁ = m₂
      · exact ⟨k₂, m₂, fun e => hkk (hk.trans e.symm), h₂, img hm₂ g₂⟩
      · exact ⟨k₁, m₂, hk, h₁, img hm₂ g₂⟩
    · by_cases hm₂ : m₂ = n
      · rw [hm₂] at g₂
        obtain ⟨k₁, k₂, hkk, h₁, h₂⟩ := hmask x₂ z₂ g₂
        by_cases hk : k₁ = m₁
        · exact ⟨m₁, k₂, fun e => hkk (hk.trans e), img hm₁ g₁, h₂⟩
        · exact ⟨m₁, k₁, fun e => hk e.symm, img hm₁ g₁, h₁⟩
      · exact ⟨m₁, m₂, hmm, img hm₁ g₁, img hm₂ g₂⟩

/-- **A masked star can be added or removed** (generated; ledger G1.comp, given S0.* and S1.wire;
the review of #526, item 8, in its pointwise form): let `F` and `F'` be per-star arrows `A → B`
between generated types, `F'` being `F` with one more star, at an index where `F` has none, each
of whose pairs two distinct stars of `F` relate. Then `F` and `F'` are context-equivalent, each
way round, and have the same capped hitting function: they cover each other
(`pointCover_of_maskedStar`, `contextEquiv_of_pointCover`, `sameHitting_of_pointCover`). The two
orientations are "added" and "removed". For every selected execution of each side; no `HMGU`.
The two arrows need not have the same guards (`SameGuards`), as the track's third fixture
shows. -/
theorem contextEquiv_of_maskedStar (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') {t : RawStar signature} {n : Nat}
    (hn : F n = none) (hFF' : ∀ m, F' m = if m = n then some t else F m)
    (hmask : ∀ x z, StarRelates κ a b F' n x z →
      ∃ k₁ k₂, k₁ ≠ k₂ ∧ StarRelates κ a b F k₁ x z ∧ StarRelates κ a b F k₂ x z) :
    ContextEquiv κ a b F F' ∧ ContextEquiv κ a b F' F ∧ SameHitting κ a b F F' := by
  obtain ⟨c₁, c₂⟩ := pointCover_of_maskedStar hn hFF' hmask
  exact ⟨contextEquiv_of_pointCover ha hb hF hF' c₁ c₂,
    contextEquiv_of_pointCover ha hb hF' hF c₂ c₁, sameHitting_of_pointCover c₁ c₂⟩

/-- **The masked-branch lemma** (generated; ledger G1.comp, given S0.* and S1.wire; the review of
#526, item 8: "Add a general masked-branch lemma (T relation contained in two distinct existing
stars)"): let `F` and `F'` be per-star arrows `A → B` between generated types, `F'` being `F`
with one more star `T`, at an index where `F` has none, whose relation lies inside the relations
of two distinct stars `k₁` and `k₂` of `F`. Then `F` and `F'` are context-equivalent, each way
round, and have the same capped hitting function (`contextEquiv_of_maskedStar`, with the same two
stars for every pair). The track's third fixture is the instance `T = [+i(l), −o(⋆)]` inside two
generic stars (`calContainedBranch_masked`, in the calibration module), and T5 the instance where
`T` is a third copy of a star that occurs twice. For every selected execution of each side; no
`HMGU`. -/
theorem contextEquiv_of_maskedBranch (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') {t : RawStar signature}
    {n k₁ k₂ : Nat} (hn : F n = none) (hFF' : ∀ m, F' m = if m = n then some t else F m)
    (hkk : k₁ ≠ k₂)
    (hsub : ∀ x z, StarRelates κ a b F' n x z →
      StarRelates κ a b F k₁ x z ∧ StarRelates κ a b F k₂ x z) :
    ContextEquiv κ a b F F' ∧ ContextEquiv κ a b F' F ∧ SameHitting κ a b F F' :=
  contextEquiv_of_maskedStar ha hb hF hF' hn hFF' fun x z h =>
    ⟨k₁, k₂, hkk, (hsub x z h).1, (hsub x z h).2⟩

end Masked

/-! ## What the selection does

The two facts about the selected execution that the track uses, for per-star arrows, and what
they give when no two stars of the factors meet. -/

section Selection

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g E : RawConstellation signature}

/-- **The two clauses of the selected execution, for per-star arrows** (support; ledger S0.exec;
the review of #526, item 9: "driven by supplied H3c split condition and selected cut"; H3c.2, #58
record 7327471280): for per-star arrows `f` and `g`,
- with a star in each, the selected composites are the ordinary composites
  (`selectedConservativeNonempty_holds`);
- with no star in one, the one selected composite is the empty constellation
  (`selectedEmptyAbsorbs_holds`).

Both through `PlainArrowShape.of_perStarArrow`, with no sort asked and no `HMGU`. These two facts
are all that the track uses of the selection, in `keyedJoin_of_selected` and in its existence
lemmas; the second is where the selected execution differs from ordinary execution. -/
theorem selected_perStar_cases (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g) :
    (((∃ k, Occurs f k) ∧ ∃ j, Occurs g j) →
      ∀ E, SelectedCompositeExecution b f g E ↔ CompositeExecution b f g E) ∧
    (((∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j) →
      ∀ E, SelectedCompositeExecution b f g E ↔ E = emptyConstellation signature) :=
  ⟨fun ⟨hfne, hgne⟩ => (selectedConservativeNonempty_holds b f g
      (PlainArrowShape.of_perStarArrow hf) (PlainArrowShape.of_perStarArrow hg) hfne hgne).2,
    fun hemp => (selectedEmptyAbsorbs_holds b f g (PlainArrowShape.of_perStarArrow hf)
      (PlainArrowShape.of_perStarArrow hg) hemp).2⟩

/-- **A selected composite has no star iff no two stars of its factors meet** (support; ledger
S0.exec; the review of #526, item 3: "nonempty incompatible factors are allowed to have no output
occurrence"): for per-star arrows `f : A → B` and `g : B → C` between generated types and a
selected composite `E`, `E` is the empty constellation iff no star of `f` relates a value to one
that a star of `g` relates on. By the keyed join (`keyedJoin_of_selected`): a meeting pair of
stars keys a star of `E`, and a star of `E` relates some pair
(`exists_starRelates_of_occurs`), through a meeting pair. An empty factor is one way to have no
meeting pair, and not the only one. -/
theorem selected_eq_empty_iff (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hE : SelectedCompositeExecution b f g E) :
    E = emptyConstellation signature ↔
      ∀ k j x y z, StarRelates κ a b f k x y → ¬ StarRelates κ b c g j y z := by
  obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected ha hb hc hf hg hE
  constructor
  · intro hE0 k j x y z hxy hyz
    obtain ⟨o, ho, -⟩ := honto k j x y z hxy hyz
    rw [hE0] at ho
    exact not_occurs_empty signature o ho
  · intro hno
    refine eq_emptyConstellation_of_forall_not_occurs fun o ho => ?_
    obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hEp ho
    obtain ⟨y, hxy, hyz⟩ := (hrel o ho x z).mp hr
    exact hno _ _ x y z hxy hyz

end Selection

/-! ## Anti-unifiers up to their instances -/

section AntiUnifiers

/-- **Two anti-unifiers of the same two values have the same instances** (support; ledger
S0.pres; the review of #526, item 2: "avoid claiming a unique syntactic normal form or a general
syntactic MGU"): if `ℓ` under `Γ` and `ℓ'` under `Γ'` are both anti-unifiers of `u` and `v` at
`τ`, a closed value is an instance of one iff it is an instance of the other: each is a typed
pattern that contains both values, and each lies inside every such pattern. So an anti-unifier is
determined up to its instance set, which is all that `IsAntiUnifier` reads. Nothing is said of the
two terms: they may differ in their variables' names and in their contexts, and no normal form is
chosen. -/
theorem IsAntiUnifier.instanceSet_iff {τ : CaseSort genSignature.Base} {u v : Term signature}
    {Γ Γ' : SortCtx genSignature} {ℓ ℓ' : Term signature} (h : IsAntiUnifier τ u v Γ ℓ)
    (h' : IsAntiUnifier τ u v Γ' ℓ') (w : Term signature) :
    InstanceSet genSignature Γ ℓ w ↔ InstanceSet genSignature Γ' ℓ' w :=
  ⟨h.2.2.2 Γ' ℓ' h'.1 h'.2.1 h'.2.2.1 w, h'.2.2.2 Γ ℓ h.1 h.2.1 h.2.2.1 w⟩

end AntiUnifiers

/-! ## Tables of typed rows

`groundSplit dom u` gives each guard one output, `u` being a function of the guard. H3c's
`rowTable` takes a list of rows, so two rows may share a guard; with rows that are typed patterns
it is a per-star arrow, as a split of typed patterns is (`perStarArrow_groundSplit`). -/

section Tables

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {rows : List (Term signature × Term signature)}

/-- **A table of typed rows is a per-star arrow** (support; ledger S0.sequent): H3c's `rowTable`,
the star `[+i(c), −o(d)]` for each row `(c, d)`, with each row's guard in `T_A` and its output in
`T_B` under a sort context of its own. The guards need not be closed, distinct or disjoint, and
two rows may have one guard. `perStarArrow_groundSplit` is the case of one output for each guard. -/
theorem perStarArrow_rowTable (ha : κ a = some A) (hb : κ b = some B)
    (h : ∀ r ∈ rows, ∃ Γ : SortCtx genSignature, InT genSignature Γ A r.1 ∧
      InT genSignature Γ B r.2) : PerStarArrow κ a b (rowTable rows) where
  support := ⟨rows.length, fun _ hk => occurs_rowTable.mp hk⟩
  typed k s hs := by
    rw [rowTable_apply] at hs
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨Γ, hπ, ht⟩ := h r (List.mem_of_getElem? hr)
    exact ⟨Γ, rayTyped_patternStar ha hb hπ ht⟩
  shape := (plainArrowShape_rowTable fun r hr =>
    let ⟨_, hπ, ht⟩ := h r hr
    ⟨hπ.plainTerm, ht.plainTerm⟩).shape

/-- **The relation of a star of a table of typed rows** (support; ledger S0.sequent): the star at
`k`, of the row `r = rows[k]`, typed under `Γ`, relates `x` to `z` exactly when a closed sorted
substitution for `Γ` sends the row's guard to `x` and its output to `z`
(`starRelates_iff_of_typed`). The table is taken to be a per-star arrow, for its shape. -/
theorem starRelates_rowTable_iff (ha : κ a = some A) (hb : κ b = some B)
    (hT : PerStarArrow κ a b (rowTable rows)) {k : Nat} {r : Term signature × Term signature}
    (hr : rows[k]? = some r) {Γ : SortCtx genSignature} (hπ : InT genSignature Γ A r.1)
    (ht : InT genSignature Γ B r.2) (x z : Term signature) :
    StarRelates κ a b (rowTable rows) k x z ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ r.1 = x ∧ Term.subst σ r.2 = z :=
  starRelates_iff_of_typed ha hb hT.shape
    (by rw [rowTable_apply, hr]; rfl)
    (rayRef_rowTable.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩) (rayRef_rowTable.mpr ⟨r, hr, .inr ⟨rfl, rfl⟩⟩)
    (rayTyped_patternStar ha hb hπ ht) x z

/-- **The star of a row of closed values relates that pair alone** (support; ledger S0.sequent):
for a row `(c, d)` of a value of `A` and a value of `B`, the star at its index relates `x` to `z`
iff `x = c` and `z = d` (`starRelates_rowTable_iff` under the empty context, closed terms being
fixed by every substitution). -/
theorem starRelates_rowTable_value_iff (ha : κ a = some A) (hb : κ b = some B)
    (hT : PerStarArrow κ a b (rowTable rows)) {k : Nat} {r : Term signature × Term signature}
    (hr : rows[k]? = some r) (hc : IsValue genSignature A r.1) (hd : IsValue genSignature B r.2)
    (x z : Term signature) :
    StarRelates κ a b (rowTable rows) k x z ↔ x = r.1 ∧ z = r.2 := by
  rw [starRelates_rowTable_iff ha hb hT hr (isValue_iff_inT_none.mp hc)
    (isValue_iff_inT_none.mp hd)]
  constructor
  · rintro ⟨σ, -, rfl, rfl⟩
    exact ⟨LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) σ,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) σ⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun y => .var y, (fun _ _ h => by cases h),
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) _,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) _⟩

end Tables

end TranscendentalSyntax.MLL.CaseTyped
