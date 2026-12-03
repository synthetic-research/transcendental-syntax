import Experiments.CaseTyped.CutDischarge
import Experiments.CaseTyped.AnchoredProbes

/-!
# R_c⁺: the contextual congruence of per-star arrows under the pole, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module opens a track of the C3 programme and is its
statement-first specification, as Gate 0 (#474), D-5 (#493), P3 (#506) and the negative-guard
calibration (#513) were specified: the definitions, and every target and fixture as a
`def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.ContextualCongruenceProofs`, the fixtures' in
`CaseTyped.ContextualCongruenceCalibration`; each docstring says whether its statement is proved.

**The question.** Three facts of the library set it up.
- *The pole is a threshold.* `P_sh` asks the pair to be in the universe, whose `H3_c` asks the
  member's splits to be well-shaped. So a constellation with two unifiable guards fails every test
  (`not_psh_of_not_splitsWellShaped`), and any two such are `≃_c`
  (`equivC_of_not_splitsWellShaped`).
- *On R_c-shaped arrows, `≃_c` is equality of relations* (D1-b, `equivC_iff_arrowRel`).
- *Composition keeps the branches.* For per-star arrows with a star each, every composite is a
  per-star arrow, its occurrences are exactly the solvable pairs of stars, and each occurrence's
  relation is the join of its pair's relations (`composite_perStarArrows`, with
  `solvablePair_iff_intermediateValue`).

Together they explain HD3e's failure (`calCollapse_not_equivC`): two case-defined arrows with one
relation, `≃_c`, whose composites after one non-functional member are a member and a non-member.
The two differ in their guards: one covers `{l, r}` with a single branch, the other with two. The
track asks: **what is the coarsest equivalence, finer than `≃_c`, that composition by execution
respects?** This module states the candidate answers and proves none itself; all of them are
proved, in the two modules named above.

**What it defines.**
- *The domain*: the generated types (`genSignature`) and the per-star arrows `F : A → B` of #503
  (`PerStarArrow κ a b F`), with or without a star. The sub-domains `RcShaped` and `CaseArrow` are
  named where a statement needs them. `oneStarArrow π t` is the arrow `[+i(π), −o(t)]`, the shape of
  the separating contexts.
- *Composition* is the selected execution of #504 and #512 (`SelectedCompositeExecution`): with a
  star in both factors it is ordinary execution (`selectedConservativeNonempty_holds`, for per-star
  arrows through `PlainArrowShape.of_perStarArrow`), and with an empty factor it is the empty
  constellation (`selectedEmptyAbsorbs_holds`).
- *The observation* is the pole alone: `EquivC` at the composite's location. No class count and no
  anchored probe enters a definition.
- *The context equivalences*: `LeftContextEquiv` (every per-star `p` into `A`), `RightContextEquiv`
  (every per-star `h` out of `B`), `TwoSidedContextEquiv` (`p` first, then `h`), and `ContextEquiv`,
  `≃_c` with all three. Each compares **every** selected composite of one side with **every**
  selected composite of the other.
- *The invariants*: `SameRel` (the same `ArrowRel`), `SameGuards` (every star of one has a star of
  the other that admits exactly the same closed inputs, and conversely) and `SameHitting` (for every
  window of two typed patterns, the stars with a pair inside it are none for both, one for both, or
  several for both: `WindowHit`, `WindowHitTwice`, over `StarHitsWindow` and `StarRelates`, a star's
  relation kept with its index).
- *Anti-unifiers* (`IsAntiUnifier`): a typed pattern whose instance set contains two values and
  lies inside the instance set of every typed pattern that contains both.

**What it states.** Existence is stated apart from every statement about composites.
- `contextCompositesExist`: selected composites of per-star arrows exist, under `HMGU` where both
  factors have a star and with none where a factor is empty; each is a per-star arrow whose relation
  is the composite of the relations.
- T1, `sortedAntiUnification`: two closed values of a generated sort have an anti-unifier, each of
  whose variables stands for one disagreement pair at one sort.
- T2, `contextSoundnessShaped`: on R_c-shaped arrows, `SameRel` and `SameGuards` give the three
  context equivalences.
- T3, `guardSeparation`: R_c-shaped arrows with `SameRel` and not `SameGuards` are separated by a
  one-star arrow `1 → A` whose output is the anti-unifier of two inputs that one of them covers
  with one star and the other with two (`GuardSeparatedAt`): a member against a constellation that
  fails every test.
- T4, `contextCharacterisationShaped`: on R_c-shaped arrows with a star, `ContextEquiv` iff
  `SameRel ∧ SameGuards`; the direction that needs the separating composites to exist takes `HMGU`.
- T5, `contextRepeatedStar`: a per-star arrow in which a star occurs twice is context-equivalent to
  itself with a third copy of that star.
- T6, `contextSoundnessHitting`: on all per-star arrows, `SameHitting` gives `ContextEquiv`.
- T7, `hittingSeparation`: not `SameHitting` gives a separating context of one star on each side.
- T8, `contextBracketing`: the two-sided composites by either bracketing are `≃_c`, for every
  execution of each. It is a target, not built into `TwoSidedContextEquiv`.
- *The fixtures*, in `Fixtures`: `fixtureCollapseGuards` (HD3e's two collapses: `SameRel`, not
  `SameGuards`, and T3's separation read off), `fixtureRepeatedGeneric` (at `2 → 1`, the generic
  star twice against three times) and `fixtureContainedBranch` (at `2 → 1`, `(R, R, T)` against
  `(R, R)`, `T` the star at `l` inside the generic `R`).

**Source contract.**
- The track's brief (porter C1, wave 6 of #58's C3 programme), which fixes the question, the
  definitions' wording and the targets T1–T8 with their fixtures.
- The three facts, in the library: `CaseTyped.AnchoredProbes` (`not_psh_of_not_splitsWellShaped`,
  `equivC_of_not_splitsWellShaped`; HD4a, #58 record 7327782545, l. 7), `CaseTyped.ArrowRelations`
  (`equivC_iff_arrowRel`; DT report §1.5, D1-b) and `CaseTyped.Composition`
  (`composite_perStarArrows`, `solvablePair_iff_intermediateValue`; HD4e, record 7327782545, and
  the review of #503).
- The failure: HD3e, #58 record 7327598315, ll. 37–39 ("compare two representatives of the SAME
  functional collapse g:2→1: g_gen=[+i(w),−o(⋆)] with generic w:2, versus g_split with distinct
  closed guards a,b … the residual has duplicate closed input guards and is not RcShaped"), checked
  as `calCollapse_not_equivC` in `CaseTyped.ProvenanceCalibration` (#515); and the review of #515,
  item 4: "Keep this negative result visible when choosing the next semantic interface".
- The selected execution: #58 record 7327471280 (H3c.2), `CaseTyped.CutDischarge`
  (`SelectedCompositeExecution`, `selectedConservativeNonempty_holds`,
  `selectedEmptyAbsorbs_holds`, `PlainArrowShape.of_perStarArrow`).
- An abstract model, enumerated by the brief's author, predicts the four conjectures (the relation
  with the guards on R_c-shaped arrows; the capped hitting function on all per-star arrows; that
  exact multiplicity and a branch inside two others are not observable). It is a reading of the
  three facts, not Lean, and it is cited nowhere as evidence.

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`, proved in the module that its docstring
  names.
- An identity type, a higher structure, a category or anything about univalence: this
  characterises a contextual equivalence of raw per-star arrows under one observation. It defines
  no quotient, and composition stays a relation between constellations.
- A new pole or a stronger observation. `P_sh`, `≃_c`, Gate 0, the targets of `CaseTyped.Targets`,
  `SelectedCompositeExecution` and every existing statement are unchanged. Class counts and
  anchored probes are finer observations and enter no definition here.
- That context equivalence is itself kept by composition: no statement here says so. The proofs
  module proves it beyond these targets, under `HMGU` (`contextEquiv_selected_left`,
  `contextEquiv_selected_right`).
- Anything at other sort signatures, at R00 sites, or for constellations that are not per-star
  arrows.

**Choices made here,** where the brief leaves something open.
- *Contexts range over the atoms of one assignment `κ`*: a context `p : X → A` is a per-star arrow
  `PerStarArrow κ x a p` with `κ x = some X`. So a statement that needs a context from `1` asks for
  an atom of sort `1` (T3, T7), and T4's separating context starts from `A` itself.
- *The two-sided form brackets to the left*, `(p ; F) ; h`; the other bracketing is T8's.
- *`SameGuards`* compares the stars that occur, by `AdmitsInput`, HD4b's admission under a context
  typing the whole star.
- *`SameHitting`* is stated without a count: "some star hits the window" (`WindowHit`) and "two
  distinct stars hit it" (`WindowHitTwice`) agree on both sides, which is "none for both, one for
  both, or several for both". A star hits a window when it relates (`StarRelates`) an instance of
  the first pattern to an instance of the second. Windows are products of two typed patterns, each
  with its own sort context; correlated windows are not used.
- *T1's explicit clause*: beside minimality, the statement gives the two closed sorted
  substitutions that send the pattern to the two values, and says that no sorted variable is sent
  to one value by both and that two variables of one sort sent to the same pair are one.
- *T3's context* is `oneStarArrow ⋆ ℓ`, with `ℓ` any anti-unifier that T1 gives; the statement
  names the two inputs and which arrow covers them with one star.
- *T4* is stated as two implications, so that `HMGU` is a hypothesis of one direction only.
  R_c-shapedness at the arrows' placement already gives a star (`exists_occurs_of_rcShaped`); the
  hypothesis is kept explicit, as D1-b keeps it.
- *T5* gives `ContextEquiv`, the two-sided form included, beyond the brief's list.
- *T6* gives `ContextEquiv`, so `≃_c` too.
- *"With a third copy"* (T5): the same star at an index where the arrow has none.
- *The fixtures* are spelled out on `groundSplit`, since no statement module imports a calibration
  module: `groundSplit [X] fun _ => ⋆` is `calCollapseGeneric` and
  `groundSplit (genValues 2) fun _ => ⋆` is `calCollapseSplit`, by definition
  (`CaseTyped.ContextualCongruenceCalibration` checks both by `rfl`).

**Choice.** `SelectedCompositeExecution` depends on `Classical.choice` in the library, so every
definition and statement here that mentions a selected composite does: the four context
equivalences, `GuardSeparatedAt`, every statement but T1, and the three fixtures. `oneStarArrow`,
`StarRelates`, `SameRel`, `SameGuards`, `StarHitsWindow`, `WindowHit`, `WindowHitTwice`,
`SameHitting`, `IsAntiUnifier` and `sortedAntiUnification` depend on `propext` and `Quot.sound`
at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: the definitions (S0.sequent,
S0.interface, S0.pres). Generated here, each stated here and proved in
`CaseTyped.ContextualCongruenceProofs`, none a target row, since in the base scope target rows
stand only in `CaseTyped.Targets`: `sortedAntiUnification` (G1.rel, given S0.*);
`contextCompositesExist`, `guardSeparation`, `contextCharacterisationShaped`, `hittingSeparation`
and `contextBracketing` (G1.comp, given S0.*, S1.wire and L.hMGU for their existence clauses);
`contextSoundnessShaped`, `contextRepeatedStar` and `contextSoundnessHitting` (G1.comp, given S0.*
and S1.wire). Calibration: the three fixtures (G1.comp; `fixtureCollapseGuards` with L.hMGU).

**Imports.** `CaseTyped.CutDischarge`, for the selected execution; through it
`CaseTyped.Composition`, `CaseTyped.Realisation` (`groundSplit`), `CaseTyped.ArrowPlacement`
(`PerStarArrow`), `CaseTyped.Behaviours` (`EquivC`, `arrowLocation`, `arrowSequent`),
`CaseTyped.Shadows` (`PSh`), `CaseTyped.Constellations` (`RcShaped`, `ArrowRel`) and
`CaseTyped.Execution` (`HMGU`). `CaseTyped.AnchoredProbes`, for `AdmitsInput`; through it
`CaseTyped.JointRelations` (`StarJointRel`, `pairValues`). No proof or calibration module of this
track.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The domain, composition and the context equivalences -/

section Contexts

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **The one-star arrow `[+i(π), −o(t)]`** (support; ledger S0.sequent): the guard `π` at the
arrows' input and the payload `t` at their output, DT's split of the one guard `π`
(`groundSplit`), as `calConstInl`, `calFreshOutput` and `calCollapseGeneric` are written. The
separating contexts of T3 and T7 are `oneStarArrow ⋆ ℓ` and `oneStarArrow Q ⋆`. -/
def oneStarArrow (π t : Term signature) : RawConstellation signature :=
  groundSplit [π] fun _ => t

/-- **`F` and `F'` are equivalent in every left context** (support; ledger S0.interface; the
track's brief: "for every per-star p into A, every selected composite of p then F is ≃_c to every
selected composite of p then F′"): for every per-star arrow `p : X → A`, with or without a star,
every selected composite of `p` then `F` is `≃_c`, at `⊢ X^⊥, B`, to every selected composite of
`p` then `F'`. It quantifies over every selected execution of each side; existence is
`contextCompositesExist`. -/
def LeftContextEquiv (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  ∀ (x : Nat) (X : CaseSort genSignature.Base), κ x = some X →
    ∀ p, PerStarArrow κ x a p →
      ∀ E E', SelectedCompositeExecution a p F E → SelectedCompositeExecution a p F' E' →
        EquivC (arrowLocation κ x b) E E'

/-- **`F` and `F'` are equivalent in every right context** (support; ledger S0.interface; the
track's brief: "the same for every per-star h out of B"): for every per-star arrow `h : B → C`,
with or without a star, every selected composite of `F` then `h` is `≃_c`, at `⊢ A^⊥, C`, to every
selected composite of `F'` then `h`. -/
def RightContextEquiv (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  ∀ (c : Nat) (C : CaseSort genSignature.Base), κ c = some C →
    ∀ h, PerStarArrow κ b c h →
      ∀ E E', SelectedCompositeExecution b F h E → SelectedCompositeExecution b F' h E' →
        EquivC (arrowLocation κ a c) E E'

/-- **`F` and `F'` are equivalent in every two-sided context** (support; ledger S0.interface; the
track's brief: "the two-sided form, with p first and then h"): for every per-star `p : X → A` and
`h : B → C`, every selected composite of (a selected composite of `p` then `F`) then `h` is `≃_c`,
at `⊢ X^⊥, C`, to every selected composite of (a selected composite of `p` then `F'`) then `h`.
The bracketing is to the left; that the other bracketing gives `≃_c` composites is the target
`contextBracketing`, not part of this definition. -/
def TwoSidedContextEquiv (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  ∀ (x c : Nat) (X C : CaseSort genSignature.Base), κ x = some X → κ c = some C →
    ∀ p h, PerStarArrow κ x a p → PerStarArrow κ b c h →
      ∀ E₁ E₁' E E', SelectedCompositeExecution a p F E₁ →
        SelectedCompositeExecution a p F' E₁' → SelectedCompositeExecution b E₁ h E →
        SelectedCompositeExecution b E₁' h E' → EquivC (arrowLocation κ x c) E E'

/-- **`F` and `F'` are context-equivalent** (support; ledger S0.interface; the track's brief:
"ContextEquiv F F′: ≃_c, and all three"): `≃_c` at `⊢ A^⊥, B`, and equivalent in every left, right
and two-sided context. The observation is `≃_c` alone, at the composite's location. It is a
relation between raw per-star arrows; no quotient is taken. -/
def ContextEquiv (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  EquivC (arrowLocation κ a b) F F' ∧ LeftContextEquiv κ a b F F' ∧
    RightContextEquiv κ a b F F' ∧ TwoSidedContextEquiv κ a b F F'

/-! ## The invariants -/

/-- **The same relation** (support; ledger S0.sequent; the track's brief: "SameRel: the same
ArrowRel"): `R_F = R_{F'}` as relations between closed values. On R_c-shaped arrows with a star it
is `≃_c` (D1-b, `equivC_iff_arrowRel`). -/
def SameRel (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F x y ↔
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F' x y

/-- **The same guards** (support; ledger S0.sequent; the track's brief: "every star of one has a
star of the other that admits exactly the same closed inputs (AdmitsInput), and conversely"): each
star of `F` has a star of `F'` such that the two admit the same inputs, and each star of `F'` has
such a star of `F`. Admission is HD4b's `AdmitsInput`: an input is a closed instance of the star's
guard under a sort context typing the whole star. -/
def SameGuards (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  (∀ k, Occurs F k → ∃ k', Occurs F' k' ∧ ∀ x,
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k') ∧
    ∀ k', Occurs F' k' → ∃ k, Occurs F k ∧ ∀ x,
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k'

/-- **Star `k` of `F` relates `x` to `z`** (support; ledger S0.sequent): `F` has a star at `k`
whose relation (`StarJointRel`, at the arrows' two sites) holds of the pair. `R_F` is the union of
its stars' relations (`jointRel_singleton_iff`); here the star is kept, by its index. -/
def StarRelates (a b : Nat) (F : RawConstellation signature) (k : Nat) (x z : Term signature) :
    Prop :=
  ∃ s, F k = some s ∧
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues x z)

/-- **Star `k` of `F` has a pair inside the window of `P` and `Q`** (support; ledger S0.sequent;
the track's brief: "the number of stars with a pair inside the window"): the star relates
(`StarRelates`) a closed instance of the pattern `P`, under its context `ΓP`, to a closed instance
of the pattern `Q`, under `ΓQ`. The window is the product of the two instance sets. -/
def StarHitsWindow (a b : Nat) (F : RawConstellation signature) (ΓP : SortCtx genSignature)
    (P : Term signature) (ΓQ : SortCtx genSignature) (Q : Term signature) (k : Nat) : Prop :=
  ∃ x z, InstanceSet genSignature ΓP P x ∧ InstanceSet genSignature ΓQ Q z ∧
    StarRelates κ a b F k x z

/-- **Some star of `F` has a pair inside the window** (support; ledger S0.sequent): the hitting
number is not zero. -/
def WindowHit (a b : Nat) (F : RawConstellation signature) (ΓP : SortCtx genSignature)
    (P : Term signature) (ΓQ : SortCtx genSignature) (Q : Term signature) : Prop :=
  ∃ k, StarHitsWindow κ a b F ΓP P ΓQ Q k

/-- **Two distinct stars of `F` have a pair inside the window** (support; ledger S0.sequent): the
hitting number is more than one. Distinct stars are distinct indices: two equal stars count
twice. -/
def WindowHitTwice (a b : Nat) (F : RawConstellation signature) (ΓP : SortCtx genSignature)
    (P : Term signature) (ΓQ : SortCtx genSignature) (Q : Term signature) : Prop :=
  ∃ k k', k ≠ k' ∧ StarHitsWindow κ a b F ΓP P ΓQ Q k ∧ StarHitsWindow κ a b F ΓP P ΓQ Q k'

/-- **The same capped hitting function** (support; ledger S0.sequent; the track's brief: "for every
pair of typed patterns, one at A and one at B, the number of stars with a pair inside the window is
zero for both, one for both, or more than one for both"): for every typed pattern `P` of `T_A` and
`Q` of `T_B`, each under its own sort context, `F` has a star hitting the window iff `F'` has one,
and `F` has two distinct stars hitting it iff `F'` has two. No count is taken: none is "no
`WindowHit`", one is "`WindowHit` and no `WindowHitTwice`", several is `WindowHitTwice`. -/
def SameHitting (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  ∀ (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ (ΓP : SortCtx genSignature) (P : Term signature) (ΓQ : SortCtx genSignature)
      (Q : Term signature), InT genSignature ΓP A P → InT genSignature ΓQ B Q →
        (WindowHit κ a b F ΓP P ΓQ Q ↔ WindowHit κ a b F' ΓP P ΓQ Q) ∧
          (WindowHitTwice κ a b F ΓP P ΓQ Q ↔ WindowHitTwice κ a b F' ΓP P ΓQ Q)

end Contexts

/-! ## Anti-unifiers -/

/-- **`ℓ`, under `Γ`, is an anti-unifier of the values `u` and `v` at the sort `τ`** (support;
ledger S0.pres; the track's brief, T1: "a typed pattern ℓ whose instance set contains both and lies
inside the instance set of every typed pattern that contains both"): `ℓ` is a term of `T_τ` under
`Γ`, both values are closed instances of it, and every closed instance of it is an instance of
every typed pattern of `T_τ`, under any sort context, that has both values as instances. Patterns
with repeated variables are among those it is compared with. -/
def IsAntiUnifier (τ : CaseSort genSignature.Base) (u v : Term signature)
    (Γ : SortCtx genSignature) (ℓ : Term signature) : Prop :=
  InT genSignature Γ τ ℓ ∧ InstanceSet genSignature Γ ℓ u ∧ InstanceSet genSignature Γ ℓ v ∧
    ∀ (Δ : SortCtx genSignature) (t : Term signature), InT genSignature Δ τ t →
      InstanceSet genSignature Δ t u → InstanceSet genSignature Δ t v →
        ∀ w, InstanceSet genSignature Γ ℓ w → InstanceSet genSignature Δ t w

/-! ## Existence, stated apart -/

/-- **Selected composites of per-star arrows exist, and are per-star arrows** (generated, proved in
`CaseTyped.ContextualCongruenceProofs`: `contextCompositesExist_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the track's brief: "Existence is stated apart, under HMGU where both factors
have a star, and with none where a factor is empty"): for per-star arrows `f : A → B` and
`g : B → C` between generated types,
- with a star in each and principal unifiers (`HMGU`), a selected composite exists;
- with no star in one of them, a selected composite exists, with no `HMGU`;
- every selected composite is a per-star arrow `A → C`, whose relation is `R_g ∘ R_f`.

So the context equivalences, which quantify over every selected composite, do not hold by vacuity
under `HMGU`, and the two-sided form composes within the domain. -/
def contextCompositesExist : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, PerStarArrow κ a b f → PerStarArrow κ b c g →
      (((∃ k, Occurs f k) ∧ ∃ j, Occurs g j) → HMGU →
        ∃ E, SelectedCompositeExecution b f g E) ∧
      (((∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j) → ∃ E, SelectedCompositeExecution b f g E) ∧
      ∀ E, SelectedCompositeExecution b f g E → PerStarArrow κ a c E ∧
        ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
            ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z

/-! ## The targets, stated -/

/-- **T1. Sorted anti-unification** (generated, proved in `CaseTyped.ContextualCongruenceProofs`:
`sortedAntiUnification_holds`; ledger G1.rel, given S0.*; the track's brief, T1: "Two closed values
of a generated sort have a typed pattern ℓ whose instance set contains both and lies inside the
instance set of every typed pattern that contains both. Repeated variables and sorts are handled
explicitly: a variable of ℓ stands for one disagreement pair at one sort"): two closed values `u`
and `v` of a generated sort `τ` have an anti-unifier `ℓ` under a context `Γ` (`IsAntiUnifier`), with
two closed sorted substitutions `θ` and `θ'` that send `ℓ` to `u` and to `v`, such that
- every sorted variable stands for a disagreement: `θ` and `θ'` differ at it;
- two variables of one sort that stand for the same pair of values are one variable.

So a pair of values that disagree at two positions of one sort gets one variable, repeated, and
the same pair at two sorts gets two variables: a sort context gives a variable one sort. No
`HMGU`: the pattern is built by recursion on the sort. -/
def sortedAntiUnification : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (u v : Term signature), IsValue genSignature τ u →
    IsValue genSignature τ v →
    ∃ (Γ : SortCtx genSignature) (ℓ : Term signature), IsAntiUnifier τ u v Γ ℓ ∧
      ∃ θ θ' : Nat → Term signature, ClosedSorted genSignature Γ θ ∧
        ClosedSorted genSignature Γ θ' ∧ Term.subst θ ℓ = u ∧ Term.subst θ' ℓ = v ∧
        (∀ n s, Γ n = some s → θ n ≠ θ' n) ∧
        ∀ n m s, Γ n = some s → Γ m = some s → θ n = θ m → θ' n = θ' m → n = m

/-- **T2. Soundness on R_c-shaped arrows** (generated, proved in
`CaseTyped.ContextualCongruenceProofs`: `contextSoundnessShaped_holds`; ledger G1.comp, given S0.*
and S1.wire; the track's brief, T2: "SameRel and SameGuards give LeftContextEquiv, RightContextEquiv
and the two-sided form"): two R_c-shaped arrows `A → B` between generated types with the same
relation and the same guards are equivalent in every left, right and two-sided context. With D1-b
(`equivC_iff_arrowRel`), which gives `≃_c` from `SameRel`, they are context-equivalent
(`contextCharacterisationShaped`). For every selected execution of each side; no `HMGU`. -/
def contextSoundnessShaped : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', RcShaped κ (arrowPlacement a b) F → RcShaped κ (arrowPlacement a b) F' →
      SameRel κ a b F F' → SameGuards κ a b F F' →
        LeftContextEquiv κ a b F F' ∧ RightContextEquiv κ a b F F' ∧
          TwoSidedContextEquiv κ a b F F'

/-- **`G` covers the inputs `x` and `x'` with one star, `G'` with two, and their anti-unifier
separates them** (support; ledger S0.sequent; the track's brief, T3: "a one-star per-star arrow
p : 1 → A, whose output is T1's pattern for two inputs that one of them covers with one star and
the other with two. Every selected composite of p with the first is a member of ⊢ 1^⊥, B; every
selected composite with the second fails every test"): one star of `G` admits both inputs; two
distinct stars of `G'` admit them, one each; and for some anti-unifier `ℓ` of the two inputs, the
one-star arrow `p = [+i(⋆), −o(ℓ)]` is a per-star arrow `1 → A`, at an atom `u` of sort `1`, with
- every selected composite of `p` then `G` a member of `⊢ 1^⊥, B`;
- every selected composite of `p` then `G'` failing every test, whatever the test;
- under `HMGU`, a selected composite of each.

A member is not `≃_c` to a constellation that fails every test (`arrowSequent_of_equivC`). -/
def GuardSeparatedAt (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat)
    (A : CaseSort genSignature.Base) (G G' : RawConstellation signature) (x x' : Term signature) :
    Prop :=
  (∃ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x' k) ∧
    (∃ k k', k ≠ k' ∧ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x' k') ∧
    ∃ (Γ : SortCtx genSignature) (ℓ : Term signature), IsAntiUnifier A x x' Γ ℓ ∧
      PerStarArrow κ u a (oneStarArrow unitTerm ℓ) ∧
      (∀ E, SelectedCompositeExecution a (oneStarArrow unitTerm ℓ) G E → arrowSequent κ u b E) ∧
      (∀ E', SelectedCompositeExecution a (oneStarArrow unitTerm ℓ) G' E' →
        ∀ T, ¬ PSh (arrowLocation κ u b) E' T) ∧
      (HMGU → (∃ E, SelectedCompositeExecution a (oneStarArrow unitTerm ℓ) G E) ∧
        ∃ E', SelectedCompositeExecution a (oneStarArrow unitTerm ℓ) G' E')

/-- **T3. Separation by guards** (generated, proved in `CaseTyped.ContextualCongruenceProofs`:
`guardSeparation_holds`; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the track's brief, T3): for
R_c-shaped arrows `F` and `F'` from `A` to `B`, generated types, with the same relation and not the
same guards, and an atom `u` of sort `1`, there are two closed inputs that one of the two arrows
covers with one star and the other with two, whose anti-unifier separates them (`GuardSeparatedAt`),
one way round or the other. The composites are compared for every selected execution; that they
exist is `GuardSeparatedAt`'s last clause, under `HMGU`. -/
def guardSeparation : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat)
    (A B : CaseSort genSignature.Base), κ u = some .one → κ a = some A → κ b = some B →
    ∀ F F', RcShaped κ (arrowPlacement a b) F → RcShaped κ (arrowPlacement a b) F' →
      SameRel κ a b F F' → ¬ SameGuards κ a b F F' →
        ∃ x x', IsValue genSignature A x ∧ IsValue genSignature A x' ∧
          (GuardSeparatedAt κ u a b A F F' x x' ∨ GuardSeparatedAt κ u a b A F' F x x')

/-- **T4. The characterisation on R_c-shaped arrows** (generated, proved in
`CaseTyped.ContextualCongruenceProofs`: `contextCharacterisationShaped_holds`; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; the track's brief, T4: "For R_c-shaped arrows with a star: ContextEquiv
iff SameRel ∧ SameGuards. Existence of the separating composites is under HMGU, stated apart"): for
R_c-shaped arrows `F` and `F'` from `A` to `B`, generated types, each with a star,
- if they have the same relation and the same guards, they are context-equivalent, with no `HMGU`;
- with principal unifiers (`HMGU`), if they are context-equivalent, they have the same relation
  and the same guards.

`HMGU` enters the second half only: it makes the separating composites exist, so that the left
context equivalence says something of them. The separating context starts from `A`, so no atom of
sort `1` is asked. -/
def contextCharacterisationShaped : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', RcShaped κ (arrowPlacement a b) F → RcShaped κ (arrowPlacement a b) F' →
      (∃ k, Occurs F k) → (∃ k, Occurs F' k) →
        (SameRel κ a b F F' ∧ SameGuards κ a b F F' → ContextEquiv κ a b F F') ∧
          (HMGU → ContextEquiv κ a b F F' → SameRel κ a b F F' ∧ SameGuards κ a b F F')

/-- **T5. The regression: a third copy of a repeated star** (generated, proved in
`CaseTyped.ContextualCongruenceProofs`: `contextRepeatedStar_holds`; ledger G1.comp, given S0.* and
S1.wire; the track's brief, T5: "If a star occurs at two indices of a per-star F, then F with a
third copy of it is ≃_c, left- and right-context-equivalent to F"): if the star `s` occurs at two
indices of a per-star arrow `F : A → B` between generated types, and `F'` is `F` with `s` also at an
index `n` where `F` has no star, then `F'` is a per-star arrow and `F` and `F'` are
context-equivalent, in two-sided contexts too. Exact multiplicity above two is not observable. No
`HMGU`. -/
def contextRepeatedStar : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ (F F' : RawConstellation signature) (s : RawStar signature) (k₁ k₂ n : Nat),
      PerStarArrow κ a b F → k₁ ≠ k₂ → F k₁ = some s → F k₂ = some s → F n = none →
      (∀ m, F' m = if m = n then some s else F m) →
        PerStarArrow κ a b F' ∧ ContextEquiv κ a b F F'

/-- **T6. Soundness of the hitting function** (generated, proved in
`CaseTyped.ContextualCongruenceProofs`: `contextSoundnessHitting_holds`; ledger G1.comp, given S0.*
and S1.wire; the track's brief, T6: "SameHitting gives the three context equivalences"): two
per-star arrows `A → B` between generated types, with or without a star, that have the same capped
hitting function are context-equivalent: `≃_c`, and equivalent in every left, right and two-sided
context. For every selected execution of each side; no `HMGU`. -/
def contextSoundnessHitting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → SameHitting κ a b F F' →
      ContextEquiv κ a b F F'

/-- **T7. Separation by the hitting function** (generated, proved in
`CaseTyped.ContextualCongruenceProofs`: `hittingSeparation_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the track's brief, T7: "Not SameHitting gives a separating context of one star
on each side"): for per-star arrows `F` and `F'` from `A` to `B`, generated types, that do not have
the same capped hitting function, and an atom `u` of sort `1`, there are typed patterns `P` of `T_A`
and `Q` of `T_B` such that, with `p = [+i(⋆), −o(P)] : 1 → A` and `h = [+i(Q), −o(⋆)] : B → 1`,
- no selected composite of (a selected composite of `p` then `F`) then `h` is `≃_c`, at
  `⊢ 1^⊥, 1`, to a selected composite of (a selected composite of `p` then `F'`) then `h`;
- under `HMGU`, such composites exist on both sides.

So `F` and `F'` are not two-sided context-equivalent, under `HMGU`. -/
def hittingSeparation : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat)
    (A B : CaseSort genSignature.Base), κ u = some .one → κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → ¬ SameHitting κ a b F F' →
      ∃ (ΓP : SortCtx genSignature) (P : Term signature) (ΓQ : SortCtx genSignature)
        (Q : Term signature), InT genSignature ΓP A P ∧ InT genSignature ΓQ B Q ∧
        PerStarArrow κ u a (oneStarArrow unitTerm P) ∧
        PerStarArrow κ b u (oneStarArrow Q unitTerm) ∧
        (∀ E₁ E₁' E E', SelectedCompositeExecution a (oneStarArrow unitTerm P) F E₁ →
          SelectedCompositeExecution a (oneStarArrow unitTerm P) F' E₁' →
          SelectedCompositeExecution b E₁ (oneStarArrow Q unitTerm) E →
          SelectedCompositeExecution b E₁' (oneStarArrow Q unitTerm) E' →
            ¬ EquivC (arrowLocation κ u u) E E') ∧
        (HMGU → ∃ E₁ E₁' E E', SelectedCompositeExecution a (oneStarArrow unitTerm P) F E₁ ∧
          SelectedCompositeExecution a (oneStarArrow unitTerm P) F' E₁' ∧
          SelectedCompositeExecution b E₁ (oneStarArrow Q unitTerm) E ∧
          SelectedCompositeExecution b E₁' (oneStarArrow Q unitTerm) E')

/-- **T8. Bracketing** (generated, proved in `CaseTyped.ContextualCongruenceProofs`:
`contextBracketing_holds`; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the track's brief, T8:
"The two-sided composites by either bracketing are ≃_c, for every execution of each"): for per-star
arrows `p : X → A`, `F : A → B` and `h : B → C` between generated types, with or without stars,
- every selected composite of (a selected composite of `p` then `F`) then `h` is `≃_c`, at
  `⊢ X^⊥, C`, to every selected composite of `p` then (a selected composite of `F` then `h`);
- under `HMGU`, composites of both bracketings exist.

The equality is `≃_c` of the two residuals, not an equality of constellations, of occurrence keys
or of executions, and no associativity of raw execution is claimed. -/
def contextBracketing : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (x a b c : Nat)
    (X A B C : CaseSort genSignature.Base), κ x = some X → κ a = some A → κ b = some B →
    κ c = some C →
    ∀ p F h, PerStarArrow κ x a p → PerStarArrow κ a b F → PerStarArrow κ b c h →
      (∀ E₁ E E₂ E', SelectedCompositeExecution a p F E₁ → SelectedCompositeExecution b E₁ h E →
        SelectedCompositeExecution b F h E₂ → SelectedCompositeExecution a p E₂ E' →
          EquivC (arrowLocation κ x c) E E') ∧
      (HMGU → ∃ E₁ E E₂ E', SelectedCompositeExecution a p F E₁ ∧
        SelectedCompositeExecution b E₁ h E ∧ SelectedCompositeExecution b F h E₂ ∧
        SelectedCompositeExecution a p E₂ E')

/-! ## The fixtures, stated -/

namespace Fixtures

/-- **Fixture: HD3e's two collapses have one relation and different guards, and T3 separates them**
(calibration, proved in `CaseTyped.ContextualCongruenceCalibration`:
`Fixtures.fixtureCollapseGuards_holds`; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the track's
brief: "the two collapses of calCollapse_not_equivC: SameRel, not SameGuards, and T3's separation
read off"; HD3e, #58 record 7327598315, ll. 37–39): at `2 → 1`, with an atom `u` of sort `1`, the
generic collapse `g_gen = [+i(w), −o(⋆)]` and the split collapse
`g_split = [+i(l), −o(⋆)] ⊎ [+i(r), −o(⋆)]`
- have the same relation;
- do not have the same guards: `g_gen`'s star admits both `l` and `r`, no star of `g_split` does;
- are separated at `l = inl ⋆` and `r = inr ⋆` (`GuardSeparatedAt`): `g_gen` covers them with one
  star and `g_split` with two, and for some anti-unifier `ℓ` of the two, every selected composite
  of `[+i(⋆), −o(ℓ)]` then `g_gen` is a member of `⊢ 1^⊥, 1`, and every selected composite with
  `g_split` fails every test; both exist under `HMGU`.

The two constellations are `calCollapseGeneric` and `calCollapseSplit` of
`CaseTyped.ProvenanceCalibration`, spelled out. -/
def fixtureCollapseGuards : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat), κ u = some .one →
    κ a = some two → κ b = some .one →
      SameRel κ a b (groundSplit [X] fun _ => unitTerm)
        (groundSplit (genValues two) fun _ => unitTerm) ∧
      ¬ SameGuards κ a b (groundSplit [X] fun _ => unitTerm)
        (groundSplit (genValues two) fun _ => unitTerm) ∧
      GuardSeparatedAt κ u a b two (groundSplit [X] fun _ => unitTerm)
        (groundSplit (genValues two) fun _ => unitTerm) (inlTerm unitTerm) (inrTerm unitTerm)

/-- **Fixture: the generic star twice against three times** (calibration, proved in
`CaseTyped.ContextualCongruenceCalibration`: `Fixtures.fixtureRepeatedGeneric_holds`; ledger
G1.comp, given S0.* and S1.wire; the track's brief: "at 2 → 1, the generic star twice against three
times (T5)"): at `2 → 1`, the constellations `(R, R)` and `(R, R, R)`, `R = [+i(w), −o(⋆)]` the
generic star, are per-star arrows and are context-equivalent. -/
def fixtureRepeatedGeneric : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some two →
    κ b = some .one →
      PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) ∧
      PerStarArrow κ a b (groundSplit [X, X, X] fun _ => unitTerm) ∧
      ContextEquiv κ a b (groundSplit [X, X] fun _ => unitTerm)
        (groundSplit [X, X, X] fun _ => unitTerm)

/-- **Fixture: a branch inside two others** (calibration, proved in
`CaseTyped.ContextualCongruenceCalibration`: `Fixtures.fixtureContainedBranch_holds`; ledger
G1.comp, given S0.* and S1.wire; the track's brief: "at 2 → 1, (R, R, T) against (R, R) with R the
generic star and T the star at l: SameHitting, context-equivalent, and T a star of one only"): at
`2 → 1`, with `R = [+i(w), −o(⋆)]` and `T = [+i(l), −o(⋆)]`, the constellations `(R, R, T)` and
`(R, R)`
- are per-star arrows with the same capped hitting function, and are context-equivalent;
- while `T` is the star at index `2` of the first and a star of the second at no index, and they
  do not have the same guards: `T` admits `l` alone, and each star of `(R, R)` admits `r` too.

So the same guards are not necessary for context equivalence outside the R_c-shaped arrows. -/
def fixtureContainedBranch : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some two →
    κ b = some .one →
      PerStarArrow κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) ∧
      PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) ∧
      SameHitting κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm) ∧
      ContextEquiv κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm) ∧
      groundSplit [X, X, inlTerm unitTerm] (fun _ => unitTerm) 2 =
        some (groundStar (inlTerm unitTerm) unitTerm) ∧
      (∀ k, groundSplit [X, X] (fun _ => unitTerm) k ≠
        some (groundStar (inlTerm unitTerm) unitTerm)) ∧
      ¬ SameGuards κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
