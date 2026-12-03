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
- The brief of this step (porter C1B, wave 6 of #58's C3 programme), which fixes the order and
  the wording of the items.
- The track's record on #58, the C1 note, 7355264998, l. 4: "what is the coarsest equivalence,
  finer than `≃_c`, that composition respects?"
- The library facts used are named in each docstring.

**What is not claimed.**
- An identity type, a quotient type, a higher structure or a category, or anything about
  univalence. The bundled theorem is about one relation between raw constellations;
  `PerStarContextEquiv` restricts it and quotients nothing.
- Anything with pairing or products in the contexts. Contexts are per-star arrows on the left, on
  the right, or on both, as the track fixes them.
- A new pole or observation. `P_sh`, `≃_c`, `SelectedCompositeExecution`, Gate 0, the targets and
  every existing statement are unchanged; no class count enters a definition.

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

**Choice.** `PerStarContextEquiv` and `RespectedInsideEquivC` mention a selected composite, whose
definition depends on `Classical.choice`, and `contextEquiv_greatestCongruence` uses it through
`CaseTyped.ContextualCongruenceProofs`.
So does `contextEquiv_bracketings`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`contextEquiv_greatestCongruence` (G1.comp, given S0.*, S1.wire and L.hMGU). Support, proved:
`PerStarContextEquiv` and `RespectedInsideEquivC` (S0.interface).
Generated, proved: `contextEquiv_bracketings` (G1.comp, given S0.* and S1.wire).

**Imports.** `CaseTyped.ContextualCongruenceProofs`, for the track's theorems; through it
`CaseTyped.ContextualCongruence`, for the statements and definitions.
No calibration module.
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

end TranscendentalSyntax.MLL.CaseTyped
