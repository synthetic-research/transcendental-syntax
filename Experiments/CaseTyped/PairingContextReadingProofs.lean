import Experiments.CaseTyped.PairingContextReading
import Experiments.CaseTyped.PairingContextProofs

/-!
# R_c⁺: the reading context with closed endpoints, and the typed contexts, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.PairingContextReading`, after the review of #537 (review 6169025961), items 6, 7 and
9: #537's reading of the capped hitting function on joint patterns, the greatest clause of its
bundle and the completeness of its grammar with no atom of sort `1`, in either order of the
pairing; and closure, totality, witness independence and the typed bundle for the grammar's
contexts on per-star arrows between generated types. It proves all thirteen. None was found
false, and no statement of that module or of `CaseTyped.PairingContexts` is changed here. Every
helper is in the namespace `PairingContextReading`.

**What it proves.**
- *The pieces* (`PairingContextReading.perStarArrow_identity`, `.perStarArrow_closedPoint`,
  `.perStarArrow_closedGuard`, with their stars' relations, `.starRelates_closedPoint_iff` and
  `.starRelates_closedGuard_iff`): the identity, the point with a closed input, taken any number
  of times, and a guard with a closed output between any two atoms are per-star arrows.
- *Closed endpoints at any three atoms* (`PairingContextReading.hits_closedEndpointsAt`,
  `.exists_closedEndpointsAt`): #537's `hits_closedEndpoints` for an arrow `A → D` at `(a, d)`
  and a guard from `d` to `b`. Every star of a composite between `{[+i(c), −o(P)]}` and
  `[+i(T), −o(c')]` relates `c` to `c'` only; the composite has a star iff a star of the arrow
  hits the rectangle of `P` and `T`, two distinct stars iff two do, with one copy, and two as
  soon as one does, with two copies.
- *The pairing with the identity* (`PairingContextReading.hits_pairingLeft`,
  `.hits_pairingRight`, with `.hit_keyedPairing_snd_oneStar`, `.pairTransportSnd_identity_guard`
  and `.pairTransportFst_identity_guard`): the stars of `⟨F, id⟩` inside the rectangle of the
  variable of `A` and of the guard `pair(Q, P)` are the stars of `F` inside the joint pattern
  `pair(P, Q)`; and the same for `⟨id, F⟩` and the guard `pair(P, Q)`. The guard's two components
  share one substitution, which is what a joint pattern adds to a rectangle. And the stars of
  `⟨F, id⟩` inside the joint pattern `pair(P, pair(Q, P))`, which repeats the input, are again
  the stars of `F` inside `pair(P, Q)` (`PairingContextReading.jointHits_pairingLeft`): a
  reading context around a pairing with the identity reads the arrow in the hole.
- *(R1) and (R3), the reading* (`jointWindowReadClosedEndpoints_holds`,
  `jointWindowReadClosedEndpointsRight_holds`, from `PairingContextReading.PointedHits`,
  `.pointedHits_readsLeft`, `.pointedHits_readsRight` and `.readsJointWindow_of_pointedHits`):
  the two lemmas above, composed; the verdicts are #537's `pointed_arrow_cases`. Existence under
  `HMGU` (`PairingContextReading.exists_readsLeft`, `.exists_readsRight`).
- *(R2) and (R3), the separation* (`jointHittingSeparationClosedEndpoints_holds`,
  `jointHittingSeparationClosedEndpointsRight_holds`, from
  `PairingContextReading.separation_of_pointedHits`, `.hitTwice_iff_of_pointedHits` and
  `.hit_iff_of_pointedHits_doubled`): with one copy the pole reads "two distinct stars hit"
  alike (#537's `hitTwice_iff_of_equivC_pointed`), and with two copies "some star hits" alike
  (`hitOnce_iff_of_equivC_doubled`); two arrows that differ at a joint pattern differ on one of
  the two.
- *(R4)* (`jointHittingGreatestClauseClosedEndpoints_holds`,
  `jointHittingGreatestClosedEndpoints_holds`, from
  `PairingContextReading.sameJointHitting_of_pointedHits`): a relation that the four formers
  keep relates the results of the reading context, which exist under `HMGU`; so they are `≃_c`,
  at every joint pattern, with one copy and with two.
- *(R5)* (`pairingContextReadingInGrammar_holds`,
  `pairingContextCompletenessClosedEndpoints_holds`,
  `pairingContextIffSameJointHittingClosedEndpoints_holds`, with
  `PairingContextReading.leftContext`, `.rightContext`, `.sends_leftContext` and
  `.sends_rightContext`): each reading context is a context of the grammar, of depth three.
- *The typed contexts* (`pairingContextClosure_holds`, `pairingContextTotality_holds`,
  `pairingContextWitnessIndependence_holds`, with `PairingContextReading.exists_sends`):
  closure and witness independence are #537's induction and its soundness, at an arrow against
  itself; totality is by induction on the context, under `HMGU`.
- *The typed bundle* (`pairingContextEquivTyped_holds`): reflexive by witness independence,
  symmetric as `≃_c` is, transitive under `HMGU` by totality, and kept by the four formers on
  the typed domain, their results there being per-star arrows between generated types.

**Where `HMGU` and the atoms enter.** `HMGU` enters the three existence lemmas
(`exists_closedEndpointsAt`, `exists_readsLeft`, `exists_readsRight`), `exists_sends`, and what
uses them: the existence clauses of (R1) to (R3), (R4), (R5)'s completeness and its iff,
totality, and the transitivity clause of the typed bundle with its last clause. No lemma about
supplied executions takes it. An atom of sort `B × A`, or `A × B`, enters (R1) to (R5), where
the pairing lands. No atom of sort `1` is used anywhere, and the typed contexts and the typed
bundle use no atom beyond the arrows' own.

**Source contract.** The statements are `CaseTyped.PairingContextReading`'s, from the review of
#537 (review 6169025961), items 6, 7 and 9, and the brief of this step (porter C3, wave 6 of
#58's C3 programme); its source contract is theirs. The proofs follow the review's hand
argument (item 7: "pair with identity at B×A, use a generic point with closed input c:A (one or
two copies), then guard pair(Q,P) with closed output c':B. The resulting A→B pointed arrows can
reuse pointed_arrow_cases and the two equivalence tests"; item 6: "Typed reflexivity follows
from J2/J3/J4 and soundness, symmetry from EquivC, transitivity under sufficient existence …
Export Context.Sends existence and closure for every typed context under HMGU by induction").
The library facts used are #537's, in `CaseTyped.PairingContextProofs`:
`keyedPairing_of_selected` (l. 935), `hit_keyedPairing_fst_oneStar` (l. 1127),
`selectedPairingsExist_holds` (l. 1231), `starRelates_identity_iff` (l. 1307),
`Context.sameJointHitting_of_sends` (l. 1728), `pairingContextSoundness_holds` (l. 1782),
`pairingContextGreatest_holds` (l. 1835), `starRelates_copies_iff` (l. 1893),
`pointed_arrow_cases` (l. 2004), `hitTwice_iff_of_equivC_pointed` (l. 2032) and
`hitOnce_iff_of_equivC_doubled` (l. 2061); and #526's keyed join and counting step, in
`CaseTyped.ContextualCongruenceProofs`.

**What is not claimed.**
- Anything beyond the statements proved. No category, quotient type or identity type, nothing
  about univalence or about coproducts, no context with more than one hole, no new pole and no
  class count. The equality proved between results is `≃_c`; of their stars, a count by indices.
- That (R4) and (R5) hold at every assignment. They are full abstraction where the assignment
  has the sorts that the reading context uses, an atom of sort `B × A` or one of sort `A × B`,
  and not a characterisation at every `κ`; no product type is formed. Some atom of a product
  sort is needed (`calNoProductAtom_greatest`); that it must be one of these two is not shown.
- That `PairingContextEquiv` is reflexive, or an equivalence relation, on raw constellations.
- Anything about the case-defined arrows, on which pairing respects `≃_c` (#519).
- That the pole tells the empty constellation from an R_c-shaped arrow with a star at general
  types: the two contexts avoid it, as #537's closed endpoints do.
- Anything about a cap other than two, which is the pole's threshold, or anything at N.
- That mutual point cover is, or is not, necessary for `SameJointHitting`.

**Choices made here.**
- *The closed endpoints' lemma is stated for any pattern in front and any three atoms*
  (`hits_closedEndpointsAt`), of which the reading context uses the variable in front. #537's
  `hits_closedEndpoints` is its case `d = b`; its module is not edited, so the two stand side by
  side, with one proof text.
- *The pairing's order is abstracted once*: `separation_of_pointedHits` and
  `sameJointHitting_of_pointedHits` take the relation "`E` is a result at `G`", so (R2) and
  (R3), and the two cases of (R4) and (R5), are each proved once.
- *The facts on a result are carried on #526's windows* (`PointedHits`), and put on the stars of
  the result (`Occurs`) at the end, as the specification states them.
- *The closed endpoints of (R4) and (R5)* are the generated types' values `genValue`.
- *The reading contexts are definitions* (`leftContext`, `rightContext`), data of the grammar's
  type, carrying their typing proofs.
- *Closure is read off #537's induction* rather than proved by a second one.

**Choice.** Twenty-nine of the 42 public declarations use `Classical.choice`: the thirteen
`_holds` theorems, and `PairingContextReading.hits_closedEndpointsAt`,
`.exists_closedEndpointsAt`, `.hits_pairingLeft`, `.hits_pairingRight`, `.jointHits_pairingLeft`,
`.pointedHits_readsLeft`, `.pointedHits_readsRight`, `.hitTwice_iff_of_pointedHits`,
`.hit_iff_of_pointedHits_doubled`, `.exists_readsLeft`, `.exists_readsRight`,
`.separation_of_pointedHits`, `.sameJointHitting_of_pointedHits`, `.sends_leftContext`,
`.sends_rightContext` and `.exists_sends`. Each inherits it from the definitions of the selected
executions, from #526's keyed join and #537's keyed pairing and pole lemmas, or from a classical
case distinction (which pattern two arrows differ at). The other thirteen use `propext` and
`Quot.sound` at most: the pieces and their relations, `hit_keyedPairing_snd_oneStar`, the two
pull-backs along the identity, `PointedHits`, `readsJointWindow_of_pointedHits`, and the two
contexts as data.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the thirteen
`_holds` theorems, with their statements' items and given ids;
`PairingContextReading.hits_closedEndpointsAt` (G1.comp, given S0.* and S1.wire);
`.exists_closedEndpointsAt` (G1.comp, given S0.*, S1.wire and L.hMGU); `.hits_pairingLeft`,
`.hits_pairingRight`, `.jointHits_pairingLeft`, `.pointedHits_readsLeft` and
`.pointedHits_readsRight` (G1.comp, given S0.*, S1.syntax and S1.wire); `.exists_readsLeft`,
`.exists_readsRight` and `.exists_sends` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`.hitTwice_iff_of_pointedHits`, `.hit_iff_of_pointedHits_doubled`, `.separation_of_pointedHits` and
`.sameJointHitting_of_pointedHits` (G1.eqc, given S0.*). Support, proved, all in the namespace
`PairingContextReading`: the pieces, their relations, the two pull-backs along the identity,
`PointedHits` and `readsJointWindow_of_pointedHits` (S0.sequent); `hit_keyedPairing_snd_oneStar`
(S0.exec); the two contexts and what they send an arrow to (S0.interface).

**Imports.** `CaseTyped.PairingContextReading`, for the statements.
`CaseTyped.PairingContextProofs`, for #537's lemmas named above; through it
`CaseTyped.ContextualCongruenceProofs` (the keyed join, the counting step,
`exists_selected_perStar`, the one-star arrows, `perStarArrow_groundSplit`),
`CaseTyped.ContextualCongruenceLaws`, `CaseTyped.ProductPairing`, `CaseTyped.Exactness`
(`genericCtx`, `instanceSet_genericPoint_iff`), `CaseTyped.AnchoredProbes`
(`not_psh_of_not_splitsWellShaped`) and `CaseTyped.CoPoints` (`genValue`). No calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts

namespace PairingContextReading

/-! ## The pieces of the two reading contexts -/

section Pieces

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b d : Nat}
  {A B D : CaseSort genSignature.Base} {Γ : SortCtx genSignature} {T c c' : Term signature}

/-- **The point with a closed input, taken once, is a one-star arrow** (support; ledger
S0.sequent): `[+i(c), −o(x)]`, by definition. -/
theorem closedPoint_one (c : Term signature) : closedPoint 1 c = oneStarArrow c X :=
  rfl

/-- **The identity is a per-star arrow** (support; ledger S0.sequent): `[+i(x), −o(x)]`, at an
atom of a generated sort (`perStarArrow_oneStarArrow`). -/
theorem perStarArrow_identity (ha : κ a = some A) : PerStarArrow κ a a (oneStarArrow X X) :=
  perStarArrow_oneStarArrow ha ha (inT_genericPoint (sortInhabited_gen A))
    (inT_genericPoint (sortInhabited_gen A))

/-- **The point with a closed input is a per-star arrow, whatever the number of copies** (support;
ledger S0.sequent): for a closed value `c` of `A`, `closedPoint n c` is a per-star arrow `A → A`,
each star typed under the context of its output variable (`perStarArrow_groundSplit`). With no
copy it has no star. -/
theorem perStarArrow_closedPoint (ha : κ a = some A) (hc : IsValue genSignature A c) (n : Nat) :
    PerStarArrow κ a a (closedPoint n c) :=
  perStarArrow_groundSplit ha ha fun _ hg =>
    ⟨genericCtx A, List.eq_of_mem_replicate hg ▸ InTWith.mono (fun _ _ k => k.elim) hc,
      inT_genericPoint (sortInhabited_gen A)⟩

/-- **The relation of a star of the point with a closed input** (support; ledger S0.sequent): the
star at `i` of `closedPoint n c`, for a closed value `c` of `A`, relates `c` to every value of
`A`, and nothing else; there is one for each `i < n`. #537's `starRelates_copies_iff` at the
variable. -/
theorem starRelates_closedPoint_iff (ha : κ a = some A) (hc : IsValue genSignature A c)
    {n i : Nat} (x₀ y : Term signature) :
    StarRelates κ a a (closedPoint n c) i x₀ y ↔ i < n ∧ x₀ = c ∧ IsValue genSignature A y := by
  have h := starRelates_copies_iff (κ := κ) (a := a) (dom := List.replicate n c) (i := i) ha hc
    (fun _ hg => List.eq_of_mem_replicate hg) (inT_genericPoint (sortInhabited_gen A)) x₀ y
  rw [List.length_replicate, instanceSet_genericPoint_iff (sortInhabited_gen A)] at h
  exact h

/-- **A guard with a closed output is a per-star arrow** (support; ledger S0.sequent):
`[+i(T), −o(c')]`, from an atom of sort `D` to one of sort `B`, for `T` a typed pattern of `T_D`
and `c'` a closed value of `B`. -/
theorem perStarArrow_closedGuard (hd : κ d = some D) (hb : κ b = some B)
    (hT : InT genSignature Γ D T) (hc' : IsValue genSignature B c') :
    PerStarArrow κ d b (oneStarArrow T c') :=
  perStarArrow_oneStarArrow hd hb hT (InTWith.mono (fun _ _ k => k.elim) hc')

/-- **The relation of a guard with a closed output, between any two atoms** (support; ledger
S0.sequent): `[+i(T), −o(c')]`, from an atom of sort `D` to one of sort `B`, has its one star at
`0`, which relates each closed instance of `T` to `c'` and nothing else. #537's
`starRelates_closedOutput_iff` is its case of one atom, `d = b`. -/
theorem starRelates_closedGuard_iff (hd : κ d = some D) (hb : κ b = some B)
    (hc' : IsValue genSignature B c') (hT : InT genSignature Γ D T) {j : Nat}
    (y z : Term signature) :
    StarRelates κ d b (oneStarArrow T c') j y z ↔
      j = 0 ∧ InstanceSet genSignature Γ T y ∧ z = c' := by
  have hcg := LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc')
  rw [starRelates_oneStarArrow_iff hd hb hT (InTWith.mono (fun _ _ k => k.elim) hc')]
  constructor
  · rintro ⟨hj, σ, hσ, rfl, rfl⟩
    exact ⟨hj, ⟨σ, hσ, rfl⟩, hcg σ⟩
  · rintro ⟨hj, ⟨σ, hσ, rfl⟩, hz⟩
    exact ⟨hj, σ, hσ, rfl, (hcg σ).trans hz.symm⟩

end Pieces

/-! ## Closed endpoints at any three atoms

#537's `hits_closedEndpoints` counts the stars of a composite between `[+i(c), −o(P)]` and
`[+i(Q), −o(c')]` for an arrow `A → B` whose guard context stands at the arrow's own target atom.
Here the arrow goes from `a` to a third atom `d`, and the guard from `d` to `b`: the pairing with
the identity is such an arrow, into the product sort. -/

section ClosedEndpoints

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b d : Nat}
  {A B D : CaseSort genSignature.Base} {G E₁ E : RawConstellation signature}
  {ΓP ΓT : SortCtx genSignature} {P T c c' : Term signature} {dom : List (Term signature)}

/-- **The stars of a composite between closed endpoints, the guard standing at a third atom**
(generated; ledger G1.comp, given S0.* and S1.wire): for a per-star arrow `G : A → D` between
generated types, at `(a, d)`, typed patterns `P` of `T_A` and `T` of `T_D`, closed values `c` of
`A` and `c'` of `B`, and a nonempty list `dom` of copies of `c`, every selected composite `E` of
(a selected composite of `{[+i(c), −o(P)]}`, one star for each copy, then `G`) then
`[+i(T), −o(c')]`, the guard at `(d, b)`, is a per-star arrow `A → B` at `(a, b)`, and
- each of its stars relates `c` to `c'` and nothing else;
- it has a star iff some star of `G` hits the window of `P` and `T`;
- with one copy, it has two distinct stars iff two distinct stars of `G` hit the window;
- with two copies or more, it has two distinct stars as soon as one star of `G` hits the window.

#537's `hits_closedEndpoints` is the case `d = b`, and its proof is this one: the counting step
(`hit_keyedJoin_right_oneStar`, `hitOnce_keyedJoin_left`, `hitTwice_keyedJoin_left`). No
`HMGU`. -/
theorem hits_closedEndpointsAt (ha : κ a = some A) (hd : κ d = some D) (hb : κ b = some B)
    (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c')
    (hdom : ∀ g ∈ dom, g = c) (hne : 0 < dom.length) (hP : InT genSignature ΓP A P)
    (hT : InT genSignature ΓT D T) (hG : PerStarArrow κ a d G)
    (hE₁ : SelectedCompositeExecution a (groundSplit dom fun _ => P) G E₁)
    (hE : SelectedCompositeExecution d E₁ (oneStarArrow T c') E) :
    PerStarArrow κ a b E ∧
      (∀ o x₀ z, StarRelates κ a b E o x₀ z → x₀ = c ∧ z = c') ∧
      (HitOnce κ a b E (pointWindow c c') ↔ WindowHit κ a d G ΓP P ΓT T) ∧
      (dom.length = 1 →
        (HitTwice κ a b E (pointWindow c c') ↔ WindowHitTwice κ a d G ΓP P ΓT T)) ∧
      (2 ≤ dom.length → WindowHit κ a d G ΓP P ΓT T → HitTwice κ a b E (pointWindow c c')) := by
  have hp : PerStarArrow κ a a (groundSplit dom fun _ => P) :=
    perStarArrow_groundSplit ha ha fun g hg =>
      ⟨ΓP, hdom g hg ▸ InTWith.mono (fun _ _ k => k.elim) hc, hP⟩
  have hh : PerStarArrow κ d b (oneStarArrow T c') := perStarArrow_closedGuard hd hb hT hc'
  obtain ⟨hE₁p, key₁, hk₁⟩ := keyedJoin_of_selected ha ha hd hp hG hE₁
  obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected ha hd hb hE₁p hh hE
  obtain ⟨r₁, r₂⟩ := hit_keyedJoin_right_oneStar hk
    (fun j _ _ hr => occurs_oneStarArrow.mp hr.occurs) (pointWindow c c')
  have l₁ := hitOnce_keyedJoin_left hk₁
    (transportRight κ d b (oneStarArrow T c') 0 (pointWindow c c'))
  have l₂ := hitTwice_keyedJoin_left hk₁
    (transportRight κ d b (oneStarArrow T c') 0 (pointWindow c c'))
  -- the window `(c, c')`, pulled back along the guard and a copy of the point
  have hstar : ∀ i k, StarHits κ a d G (transportLeft κ a a (groundSplit dom fun _ => P) i
      (transportRight κ d b (oneStarArrow T c') 0 (pointWindow c c'))) k ↔
        i < dom.length ∧ StarHitsWindow κ a d G ΓP P ΓT T k := by
    intro i k
    constructor
    · rintro ⟨y, z, ⟨x₀, hpr, z', hhr, -, -⟩, hr⟩
      obtain ⟨hi, -, hy⟩ := (starRelates_copies_iff ha hc hdom hP x₀ y).mp hpr
      obtain ⟨-, hz, -⟩ := (starRelates_closedGuard_iff hd hb hc' hT z z').mp hhr
      exact ⟨hi, y, z, hy, hz, hr⟩
    · rintro ⟨hi, y, z, hy, hz, hr⟩
      exact ⟨y, z, ⟨c, (starRelates_copies_iff ha hc hdom hP c y).mpr ⟨hi, rfl, hy⟩, c',
        (starRelates_closedGuard_iff hd hb hc' hT z c').mpr ⟨rfl, hz, rfl⟩, rfl, rfl⟩, hr⟩
  refine ⟨hEp, fun o x₀ z hr => ?_, r₁.trans (l₁.trans ⟨?_, ?_⟩), fun h1 =>
    r₂.trans (l₂.trans ⟨?_, ?_⟩), fun h2 ⟨k, hk'⟩ => r₂.mpr (l₂.mpr (.inr ⟨0, 1, by decide,
      ⟨k, (hstar 0 k).mpr ⟨hne, hk'⟩⟩, ⟨k, (hstar 1 k).mpr ⟨h2, hk'⟩⟩⟩))⟩
  · obtain ⟨y', h₁, h₂⟩ := (hk.1 o hr.occurs x₀ z).mp hr
    obtain ⟨-, -, hz⟩ := (starRelates_closedGuard_iff hd hb hc' hT y' z).mp h₂
    obtain ⟨y, h₃, -⟩ := (hk₁.1 _ h₁.occurs x₀ y').mp h₁
    exact ⟨((starRelates_copies_iff ha hc hdom hP x₀ y).mp h₃).2.1, hz⟩
  · rintro ⟨i, k, hik⟩
    exact ⟨k, ((hstar i k).mp hik).2⟩
  · rintro ⟨k, hk'⟩
    exact ⟨0, k, (hstar 0 k).mpr ⟨hne, hk'⟩⟩
  · rintro (⟨i, k, k', hkk, g, g'⟩ | ⟨i, i', hii, ⟨k, g⟩, ⟨k', g'⟩⟩)
    · exact ⟨k, k', hkk, ((hstar i k).mp g).2, ((hstar i k').mp g').2⟩
    · have hi := ((hstar i k).mp g).1
      have hi' := ((hstar i' k').mp g').1
      exact absurd (by omega : i = i') hii
  · rintro ⟨k, k', hkk, g, g'⟩
    exact .inl ⟨0, k, k', hkk, (hstar 0 k).mpr ⟨hne, g⟩, (hstar 0 k').mpr ⟨hne, g'⟩⟩

/-- **The two executions around an arrow exist, with principal unifiers** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU): under `HMGU`, for a per-star arrow `G : A → D`, a
selected composite of the point with a closed input then `G`, and a selected composite of that
then the guard with a closed output (`exists_selected_perStar`). `HMGU` enters here only. -/
theorem exists_closedEndpointsAt (hMGU : HMGU) (ha : κ a = some A) (hd : κ d = some D)
    (hb : κ b = some B) (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c')
    (hT : InT genSignature ΓT D T) (hG : PerStarArrow κ a d G) (n : Nat) :
    ∃ Q₁ E, SelectedCompositeExecution a (closedPoint n c) G Q₁ ∧
      SelectedCompositeExecution d Q₁ (oneStarArrow T c') E := by
  have hpt := perStarArrow_closedPoint ha hc n
  obtain ⟨Q₁, hQ₁⟩ := exists_selected_perStar hMGU ha ha hd hpt hG
  obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha hd hb
    (keyedJoin_of_selected ha ha hd hpt hG hQ₁).1 (perStarArrow_closedGuard hd hb hT hc')
  exact ⟨Q₁, E, hQ₁, hE⟩

end ClosedEndpoints

/-! ## The pairing with the identity, the hole on either side

The pairing `⟨F, id⟩` sends a star of `F` that relates `x` to `e` to a star that relates `x` to
`pair(e, x)`, and `⟨id, F⟩` to one that relates `x` to `pair(x, e)`. So the stars of the pairing
whose output is inside a guard `pair(Q, P)`, or `pair(P, Q)`, are the stars of `F` inside the
joint pattern `pair(P, Q)`: the guard's two components share the substitution. -/

section PairingWithIdentity

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c d : Nat}
  {A B C : CaseSort genSignature.Base} {F G P₁ : RawConstellation signature}
  {Γ : SortCtx genSignature} {P Q : Term signature}

/-- **The counting step through a pairing whose fixed first factor has one star** (support;
ledger S0.exec): if the stars of `G` are all at index `0`, a keyed pairing of `G` and `F`, the
hole on the right, has a star, or two distinct stars, inside `W` iff `F` has inside `W` pulled
back along that star (`capped_of_keyed`). #537's `hit_keyedPairing_fst_oneStar` with the two
factors exchanged. For any window. -/
theorem hit_keyedPairing_snd_oneStar {key : Nat → Nat × Nat}
    (hk : KeyedPairing κ a c b d G F P₁ key)
    (hG0 : ∀ k x₀ e, StarRelates κ a c G k x₀ e → k = 0)
    (W : Term signature → Term signature → Prop) :
    (HitOnce κ a d P₁ W ↔ HitOnce κ a b F (pairTransportFst κ a c G 0 W)) ∧
      (HitTwice κ a d P₁ W ↔ HitTwice κ a b F (pairTransportFst κ a c G 0 W)) := by
  have h0 : ∀ {k l : Nat}, StarHits κ a b F (pairTransportFst κ a c G k W) l → k = 0 :=
    fun ⟨_, _, ⟨_, hr, _⟩, _⟩ => hG0 _ _ _ hr
  obtain ⟨c₁, c₂⟩ := capped_of_keyed (H := fun o => StarHits κ a d P₁ W o)
    (K := fun k l => StarHits κ a b F (pairTransportFst κ a c G k W) l) (key := key)
    (fun o ho => (starHits_keyedPairing_snd hk ho.occurs W).mp ho)
    (fun o o' ho ho' e => hk.2.1 o o' ho.occurs ho'.occurs e)
    (fun k l h =>
      let ⟨o, _, hko, ho⟩ := exists_starHits_keyedPairing_snd hk h
      ⟨o, ho, hko⟩)
  constructor
  · refine c₁.trans ⟨?_, fun ⟨l, hl0⟩ => ⟨0, l, hl0⟩⟩
    rintro ⟨k, l, hl⟩
    obtain rfl := h0 hl
    exact ⟨l, hl⟩
  · refine c₂.trans ⟨?_, fun ⟨l, l', hll, g, g'⟩ => .inl ⟨0, l, l', hll, g, g'⟩⟩
    rintro (⟨k, l, l', hll, g, g'⟩ | ⟨k, k', l, l', hkk, g, g'⟩)
    · obtain rfl := h0 g
      exact ⟨l, l', hll, g, g'⟩
    · exact absurd ((h0 g).trans (h0 g').symm) hkk

/-- **A guard `pair(Q, P)`, pulled back along the identity as second factor, is the joint
pattern `pair(P, Q)`** (support; ledger S0.sequent): the window "any input, and an output inside
`pair(Q, P)`" at `A × (B × A)`, pulled back along the one star of the identity
(`pairTransportSnd`), is the window of `pair(P, Q)` at `A × B`. The pairing `⟨F, id⟩` lists
`(output, input)`, and the guard's two components share one substitution. -/
theorem pairTransportSnd_identity_guard (ha : κ a = some A) (hP : InT genSignature Γ A P) :
    pairTransportSnd κ a a (oneStarArrow X X) 0
        (fun x w => InstanceSet genSignature (genericCtx A) X x ∧
          InstanceSet genSignature Γ (pairTerm Q P) w) =
      jointWindow Γ (pairTerm P Q) := by
  funext x₀ e₁
  refine propext ⟨?_, fun hw => ?_⟩
  · rintro ⟨e₂, hid, -, hinst⟩
    obtain ⟨-, -, rfl⟩ := (starRelates_identity_iff ha _ _).mp hid
    obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hinst
    exact instanceSet_pair_iff.mpr ⟨σ, hσ, h2, h1⟩
  · obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hw
    have hx₀ : IsValue genSignature A x₀ := h1 ▸ isValue_subst_of_closedSorted hσ hP
    exact ⟨x₀, (starRelates_identity_iff ha _ _).mpr ⟨rfl, hx₀, rfl⟩,
      (instanceSet_genericPoint_iff (sortInhabited_gen A) x₀).mpr hx₀,
      instanceSet_pair_iff.mpr ⟨σ, hσ, h2, h1⟩⟩

/-- **A guard `pair(P, Q)`, pulled back along the identity as first factor, is the joint pattern
`pair(P, Q)`** (support; ledger S0.sequent): the window "any input, and an output inside
`pair(P, Q)`" at `A × (A × B)`, pulled back along the one star of the identity
(`pairTransportFst`), is the window of `pair(P, Q)` at `A × B`. The pairing `⟨id, F⟩` lists
`(input, output)`. -/
theorem pairTransportFst_identity_guard (ha : κ a = some A) (hP : InT genSignature Γ A P) :
    pairTransportFst κ a a (oneStarArrow X X) 0
        (fun x w => InstanceSet genSignature (genericCtx A) X x ∧
          InstanceSet genSignature Γ (pairTerm P Q) w) =
      jointWindow Γ (pairTerm P Q) := by
  funext x₀ e₂
  refine propext ⟨?_, fun hw => ?_⟩
  · rintro ⟨e₁, hid, -, hinst⟩
    obtain ⟨-, -, rfl⟩ := (starRelates_identity_iff ha _ _).mp hid
    exact hinst
  · obtain ⟨σ, hσ, h1, -⟩ := instanceSet_pair_iff.mp hw
    have hx₀ : IsValue genSignature A x₀ := h1 ▸ isValue_subst_of_closedSorted hσ hP
    exact ⟨x₀, (starRelates_identity_iff ha _ _).mpr ⟨rfl, hx₀, rfl⟩,
      (instanceSet_genericPoint_iff (sortInhabited_gen A) x₀).mpr hx₀, hw⟩

/-- **The stars of `⟨F, id⟩` whose output is inside the guard `pair(Q, P)` are the stars of `F`
inside the joint pattern `pair(P, Q)`** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): for a per-star arrow `F : A → B` between generated types, an atom `d` of sort `B × A`,
and typed patterns `P` of `T_A` and `Q` of `T_B` under one context, every selected pairing `P₁`
of `F` with the identity is a per-star arrow `A → B × A`, and it hits the rectangle of the
variable of `A` and of `pair(Q, P)` once, and twice, as `F` hits `pair(P, Q)`. The keyed pairing
(`keyedPairing_of_selected`), counted through the identity's one star
(`hit_keyedPairing_fst_oneStar`). With or without stars in `F`; no `HMGU`. -/
theorem hits_pairingLeft (ha : κ a = some A) (hb : κ b = some B) (hd : κ d = some (.prod B A))
    (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hP₁ : SelectedPairingExecution a F (oneStarArrow X X) P₁) :
    PerStarArrow κ a d P₁ ∧
      (WindowHit κ a d P₁ (genericCtx A) X Γ (pairTerm Q P) ↔
        JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
      (WindowHitTwice κ a d P₁ (genericCtx A) X Γ (pairTerm Q P) ↔
        JointWindowHitTwice κ a b F Γ (pairTerm P Q)) := by
  obtain ⟨hP₁p, key, hk⟩ := keyedPairing_of_selected ha hb ha hd hF (perStarArrow_identity ha) hP₁
  obtain ⟨p₁, p₂⟩ := hit_keyedPairing_fst_oneStar hk
    (fun l _ _ hr => occurs_oneStarArrow.mp hr.occurs)
    (fun x w => InstanceSet genSignature (genericCtx A) X x ∧
      InstanceSet genSignature Γ (pairTerm Q P) w)
  rw [pairTransportSnd_identity_guard ha hP] at p₁ p₂
  exact ⟨hP₁p,
    Iff.trans ⟨fun ⟨k, x, w, h₁, h₂, hr⟩ => ⟨k, x, w, ⟨h₁, h₂⟩, hr⟩,
      fun ⟨k, x, w, ⟨h₁, h₂⟩, hr⟩ => ⟨k, x, w, h₁, h₂, hr⟩⟩ p₁,
    Iff.trans ⟨fun ⟨k, k', hkk, ⟨x, w, h₁, h₂, hr⟩, ⟨x', w', h₁', h₂', hr'⟩⟩ =>
        ⟨k, k', hkk, ⟨x, w, ⟨h₁, h₂⟩, hr⟩, ⟨x', w', ⟨h₁', h₂'⟩, hr'⟩⟩,
      fun ⟨k, k', hkk, ⟨x, w, ⟨h₁, h₂⟩, hr⟩, ⟨x', w', ⟨h₁', h₂'⟩, hr'⟩⟩ =>
        ⟨k, k', hkk, ⟨x, w, h₁, h₂, hr⟩, ⟨x', w', h₁', h₂', hr'⟩⟩⟩ p₂⟩

/-- **The stars of `⟨id, F⟩` whose output is inside the guard `pair(P, Q)` are the stars of `F`
inside the joint pattern `pair(P, Q)`** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): `hits_pairingLeft` with the pairing in the other order, at an atom `d` of sort `A × B`.
The keyed pairing, counted through the identity's one star as first factor
(`hit_keyedPairing_snd_oneStar`). No `HMGU`. -/
theorem hits_pairingRight (ha : κ a = some A) (hb : κ b = some B) (hd : κ d = some (.prod A B))
    (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hP₁ : SelectedPairingExecution a (oneStarArrow X X) F P₁) :
    PerStarArrow κ a d P₁ ∧
      (WindowHit κ a d P₁ (genericCtx A) X Γ (pairTerm P Q) ↔
        JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
      (WindowHitTwice κ a d P₁ (genericCtx A) X Γ (pairTerm P Q) ↔
        JointWindowHitTwice κ a b F Γ (pairTerm P Q)) := by
  obtain ⟨hP₁p, key, hk⟩ := keyedPairing_of_selected ha ha hb hd (perStarArrow_identity ha) hF hP₁
  obtain ⟨p₁, p₂⟩ := hit_keyedPairing_snd_oneStar hk
    (fun l _ _ hr => occurs_oneStarArrow.mp hr.occurs)
    (fun x w => InstanceSet genSignature (genericCtx A) X x ∧
      InstanceSet genSignature Γ (pairTerm P Q) w)
  rw [pairTransportFst_identity_guard ha hP] at p₁ p₂
  exact ⟨hP₁p,
    Iff.trans ⟨fun ⟨k, x, w, h₁, h₂, hr⟩ => ⟨k, x, w, ⟨h₁, h₂⟩, hr⟩,
      fun ⟨k, x, w, ⟨h₁, h₂⟩, hr⟩ => ⟨k, x, w, h₁, h₂, hr⟩⟩ p₁,
    Iff.trans ⟨fun ⟨k, k', hkk, ⟨x, w, h₁, h₂, hr⟩, ⟨x', w', h₁', h₂', hr'⟩⟩ =>
        ⟨k, k', hkk, ⟨x, w, ⟨h₁, h₂⟩, hr⟩, ⟨x', w', ⟨h₁', h₂'⟩, hr'⟩⟩,
      fun ⟨k, k', hkk, ⟨x, w, ⟨h₁, h₂⟩, hr⟩, ⟨x', w', ⟨h₁', h₂'⟩, hr'⟩⟩ =>
        ⟨k, k', hkk, ⟨x, w, h₁, h₂, hr⟩, ⟨x', w', h₁', h₂', hr'⟩⟩⟩ p₂⟩

/-- **The stars of `⟨F, id⟩` inside the joint pattern `pair(P, pair(Q, P))` are the stars of `F`
inside `pair(P, Q)`** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): for a per-star
arrow `F : A → B` between generated types, an atom `d` of sort `B × A`, and typed patterns `P` of
`T_A` and `Q` of `T_B` under one context, every selected pairing `P₁` of `F` with the identity is a
per-star arrow `A → B × A` that hits the pattern `pair(P, pair(Q, P))` of `A × (B × A)`, which
repeats the input's pattern, once, and twice, as `F` hits `pair(P, Q)`. The keyed pairing, counted
through the identity's one star (`hit_keyedPairing_fst_oneStar`): the pattern's window, pulled back
along that star, is the window of `pair(P, Q)`. So a reading context around a pairing with the
identity reads `F` again. No `HMGU`. -/
theorem jointHits_pairingLeft (ha : κ a = some A) (hb : κ b = some B)
    (hd : κ d = some (.prod B A)) (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hP₁ : SelectedPairingExecution a F (oneStarArrow X X) P₁) :
    PerStarArrow κ a d P₁ ∧
      (JointWindowHit κ a d P₁ Γ (pairTerm P (pairTerm Q P)) ↔
        JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
      (JointWindowHitTwice κ a d P₁ Γ (pairTerm P (pairTerm Q P)) ↔
        JointWindowHitTwice κ a b F Γ (pairTerm P Q)) := by
  obtain ⟨hP₁p, key, hk⟩ := keyedPairing_of_selected ha hb ha hd hF (perStarArrow_identity ha) hP₁
  obtain ⟨p₁, p₂⟩ := hit_keyedPairing_fst_oneStar hk
    (fun l _ _ hr => occurs_oneStarArrow.mp hr.occurs)
    (jointWindow Γ (pairTerm P (pairTerm Q P)))
  have hwin : pairTransportSnd κ a a (oneStarArrow X X) 0
      (jointWindow Γ (pairTerm P (pairTerm Q P))) = jointWindow Γ (pairTerm P Q) := by
    funext x₀ e₁
    refine propext ⟨?_, fun hw => ?_⟩
    · rintro ⟨e₂, hid, hinst⟩
      obtain ⟨-, -, rfl⟩ := (starRelates_identity_iff ha _ _).mp hid
      obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hinst
      rw [subst_pairTerm] at h2
      exact instanceSet_pair_iff.mpr ⟨σ, hσ, h1, (pairTerm_inj h2).1⟩
    · obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hw
      have hx₀ : IsValue genSignature A x₀ := h1 ▸ isValue_subst_of_closedSorted hσ hP
      refine ⟨x₀, (starRelates_identity_iff ha _ _).mpr ⟨rfl, hx₀, rfl⟩,
        instanceSet_pair_iff.mpr ⟨σ, hσ, h1, ?_⟩⟩
      rw [subst_pairTerm, h2, h1]
  rw [hwin] at p₁ p₂
  exact ⟨hP₁p, p₁, p₂⟩

end PairingWithIdentity

/-! ## What a result of a reading context says of the arrow

The facts on a result that the proofs carry, stated on #526's windows (`HitOnce`, `HitTwice` at
the window of the pair `(c, c')`); the specification's `ReadsJointWindow` states them on the
stars of the result, with the verdicts. -/

section Reading

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b d : Nat}
  {A B : CaseSort genSignature.Base} {F F' E E' : RawConstellation signature}
  {Γ : SortCtx genSignature} {P Q c c' : Term signature} {n : Nat}

/-- **`E` is pointed at `(c, c')` and hits it as `F` hits the joint pattern `pair(P, Q)`, with
`n` copies of the point** (support; ledger S0.sequent): `E` is a per-star arrow at `(a, b)`; each
of its stars relates `c` to `c'` only; it has a star at `(c, c')` iff some star of `F` hits
`pair(P, Q)`; with one copy it has two distinct stars there iff two distinct stars of `F` hit it;
and with two copies or more it has two distinct stars there as soon as one star of `F` hits it.
The form in which the two reading contexts are counted, and from which
`PairingContextReading.ReadsJointWindow` and the two tests by the pole follow. -/
def PointedHits (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F : RawConstellation signature) (Γ : SortCtx genSignature) (P Q c c' : Term signature)
    (n : Nat) (E : RawConstellation signature) : Prop :=
  PerStarArrow κ a b E ∧
    (∀ o x₀ z, StarRelates κ a b E o x₀ z → x₀ = c ∧ z = c') ∧
    (HitOnce κ a b E (pointWindow c c') ↔ JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
    (n = 1 → (HitTwice κ a b E (pointWindow c c') ↔
      JointWindowHitTwice κ a b F Γ (pairTerm P Q))) ∧
    (2 ≤ n → JointWindowHit κ a b F Γ (pairTerm P Q) → HitTwice κ a b E (pointWindow c c'))

/-- **The results of the reading context with the hole on the left are pointed, and hit their
point as the arrow hits the joint pattern** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire; the review of #537, item 7): for a per-star arrow `F : A → B` between generated types,
an atom `d` of sort `B × A`, typed patterns `P` of `T_A` and `Q` of `T_B` under one context,
closed values `c` of `A` and `c'` of `B`, and `n ≥ 1` copies of the point, every result of
`ReadsLeft` has `PointedHits`. The pairing with the identity turns the joint pattern into the
rectangle of the variable of `A` and of the guard `pair(Q, P)` (`hits_pairingLeft`), which the
closed endpoints count (`hits_closedEndpointsAt`). With or without stars in `F`; no `HMGU`. -/
theorem pointedHits_readsLeft (ha : κ a = some A) (hb : κ b = some B)
    (hd : κ d = some (.prod B A)) (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hQ : InT genSignature Γ B Q) (hc : IsValue genSignature A c)
    (hc' : IsValue genSignature B c') (hn : 0 < n) (hE : ReadsLeft a d n c c' P Q F E) :
    PointedHits κ a b F Γ P Q c c' n E := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hE⟩ := hE
  obtain ⟨hP₁p, w₁, w₂⟩ := hits_pairingLeft (Q := Q) ha hb hd hF hP hP₁
  obtain ⟨hEp, hpt, h₁, h₂, h₃⟩ := hits_closedEndpointsAt (dom := List.replicate n c) ha hd hb hc
    hc' (fun _ hg => List.eq_of_mem_replicate hg) (by rw [List.length_replicate]; exact hn)
    (inT_genericPoint (sortInhabited_gen A)) (.pair hQ hP) hP₁p hQ₁ hE
  rw [List.length_replicate] at h₂ h₃
  exact ⟨hEp, hpt, h₁.trans w₁, fun h1 => (h₂ h1).trans w₂, fun h2 hh => h₃ h2 (w₁.mpr hh)⟩

/-- **The results of the reading context with the hole on the right are pointed, and hit their
point as the arrow hits the joint pattern** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire; the review of #537, item 7: "Also support the opposite-order product atom A×B"):
`pointedHits_readsLeft` with the pairing `⟨id, F⟩`, at an atom `d` of sort `A × B`, and the guard
`pair(P, Q)` (`hits_pairingRight`). No `HMGU`. -/
theorem pointedHits_readsRight (ha : κ a = some A) (hb : κ b = some B)
    (hd : κ d = some (.prod A B)) (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hQ : InT genSignature Γ B Q) (hc : IsValue genSignature A c)
    (hc' : IsValue genSignature B c') (hn : 0 < n) (hE : ReadsRight a d n c c' P Q F E) :
    PointedHits κ a b F Γ P Q c c' n E := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hE⟩ := hE
  obtain ⟨hP₁p, w₁, w₂⟩ := hits_pairingRight (Q := Q) ha hb hd hF hP hP₁
  obtain ⟨hEp, hpt, h₁, h₂, h₃⟩ := hits_closedEndpointsAt (dom := List.replicate n c) ha hd hb hc
    hc' (fun _ hg => List.eq_of_mem_replicate hg) (by rw [List.length_replicate]; exact hn)
    (inT_genericPoint (sortInhabited_gen A)) (.pair hP hQ) hP₁p hQ₁ hE
  rw [List.length_replicate] at h₂ h₃
  exact ⟨hEp, hpt, h₁.trans w₁, fun h1 => (h₂ h1).trans w₂, fun h2 hh => h₃ h2 (w₁.mpr hh)⟩

/-- **A pointed result reads the joint pattern** (support; ledger S0.sequent): `PointedHits`
gives the specification's `ReadsJointWindow`. Each star of a per-star arrow between generated
types relates some pair (`exists_starRelates_of_occurs`), here `(c, c')`, so the stars of the
result are its stars at that pair; the verdicts are those of an arrow all of whose stars relate
one pair (`pointed_arrow_cases`), an arrow with ill-shaped splits failing every test
(`not_psh_of_not_splitsWellShaped`). The verdict "several" is the universe's split condition: no
count of shadow classes is taken. -/
theorem readsJointWindow_of_pointedHits (ha : κ a = some A) (hb : κ b = some B)
    (h : PointedHits κ a b F Γ P Q c c' n E) : ReadsJointWindow κ a b F Γ P Q c c' n E := by
  obtain ⟨hEp, hpt, h₁, h₂, h₃⟩ := h
  have hin : ∀ {o : Nat}, Occurs E o → StarRelates κ a b E o c c' := fun {o} ho => by
    obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hEp ho
    obtain ⟨rfl, rfl⟩ := hpt o x₀ z hr
    exact hr
  have occ₁ : (∃ o, Occurs E o) ↔ HitOnce κ a b E (pointWindow c c') :=
    ⟨fun ⟨o, ho⟩ => ⟨o, starHits_pointWindow_iff.mpr (hin ho)⟩, fun ⟨o, ho⟩ => ⟨o, ho.occurs⟩⟩
  have occ₂ : (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ↔
      HitTwice κ a b E (pointWindow c c') :=
    ⟨fun ⟨o, o', hoo, ho, ho'⟩ => ⟨o, o', hoo, starHits_pointWindow_iff.mpr (hin ho),
        starHits_pointWindow_iff.mpr (hin ho')⟩,
      fun ⟨o, o', hoo, ho, ho'⟩ => ⟨o, o', hoo, ho.occurs, ho'.occurs⟩⟩
  obtain ⟨c₀, c₁, c₂⟩ := pointed_arrow_cases ha hb hEp hpt
  refine ⟨hEp, fun o ho x₀ z => ⟨hpt o x₀ z, ?_⟩, occ₁.trans h₁, fun h1 => occ₂.trans (h₂ h1),
    fun h2 hh => occ₂.mpr (h₃ h2 hh), fun hno => c₀ fun hh => hno (h₁.mp hh),
    fun h1 hh hno => c₁ (h₁.mpr hh) fun h' => hno ((h₂ h1).mp h'),
    fun hh _ => not_psh_of_not_splitsWellShaped (c₂ (occ₂.mp hh))⟩
  rintro ⟨rfl, rfl⟩
  exact hin ho

/-- **With one copy, the pole reads "two distinct stars hit" alike** (generated; ledger G1.eqc,
given S0.*): two pointed results, of `F` and of `F'`, at one joint pattern and one pair
`(c, c')`, with one copy of the point, that are `≃_c`, come from arrows of which two distinct
stars hit the pattern alike (`hitTwice_iff_of_equivC_pointed`): an ill-split arrow is `≃_c`
neither to the empty constellation nor to an R_c-shaped arrow with a star. -/
theorem hitTwice_iff_of_pointedHits (ha : κ a = some A) (hb : κ b = some B)
    (h : PointedHits κ a b F Γ P Q c c' 1 E) (h' : PointedHits κ a b F' Γ P Q c c' 1 E')
    (heq : EquivC (arrowLocation κ a b) E E') :
    JointWindowHitTwice κ a b F Γ (pairTerm P Q) ↔
      JointWindowHitTwice κ a b F' Γ (pairTerm P Q) := by
  obtain ⟨hEp, hpt, -, t₂, -⟩ := h
  obtain ⟨hEp', hpt', -, t₂', -⟩ := h'
  exact (t₂ rfl).symm.trans ((hitTwice_iff_of_equivC_pointed ha hb hEp hEp' hpt hpt' heq).trans
    (t₂' rfl))

/-- **With two copies, the pole reads "some star hits" alike** (generated; ledger G1.eqc, given
S0.*): two pointed results, of `F` and of `F'`, at one joint pattern and one pair `(c, c')`, with
two copies of the point, that are `≃_c`, come from arrows of which some star hits the pattern
alike (`hitOnce_iff_of_equivC_doubled`): a result with a star has two, and is ill-split, and the
empty constellation is `≃_c` to no ill-split arrow. -/
theorem hit_iff_of_pointedHits_doubled (ha : κ a = some A) (hb : κ b = some B)
    (h : PointedHits κ a b F Γ P Q c c' 2 E) (h' : PointedHits κ a b F' Γ P Q c c' 2 E')
    (heq : EquivC (arrowLocation κ a b) E E') :
    JointWindowHit κ a b F Γ (pairTerm P Q) ↔ JointWindowHit κ a b F' Γ (pairTerm P Q) := by
  obtain ⟨hEp, hpt, o₁, -, d₂⟩ := h
  obtain ⟨hEp', hpt', o₁', -, d₂'⟩ := h'
  exact o₁.symm.trans ((hitOnce_iff_of_equivC_doubled ha hb hEp hEp' hpt hpt'
    (fun hh => d₂ (Nat.le_refl 2) (o₁.mp hh)) (fun hh => d₂' (Nat.le_refl 2) (o₁'.mp hh))
    heq).trans o₁')

/-- **The reading context with the hole on the left has a result, with principal unifiers**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU): under `HMGU`, for a
per-star arrow `F : A → B` between generated types, with or without a star, and any number of
copies, a selected pairing of `F` with the identity (`selectedPairingsExist_holds`) and the two
selected composites around it (`exists_closedEndpointsAt`). `HMGU` enters here only. -/
theorem exists_readsLeft (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hd : κ d = some (.prod B A)) (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hQ : InT genSignature Γ B Q) (hc : IsValue genSignature A c)
    (hc' : IsValue genSignature B c') (n : Nat) : ∃ E, ReadsLeft a d n c c' P Q F E := by
  obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ a b a d A B A ha hb ha hd F _ hF
    (perStarArrow_identity ha)
  obtain ⟨P₁, hP₁⟩ := hex hMGU
  obtain ⟨Q₁, E, hQ₁, hE⟩ := exists_closedEndpointsAt hMGU ha hd hb hc hc' (.pair hQ hP)
    (hall P₁ hP₁).1 n
  exact ⟨E, P₁, Q₁, hP₁, hQ₁, hE⟩

/-- **The reading context with the hole on the right has a result, with principal unifiers**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU): `exists_readsLeft` with
the pairing `⟨id, F⟩`, at an atom of sort `A × B`. `HMGU` enters here only. -/
theorem exists_readsRight (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hd : κ d = some (.prod A B)) (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hQ : InT genSignature Γ B Q) (hc : IsValue genSignature A c)
    (hc' : IsValue genSignature B c') (n : Nat) : ∃ E, ReadsRight a d n c c' P Q F E := by
  obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ a a b d A A B ha ha hb hd _ F
    (perStarArrow_identity ha) hF
  obtain ⟨P₁, hP₁⟩ := hex hMGU
  obtain ⟨Q₁, E, hQ₁, hE⟩ := exists_closedEndpointsAt hMGU ha hd hb hc hc' (.pair hP hQ)
    (hall P₁ hP₁).1 n
  exact ⟨E, P₁, Q₁, hP₁, hQ₁, hE⟩

end Reading

/-! ## Separation, and the invariant from related results

Two lemmas that do not name the pairing's order: each takes the relation "`E` is a result at `G`"
of a reading context, with what is proved of it. So (R2) and (R3), and the two cases of (R4) and
(R5), are each proved once. -/

section Separation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **Separation, for either reading context** (generated; ledger G1.eqc, given S0.*): let
`Rd n c c' P Q` relate a per-star arrow to its results in a reading context with `n` copies of
the point, all of which are pointed and hit their point as the arrow hits `pair(P, Q)`
(`PointedHits`), and which exist under `HMGU`. Then for per-star arrows `F` and `F'`:
- results that are `≃_c` come from arrows with "two distinct stars hit" alike, with one copy
  (`hitTwice_iff_of_pointedHits`), and with "some star hits" alike, with two
  (`hit_iff_of_pointedHits_doubled`);
- if `F` and `F'` do not have the same capped hitting function on joint patterns, they differ at
  some typed pattern of `A × B` (classically), which has the window of a pair `pair(P, Q)` under
  one context (`exists_pair_of_jointPattern`); if they differ there on "two distinct stars", one
  copy separates them, and otherwise they differ on "some star" and two copies do, for all closed
  values `c` and `c'`.

`HMGU` is a hypothesis of the existence clause only. -/
theorem separation_of_pointedHits (ha : κ a = some A) (hb : κ b = some B)
    {Rd : Nat → Term signature → Term signature → Term signature → Term signature →
      RawConstellation signature → RawConstellation signature → Prop}
    (hits : ∀ {G E : RawConstellation signature} {Γ : SortCtx genSignature}
      {P Q c c' : Term signature} {n : Nat}, PerStarArrow κ a b G → InT genSignature Γ A P →
      InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' → 0 < n →
      Rd n c c' P Q G E → PointedHits κ a b G Γ P Q c c' n E)
    (hex : HMGU → ∀ {G : RawConstellation signature} {Γ : SortCtx genSignature}
      {P Q c c' : Term signature} (n : Nat), PerStarArrow κ a b G → InT genSignature Γ A P →
      InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
      ∃ E, Rd n c c' P Q G E)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') :
    (∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
      (∀ E E', Rd 1 c c' P Q F E → Rd 1 c c' P Q F' E' → EquivC (arrowLocation κ a b) E E' →
        (JointWindowHitTwice κ a b F Γ (pairTerm P Q) ↔
          JointWindowHitTwice κ a b F' Γ (pairTerm P Q))) ∧
      ∀ E E', Rd 2 c c' P Q F E → Rd 2 c c' P Q F' E' → EquivC (arrowLocation κ a b) E E' →
        (JointWindowHit κ a b F Γ (pairTerm P Q) ↔
          JointWindowHit κ a b F' Γ (pairTerm P Q))) ∧
    (¬ SameJointHitting κ a b F F' →
      ∃ (Γ : SortCtx genSignature) (P Q : Term signature) (n : Nat), InT genSignature Γ A P ∧
        InT genSignature Γ B Q ∧ (n = 1 ∨ n = 2) ∧
        ∀ c c', IsValue genSignature A c → IsValue genSignature B c' →
          (∀ E E', Rd n c c' P Q F E → Rd n c c' P Q F' E' →
            ¬ EquivC (arrowLocation κ a b) E E') ∧
          (HMGU → ∃ E E', Rd n c c' P Q F E ∧ Rd n c c' P Q F' E')) := by
  have key : ∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
      (∀ E E', Rd 1 c c' P Q F E → Rd 1 c c' P Q F' E' → EquivC (arrowLocation κ a b) E E' →
        (JointWindowHitTwice κ a b F Γ (pairTerm P Q) ↔
          JointWindowHitTwice κ a b F' Γ (pairTerm P Q))) ∧
      ∀ E E', Rd 2 c c' P Q F E → Rd 2 c c' P Q F' E' → EquivC (arrowLocation κ a b) E E' →
        (JointWindowHit κ a b F Γ (pairTerm P Q) ↔
          JointWindowHit κ a b F' Γ (pairTerm P Q)) :=
    fun Γ P Q c c' hP hQ hc hc' =>
      ⟨fun E E' hE hE' heq => hitTwice_iff_of_pointedHits ha hb
          (hits hF hP hQ hc hc' Nat.one_pos hE) (hits hF' hP hQ hc hc' Nat.one_pos hE') heq,
        fun E E' hE hE' heq => hit_iff_of_pointedHits_doubled ha hb
          (hits hF hP hQ hc hc' Nat.two_pos hE) (hits hF' hP hQ hc hc' Nat.two_pos hE') heq⟩
  refine ⟨key, fun hn => ?_⟩
  -- a joint pattern at which the two differ
  obtain ⟨A', hn⟩ := Classical.not_forall.mp hn
  obtain ⟨B', hn⟩ := Classical.not_forall.mp hn
  obtain ⟨ha', hn⟩ := Classical.not_imp.mp hn
  obtain ⟨hb', hn⟩ := Classical.not_imp.mp hn
  obtain ⟨Γ, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨W, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨hW, hdiff⟩ := Classical.not_imp.mp hn
  obtain rfl : A' = A := Option.some.inj (ha'.symm.trans ha)
  obtain rfl : B' = B := Option.some.inj (hb'.symm.trans hb)
  obtain ⟨Γ', P, Q, hP, hQ, hiff⟩ := exists_pair_of_jointPattern hW
  have hfun : jointWindow Γ W = jointWindow Γ' (pairTerm P Q) :=
    funext fun x₀ => funext fun z => propext (hiff x₀ z)
  have hdiff' : ¬ ((JointWindowHit κ a b F Γ' (pairTerm P Q) ↔
      JointWindowHit κ a b F' Γ' (pairTerm P Q)) ∧
      (JointWindowHitTwice κ a b F Γ' (pairTerm P Q) ↔
        JointWindowHitTwice κ a b F' Γ' (pairTerm P Q))) := fun h => hdiff (by
    show SameHitsAt κ a b F F' (jointWindow Γ W)
    rw [hfun]
    exact h)
  by_cases htw : JointWindowHitTwice κ a b F Γ' (pairTerm P Q) ↔
      JointWindowHitTwice κ a b F' Γ' (pairTerm P Q)
  · -- they differ on "some star": the point twice
    refine ⟨Γ', P, Q, 2, hP, hQ, .inr rfl, fun c c' hc hc' =>
      ⟨fun E E' hE hE' heq => hdiff' ⟨(key Γ' P Q c c' hP hQ hc hc').2 E E' hE hE' heq, htw⟩,
        fun hMGU => ?_⟩⟩
    obtain ⟨E, hE⟩ := hex hMGU 2 hF hP hQ hc hc'
    obtain ⟨E', hE'⟩ := hex hMGU 2 hF' hP hQ hc hc'
    exact ⟨E, E', hE, hE'⟩
  · -- they differ on "two distinct stars": the point once
    refine ⟨Γ', P, Q, 1, hP, hQ, .inl rfl, fun c c' hc hc' =>
      ⟨fun E E' hE hE' heq => htw ((key Γ' P Q c c' hP hQ hc hc').1 E E' hE hE' heq),
        fun hMGU => ?_⟩⟩
    obtain ⟨E, hE⟩ := hex hMGU 1 hF hP hQ hc hc'
    obtain ⟨E', hE'⟩ := hex hMGU 1 hF' hP hQ hc hc'
    exact ⟨E, E', hE, hE'⟩

/-- **The invariant, from `≃_c` results at every joint pattern, with one copy and with two**
(generated; ledger G1.eqc, given S0.*): if, for every pair of typed patterns `P` of `T_A` and `Q`
of `T_B` under one context, and for one copy of the point and for two, `F` and `F'` have pointed
results (`PointedHits`), at some pair of closed values, that are `≃_c`, then `F` and `F'` have
the same capped hitting function on joint patterns. One copy gives "two distinct stars" alike
and two copies give "some star" alike; every joint pattern has the window of such a pair
(`exists_pair_of_jointPattern`). The step from the contexts to the invariant in (R4) and (R5). -/
theorem sameJointHitting_of_pointedHits (ha : κ a = some A) (hb : κ b = some B)
    (h : ∀ (Γ : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q → ∀ n, n = 1 ∨ n = 2 →
      ∃ c c' E E', PointedHits κ a b F Γ P Q c c' n E ∧ PointedHits κ a b F' Γ P Q c c' n E' ∧
        EquivC (arrowLocation κ a b) E E') :
    SameJointHitting κ a b F F' := by
  intro A' B' ha' hb' Γ W hW
  obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
  obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
  obtain ⟨Γ', P, Q, hP, hQ, hiff⟩ := exists_pair_of_jointPattern hW
  have hfun : jointWindow Γ W = jointWindow Γ' (pairTerm P Q) :=
    funext fun x₀ => funext fun z => propext (hiff x₀ z)
  obtain ⟨c₁, c₁', E₁, E₁', p₁, p₁', e₁⟩ := h Γ' P Q hP hQ 1 (.inl rfl)
  obtain ⟨c₂, c₂', E₂, E₂', p₂, p₂', e₂⟩ := h Γ' P Q hP hQ 2 (.inr rfl)
  show SameHitsAt κ a b F F' (jointWindow Γ W)
  rw [hfun]
  exact ⟨hit_iff_of_pointedHits_doubled ha hb p₂ p₂' e₂,
    hitTwice_iff_of_pointedHits ha hb p₁ p₁' e₁⟩

end Separation

end PairingContextReading

open PairingContextReading

/-! ## (R1) to (R3), proved -/

/-- **(R1), proved: the reading context with closed endpoints reads the capped count at a joint
pattern** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`jointWindowReadClosedEndpoints`): the three pieces are per-star arrows
(`PairingContextReading.perStarArrow_identity`, `PairingContextReading.perStarArrow_closedPoint`,
`PairingContextReading.perStarArrow_closedGuard`); every result is pointed and hits its point as
`F` hits the joint pattern (`PairingContextReading.pointedHits_readsLeft`), which is the reading
on the stars of the result, with its verdicts
(`PairingContextReading.readsJointWindow_of_pointedHits`); and a result exists under `HMGU`
(`PairingContextReading.exists_readsLeft`). No atom of sort `1`. `HMGU` is a hypothesis of the
existence clause only. -/
theorem jointWindowReadClosedEndpoints_holds : jointWindowReadClosedEndpoints :=
  fun _ _ _ _ _ _ ha hb hd _ hF _ _ _ _ _ hP hQ hc hc' =>
    ⟨perStarArrow_identity ha, fun n => perStarArrow_closedPoint ha hc n,
      perStarArrow_closedGuard hd hb (.pair hQ hP) hc',
      fun _ _ hn hE => readsJointWindow_of_pointedHits ha hb
        (pointedHits_readsLeft ha hb hd hF hP hQ hc hc' hn hE),
      fun hMGU n => exists_readsLeft hMGU ha hb hd hF hP hQ hc hc' n⟩

/-- **(R2), proved: arrows that differ at a joint pattern are separated, with closed endpoints**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`jointHittingSeparationClosedEndpoints`): `PairingContextReading.separation_of_pointedHits` at
the reading context with the hole on the left, whose results are pointed
(`PairingContextReading.pointedHits_readsLeft`) and exist under `HMGU`
(`PairingContextReading.exists_readsLeft`). The pole's two tests are #537's
(`PairingContexts.hitTwice_iff_of_equivC_pointed`,
`PairingContexts.hitOnce_iff_of_equivC_doubled`). The atoms used are `a`, `b` and `d` of sort
`B × A`. -/
theorem jointHittingSeparationClosedEndpoints_holds : jointHittingSeparationClosedEndpoints :=
  fun _ a _ d _ _ ha hb hd _ _ hF hF' =>
    separation_of_pointedHits ha hb
      (Rd := fun n c c' P Q G E => ReadsLeft a d n c c' P Q G E)
      (fun hG hP hQ hc hc' hn hE => pointedHits_readsLeft ha hb hd hG hP hQ hc hc' hn hE)
      (fun hMGU _ _ _ _ _ _ n hG hP hQ hc hc' =>
        exists_readsLeft hMGU ha hb hd hG hP hQ hc hc' n) hF hF'

/-- **(R3), proved: the reading, with the pairing in the other order** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`jointWindowReadClosedEndpointsRight`): as (R1), with
`PairingContextReading.pointedHits_readsRight` and `PairingContextReading.exists_readsRight`, at
an atom of sort `A × B`. -/
theorem jointWindowReadClosedEndpointsRight_holds : jointWindowReadClosedEndpointsRight :=
  fun _ _ _ _ _ _ ha hb hd _ hF _ _ _ _ _ hP hQ hc hc' =>
    ⟨perStarArrow_identity ha, fun n => perStarArrow_closedPoint ha hc n,
      perStarArrow_closedGuard hd hb (.pair hP hQ) hc',
      fun _ _ hn hE => readsJointWindow_of_pointedHits ha hb
        (pointedHits_readsRight ha hb hd hF hP hQ hc hc' hn hE),
      fun hMGU n => exists_readsRight hMGU ha hb hd hF hP hQ hc hc' n⟩

/-- **(R3), proved: the separation, with the pairing in the other order** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`jointHittingSeparationClosedEndpointsRight`): as (R2), at the reading context with the hole on
the right. The atoms used are `a`, `b` and `d` of sort `A × B`. -/
theorem jointHittingSeparationClosedEndpointsRight_holds :
    jointHittingSeparationClosedEndpointsRight :=
  fun _ a _ d _ _ ha hb hd _ _ hF hF' =>
    separation_of_pointedHits ha hb
      (Rd := fun n c c' P Q G E => ReadsRight a d n c c' P Q G E)
      (fun hG hP hQ hc hc' hn hE => pointedHits_readsRight ha hb hd hG hP hQ hc hc' hn hE)
      (fun hMGU _ _ _ _ _ _ n hG hP hQ hc hc' =>
        exists_readsRight hMGU ha hb hd hG hP hQ hc hc' n) hF hF'

namespace PairingContextReading

/-! ## The two reading contexts as contexts of the grammar, and the typed contexts -/

section Grammar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b d : Nat}
  {A B : CaseSort genSignature.Base} {F : RawConstellation signature}
  {Γ : SortCtx genSignature} {P Q c c' : Term signature}

/-- **The reading context with the hole on the left, as a context of the grammar** (support;
ledger S0.interface): a composition behind with the guard `[+i(pair(Q, P)), −o(c')]`, around a
composition in front with the point `closedPoint n c`, around the pairing `⟨□, id⟩`, around the
hole. A context from `(a, b)` to `(a, b)`, of depth three, with one hole. -/
def leftContext (ha : κ a = some A) (hb : κ b = some B) (hd : κ d = some (.prod B A))
    (hP : InT genSignature Γ A P) (hQ : InT genSignature Γ B Q)
    (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c') (n : Nat) :
    Context κ a b a b :=
  .compRight b B (oneStarArrow (pairTerm Q P) c') hb
    (perStarArrow_closedGuard hd hb (.pair hQ hP) hc')
    (.compLeft a A (closedPoint n c) ha (perStarArrow_closedPoint ha hc n)
      (.pairLeft a d B A (oneStarArrow X X) hb ha hd (perStarArrow_identity ha) .hole))

/-- **The reading context with the hole on the right, as a context of the grammar** (support;
ledger S0.interface): as `leftContext`, with the pairing `⟨id, □⟩`, at an atom of sort `A × B`,
and the guard `[+i(pair(P, Q)), −o(c')]`. -/
def rightContext (ha : κ a = some A) (hb : κ b = some B) (hd : κ d = some (.prod A B))
    (hP : InT genSignature Γ A P) (hQ : InT genSignature Γ B Q)
    (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c') (n : Nat) :
    Context κ a b a b :=
  .compRight b B (oneStarArrow (pairTerm P Q) c') hb
    (perStarArrow_closedGuard hd hb (.pair hP hQ) hc')
    (.compLeft a A (closedPoint n c) ha (perStarArrow_closedPoint ha hc n)
      (.pairRight a d B A (oneStarArrow X X) hb ha hd (perStarArrow_identity ha) .hole))

/-- **What `leftContext` sends an arrow to: the results of `ReadsLeft`** (support; ledger
S0.interface), by definition of `Context.Sends`, former by former. -/
theorem sends_leftContext (ha : κ a = some A) (hb : κ b = some B) (hd : κ d = some (.prod B A))
    (hP : InT genSignature Γ A P) (hQ : InT genSignature Γ B Q)
    (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c') (n : Nat)
    (F E : RawConstellation signature) :
    (leftContext ha hb hd hP hQ hc hc' n).Sends F E ↔ ReadsLeft a d n c c' P Q F E := by
  constructor
  · rintro ⟨Q₁, ⟨P₁, ⟨F₀, hF₀, hP₁⟩, hQ₁⟩, hE⟩
    obtain rfl : F₀ = F := hF₀
    exact ⟨P₁, Q₁, hP₁, hQ₁, hE⟩
  · rintro ⟨P₁, Q₁, hP₁, hQ₁, hE⟩
    exact ⟨Q₁, ⟨P₁, ⟨F, rfl, hP₁⟩, hQ₁⟩, hE⟩

/-- **What `rightContext` sends an arrow to: the results of `ReadsRight`** (support; ledger
S0.interface), by definition of `Context.Sends`. -/
theorem sends_rightContext (ha : κ a = some A) (hb : κ b = some B) (hd : κ d = some (.prod A B))
    (hP : InT genSignature Γ A P) (hQ : InT genSignature Γ B Q)
    (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c') (n : Nat)
    (F E : RawConstellation signature) :
    (rightContext ha hb hd hP hQ hc hc' n).Sends F E ↔ ReadsRight a d n c c' P Q F E := by
  constructor
  · rintro ⟨Q₁, ⟨P₁, ⟨F₀, hF₀, hP₁⟩, hQ₁⟩, hE⟩
    obtain rfl : F₀ = F := hF₀
    exact ⟨P₁, Q₁, hP₁, hQ₁, hE⟩
  · rintro ⟨P₁, Q₁, hP₁, hQ₁, hE⟩
    exact ⟨Q₁, ⟨P₁, ⟨F, rfl, hP₁⟩, hQ₁⟩, hE⟩

/-- **Every context has a result at a per-star arrow between generated types, and that result is
one, with principal unifiers** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #537, item 6: "Export Context.Sends existence and closure for every typed
context under HMGU by induction"): under `HMGU`, by induction on the context. The hole sends `F`
to itself. Around a context whose result `E₁` is a per-star arrow between generated types, a
composition has a selected composite (`exists_selected_perStar`), which is a per-star arrow
(`keyedJoin_of_selected`), and a pairing has a selected pairing, which is one
(`selectedPairingsExist_holds`). `HMGU` is the hypothesis of existence at each former. -/
theorem exists_sends (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) :
    ∀ {a' b' : Nat} (C : Context κ a b a' b'), ∃ E, C.Sends F E ∧
      ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' E := by
  intro a' b' C
  induction C with
  | hole => exact ⟨F, rfl, A, B, ha, hb, hF⟩
  | compLeft x' U p hx hp C ih =>
      obtain ⟨E₁, h₁, A', B', ha', hb', hE₁⟩ := ih
      obtain ⟨E, hE⟩ := exists_selected_perStar hMGU hx ha' hb' hp hE₁
      exact ⟨E, ⟨E₁, h₁, hE⟩, U, B', hx, hb', (keyedJoin_of_selected hx ha' hb' hp hE₁ hE).1⟩
  | compRight c V g hc hh C ih =>
      obtain ⟨E₁, h₁, A', B', ha', hb', hE₁⟩ := ih
      obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha' hb' hc hE₁ hh
      exact ⟨E, ⟨E₁, h₁, hE⟩, A', V, ha', hc, (keyedJoin_of_selected ha' hb' hc hE₁ hh hE).1⟩
  | pairLeft c d B'' V G hb'' hc hd hG C ih =>
      obtain ⟨E₁, h₁, A', B', ha', -, hE₁⟩ := ih
      obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ _ _ c d A' B'' V ha' hb'' hc hd E₁ G
        hE₁ hG
      obtain ⟨E, hE⟩ := hex hMGU
      exact ⟨E, ⟨E₁, h₁, hE⟩, A', .prod B'' V, ha', hd, (hall E hE).1⟩
  | pairRight c d B'' V G hb'' hc hd hG C ih =>
      obtain ⟨E₁, h₁, A', B', ha', -, hE₁⟩ := ih
      obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ _ c _ d A' V B'' ha' hc hb'' hd G E₁
        hG hE₁
      obtain ⟨E, hE⟩ := hex hMGU
      exact ⟨E, ⟨E₁, h₁, hE⟩, A', .prod V B'', ha', hd, (hall E hE).1⟩

end Grammar

end PairingContextReading

/-! ## (R5), the contexts of the grammar; and the typed contexts, proved -/

/-- **(R5), proved: the two reading contexts are contexts of the grammar** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the statement `pairingContextReadingInGrammar`): the
contexts `PairingContextReading.leftContext` and `PairingContextReading.rightContext`, each a
composition behind, around a composition in front, around a pairing, around the hole, which send
an arrow to exactly the results of `ReadsLeft` and of `ReadsRight`
(`PairingContextReading.sends_leftContext`, `PairingContextReading.sends_rightContext`). No
`HMGU`. -/
theorem pairingContextReadingInGrammar_holds : pairingContextReadingInGrammar :=
  fun _ _ _ _ _ _ ha hb _ _ _ _ _ n hP hQ hc hc' =>
    ⟨fun hd => ⟨leftContext ha hb hd hP hQ hc hc' n, sends_leftContext ha hb hd hP hQ hc hc' n⟩,
      fun hd =>
        ⟨rightContext ha hb hd hP hQ hc hc' n, sends_rightContext ha hb hd hP hQ hc hc' n⟩⟩

/-- **Closure, proved: a context sends a per-star arrow between generated types to per-star
arrows between generated types** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire;
the statement `pairingContextClosure`): #537's induction on the context
(`PairingContexts.Context.sameJointHitting_of_sends`), read at `F` against itself: it carries
the typing of the results with the invariant. For every selected execution at each former; no
`HMGU`. -/
theorem pairingContextClosure_holds : pairingContextClosure :=
  fun _ _ _ _ _ ha hb _ hF _ _ C _ hE =>
    let ⟨A', B', ha', hb', hEp, _, _⟩ := PairingContexts.Context.sameJointHitting_of_sends ha hb
      hF hF (fun _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) C hE hE
    ⟨A', B', ha', hb', hEp⟩

/-- **Totality, proved: under `HMGU`, every context has a result at every per-star arrow between
generated types** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
statement `pairingContextTotality`): `PairingContextReading.exists_sends`, by induction
on the context. `HMGU` is the hypothesis of existence of each former's selected execution. -/
theorem pairingContextTotality_holds : pairingContextTotality :=
  fun hMGU _ _ _ _ _ ha hb _ hF _ _ C =>
    let ⟨E, hE, _⟩ := exists_sends hMGU ha hb hF C
    ⟨E, hE⟩

/-- **Witness independence, proved: two results of one context at one per-star arrow are `≃_c`**
(generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement
`pairingContextWitnessIndependence`): #537's soundness (`pairingContextSoundness_holds`) at `F`
against itself, the invariant being reflexive. The relation proved is `≃_c`. No `HMGU`. -/
theorem pairingContextWitnessIndependence_holds : pairingContextWitnessIndependence :=
  fun κ a b A B ha hb F hF a' b' C E E' hE hE' =>
    pairingContextSoundness_holds κ a b A B ha hb F F hF hF
      (fun _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) a' b' C E E' hE hE'

/-- **The typed bundle, proved: on the per-star arrows between generated types, equivalence in every
one-hole context with pairing is reflexive, symmetric and, under `HMGU`, transitive, and the four
formers keep it** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
statement `pairingContextEquivTyped`). Clause by clause, with the hypotheses each takes:
1. reflexive on those arrows: witness independence
   (`pairingContextWitnessIndependence_holds`). No `HMGU`.
2. symmetric: `≃_c` is (`EquivC.symm`). None.
3. transitive through a per-star arrow: the middle arrow has a result in each context
   (`pairingContextTotality_holds`), and `≃_c` is transitive (`EquivC.trans`). **`HMGU`.**
4. the four formers keep it on the typed domain: they keep `PairingContextEquiv` on raw
   constellations (#537's `pairingContextGreatest_holds`, clause 1), and their results at
   per-star arrows between generated types are per-star arrows between generated types
   (`keyedJoin_of_selected`, `PairingContexts.keyedPairing_of_selected`). No `HMGU`.
5. so an equivalence relation on the subtype of the per-star arrows at `(a, b)`: clauses 1 to 3.
   **`HMGU`**, for transitivity.

No atom of sort `1` and no atom of a product sort is used. -/
theorem pairingContextEquivTyped_holds : pairingContextEquivTyped := by
  intro κ
  have hrefl : ∀ (a b : Nat) (A B : CaseSort genSignature.Base)
      (F : RawConstellation signature), κ a = some A → κ b = some B → PerStarArrow κ a b F →
      PairingContextEquiv κ a b F F := fun a b A B F ha hb hF a' b' C E E' hE hE' =>
    pairingContextWitnessIndependence_holds κ a b A B ha hb F hF a' b' C E E' hE hE'
  have hsymm : ∀ (a b : Nat) (F F' : RawConstellation signature),
      PairingContextEquiv κ a b F F' → PairingContextEquiv κ a b F' F :=
    fun a b F F' h a' b' C E E' hE hE' => (h a' b' C E' E hE' hE).symm
  have htrans : HMGU → ∀ (a b : Nat) (A B : CaseSort genSignature.Base)
      (F F' F'' : RawConstellation signature), κ a = some A → κ b = some B →
      PerStarArrow κ a b F' → PairingContextEquiv κ a b F F' →
      PairingContextEquiv κ a b F' F'' → PairingContextEquiv κ a b F F'' :=
    fun hMGU a b A B F F' F'' ha hb hF' h₁ h₂ a' b' C E E'' hE hE'' =>
      let ⟨E', hE'⟩ := pairingContextTotality_holds hMGU κ a b A B ha hb F' hF' a' b' C
      (h₁ a' b' C E E' hE hE').trans (h₂ a' b' C E' E'' hE' hE'')
  obtain ⟨⟨⟨_, kL, kR⟩, kPL, kPR⟩, -, -, -⟩ := pairingContextGreatest_holds κ
  refine ⟨hrefl, hsymm, htrans, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun hMGU a b A B ha hb =>
    ⟨fun F => hrefl a b A B F.1 ha hb F.2, fun {F F'} h => hsymm a b F.1 F'.1 h,
      fun {F F' F''} h₁ h₂ => htrans hMGU a b A B F.1 F'.1 F''.1 ha hb F'.2 h₁ h₂⟩⟩
  · rintro a b F F' ⟨-, -, -, -, h⟩
    exact h a b .hole F F' rfl rfl
  · rintro x a b U p F F' E E' hx hp ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', h⟩ hE hE'
    exact ⟨⟨U, hx⟩, ⟨B, hb⟩, (keyedJoin_of_selected hx ha hb hp hF hE).1,
      (keyedJoin_of_selected hx ha hb hp hF' hE').1, kL x a b U p F F' E E' hx hp h hE hE'⟩
  · rintro a b c C g F F' E E' hc hg ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', h⟩ hE hE'
    exact ⟨⟨A, ha⟩, ⟨C, hc⟩, (keyedJoin_of_selected ha hb hc hF hg hE).1,
      (keyedJoin_of_selected ha hb hc hF' hg hE').1, kR a b c C g F F' E E' hc hg h hE hE'⟩
  · rintro a b c d B C G F F' P P' hb hc hd hG ⟨⟨A, ha⟩, -, hF, hF', h⟩ hP hP'
    exact ⟨⟨A, ha⟩, ⟨_, hd⟩, (PairingContexts.keyedPairing_of_selected ha hb hc hd hF hG hP).1,
      (PairingContexts.keyedPairing_of_selected ha hb hc hd hF' hG hP').1,
      kPL a b c d B C G F F' P P' hb hc hd hG h hP hP'⟩
  · rintro a b c d B C G F F' P P' hb hc hd hG ⟨⟨A, ha⟩, -, hF, hF', h⟩ hP hP'
    exact ⟨⟨A, ha⟩, ⟨_, hd⟩, (PairingContexts.keyedPairing_of_selected ha hc hb hd hG hF hP).1,
      (PairingContexts.keyedPairing_of_selected ha hc hb hd hG hF' hP').1,
      kPR a b c d B C G F F' P P' hb hc hd hG h hP hP'⟩

/-! ## (R4) and (R5), proved -/

/-- **(R4), proved: the greatest clause with no atom of sort `1`** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`jointHittingGreatestClauseClosedEndpoints`): at each pair of typed patterns under one context,
with one copy of the point and with two, and with the generated types' values `genValue` as
closed endpoints, each of the two arrows has a result in the reading context, under `HMGU`
(`PairingContextReading.exists_readsLeft`, or `exists_readsRight` where the atom is of sort
`A × B`). A relation that the four formers keep relates the two results, by its pairing clause at
the identity and then its two composition clauses; so they are `≃_c`, and the invariant follows
(`PairingContextReading.sameJointHitting_of_pointedHits`). **`HMGU`**, for the results to exist;
**an atom of sort `B × A` or of sort `A × B`**, where the pairing lands. No atom of sort `1`. -/
theorem jointHittingGreatestClauseClosedEndpoints_holds :
    jointHittingGreatestClauseClosedEndpoints := by
  intro κ hMGU R hR a b d A B F F' ha hb hd hF hF' hRel
  refine sameJointHitting_of_pointedHits ha hb fun Γ P Q hP hQ n hn => ?_
  have hc := isValue_genValue A
  have hc' := isValue_genValue B
  have hn0 : 0 < n := by
    rcases hn with rfl | rfl
    · exact Nat.one_pos
    · exact Nat.two_pos
  have hid := perStarArrow_identity (κ := κ) ha
  have hpt := perStarArrow_closedPoint (κ := κ) ha hc n
  rcases hd with hd | hd
  · obtain ⟨E, hE⟩ := exists_readsLeft hMGU ha hb hd hF hP hQ hc hc' n
    obtain ⟨E', hE'⟩ := exists_readsLeft hMGU ha hb hd hF' hP hQ hc hc' n
    refine ⟨_, _, E, E', pointedHits_readsLeft ha hb hd hF hP hQ hc hc' hn0 hE,
      pointedHits_readsLeft ha hb hd hF' hP hQ hc hc' hn0 hE', hR.1.1 a b E E' ?_⟩
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hE⟩ := hE
    obtain ⟨P₁', Q₁', hP₁', hQ₁', hE'⟩ := hE'
    have r₁ : R a d P₁ P₁' :=
      hR.2.1 a b a d B A (oneStarArrow X X) F F' P₁ P₁' hb ha hd hid hRel hP₁ hP₁'
    have r₂ : R a d Q₁ Q₁' :=
      hR.1.2.1 a a d A (closedPoint n (genValue A)) P₁ P₁' Q₁ Q₁' ha hpt r₁ hQ₁ hQ₁'
    exact hR.1.2.2 a d b B (oneStarArrow (pairTerm Q P) (genValue B)) Q₁ Q₁' E E' hb
      (perStarArrow_closedGuard hd hb (.pair hQ hP) hc') r₂ hE hE'
  · obtain ⟨E, hE⟩ := exists_readsRight hMGU ha hb hd hF hP hQ hc hc' n
    obtain ⟨E', hE'⟩ := exists_readsRight hMGU ha hb hd hF' hP hQ hc hc' n
    refine ⟨_, _, E, E', pointedHits_readsRight ha hb hd hF hP hQ hc hc' hn0 hE,
      pointedHits_readsRight ha hb hd hF' hP hQ hc hc' hn0 hE', hR.1.1 a b E E' ?_⟩
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hE⟩ := hE
    obtain ⟨P₁', Q₁', hP₁', hQ₁', hE'⟩ := hE'
    have r₁ : R a d P₁ P₁' :=
      hR.2.2 a b a d B A (oneStarArrow X X) F F' P₁ P₁' hb ha hd hid hRel hP₁ hP₁'
    have r₂ : R a d Q₁ Q₁' :=
      hR.1.2.1 a a d A (closedPoint n (genValue A)) P₁ P₁' Q₁ Q₁' ha hpt r₁ hQ₁ hQ₁'
    exact hR.1.2.2 a d b B (oneStarArrow (pairTerm P Q) (genValue B)) Q₁ Q₁' E E' hb
      (perStarArrow_closedGuard hd hb (.pair hP hQ) hc') r₂ hE hE'

/-- **(R4), proved: the bundle with no atom of sort `1`** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the statement `jointHittingGreatestClosedEndpoints`):
clauses 1 to 5 and 7 are those of #537's bundle (`jointHittingGreatest_holds`), which take no
hypothesis; clause 6 is `jointHittingGreatestClauseClosedEndpoints_holds`, under `HMGU` with an
atom of sort `B × A` or of sort `A × B`. So only clause 6 takes a hypothesis, and no clause takes
an atom of sort `1`. -/
theorem jointHittingGreatestClosedEndpoints_holds : jointHittingGreatestClosedEndpoints :=
  fun κ =>
    let ⟨h₁, h₂, h₃, h₄, h₅, _, h₇⟩ := jointHittingGreatest_holds κ
    ⟨h₁, h₂, h₃, h₄, h₅, fun hMGU R hR a b d A B F F' ha hb hd hF hF' h =>
      jointHittingGreatestClauseClosedEndpoints_holds κ hMGU R hR a b d A B F F' ha hb hd hF hF'
        h, h₇⟩

/-- **(R5), proved: completeness of the grammar, with no atom of sort `1`** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`pairingContextCompletenessClosedEndpoints`): each reading context is a context of the grammar
(`PairingContextReading.leftContext`, `PairingContextReading.rightContext`), so two arrows that
are equivalent in every context have `≃_c` results in it, at every pair of typed patterns, with
one copy of the point and with two; under `HMGU` those results exist; and the invariant follows
(`PairingContextReading.sameJointHitting_of_pointedHits`). The closed endpoints are the
generated types' values `genValue`. -/
theorem pairingContextCompletenessClosedEndpoints_holds :
    pairingContextCompletenessClosedEndpoints := by
  intro κ a b d A B ha hb hd F F' hF hF' hMGU hPC
  refine sameJointHitting_of_pointedHits ha hb fun Γ P Q hP hQ n hn => ?_
  have hc := isValue_genValue A
  have hc' := isValue_genValue B
  have hn0 : 0 < n := by
    rcases hn with rfl | rfl
    · exact Nat.one_pos
    · exact Nat.two_pos
  rcases hd with hd | hd
  · obtain ⟨E, hE⟩ := exists_readsLeft hMGU ha hb hd hF hP hQ hc hc' n
    obtain ⟨E', hE'⟩ := exists_readsLeft hMGU ha hb hd hF' hP hQ hc hc' n
    exact ⟨_, _, E, E', pointedHits_readsLeft ha hb hd hF hP hQ hc hc' hn0 hE,
      pointedHits_readsLeft ha hb hd hF' hP hQ hc hc' hn0 hE',
      hPC a b (leftContext ha hb hd hP hQ hc hc' n) E E'
        ((sends_leftContext ha hb hd hP hQ hc hc' n F E).mpr hE)
        ((sends_leftContext ha hb hd hP hQ hc hc' n F' E').mpr hE')⟩
  · obtain ⟨E, hE⟩ := exists_readsRight hMGU ha hb hd hF hP hQ hc hc' n
    obtain ⟨E', hE'⟩ := exists_readsRight hMGU ha hb hd hF' hP hQ hc hc' n
    exact ⟨_, _, E, E', pointedHits_readsRight ha hb hd hF hP hQ hc hc' hn0 hE,
      pointedHits_readsRight ha hb hd hF' hP hQ hc hc' hn0 hE',
      hPC a b (rightContext ha hb hd hP hQ hc hc' n) E E'
        ((sends_rightContext ha hb hd hP hQ hc hc' n F E).mpr hE)
        ((sends_rightContext ha hb hd hP hQ hc hc' n F' E').mpr hE')⟩

/-- **(R5), proved: on per-star arrows, equivalence in every one-hole context with pairing is
the capped hitting function on joint patterns, with no atom of sort `1`** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`pairingContextIffSameJointHittingClosedEndpoints`): from the contexts to the invariant,
`pairingContextCompletenessClosedEndpoints_holds`, under `HMGU` with the product atom; from the
invariant to the contexts, #537's `pairingContextSoundness_holds`, with no hypothesis. -/
theorem pairingContextIffSameJointHittingClosedEndpoints_holds :
    pairingContextIffSameJointHittingClosedEndpoints :=
  fun κ hMGU a b d A B F F' ha hb hd hF hF' =>
    ⟨pairingContextCompletenessClosedEndpoints_holds κ a b d A B ha hb hd F F' hF hF' hMGU,
      pairingContextSoundness_holds κ a b A B ha hb F F' hF hF'⟩

end TranscendentalSyntax.MLL.CaseTyped
