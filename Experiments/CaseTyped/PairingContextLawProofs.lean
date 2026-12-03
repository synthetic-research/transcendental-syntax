import Experiments.CaseTyped.PairingContextLaws
import Experiments.CaseTyped.PairingContextReadingProofs
import Experiments.CaseTyped.CoproductEtaProofs

/-!
# R_c⁺: laws of the one-hole contexts with pairing on typed per-star arrows, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.PairingContextLaws`, after the review of #541 (review 6170615542), items 3 and 9; that
module's three fixtures are proved in `CaseTyped.CoproductJointContextCalibration`. **All five
statements are proved as stated; none was found false**, and no statement of that module, of
#534, of #537 or of #541 is changed here. Every declaration is in the namespace
`PairingContextLaws`.

**What it proves, for the first part** (the review's item 3).
- *Stronger witness independence* (`witnessJointHitting_holds`): #537's induction on the
  context (`PairingContexts.Context.sameJointHitting_of_sends`), read at `F` against itself, the
  invariant being reflexive, carries `SameJointHitting` to any two results of one context; #537's
  soundness (`pairingContextSoundness_holds`) then gives `PairingContextEquiv` between them.
  No `HMGU`, no atom of sort `1` and no atom of a product sort. This is the review's proof.
- *Two factors at once, at composition* (`compositionRespectsBoth_holds`): under `HMGU` a
  selected composite `M` of `F'` then `G` exists (`exists_selected_perStar`) and is a per-star
  arrow (`keyedJoin_of_selected`); a composite of `F` then `G` is `PairingContextEquiv` to `M`
  and `M` to a composite of `F'` then `G'`, composition keeping the equivalence in each argument
  (`pairingContextGreatest_holds`, clause 1); and the equivalence is transitive through `M`
  (`pairingContextEquivTyped_holds`, clause 3).
- *Two factors at once, at pairing* (`pairingRespectsBoth_holds`): the same through a selected
  pairing `⟨F', G⟩`, which exists under `HMGU` and is a per-star arrow
  (`selectedPairingsExist_holds`).

**What it proves, for the second part** (the review's item 9).
- *The cover of an arrow by a copairing of its restrictions* (`copairRestrictionsCover_holds`):
  the stars of the copairing are the arrow's stars split by tags, by a keyed correspondence
  ((H1) of `CaseTyped.CoproductEta`); and a split by tags covers its arrow, and is covered by it
  iff two pairs that one star relates under the two tags are always related by two distinct
  stars (`pointCover_tagSplit`). The relation is `PointCover`. No `HMGU`.
- *A cover of a copairing by a copairing is a cover of each operand by the operand on its side*
  (`pointCover_of_copair`): the lemma of the fixture with no cover on either side.
- *The formers with copairing* (`jointHittingGreatestWithCopairing_holds`): the class of the
  relations that the six formers keep is contained in the class of those that the four keep, by
  definition; the copairing with a fixed per-star arrow keeps the invariant on the per-star
  arrows, the hole on either side (`respectedByCopairing_perStarSameJointHitting`, from #541's
  (a′)); and the greatest clause is #541's (R4) at a relation of the old class. So "greatest"
  transfers by the containment, and only "kept" needed a proof about the copairing.

**Where `HMGU` enters.** In the two laws of the binary formers, twice each: the mixed result
must exist, and the typed transitivity through it is by totality. In the proofs as written only
`F'` and `G` are used as typed per-star arrows, the factors of the mixed result; the statements
ask it of all four. In the greatest clause with copairing, where it is (R4)'s: the separating
context's results must exist. No other proof here takes it.

**Source contract.** The statements are `CaseTyped.PairingContextLaws`', from the review of #541
(review 6170615542), item 3 ("the same induction does the work"; "use HMGU to choose a mixed
intermediate result, apply the two one-factor preservation laws and typed transitivity") and
item 9 ("whether mutual PointCover is necessary for SameJointHitting, and whether the
joint-pattern congruence is greatest for an explicitly extended grammar including copairing"),
and the brief of this step (porter C4, wave 6 of #58's C3 programme), items 2 and 3; its source
contract is theirs. The library facts used are #537's, in `CaseTyped.PairingContextProofs`:
`PairingContexts.Context.sameJointHitting_of_sends` (l. 1728), `pairingContextSoundness_holds`
(l. 1782), `pairingContextGreatest_holds` (l. 1835), `selectedPairingsExist_holds` (l. 1231) and
`jointHittingGreatest_holds` (l. 1549); #541's, in `CaseTyped.PairingContextReadingProofs`:
`pairingContextEquivTyped_holds` (l. 1039) and `jointHittingGreatestClauseClosedEndpoints_holds`
(l. 1088), and in `CaseTyped.CoproductJointContextProofs`:
`CoproductJointContexts.sameJointHitting_copair_typing` (l. 398); #534's, in
`CaseTyped.CoproductContextProofs`: `CoproductContexts.taggedJoin_of_copairOf` (l. 335),
`CoproductContexts.copairOf_perStarArrow_typing` (l. 648) and `pointCover_typing` (l. 162);
#526's, in `CaseTyped.ContextualCongruenceProofs`: `exists_selected_perStar` (l. 1084),
`keyedJoin_of_selected` (l. 754) and `StarRelates.isValue` (l. 2256); and this step's (H1), in
`CaseTyped.CoproductEtaProofs`: `CoproductEta.tagSplit_of_copair_restrictions` (l. 238).

**What is not claimed.**
- Anything beyond the statements proved. The two laws are laws of one former at two pairs of
  factors. No context with several holes is defined or treated, such as `⟨□, □⟩`, whose holes
  share one scope; no quotient type, `Setoid` instance or category is formed.
- That the two laws need `HMGU`: they are proved under it, and nothing is shown without it.
- A datatype of contexts with a copairing former, or an equivalence "in every such context":
  the formers are a list of clauses that a relation is asked to respect. The greatest clause is
  full abstraction where the assignment has the sorts that the reading context uses, not a
  characterisation at every assignment.
- A coproduct, or anything about the nonexistence of one.
- Anything about the case-defined arrows, an identity type, univalence, or anything at N.

**Choices made here.**
- *The mixed result is of `F'` and `G`*; the other one, of `F` and `G'`, would do as well.
- *The one-factor laws are read off #537's bundle* (`pairingContextGreatest_holds`), which
  states them on raw constellations, and the transitivity off #541's
  (`pairingContextEquivTyped_holds`), which asks the middle arrow to be a typed per-star arrow.
- *`pointCover_tagSplit` is stated on the keyed correspondence*, not on the executions, so that
  the fixture's two tables, which are no copairing of executions, use it too.
- *`pointCover_of_copair` is at a typing for each of the three arrows*, as #541's (a′) is in
  `CoproductJointContexts.sameJointHitting_copair_typing`.

**Choice.** Five of the eight theorems use `Classical.choice`: the three of the first part,
through `PairingContextEquiv` and the selected executions, whose definitions depend on it, and
through the theorems they apply; `copairRestrictionsCover_holds`, through the selected
executions; and `jointHittingGreatestWithCopairing_holds`, through #537's and #541's bundles.
`pointCover_tagSplit`, `pointCover_of_copair` and `respectedByCopairing_perStarSameJointHitting`
depend on `propext` and `Quot.sound` only.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the five
`_holds` theorems, with their statements' items and given ids, and
`respectedByCopairing_perStarSameJointHitting` (G1.comp, given S0.* and S1.syntax). Support:
`pointCover_tagSplit` (S0.exec) and `pointCover_of_copair` (S0.sequent).

**Imports.** `CaseTyped.PairingContextLaws`, for the statements.
`CaseTyped.PairingContextReadingProofs`, for the typed bundle and (R4); through it
`CaseTyped.PairingContextProofs` (#537's induction on the context, soundness, the bundles and
the selected pairings) and `CaseTyped.ContextualCongruenceProofs` (the selected composites).
`CaseTyped.CoproductEtaProofs`, for (H1)'s keyed correspondence; through it
`CaseTyped.CoproductJointContextProofs` (#541's (a′) at three typings) and
`CaseTyped.CoproductContextProofs` (#534's tagged sum and the transports between typings). No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts CoproductContexts CoproductJointContexts

namespace PairingContextLaws

/-- **Stronger witness independence, proved** (generated; ledger G1.comp, given S0.*, S1.syntax
and S1.wire; the statement `witnessJointHitting`; the review of #541, item 3: "by the existing
induction at F against itself, hence PairingContextEquiv by soundness"): #537's induction on the
context carries the capped hitting function on joint patterns from a pair of arrows to every
pair of their results, with the results' typing
(`PairingContexts.Context.sameJointHitting_of_sends`); at `F` against itself its hypothesis is
the invariant's reflexivity. #537's soundness, at the two results, gives the equivalence in
every context (`pairingContextSoundness_holds`). No `HMGU`, no atom of sort `1` and no atom of a
product sort. -/
theorem witnessJointHitting_holds : witnessJointHitting := by
  intro κ a b A B ha hb F hF a' b' C E E' hE hE'
  obtain ⟨A', B', ha', hb', hEp, hEp', hS⟩ :=
    Context.sameJointHitting_of_sends ha hb hF hF (fun _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) C
      hE hE'
  exact ⟨hS, pairingContextSoundness_holds κ a' b' A' B' ha' hb' E E' hEp hEp' hS⟩

/-- **Two factors at once, at composition, proved** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the statement `compositionRespectsBoth`; the review of #541, item
3: "use HMGU to choose a mixed intermediate result, apply the two one-factor preservation laws
and typed transitivity"). Under `HMGU`:
- a selected composite `M` of `F'` then `G` exists (`exists_selected_perStar`), and is a
  per-star arrow `A → C` (`keyedJoin_of_selected`);
- `E`, of `F` then `G`, is `PairingContextEquiv` to `M`: composition with `G` behind keeps the
  equivalence of `F` and `F'` (`pairingContextGreatest_holds`, clause 1);
- `M` is `PairingContextEquiv` to `E'`, of `F'` then `G'`: composition with `F'` in front keeps
  the equivalence of `G` and `G'`;
- so `E` and `E'` are, the equivalence being transitive through the typed per-star arrow `M`
  (`pairingContextEquivTyped_holds`, clause 3).

`HMGU` is used for `M`'s existence and for that transitivity. A law of the former at two pairs
of factors, and no statement about a context with several holes. -/
theorem compositionRespectsBoth_holds : compositionRespectsBoth := by
  intro hMGU κ a b c A B C ha hb hc F F' G G' _ hF' hG _ hFF hGG E E' hE hE'
  obtain ⟨⟨⟨-, kL, kR⟩, -, -⟩, -, -, -⟩ := pairingContextGreatest_holds κ
  obtain ⟨-, -, htrans, -, -⟩ := pairingContextEquivTyped_holds κ
  obtain ⟨M, hM⟩ := exists_selected_perStar hMGU ha hb hc hF' hG
  exact htrans hMGU a c A C E M E' ha hc (keyedJoin_of_selected ha hb hc hF' hG hM).1
    (kR a b c C G F F' E M hc hG hFF hE hM) (kL a b c A F' G G' M E' ha hF' hGG hM hE')

/-- **Two factors at once, at pairing, proved** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the statement `pairingRespectsBoth`). Under `HMGU`:
- a selected pairing `M` of `F'` and `G` exists, and is a per-star arrow `A → B × C`, at the
  atom `d` (`selectedPairingsExist_holds`);
- `P`, a pairing `⟨F, G⟩`, is `PairingContextEquiv` to `M`: the pairing with `G`, the hole on
  the left, keeps the equivalence of `F` and `F'` (`pairingContextGreatest_holds`, clause 1);
- `M` is `PairingContextEquiv` to `P'`, a pairing `⟨F', G'⟩`: the pairing with `F'`, the hole on
  the right, keeps the equivalence of `G` and `G'`;
- so `P` and `P'` are, by transitivity through `M` (`pairingContextEquivTyped_holds`, clause 3).

`HMGU` is used for `M`'s existence and for that transitivity. The atom `d` of sort `B × C` is
where the three pairings land. A law of the former at two pairs of factors, and no statement
about a context with several holes. -/
theorem pairingRespectsBoth_holds : pairingRespectsBoth := by
  intro hMGU κ a b c d A B C ha hb hc hd F F' G G' _ hF' hG _ hFF hGG P P' hP hP'
  obtain ⟨⟨-, kPL, kPR⟩, -, -, -⟩ := pairingContextGreatest_holds κ
  obtain ⟨-, -, htrans, -, -⟩ := pairingContextEquivTyped_holds κ
  obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ a b c d A B C ha hb hc hd F' G hF' hG
  obtain ⟨M, hM⟩ := hex hMGU
  exact htrans hMGU a d A (.prod B C) P M P' ha hd (hall M hM).1
    (kPL a b c d B C G F F' P M hb hc hd hG hFF hP hM)
    (kPR a c b d C B F' G G' M P' hc hb hd hF' hGG hM hP')

/-! ## The second part: point cover, and the copairing of an arrow's restrictions -/

section Cover

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {h F : RawConstellation signature}
  {key : Nat → Bool × Nat}

/-- **A split by tags covers its arrow, and is covered by it iff two pairs that one star relates
under the two tags are always related by two distinct stars** (support; ledger S0.exec): for a
per-star arrow `h : B + C → A` between generated types and a constellation `F` whose stars are
the stars of `h` split by tags, by a keyed correspondence (`CoproductEta.TagSplit`),
- `F` covers `h`: a star of `h` at a pair is the star of `F` with its key and the tag of the
  pair's input, the input being a value of the sum (`StarRelates.isValue`, `isValue_sum_inv`),
  and two stars of `h` give two keys;
- `h` covers `F` iff the condition holds: two distinct stars of `F` have two stars of `h`, where
  nothing is asked, or one star of `h` and the two tags, where the condition is what the cover
  asks, and in each direction.

It reads the keyed correspondence only: no execution, no `HMGU` and no choice. -/
theorem pointCover_tagSplit (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (hT : CoproductEta.TagSplit κ a b h F key) :
    PointCover κ a b h F ∧
      (PointCover κ a b F h ↔
        ∀ (k : Nat) (u₁ z₁ u₂ z₂ : Term signature),
          StarRelates κ a b h k (injTerm false u₁) z₁ →
          StarRelates κ a b h k (injTerm true u₂) z₂ →
          ∃ k₁ k₂, k₁ ≠ k₂ ∧ StarRelates κ a b h k₁ (injTerm false u₁) z₁ ∧
            StarRelates κ a b h k₂ (injTerm true u₂) z₂) := by
  obtain ⟨hrel, hinj, hsurj⟩ := hT
  -- a star of `h` at a pair is a star of `F`, by the tag of the pair's input
  have up : ∀ {k : Nat} {x z : Term signature}, StarRelates κ a b h k x z →
      ∃ c n, key n = (c, k) ∧ StarRelates κ a b F n x z := fun {k x z} hr => by
    obtain ⟨hx, -⟩ := hr.isValue ha hb hh.shape
    obtain ⟨c, u, rfl⟩ : ∃ c u, x = injTerm c u := by
      rcases isValue_sum_inv hx with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩
      · exact ⟨false, u, rfl⟩
      · exact ⟨true, u, rfl⟩
    obtain ⟨n, hn, hk⟩ := hsurj c k u z hr
    exact ⟨c, n, hk, (hrel n c k hn hk _ _).mpr ⟨⟨u, rfl⟩, hr⟩⟩
  -- a star of `F` at a pair is under its star of `h`, the pair's input under its tag
  have down : ∀ {n : Nat} {x z : Term signature}, StarRelates κ a b F n x z →
      ∃ c k u, key n = (c, k) ∧ x = injTerm c u ∧ StarRelates κ a b h k x z :=
    fun {n x z} hr => by
      rcases hk : key n with ⟨c, k⟩
      obtain ⟨⟨u, hu⟩, hr'⟩ := (hrel n c k hr.occurs hk x z).mp hr
      exact ⟨c, k, u, rfl, hu, hr'⟩
  refine ⟨⟨fun k x z hr => ?_, fun k₁ k₂ x₁ z₁ x₂ z₂ hne r₁ r₂ => ?_⟩,
    fun hc k u₁ z₁ u₂ z₂ r₁ r₂ => ?_,
    fun hcond => ⟨fun n x z hr => ?_, fun n₁ n₂ x₁ z₁ x₂ z₂ hne r₁ r₂ => ?_⟩⟩
  · obtain ⟨-, n, -, hn⟩ := up hr
    exact ⟨n, hn⟩
  · obtain ⟨c₁, n₁, hk₁, hn₁⟩ := up r₁
    obtain ⟨c₂, n₂, hk₂, hn₂⟩ := up r₂
    refine ⟨n₁, n₂, fun e => hne ?_, hn₁, hn₂⟩
    rw [e, hk₂] at hk₁
    exact (Prod.mk.inj hk₁).2.symm
  · obtain ⟨n₁, hn₁, hk₁⟩ := hsurj false k u₁ z₁ r₁
    obtain ⟨n₂, hn₂, hk₂⟩ := hsurj true k u₂ z₂ r₂
    have hne : n₁ ≠ n₂ := fun e => by
      rw [e, hk₂] at hk₁
      exact absurd (Prod.mk.inj hk₁).1 (by decide)
    exact hc.2 n₁ n₂ _ _ _ _ hne ((hrel n₁ false k hn₁ hk₁ _ _).mpr ⟨⟨u₁, rfl⟩, r₁⟩)
      ((hrel n₂ true k hn₂ hk₂ _ _).mpr ⟨⟨u₂, rfl⟩, r₂⟩)
  · obtain ⟨-, k, -, -, -, hr'⟩ := down hr
    exact ⟨k, hr'⟩
  · obtain ⟨c₁, k₁, u₁, hk₁, rfl, r₁'⟩ := down r₁
    obtain ⟨c₂, k₂, u₂, hk₂, rfl, r₂'⟩ := down r₂
    by_cases hkk : k₁ = k₂
    · subst hkk
      have hcc : c₁ ≠ c₂ := fun e =>
        hne (hinj n₁ n₂ r₁.occurs r₂.occurs (by rw [hk₁, hk₂, e]))
      cases c₁ <;> cases c₂
      · exact absurd rfl hcc
      · exact hcond k₁ u₁ z₁ u₂ z₂ r₁' r₂'
      · obtain ⟨j₁, j₂, hjj, g₁, g₂⟩ := hcond k₁ u₂ z₂ u₁ z₁ r₂' r₁'
        exact ⟨j₂, j₁, hjj.symm, g₂, g₁⟩
      · exact absurd rfl hcc
    · exact ⟨k₁, k₂, hkk, r₁', r₂'⟩

end Cover

/-- **The cover of an arrow by a copairing of its restrictions, proved** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the statement `copairRestrictionsCover`): the stars
of a copairing of the two restrictions are the stars of the arrow split by tags, by a keyed
correspondence ((H1) of `CaseTyped.CoproductEta`, `CoproductEta.tagSplit_of_copair_restrictions`),
and a split by tags covers and is covered as stated (`pointCover_tagSplit`). For every selected
execution and every copairing, with no `HMGU`. -/
theorem copairRestrictionsCover_holds : copairRestrictionsCover := by
  intro κ a b A B C ha hb h E₁ E₂ F hh h₁ h₂ hF
  obtain ⟨-, key, hT⟩ := CoproductEta.tagSplit_of_copair_restrictions ha hb hh h₁ h₂ hF
  exact pointCover_tagSplit ha hb hh hT

section CopairCover

variable {κf κg κF : Nat → Option (CaseSort genSignature.Base)} {af bf ag bg aF bF : Nat}
  {A B C : CaseSort genSignature.Base} {f f' g g' F F' : RawConstellation signature}

/-- **A cover of a copairing by a copairing is a cover of each operand by the operand on its
side** (support; ledger S0.sequent): for per-star arrows `f, f' : B → A` at `κf` and
`g, g' : C → A` at `κg`, a copairing `F` of `f` and `g` and a copairing `F'` of `f'` and `g'`,
read at `κF`: if `F'` covers `F`, then `f'` covers `f` and `g'` covers `g`. A star of a
copairing relates inputs under its one tag, to what its source star relates (#534's
`CoproductContexts.taggedJoin_of_copairOf`); so a star of `F'` at a pair whose input is under a
tag has its source in the operand on that side, and two distinct stars of `F'` on one side have
two sources. The three typings are carried to the fixed one (#534's `pointCover_typing`,
`perStarArrow_typing`). No split condition, no `HMGU` and no choice. -/
theorem pointCover_of_copair (hfa : κf af = some B) (hfb : κf bf = some A)
    (hga : κg ag = some C) (hgb : κg bg = some A) (hFa : κF aF = some (.sum B C))
    (hFb : κF bF = some A) (hf : PerStarArrow κf af bf f) (hf' : PerStarArrow κf af bf f')
    (hg : PerStarArrow κg ag bg g) (hg' : PerStarArrow κg ag bg g')
    (hF : CopairOf (rootSite 0) f g F) (hF' : CopairOf (rootSite 0) f' g' F')
    (hc : PointCover κF aF bF F F') : PointCover κf af bf f f' ∧ PointCover κg ag bg g g' := by
  have ef : ∀ {Φ : RawConstellation signature}, PerStarArrow κf af bf Φ →
      PerStarArrow (arrowTyping B A) 0 1 Φ := fun h => (perStarArrow_typing hfa hfb).mp h
  have eg : ∀ {Φ : RawConstellation signature}, PerStarArrow κg ag bg Φ →
      PerStarArrow (arrowTyping C A) 0 1 Φ := fun h => (perStarArrow_typing hga hgb).mp h
  have hc' : PointCover (arrowTyping (.sum B C) A) 0 1 F F' :=
    (pointCover_typing (κ' := arrowTyping (.sum B C) A) (a' := 0) (b' := 1) hFa hFb).mp hc
  obtain ⟨src, hrel, -, hsurj⟩ := taggedJoin_of_copairOf (ef hf) (eg hg) hF
  obtain ⟨src', hrel', hinj', -⟩ := taggedJoin_of_copairOf (ef hf') (eg hg') hF'
  have side : ∀ c₀ : Bool, PointCover (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
      (cond c₀ g' f') := fun c₀ => by
    -- a star of the operand at a pair is a star of `F`, the pair's input under the tag
    have up : ∀ {k : Nat} {u z : Term signature},
        StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) k u z →
        ∃ n, src n = (c₀, k) ∧
          StarRelates (arrowTyping (.sum B C) A) 0 1 F n (injTerm c₀ u) z := fun {k u z} hr => by
      obtain ⟨n, hn, hs⟩ := hsurj c₀ k hr.occurs
      exact ⟨n, hs, ((hrel n c₀ k hn hs).2 _ _).mpr ⟨u, rfl, hr⟩⟩
    -- a star of `F'` at a pair whose input is under the tag has its source on that side
    have down : ∀ {n : Nat} {u z : Term signature},
        StarRelates (arrowTyping (.sum B C) A) 0 1 F' n (injTerm c₀ u) z →
        ∃ k, src' n = (c₀, k) ∧
          StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g' f') k u z :=
      fun {n u z} hr => by
        rcases hs : src' n with ⟨c₁, k⟩
        obtain ⟨u', hu, hr'⟩ := ((hrel' n c₁ k hr.occurs hs).2 _ _).mp hr
        obtain ⟨rfl, rfl⟩ := injTerm_inj hu
        exact ⟨k, rfl, hr'⟩
    refine ⟨fun k u z hr => ?_, fun k₁ k₂ u₁ z₁ u₂ z₂ hne r₁ r₂ => ?_⟩
    · obtain ⟨n, -, hn⟩ := up hr
      obtain ⟨n', hn'⟩ := hc'.1 n _ _ hn
      obtain ⟨k', -, hk'⟩ := down hn'
      exact ⟨k', hk'⟩
    · obtain ⟨n₁, s₁, hn₁⟩ := up r₁
      obtain ⟨n₂, s₂, hn₂⟩ := up r₂
      have hnn : n₁ ≠ n₂ := fun e => by
        rw [e, s₂] at s₁
        exact hne (Prod.mk.inj s₁).2.symm
      obtain ⟨m₁, m₂, hmm, g₁, g₂⟩ := hc'.2 n₁ n₂ _ _ _ _ hnn hn₁ hn₂
      obtain ⟨j₁, t₁, hj₁⟩ := down g₁
      obtain ⟨j₂, t₂, hj₂⟩ := down g₂
      exact ⟨j₁, j₂, fun e => hmm (hinj' m₁ m₂ g₁.occurs g₂.occurs (by rw [t₁, t₂, e])),
        hj₁, hj₂⟩
  exact ⟨(pointCover_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mpr
      (side false),
    (pointCover_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mpr (side true)⟩

end CopairCover

/-! ## The second part: the formers, with copairing -/

/-- **The copairing with a fixed per-star arrow keeps the invariant on the per-star arrows, the
hole on either side** (generated; ledger G1.comp, given S0.* and S1.syntax): if two per-star
arrows `f, f' : B → A` between generated types have the same capped hitting function on joint
patterns, so have every copairing `[f, g]` and every copairing `[f', g]` with a per-star arrow
`g : C → A`, at an atom of sort `B + C`, and every `[g, f]` and `[g, f']`, at an atom of sort
`C + B`; and the copairings are per-star arrows. #541's (a′) at one assignment
(`CoproductJointContexts.sameJointHitting_copair_typing`), the fixed arrow having the invariant
with itself, and #534's `CoproductContexts.copairOf_perStarArrow_typing`. No `HMGU`, the
copairing being no execution, and no choice. -/
theorem respectedByCopairing_perStarSameJointHitting
    (κ : Nat → Option (CaseSort genSignature.Base)) :
    RespectedByCopairing κ (PerStarSameJointHitting κ) := by
  refine ⟨fun a b c e B C g f f' F F' ha hc he hg ⟨_, ⟨A, hb⟩, hf, hf', hS⟩ hF hF' => ?_,
    fun a b c e B C g f f' F F' ha hc he hg ⟨_, ⟨A, hb⟩, hf, hf', hS⟩ hF hF' => ?_⟩
  · exact ⟨⟨_, he⟩, ⟨A, hb⟩, copairOf_perStarArrow_typing ha hb hc hb he hb hf hg hF,
      copairOf_perStarArrow_typing ha hb hc hb he hb hf' hg hF',
      (sameJointHitting_copair_typing ha hb hc hb he hb hf hf' hg hg hF hF').mpr
        ⟨hS, fun _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩⟩
  · exact ⟨⟨_, he⟩, ⟨A, hb⟩, copairOf_perStarArrow_typing hc hb ha hb he hb hg hf hF,
      copairOf_perStarArrow_typing hc hb ha hb he hb hg hf' hF',
      (sameJointHitting_copair_typing hc hb ha hb he hb hg hg hf hf' hF hF').mpr
        ⟨fun _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩, hS⟩⟩

/-- **The invariant is the greatest relation that the six formers keep, where the assignment has
the reading context's sorts, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU; the statement `jointHittingGreatestWithCopairing`).
1. *The extended class is contained in the old one*: the first component of
   `RespectedBySixFormers`, by definition.
2. *The six formers keep the invariant*: #537's fifth clause (`jointHittingGreatest_holds`) for
   the four, and `respectedByCopairing_perStarSameJointHitting` for the copairing. No `HMGU`.
3. *Greatest*: #541's (R4), `jointHittingGreatestClauseClosedEndpoints_holds`, at the relation
   that clause 1 gives. `HMGU` and the product atom are (R4)'s; the copairing clauses are not
   read.

So "greatest" transfers because the six formers' relations are among the four's, and only "kept"
needed a proof about the copairing. -/
theorem jointHittingGreatestWithCopairing_holds : jointHittingGreatestWithCopairing :=
  fun κ => ⟨fun _ hR => hR.1,
    ⟨(jointHittingGreatest_holds κ).2.2.2.2.1, respectedByCopairing_perStarSameJointHitting κ⟩,
    fun hMGU R hR a b d A B F F' ha hb hd hF hF' hRel =>
      jointHittingGreatestClauseClosedEndpoints_holds κ hMGU R hR.1 a b d A B F F' ha hb hd hF
        hF' hRel⟩

end PairingContextLaws

end TranscendentalSyntax.MLL.CaseTyped
