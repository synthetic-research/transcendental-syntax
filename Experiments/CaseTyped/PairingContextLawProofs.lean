import Experiments.CaseTyped.PairingContextLaws
import Experiments.CaseTyped.PairingContextReadingProofs

/-!
# R_c⁺: laws of the one-hole contexts with pairing on typed per-star arrows, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.PairingContextLaws`, after the review of #541 (review 6170615542), item 3. **All three
are proved as stated; none was found false**, and no statement of that module, of #537 or of
#541 is changed here. Every declaration is in the namespace `PairingContextLaws`.

**What it proves.**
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

**Where `HMGU` enters.** In the two laws of the binary formers, twice each: the mixed result
must exist, and the typed transitivity through it is by totality. In the proofs as written only
`F'` and `G` are used as typed per-star arrows, the factors of the mixed result; the statements
ask it of all four. `witnessJointHitting_holds` takes none.

**Source contract.** The statements are `CaseTyped.PairingContextLaws`', from the review of #541
(review 6170615542), item 3 ("the same induction does the work"; "use HMGU to choose a mixed
intermediate result, apply the two one-factor preservation laws and typed transitivity"), and the
brief of this step (porter C4, wave 6 of #58's C3 programme), item 2; its source contract is
theirs. The library facts used are #537's, in `CaseTyped.PairingContextProofs`:
`PairingContexts.Context.sameJointHitting_of_sends` (l. 1728), `pairingContextSoundness_holds`
(l. 1782), `pairingContextGreatest_holds` (l. 1835) and `selectedPairingsExist_holds` (l. 1231);
#541's, in `CaseTyped.PairingContextReadingProofs`: `pairingContextEquivTyped_holds` (l. 1039);
and #526's, in `CaseTyped.ContextualCongruenceProofs`: `exists_selected_perStar` (l. 1084) and
`keyedJoin_of_selected` (l. 754).

**What is not claimed.**
- Anything beyond the statements proved. The two laws are laws of one former at two pairs of
  factors. No context with several holes is defined or treated, such as `⟨□, □⟩`, whose holes
  share one scope; no quotient type, `Setoid` instance or category is formed.
- That the two laws need `HMGU`: they are proved under it, and nothing is shown without it.
- Anything about the case-defined arrows, an identity type, univalence, coproducts, or anything
  at N.

**Choices made here.**
- *The mixed result is of `F'` and `G`*; the other one, of `F` and `G'`, would do as well.
- *The one-factor laws are read off #537's bundle* (`pairingContextGreatest_holds`), which
  states them on raw constellations, and the transitivity off #541's
  (`pairingContextEquivTyped_holds`), which asks the middle arrow to be a typed per-star arrow.

**Choice.** The three theorems use `Classical.choice`, through `PairingContextEquiv` and the
selected executions, whose definitions depend on it, and through the theorems they apply.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the three
`_holds` theorems, with their statements' items and given ids.

**Imports.** `CaseTyped.PairingContextLaws`, for the statements.
`CaseTyped.PairingContextReadingProofs`, for the typed bundle; through it
`CaseTyped.PairingContextProofs` (#537's induction on the context, soundness, the bundle and the
selected pairings) and `CaseTyped.ContextualCongruenceProofs` (the selected composites). No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts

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

end PairingContextLaws

end TranscendentalSyntax.MLL.CaseTyped
