import Experiments.CaseTyped.PairingContexts

/-!
# R_c⁺: laws of the one-hole contexts with pairing on typed per-star arrows, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues the typed contexts of
`CaseTyped.PairingContextReading` (#541), after the review of #541 (review 6170615542), item 3.
It is a statement-first specification, as that module is: every target as a `def … : Prop`,
stated before any proof. The proofs are in `CaseTyped.PairingContextLawProofs`; each docstring
names its proof. **Status: the three statements are proved, as stated, and none was found
false.** The code of this first part of the module has not changed since the commit that stated
it. No statement of #537 or of #541 is changed, and every declaration here is in the namespace
`PairingContextLaws`.

**The question.** #541 proves, on the per-star arrows between generated types, that two results
of one context of the grammar at one arrow are `≃_c` (`pairingContextWitnessIndependence`), and
that `PairingContextEquiv` is reflexive, symmetric and, under `HMGU`, transitive, and kept by
each of the four one-hole formers (`pairingContextEquivTyped`). The review asks for two things
more before any quotient is formed: "any two results of a single typed context have
SameJointHitting by the existing induction at F against itself, hence PairingContextEquiv by
soundness, without HMGU or special atoms. Export this as the stronger witness-independence
theorem"; and "For simultaneous substitution of two equivalent factors at a binary former, use
HMGU to choose a mixed intermediate result, apply the two one-factor preservation laws and typed
transitivity".

**The setting** is `CaseTyped.PairingContexts`': the per-star arrows between generated types
over the atoms of one assignment `κ`; composition is the selected execution and pairing the
selected pairing; the observation is the pole alone, `≃_c` at the result's location; every
statement about composites or pairings holds for every selected execution of each side.

**What it states.** None is proved here; all are proved in
`CaseTyped.PairingContextLawProofs`.
- *Stronger witness independence* (`witnessJointHitting`): two results of one context of the
  grammar at one per-star arrow between generated types have the same capped hitting function on
  joint patterns (`SameJointHitting`), and are equivalent in every one-hole context with pairing
  (`PairingContextEquiv`). No `HMGU`, no atom of sort `1` and no atom of a product sort.
- *Two factors at once, at composition* (`compositionRespectsBoth`): under `HMGU`, for per-star
  arrows `F, F' : A → B` and `G, G' : B → C` between generated types with `F` and `F'`
  `PairingContextEquiv` and `G` and `G'` `PairingContextEquiv`, every selected composite of `F`
  then `G` is `PairingContextEquiv` to every selected composite of `F'` then `G'`.
- *Two factors at once, at pairing* (`pairingRespectsBoth`): the same for the selected pairings
  `⟨F, G⟩` and `⟨F', G'⟩` of arrows `F, F' : A → B` and `G, G' : A → C` out of one atom, landing
  at an atom of sort `B × C`.

**Where `HMGU` and the atoms enter the statements.** `witnessJointHitting` takes none. The two
laws of the binary formers take `HMGU`, for two things: a mixed result must exist, a selected
composite of `F'` then `G`, or a selected pairing `⟨F', G⟩`; and the equivalence is transitive
through that mixed result only where the mixed result has a result in every context
(`pairingContextTotality`). No statement here takes an atom of sort `1`, and none takes an atom
of a product sort beyond the atom where a pairing lands: no joint pattern is read.

**What the two laws are, and are not.** Each is a law of *one former at two pairs of factors*:
each of the former's two arguments is replaced once by an equivalent arrow. They are the laws
that a well-defined operation on the classes of `PairingContextEquiv` would need, in both
arguments at once. **They are not statements about contexts with several holes.** The grammar of
`PairingContexts.Context` keeps its one hole; no datatype of contexts with several holes is
defined, no equivalence "in every context with several holes" is stated, and nothing is proved
by induction on such contexts. A context whose holes share one scope, such as `⟨□, □⟩`, is
another matter and is not treated here. (Where the two pairs of factors of `pairingRespectsBoth`
are one pair, its instance is about the selected pairings of an arrow with itself, read as two
factors; it defines no context with two holes.) No quotient type is formed and no category is
claimed.

**Source contract.**
- The review of #541 (review 6170615542), item 3: "One useful strengthening: any two results of
  a single typed context have SameJointHitting by the existing induction at F against itself,
  hence PairingContextEquiv by soundness, without HMGU or special atoms. Export this as the
  stronger witness-independence theorem before constructing a quotient; the same induction does
  the work. For simultaneous substitution of two equivalent factors at a binary former, use HMGU
  to choose a mixed intermediate result, apply the two one-factor preservation laws and typed
  transitivity; distinguish this from a multiple-hole context that shares the same variable
  scope. No category is established merely by the Equivalence bundle."
- The brief of this step (porter C4, wave 6 of #58's C3 programme), item 2: "two results of one
  context of the grammar at one typed per-star arrow have SameJointHitting, and so are
  PairingContextEquiv. No HMGU, and no atom of sort 1 or of a product sort"; "for typed per-star
  arrows with F ≈ F′ and G ≈ G′, where ≈ is PairingContextEquiv, every selected composite of F
  then G is ≈ to every selected composite of F′ then G′. Under HMGU, through a mixed composite
  and #541's typed transitivity"; "the same for the selected pairing of two arrows out of one
  atom"; and "a context with several holes that share one scope, such as ⟨□, □⟩, is another
  matter and is not treated. No quotient type and no category."
- The statements it stands beside: `pairingContextWitnessIndependence` and
  `pairingContextEquivTyped` (`CaseTyped.PairingContextReading`, ll. 629 and 669);
  `pairingContextSoundness` and `pairingContextGreatest` (`CaseTyped.PairingContexts`, ll. 774
  and 817), whose first clause is that each former keeps `PairingContextEquiv` in its one hole.
- The definitions it builds on: `PairingContexts.Context`, `PairingContexts.Context.Sends`,
  `PairingContextEquiv` and `SameJointHitting` (`CaseTyped.PairingContexts`, ll. 698, 731, 760
  and 285); `SelectedCompositeExecution` (`CaseTyped.CutDischarge`); `SelectedPairingExecution`
  (`CaseTyped.ProductPairing`). None is changed.

**What is not claimed.**
- Any proof here: every statement is a `Prop`.
- A context with several holes, as said above; a quotient type, a `Setoid` instance or a
  category; an identity type, or anything about univalence.
- That `PairingContextEquiv` is an equivalence relation on raw constellations: the laws are on
  the per-star arrows between generated types.
- That the two laws of the binary formers hold with no `HMGU`: they are stated under it, and
  whether it can be dropped is not addressed.
- Anything about the case-defined arrows, about coproducts, or at N.
- A new pole or observation. `P_sh`, `≃_c`, the execution predicates, `SameJointHitting`,
  `PairingContextEquiv` and every existing statement are unchanged.

**Choices made here.**
- *`witnessJointHitting` states both conclusions*, the invariant and the equivalence in every
  context: the second follows from the first by #537's soundness, and is the form in which
  witness independence is used on the classes.
- *The two laws ask all four arrows to be typed per-star arrows*, as the brief words them; the
  mixed result is of `F'` and `G`.
- *`HMGU` is the first hypothesis of the two laws*, as of #541's `pairingContextTotality`.
- *The pairing lands at one atom `d`* of sort `B × C` for both sides, in one assignment, as in
  `CaseTyped.PairingContexts`.

**Choice.** `PairingContexts.Context.Sends`, `PairingContextEquiv` and the execution predicates
depend on `Classical.choice` in the library, so the three statements do.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, each stated here and
proved in `CaseTyped.PairingContextLawProofs`, none a target row, since in the base scope
target rows stand only in `CaseTyped.Targets`: `witnessJointHitting` (G1.comp, given S0.*,
S1.syntax and S1.wire); `compositionRespectsBoth` and `pairingRespectsBoth` (G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU).

**Imports.** `CaseTyped.PairingContexts`, for the grammar, `PairingContextEquiv` and the
invariant; through it `CaseTyped.CutDischarge` (`SelectedCompositeExecution`) and
`CaseTyped.ProductPairing` (`SelectedPairingExecution`). No calibration module, and no proof
module of this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace PairingContextLaws

/-! ## Stronger witness independence -/

/-- **Stronger witness independence: two results of one context at one per-star arrow have the
same capped hitting function on joint patterns** (generated, proved in
`CaseTyped.PairingContextLawProofs`: `witnessJointHitting_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review of #541, item 3: "any two results of a single typed context
have SameJointHitting by the existing induction at F against itself, hence PairingContextEquiv by
soundness, without HMGU or special atoms. Export this as the stronger witness-independence
theorem before constructing a quotient"): for a per-star arrow `F : A → B` between generated
types, at the atoms `a` and `b`, with or without a star, and a context `C` of the grammar from
`(a, b)` to `(a', b')`, any two constellations that `C` sends `F` to
- have the same capped hitting function on joint patterns (`SameJointHitting`), at `(a', b')`;
- and are equivalent in every one-hole context with pairing (`PairingContextEquiv`), there.

#541's `pairingContextWitnessIndependence` gives `≃_c` between the two results, which is the
second conclusion at the hole alone. So the choices of executions inside a context are observed
neither by the pole nor by any context of the grammar around them. **No `HMGU`, no atom of sort
`1` and no atom of a product sort**: #537's induction on the context, at `F` against itself, and
its soundness. The relations proved are `SameJointHitting` and `PairingContextEquiv`, between
raw per-star arrows; no quotient is taken. -/
def witnessJointHitting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : PairingContexts.Context κ a b a' b') (E E' : RawConstellation signature),
      C.Sends F E → C.Sends F E' →
        SameJointHitting κ a' b' E E' ∧ PairingContextEquiv κ a' b' E E'

/-! ## Two equivalent factors at once, at a binary former -/

/-- **Two factors at once, at composition** (generated, proved in
`CaseTyped.PairingContextLawProofs`: `compositionRespectsBoth_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #541, item 3: "For simultaneous substitution of two
equivalent factors at a binary former, use HMGU to choose a mixed intermediate result, apply the
two one-factor preservation laws and typed transitivity"; the brief of this step, item 2): with
principal unifiers (`HMGU`), for per-star arrows `F, F' : A → B`, at the atoms `a` and `b`, and
`G, G' : B → C`, at `b` and `c`, between generated types, with or without stars: if `F` and `F'`
are equivalent in every one-hole context with pairing (`PairingContextEquiv`), and `G` and `G'`
are, then every selected composite of `F` then `G` is equivalent, in every one-hole context with
pairing, to every selected composite of `F'` then `G'`, at `(a, c)`.

By hand, the review's: a selected composite `M` of `F'` then `G` exists, under `HMGU`; a
composite of `F` then `G` is equivalent to `M`, the former keeping the equivalence in its first
argument, and `M` to a composite of `F'` then `G'`, in its second (#537's
`pairingContextGreatest`, clause 1); and the equivalence is transitive through `M`, a per-star
arrow, under `HMGU` (#541's `pairingContextEquivTyped`, clause 3). **`HMGU`** is the hypothesis
of the mixed composite's existence and of that transitivity. No atom of sort `1` and no atom of
a product sort.

A law of the former at two pairs of factors. It is not a statement about a context with several
holes; no quotient type and no category is claimed. -/
def compositionRespectsBoth : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ F F' G G', PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ b c G →
      PerStarArrow κ b c G' → PairingContextEquiv κ a b F F' → PairingContextEquiv κ b c G G' →
      ∀ E E', SelectedCompositeExecution b F G E → SelectedCompositeExecution b F' G' E' →
        PairingContextEquiv κ a c E E'

/-- **Two factors at once, at pairing** (generated, proved in
`CaseTyped.PairingContextLawProofs`: `pairingRespectsBoth_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #541, item 3; the brief of this step, item 2: "the
same for the selected pairing of two arrows out of one atom"): with principal unifiers
(`HMGU`), for per-star arrows `F, F' : A → B`, at the atoms `a` and `b`, and `G, G' : A → C`, at
`a` and `c`, between generated types, with or without stars, and an atom `d` of sort `B × C`: if
`F` and `F'` are equivalent in every one-hole context with pairing, and `G` and `G'` are, then
every selected pairing `⟨F, G⟩` is equivalent, in every one-hole context with pairing, to every
selected pairing `⟨F', G'⟩`, at `(a, d)`.

By hand: through a selected pairing `⟨F', G⟩`, which exists under `HMGU`
(`selectedPairingsExist`) and is a per-star arrow; the pairing keeps the equivalence with the
hole on the left and with the hole on the right (#537's `pairingContextGreatest`, clause 1); and
the equivalence is transitive through the mixed pairing (#541's `pairingContextEquivTyped`,
clause 3). **`HMGU`**, for the mixed pairing's existence and for that transitivity. The atom `d`
is where the pairing lands; no other atom of a product sort and no atom of sort `1` is asked.

A law of the former at two pairs of factors, each argument replaced once. **It is not a
statement about a context with several holes**: the grammar keeps its one hole, and a context
whose holes share one scope, such as `⟨□, □⟩`, is not treated. Where `G` is `F` and `G'` is
`F'`, this is about the selected pairings of an arrow with itself as two factors, and it defines
no context with two holes. No quotient type and no category is claimed. -/
def pairingRespectsBoth : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some (.prod B C) →
    ∀ F F' G G', PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ a c G →
      PerStarArrow κ a c G' → PairingContextEquiv κ a b F F' → PairingContextEquiv κ a c G G' →
      ∀ P P', SelectedPairingExecution a F G P → SelectedPairingExecution a F' G' P' →
        PairingContextEquiv κ a d P P'

end PairingContextLaws

end TranscendentalSyntax.MLL.CaseTyped
