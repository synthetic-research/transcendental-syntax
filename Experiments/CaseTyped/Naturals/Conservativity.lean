import Experiments.CaseTyped.Naturals.Targets
import Experiments.CaseTyped.GeneratedLiftProofs

/-!
# R_c⁺ with N: conservativity on the overlap with the base

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves P3's first targets, the conservativity of
the naturals extension E-N over the base (plan issuecomment-7284732686, §3: "Each starts with its
conservativity theorem on the overlap with the base"), in the review of #506's order
(issuecomment-7339544419: "Prioritize conservativity, …").

**What it proves.**
- *The three targets*, for N and for lists over 2 (`conservativeVerdicts_holds`,
  `conservativeEquivC_holds`, `conservativeArrows_holds`): adding N, or lists over 2, to the
  signature changes no pair verdict, no `≃_c`, no member of `⊢ A^⊥, B` and no case-defined arrow at
  a location or an assignment of the generated types and R00 sites. Each is the instance at the
  two signatures of the statement over every sort signature (`conservativeVerdicts_at`,
  `conservativeEquivC_at`, `conservativeArrows_at`).

**The infrastructure over any signature, and its old names here.** Everything that this module
proved over a sort signature is the base's since the helpers' consolidation (the review of #548,
6173764333, item 6; the review of #542, 6171532939, item 7: "Move the generic lift, unlift and
conservativity infrastructure out of Naturals to an owner for generated-sort extension"): the lifts
are `CaseTyped.GeneratedLift`'s, and the rest, with the same text and the same names in the base
namespace, `CaseTyped.GeneratedLiftProofs`'. This module keeps every old name at its type:
- *as a thin wrapper*, `Naturals.X` being `CaseTyped.X` at its arguments: the definitions
  `unliftGenSort`, `liftCtx`, `unliftCtx`, `relinkDiagram` and `shadowIsoRelink`, and every
  theorem, from `unliftGenSort_liftGenSort` to `conservativeArrows_at`;
- *with its own text*, the structure `LocationsAgree`: a structure cannot be another's wrapper
  without changing its kind and losing its constructor and fields. Its eight lemmas, and
  `locationsAgree_liftGenLocation`, are the base's through the structure's two fields, which are
  the base structure's.

A wrapper is the base's declaration by definition, but a proof that unfolds the old name by its
equations now meets the base's name: one proof above, `generatedEmbeddingInjectiveValues`
(`CaseTyped.Naturals.GeneratedEmbeddingImage`), unfolded `unliftGenSort` so in two places, and now
rewrites with the wrapper's equation first. Keeping `unliftGenSort`'s own text instead would have
cost a second proof of each of its two lemmas: the elaborator does not identify two recursive
definitions at a variable argument, so they could not be the base's.

**Source contract.** The P3 reports, read-only in the Gate 0 notes (reports/IF-final-report.md,
reports/IK-final-report.md, reports/VIF-final-report.md, reports/VIK-final-report.md):
- IF report §1.11, ll. 423–426: "With sorted constructors, a typed constellation at finite-type or
  R00 sites contains no N- or L2-position … So verdicts and ≃_c on the finite types are unchanged";
  l. 436: "Nothing changes in the pole, the duality, the universe or the conventions";
- IK report §1.9, ll. 443–445: "At {i: A, o: B} with A and B finite, typing and sorted constructors
  exclude N-sorted variables, 0 and s. So the constellations, tests and verdicts are those of R_c⁺,
  unchanged"; "M_c^gen is the full subcategory of M_c^N on the finite types, with the same hom-sets,
  ≃_c and composition";
- VIF report §1.8, ll. 241–244 ("no typed constellation at finite-type or R00 sites contains z, s,
  nil, cons or an N- or L2-sorted variable, pads included"), and VIK report l. 40 and ll. 230–232
  ("Definitional (sorted constructors)").

**How the Lean proof departs from the sources' argument.** The sources argue that no new symbol and
no new variable occurs at finite-type or R00 sites. In Lean the new codes may occur at R00 positions
and in pads (`NoGenCtor` keeps only the generated constructors out; #506's reading choice, "Pads"),
in both signatures alike: `R00Payload` reads no code. So the proof does not exclude them; it shows
that both signatures type the same constellations, and that the pole reads nothing else of the
signature (`CaseTyped.GeneratedLiftProofs`). What happens where the new codes stand, at R00
positions, in pads and at generated-type positions, is pinned by
`CaseTyped.Naturals.ConservativityCalibration` (the review of #506, its P2): an R00 payload's code
is read by the verdict, a pad's is not, and a generated-type position rejects it, in both
signatures.

**What is not claimed.** Anything at a location with a site of a sort outside the generated types:
there the signatures differ, as they should. Nothing about executions or composition, which no
signature enters (`CompositeExecution` does not mention one). Conservativity over R00 (plan §1.2
(f)), a base target to come, is a different statement: it compares R_c⁺ with R00, not two
signatures of R_c⁺.

**Choices made here.**
- *The old names stay, as wrappers*, as the switch-over kept the old names of the category at N
  (the review of #542, 6171532939, item 3: "keeping old public names as thin instances/wrappers and
  their exact types"). Removing them is an API decision gated on its own (the review of #548,
  6173764333, item 3).
- *The unlift of a sort context keeps the lifted sorts and drops the others* (`unliftCtx`), as the
  base's does: a variable of a sort with a base sort occurs at no position of a generated location,
  so dropping its sort changes no typing.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: naturals. Generated here: the three targets, proved
(`conservativeVerdicts_holds` and `conservativeEquivC_holds`, G3.IC; `conservativeArrows_holds`,
G3.PM; given S0.* and S3.N), with their forms for every signature (`conservativeVerdicts_at`,
`conservativeEquivC_at`, `conservativeArrows_at`, given S0.*), now the base's under their old
names. Support, proved: the rest (`LocationsAgree` and its lemmas, the relinking of diagrams, the
lifts of sorts, contexts and locations), each row unchanged; the base declarations of the same
names have rows of their own.

**Imports.** `CaseTyped.Naturals.Targets`, for the targets and the old names of the lifts
(`liftGenSort`, `liftGenLocation`, `liftGenAtoms`); `CaseTyped.GeneratedLiftProofs`, for the base's
declarations, and through it `CaseTyped.GeneratedLift`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The generated types inside a signature -/

section Lift

variable {S : SortSignature}

/-- **A sort of `S` read back as a generated type** (support; ledger G3.IC): `1`, sums and products
of generated types; `none` as soon as a base sort occurs. The partial inverse of `liftGenSort`.
The base's `CaseTyped.unliftGenSort`, under its old name. A proof that unfolds this name by its
equations now reaches the base's definition, whose equations it unfolds in turn. -/
def unliftGenSort (S : SortSignature) : CaseSort S.Base → Option (CaseSort genSignature.Base) :=
  CaseTyped.unliftGenSort S

/-- (support; ledger G3.IC) The base's `CaseTyped.unliftGenSort_liftGenSort`, under its old
name. -/
theorem unliftGenSort_liftGenSort :
    ∀ σ : CaseSort genSignature.Base, unliftGenSort S (liftGenSort S σ) = some σ :=
  CaseTyped.unliftGenSort_liftGenSort (S := S)

/-- (support; ledger G3.IC) The base's `CaseTyped.liftGenSort_of_unliftGenSort`, under its old
name. -/
theorem liftGenSort_of_unliftGenSort :
    ∀ {τ : CaseSort S.Base} {σ : CaseSort genSignature.Base},
      unliftGenSort S τ = some σ → liftGenSort S σ = τ :=
  CaseTyped.liftGenSort_of_unliftGenSort (S := S)

/-- **A term of a generated type stays one, read in `S`** (support; ledger G3.IC), for conditions on
variables that correspond. The base's `CaseTyped.inTWith_liftGenSort`, under its old name. -/
theorem inTWith_liftGenSort {V : Nat → CaseSort S.Base → Prop}
    {V' : Nat → CaseSort genSignature.Base → Prop} (hV : ∀ x σ, V' x σ → V x (liftGenSort S σ))
    {σ : CaseSort genSignature.Base} {t : Term signature} (h : InTWith genSignature V' σ t) :
    InTWith S V (liftGenSort S σ) t :=
  CaseTyped.inTWith_liftGenSort hV h

/-- **A term of `S` at a lifted generated type is a term of that type** (support; ledger G3.IC): no
base constructor builds a lifted type. The base's `CaseTyped.inTWith_of_liftGenSort`, under its old
name. -/
theorem inTWith_of_liftGenSort {V : Nat → CaseSort S.Base → Prop}
    {V' : Nat → CaseSort genSignature.Base → Prop} (hV : ∀ x σ, V x (liftGenSort S σ) → V' x σ)
    {σ : CaseSort genSignature.Base} {t : Term signature}
    (h : InTWith S V (liftGenSort S σ) t) : InTWith genSignature V' σ t :=
  CaseTyped.inTWith_of_liftGenSort hV h

/-- **The values of a lifted generated type are its values** (support; ledger G3.IC). The base's
`CaseTyped.isValue_liftGenSort_iff`, under its old name. -/
theorem isValue_liftGenSort_iff {σ : CaseSort genSignature.Base} {v : Term signature} :
    IsValue S (liftGenSort S σ) v ↔ IsValue genSignature σ v :=
  CaseTyped.isValue_liftGenSort_iff

/-- **A lifted generated type is inhabited** (support; ledger G3.IC). The base's
`CaseTyped.sortInhabited_liftGenSort`, under its old name. -/
theorem sortInhabited_liftGenSort (σ : CaseSort genSignature.Base) :
    SortInhabited S (liftGenSort S σ) :=
  CaseTyped.sortInhabited_liftGenSort σ

/-- **A sort context of the generated types, read in `S`** (support; ledger G3.IC). The base's
`CaseTyped.liftCtx`, under its old name. -/
def liftCtx (S : SortSignature) (Γ : SortCtx genSignature) : SortCtx S :=
  CaseTyped.liftCtx S Γ

/-- **A sort context of `S`, cut down to the generated types** (support; ledger G3.IC): the
variables of a lifted generated type keep it, and the others become R00 variables. The base's
`CaseTyped.unliftCtx`, under its old name. -/
def unliftCtx (Γ : SortCtx S) : SortCtx genSignature := CaseTyped.unliftCtx Γ

/-- (support; ledger G3.IC) The base's `CaseTyped.inT_liftCtx`, under its old name. -/
theorem inT_liftCtx {Γ : SortCtx genSignature} {σ : CaseSort genSignature.Base}
    {t : Term signature} (h : InT genSignature Γ σ t) : InT S (liftCtx S Γ) (liftGenSort S σ) t :=
  CaseTyped.inT_liftCtx h

/-- (support; ledger G3.IC) The base's `CaseTyped.inT_unliftCtx`, under its old name. -/
theorem inT_unliftCtx {Γ : SortCtx S} {σ : CaseSort genSignature.Base} {t : Term signature}
    (h : InT S Γ (liftGenSort S σ) t) : InT genSignature (unliftCtx Γ) σ t :=
  CaseTyped.inT_unliftCtx h

/-- (support; ledger G3.IC) The base's `CaseTyped.r00Payload_liftCtx`, under its old name. -/
theorem r00Payload_liftCtx {Γ : SortCtx genSignature} {t : Term signature}
    (h : R00Payload genSignature Γ t) : R00Payload S (liftCtx S Γ) t :=
  CaseTyped.r00Payload_liftCtx h

/-- (support; ledger G3.IC) The base's `CaseTyped.r00Payload_unliftCtx`, under its old name. -/
theorem r00Payload_unliftCtx {Γ : SortCtx S} {t : Term signature} (h : R00Payload S Γ t) :
    R00Payload genSignature (unliftCtx Γ) t :=
  CaseTyped.r00Payload_unliftCtx h

end Lift

/-! ## Generated locations, read in a signature -/

section Locations

variable {S : SortSignature}

/-- **The case-typed sites of a lifted location are its own** (support; ledger G3.IC). The base's
`CaseTyped.isCaseTyped_liftGenLocation`, under its old name. -/
theorem isCaseTyped_liftGenLocation {L : Location genSignature} {ℓ : StableSite} :
    (liftGenLocation S L).IsCaseTyped ℓ ↔ L.IsCaseTyped ℓ :=
  CaseTyped.isCaseTyped_liftGenLocation

/-- (support; ledger G3.IC) The base's `CaseTyped.rayTyped_liftGenLocation`, under its old name. -/
theorem rayTyped_liftGenLocation {L : Location genSignature} {Γ : SortCtx genSignature}
    {r : Term signature} (h : RayTyped genSignature L Γ r) :
    RayTyped S (liftGenLocation S L) (liftCtx S Γ) r :=
  CaseTyped.rayTyped_liftGenLocation h

/-- (support; ledger G3.IC) The base's `CaseTyped.rayTyped_unliftCtx`, under its old name. -/
theorem rayTyped_unliftCtx {L : Location genSignature} {Γ : SortCtx S} {r : Term signature}
    (h : RayTyped S (liftGenLocation S L) Γ r) : RayTyped genSignature L (unliftCtx Γ) r :=
  CaseTyped.rayTyped_unliftCtx h

/-- **A sorted variable of a ray typed at a lifted location has a lifted type** (support; ledger
G3.IC): at a case-typed site it sits at a position of a lifted generated type, and an R00 position
holds no sorted variable. The base's `CaseTyped.unliftCtx_of_rayTyped`, under its old name. -/
theorem unliftCtx_of_rayTyped {L : Location genSignature} {Γ : SortCtx S} {r : Term signature}
    (h : RayTyped S (liftGenLocation S L) Γ r) {x : Nat} (hx : r.HasVar x) {τ : CaseSort S.Base}
    (hτx : Γ x = some τ) : ∃ σ, unliftCtx Γ x = some σ :=
  CaseTyped.unliftCtx_of_rayTyped h hx hτx

/-- **A constellation is typed at a lifted location iff it is at the location** (support; ledger
G3.IC). The base's `CaseTyped.typed_liftGenLocation_iff`, under its old name. -/
theorem typed_liftGenLocation_iff {L : Location genSignature} {Φ : RawConstellation signature} :
    Typed S (liftGenLocation S L) Φ ↔ Typed genSignature L Φ :=
  CaseTyped.typed_liftGenLocation_iff

/-- **The union of lifted locations is the lifted union** (support; ledger G3.IC). The base's
`CaseTyped.liftGenLocation_union`, under its old name. -/
theorem liftGenLocation_union (L₁ L₂ : Location genSignature) :
    liftGenLocation S (L₁.union L₂) = (liftGenLocation S L₁).union (liftGenLocation S L₂) :=
  CaseTyped.liftGenLocation_union L₁ L₂

/-- (support; ledger G3.IC) The base's `CaseTyped.liftGenLocation_single`, under its old name. -/
theorem liftGenLocation_single (ℓ : StableSite) (τ : CaseSort genSignature.Base) :
    liftGenLocation S (Location.single ℓ τ) = Location.single ℓ (liftGenSort S τ) :=
  CaseTyped.liftGenLocation_single ℓ τ

/-- (support; ledger G3.IC) The base's `CaseTyped.liftGenLocation_empty`, under its old name. -/
theorem liftGenLocation_empty : liftGenLocation S (Location.empty : Location genSignature) =
    Location.empty :=
  CaseTyped.liftGenLocation_empty (S := S)

end Locations

/-! ## The atoms: literals, formulas and placements -/

section Atoms

variable {S : SortSignature} (κ : Nat → Option (CaseSort genSignature.Base))

/-- (support; ledger G3.IC) The base's `CaseTyped.literalLocation_liftGenAtoms`, under its old
name. -/
theorem literalLocation_liftGenAtoms (i : Nat) (ℓ : StableSite) :
    literalLocation (liftGenAtoms S κ) i ℓ = liftGenLocation S (literalLocation κ i ℓ) :=
  CaseTyped.literalLocation_liftGenAtoms κ i ℓ

/-- (support; ledger G3.IC) The base's `CaseTyped.formulaLocation_liftGenAtoms`, under its old
name. -/
theorem formulaLocation_liftGenAtoms : ∀ (C : Formula) (w : SequentVertex),
    formulaLocation (liftGenAtoms S κ) C w = liftGenLocation S (formulaLocation κ C w) :=
  CaseTyped.formulaLocation_liftGenAtoms κ

/-- (support; ledger G3.IC) The base's `CaseTyped.placedLocation_liftGenAtoms`, under its old
name. -/
theorem placedLocation_liftGenAtoms : ∀ Θ : Placement,
    placedLocation (liftGenAtoms S κ) Θ = liftGenLocation S (placedLocation κ Θ) :=
  CaseTyped.placedLocation_liftGenAtoms κ

/-- (support; ledger G3.IC) The base's `CaseTyped.arrowLocation_liftGenAtoms`, under its old
name. -/
theorem arrowLocation_liftGenAtoms (a b : Nat) :
    arrowLocation (liftGenAtoms S κ) a b = liftGenLocation S (arrowLocation κ a b) :=
  CaseTyped.arrowLocation_liftGenAtoms κ a b

end Atoms

/-! ## What the pole reads of a location

The typed duality, the splits, H3_c, the skeleton and the trace shadows read a location through its
case-typed sites only; the universe reads its typing. Two locations, over two signatures, that agree
on both have the same verdicts. -/

section Congruence

variable {S₁ S₂ : SortSignature} {L₁ : Location S₁} {L₂ : Location S₂}

/-- **Two locations, possibly over two sort signatures, that the pole does not tell apart**
(support; ledger G3.IC): the same case-typed sites, and the same typed constellations. It keeps its
own text: the base's `CaseTyped.LocationsAgree` has the same two fields, and each of the lemmas
below reads this structure through them. -/
structure LocationsAgree (L₁ : Location S₁) (L₂ : Location S₂) : Prop where
  /-- The same case-typed sites. -/
  caseTyped : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ
  /-- The same typed constellations. -/
  typed : ∀ Φ, Typed S₁ L₁ Φ ↔ Typed S₂ L₂ Φ

/-- **The typed duality reads only the case-typed sites** (support; ledger G3.IC). The base's
`CaseTyped.dualC_eq_of_caseTyped`, under its old name. -/
theorem dualC_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    DualC L₁ = DualC L₂ :=
  CaseTyped.dualC_eq_of_caseTyped hct

/-- **The alternatives read only the case-typed sites** (support; ledger G3.IC). The base's
`CaseTyped.isAlternative_eq_of_caseTyped`, under its old name. -/
theorem isAlternative_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    IsAlternative L₁ = IsAlternative L₂ :=
  CaseTyped.isAlternative_eq_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.splitsWellShaped_iff_of_caseTyped`, under its
old name. -/
theorem splitsWellShaped_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {Φ : RawConstellation signature} : SplitsWellShaped L₁ Φ ↔ SplitsWellShaped L₂ Φ :=
  CaseTyped.splitsWellShaped_iff_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.altIn_eq_of_caseTyped`, under its old name. -/
theorem altIn_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    AltIn L₁ = AltIn L₂ :=
  CaseTyped.altIn_eq_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.skelOf_eq_of_caseTyped`, under its old name. -/
theorem skelOf_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    SkelOf L₁ = SkelOf L₂ :=
  CaseTyped.skelOf_eq_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.partnerC_eq_of_caseTyped`, under its old name. -/
theorem partnerC_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    PartnerC L₁ = PartnerC L₂ :=
  CaseTyped.partnerC_eq_of_caseTyped hct

/-- **H3_c reads only the case-typed sites** (support; ledger G3.IC). The base's
`CaseTyped.h3c_iff_of_caseTyped`, under its old name. -/
theorem h3c_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {M T : RawConstellation signature} : H3c L₁ M T ↔ H3c L₂ M T :=
  CaseTyped.h3c_iff_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.isBranch_iff_of_caseTyped`, under its old
name. -/
theorem isBranch_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {Φ B : RawConstellation signature} : IsBranch L₁ Φ B ↔ IsBranch L₂ Φ B :=
  CaseTyped.isBranch_iff_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.noInternalLinks_iff_of_caseTyped`, under its old
name. -/
theorem noInternalLinks_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {T : RawConstellation signature} : NoInternalLinks L₁ T ↔ NoInternalLinks L₂ T :=
  CaseTyped.noInternalLinks_iff_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.vertexLabelOf_eq_of_caseTyped`, under its old
name. -/
theorem vertexLabelOf_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    VertexLabelOf L₁ = VertexLabelOf L₂ :=
  CaseTyped.vertexLabelOf_eq_of_caseTyped hct

/-- (support; ledger G3.IC) The base's `CaseTyped.endLabelOf_eq_of_caseTyped`, under its old
name. -/
theorem endLabelOf_eq_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ) :
    EndLabelOf L₁ = EndLabelOf L₂ :=
  CaseTyped.endLabelOf_eq_of_caseTyped hct

/-! ### Diagrams, read over another link relation -/

/-- **A diagram over `R`, read over `R'`** (support; ledger G3.IC), along `R ⊆ R'`: the same graph,
the same stars and the same edges, each edge's link read in `R'`. The base's
`CaseTyped.relinkDiagram`, under its old name. -/
def relinkDiagram {X : RawConstellation signature} {R R' : LinkRelation}
    (h : ∀ x y, R x y → R' x y) (δ : LinkDiagram X R) : LinkDiagram X R' :=
  CaseTyped.relinkDiagram h δ

section Relink

variable {X : RawConstellation signature} {R R' : LinkRelation}

/-- (support; ledger G3.IC) The base's `CaseTyped.relinkDiagram_endPort`, under its old name. -/
theorem relinkDiagram_endPort (h : ∀ x y, R x y → R' x y) (δ : LinkDiagram X R)
    (e : Fin δ.graph.edgeCount) (b : Bool) :
    (relinkDiagram h δ).map.endPort e b = δ.map.endPort e b :=
  CaseTyped.relinkDiagram_endPort h δ e b

/-- **Relinking back gives the diagram** (support; ledger G3.IC): links are proofs. The base's
`CaseTyped.relinkDiagram_relinkDiagram`, under its old name. -/
theorem relinkDiagram_relinkDiagram (h : ∀ x y, R x y → R' x y) (h' : ∀ x y, R' x y → R x y)
    (δ : LinkDiagram X R) : relinkDiagram h' (relinkDiagram h δ) = δ :=
  CaseTyped.relinkDiagram_relinkDiagram h h' δ

/-- **Relinking keeps correctness and saturation**, for the same links both ways (support; ledger
G3.IC). The base's `CaseTyped.relinkDiagram_correctSaturated`, under its old name. -/
theorem relinkDiagram_correctSaturated (h : ∀ x y, R x y → R' x y)
    (h' : ∀ x y, R' x y → R x y) (δ : LinkDiagram X R) :
    (relinkDiagram h δ).CorrectSaturated ↔ δ.CorrectSaturated :=
  CaseTyped.relinkDiagram_correctSaturated h h' δ

end Relink

/-- **A shadow isomorphism, at a location with the same case-typed sites** (support; ledger
G3.IC): the same bijections, between the relinked diagrams. The base's
`CaseTyped.shadowIsoRelink`, under its old name. -/
def shadowIsoRelink (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    (hD : ∀ x y, DualC L₁ x y → DualC L₂ x y) {M T : RawConstellation signature}
    {δ ε : PairDiagram L₁ M T} (i : ShadowIso L₁ M T δ ε) :
    ShadowIso L₂ M T (relinkDiagram hD δ) (relinkDiagram hD ε) :=
  CaseTyped.shadowIsoRelink hct hD i

/-- **The shadow classes read only the case-typed sites** (support; ledger G3.IC): relinking the
diagrams in the other location's duality carries the correct saturated diagrams and their trace
shadows both ways. The base's `CaseTyped.shadowClassCount_iff_of_caseTyped`, under its old name. -/
theorem shadowClassCount_iff_of_caseTyped (hct : ∀ ℓ, L₁.IsCaseTyped ℓ ↔ L₂.IsCaseTyped ℓ)
    {M T : RawConstellation signature} {n : Nat} :
    ShadowClassCount L₁ M T n ↔ ShadowClassCount L₂ M T n :=
  CaseTyped.shadowClassCount_iff_of_caseTyped hct

namespace LocationsAgree

variable (h : LocationsAgree L₁ L₂)
include h

/-- (support; ledger G3.IC) The base's `CaseTyped.LocationsAgree.universeOne_iff`, at the base
structure with this one's fields. -/
theorem universeOne_iff {Φ : RawConstellation signature} :
    UniverseOne L₁ Φ ↔ UniverseOne L₂ Φ :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).universeOne_iff

/-- (support; ledger G3.IC) The base's `CaseTyped.LocationsAgree.pairUniverseCore_iff`, at the base
structure with this one's fields. -/
theorem pairUniverseCore_iff {M T : RawConstellation signature} :
    PairUniverseCore L₁ M T ↔ PairUniverseCore L₂ M T :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).pairUniverseCore_iff

/-- (support; ledger G3.IC) The base's `CaseTyped.LocationsAgree.pairUniverse_iff`, at the base
structure with this one's fields. -/
theorem pairUniverse_iff {M T : RawConstellation signature} :
    PairUniverse L₁ M T ↔ PairUniverse L₂ M T :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).pairUniverse_iff

/-- **Locations that agree have the same pair verdicts** (support; ledger G3.IC). The base's
`CaseTyped.LocationsAgree.psh_iff`, at the base structure with this one's fields. -/
theorem psh_iff {M T : RawConstellation signature} : PSh L₁ M T ↔ PSh L₂ M T :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).psh_iff

/-- (support; ledger G3.IC) The base's `CaseTyped.LocationsAgree.testUniverse_iff`, at the base
structure with this one's fields. -/
theorem testUniverse_iff {T : RawConstellation signature} :
    TestUniverse L₁ T ↔ TestUniverse L₂ T :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).testUniverse_iff

/-- **Locations that agree have the same `≃_c`** (support; ledger G3.IC): the same tests, with the
same verdicts. The base's `CaseTyped.LocationsAgree.equivC_iff`, at the base structure with this
one's fields. -/
theorem equivC_iff {f g : RawConstellation signature} : EquivC L₁ f g ↔ EquivC L₂ f g :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).equivC_iff

/-- **Locations that agree have the same tests of every set of members** (support; ledger G3.IC).
The base's `CaseTyped.LocationsAgree.testsOf_eq`, at the base structure with this one's fields. -/
theorem testsOf_eq : testsOf L₁ = testsOf L₂ :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).testsOf_eq

/-- **Locations that agree have the same members of every set of tests** (support; ledger G3.IC).
The base's `CaseTyped.LocationsAgree.membersOf_eq`, at the base structure with this one's
fields. -/
theorem membersOf_eq : membersOf L₁ = membersOf L₂ :=
  (⟨h.caseTyped, h.typed⟩ : CaseTyped.LocationsAgree L₁ L₂).membersOf_eq

end LocationsAgree

end Congruence

/-! ## The generated fragment, read in a signature -/

section Generated

variable {S : SortSignature}

/-- **A generated location, read in any signature, agrees with itself** (support; ledger G3.IC): the
same case-typed sites, and the same typed constellations. The two fields of the base's
`CaseTyped.locationsAgree_liftGenLocation`. -/
theorem locationsAgree_liftGenLocation (L : Location genSignature) :
    LocationsAgree (liftGenLocation S L) L :=
  ⟨(CaseTyped.locationsAgree_liftGenLocation L).caseTyped,
    (CaseTyped.locationsAgree_liftGenLocation L).typed⟩

/-- (support; ledger G3.IC) The base's `CaseTyped.psh_liftGenLocation_iff`, under its old name. -/
theorem psh_liftGenLocation_iff {L : Location genSignature} {M T : RawConstellation signature} :
    PSh (liftGenLocation S L) M T ↔ PSh L M T :=
  CaseTyped.psh_liftGenLocation_iff

/-- (support; ledger G3.IC) The base's `CaseTyped.equivC_liftGenLocation_iff`, under its old
name. -/
theorem equivC_liftGenLocation_iff {L : Location genSignature} {f g : RawConstellation signature} :
    EquivC (liftGenLocation S L) f g ↔ EquivC L f g :=
  CaseTyped.equivC_liftGenLocation_iff

/-- (support; ledger G3.IC) The base's `CaseTyped.testsOf_liftGenLocation`, under its old name. -/
theorem testsOf_liftGenLocation (L : Location genSignature) :
    testsOf (liftGenLocation S L) = testsOf L :=
  CaseTyped.testsOf_liftGenLocation L

/-- (support; ledger G3.IC) The base's `CaseTyped.membersOf_liftGenLocation`, under its old
name. -/
theorem membersOf_liftGenLocation (L : Location genSignature) :
    membersOf (liftGenLocation S L) = membersOf L :=
  CaseTyped.membersOf_liftGenLocation L

/-- (support; ledger G3.IC) The base's `CaseTyped.basisPoints_liftGenSort`, under its old name. -/
theorem basisPoints_liftGenSort (τ : CaseSort genSignature.Base) (ℓ : StableSite) :
    basisPoints S (liftGenSort S τ) ℓ = basisPoints genSignature τ ℓ :=
  CaseTyped.basisPoints_liftGenSort τ ℓ

/-- **The type of a lifted generated type is its type** (support; ledger G3.IC). The base's
`CaseTyped.caseType_liftGenSort`, under its old name. -/
theorem caseType_liftGenSort (τ : CaseSort genSignature.Base) (ℓ : StableSite) :
    caseType (liftGenSort S τ) ℓ = caseType τ ℓ :=
  CaseTyped.caseType_liftGenSort τ ℓ

/-- (support; ledger G3.IC) The base's `CaseTyped.tensorC_liftGenLocation`, under its old name. -/
theorem tensorC_liftGenLocation (L₁ L₂ : Location genSignature) (A B : PreBehaviour signature) :
    tensorC (liftGenLocation S L₁) (liftGenLocation S L₂) A B = tensorC L₁ L₂ A B :=
  CaseTyped.tensorC_liftGenLocation L₁ L₂ A B

/-- (support; ledger G3.IC) The base's `CaseTyped.parC_liftGenLocation`, under its old name. -/
theorem parC_liftGenLocation (L₁ L₂ : Location genSignature) (A B : PreBehaviour signature) :
    parC (liftGenLocation S L₁) (liftGenLocation S L₂) A B = parC L₁ L₂ A B :=
  CaseTyped.parC_liftGenLocation L₁ L₂ A B

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- (support; ledger G3.IC) The base's `CaseTyped.posLiteral_liftGenAtoms`, under its old name. -/
theorem posLiteral_liftGenAtoms (i : Nat) (ℓ : StableSite) :
    posLiteral (liftGenAtoms S κ) i ℓ = posLiteral κ i ℓ :=
  CaseTyped.posLiteral_liftGenAtoms κ i ℓ

/-- (support; ledger G3.IC) The base's `CaseTyped.negLiteral_liftGenAtoms`, under its old name. -/
theorem negLiteral_liftGenAtoms (i : Nat) (ℓ : StableSite) :
    negLiteral (liftGenAtoms S κ) i ℓ = negLiteral κ i ℓ :=
  CaseTyped.negLiteral_liftGenAtoms κ i ℓ

/-- **The interpretation of a formula over generated atoms is the base's** (support; ledger
G3.IC). The base's `CaseTyped.interpC_liftGenAtoms`, under its old name. -/
theorem interpC_liftGenAtoms : ∀ (C : Formula) (w : SequentVertex),
    interpC (liftGenAtoms S κ) C w = interpC κ C w :=
  CaseTyped.interpC_liftGenAtoms κ

/-- (support; ledger G3.IC) The base's `CaseTyped.testsC_liftGenAtoms`, under its old name. -/
theorem testsC_liftGenAtoms (C : Formula) (w : SequentVertex) :
    testsC (liftGenAtoms S κ) C w = testsC κ C w :=
  CaseTyped.testsC_liftGenAtoms κ C w

/-- (support; ledger G3.IC) The base's `CaseTyped.placedTestsC_liftGenAtoms`, under its old
name. -/
theorem placedTestsC_liftGenAtoms : ∀ Θ : Placement,
    placedTestsC (liftGenAtoms S κ) Θ = placedTestsC κ Θ :=
  CaseTyped.placedTestsC_liftGenAtoms κ

/-- **The members of a placement of generated atoms are the base's** (support; ledger G3.IC). The
base's `CaseTyped.placedC_liftGenAtoms`, under its old name. -/
theorem placedC_liftGenAtoms (Θ : Placement) : placedC (liftGenAtoms S κ) Θ = placedC κ Θ :=
  CaseTyped.placedC_liftGenAtoms κ Θ

/-- **The members of `⊢ A^⊥, B` between generated types are the base's** (support; ledger G3.PM).
The base's `CaseTyped.arrowSequent_liftGenAtoms`, under its old name. -/
theorem arrowSequent_liftGenAtoms (a b : Nat) :
    arrowSequent (liftGenAtoms S κ) a b = arrowSequent κ a b :=
  CaseTyped.arrowSequent_liftGenAtoms κ a b

variable {κ}

/-- **Determinacy at a lifted location** (support; ledger G3.PM): a sorted variable of a typed star
has a lifted type, so the two readings quantify over the same variables. The base's
`CaseTyped.determinate_liftGenLocation_iff`, under its old name. -/
theorem determinate_liftGenLocation_iff {L : Location genSignature} {Θ : Placement}
    {Φ : RawConstellation signature} :
    Determinate (liftGenLocation S L) Θ Φ ↔ Determinate L Θ Φ :=
  CaseTyped.determinate_liftGenLocation_iff

/-- **R_c-shapedness over generated atoms is the base's** (support; ledger G3.PM). The base's
`CaseTyped.rcShaped_liftGenAtoms_iff`, under its old name. -/
theorem rcShaped_liftGenAtoms_iff {Θ : Placement} {Φ : RawConstellation signature} :
    RcShaped (liftGenAtoms S κ) Θ Φ ↔ RcShaped κ Θ Φ :=
  CaseTyped.rcShaped_liftGenAtoms_iff

/-- **R_c-admissibility over generated atoms is the base's** (support; ledger G3.PM). The base's
`CaseTyped.rcAdmissible_liftGenAtoms_iff`, under its old name. -/
theorem rcAdmissible_liftGenAtoms_iff {Θ : Placement} {Φ : RawConstellation signature} :
    RcAdmissible (liftGenAtoms S κ) Θ Φ ↔ RcAdmissible κ Θ Φ :=
  CaseTyped.rcAdmissible_liftGenAtoms_iff

/-- **The case-defined arrows between generated types are the base's** (support; ledger G3.PM). The
base's `CaseTyped.caseArrow_liftGenAtoms_iff`, under its old name. -/
theorem caseArrow_liftGenAtoms_iff {a b : Nat} {f : RawConstellation signature} :
    CaseArrow (liftGenAtoms S κ) a b f ↔ CaseArrow κ a b f :=
  CaseTyped.caseArrow_liftGenAtoms_iff

end Generated

/-! ## The targets -/

/-- **Conservativity of the verdicts, for every sort signature** (generated; ledger G3.IC, given
S0.*; IF report §1.11, ll. 423–426; IK report §1.9, ll. 443–444): a generated location, read in `S`,
gives every pair the base's verdict. The base's `CaseTyped.conservativeVerdicts_at`, under its old
name. -/
theorem conservativeVerdicts_at (S : SortSignature) : ConservativeVerdicts S :=
  CaseTyped.conservativeVerdicts_at S

/-- **Conservativity of `≃_c`, for every sort signature** (generated; ledger G3.IC, given S0.*; IF
report ll. 425–426; IK report l. 112). The base's `CaseTyped.conservativeEquivC_at`, under its old
name. -/
theorem conservativeEquivC_at (S : SortSignature) : ConservativeEquivC S :=
  CaseTyped.conservativeEquivC_at S

/-- **Conservativity of the members and of the case-defined arrows, for every sort signature**
(generated; ledger G3.PM, given S0.*; IK report l. 445; IF report l. 426). The base's
`CaseTyped.conservativeArrows_at`, under its old name. -/
theorem conservativeArrows_at (S : SortSignature) : ConservativeArrows S :=
  CaseTyped.conservativeArrows_at S

/-- **`conservativeVerdicts`, proved** (generated; ledger G3.IC, given S0.* and S3.N): for N and for
lists over 2, the instances of `conservativeVerdicts_at`. -/
theorem conservativeVerdicts_holds : conservativeVerdicts :=
  ⟨conservativeVerdicts_at _, conservativeVerdicts_at _⟩

/-- **`conservativeEquivC`, proved** (generated; ledger G3.IC, given S0.* and S3.N). -/
theorem conservativeEquivC_holds : conservativeEquivC :=
  ⟨conservativeEquivC_at _, conservativeEquivC_at _⟩

/-- **`conservativeArrows`, proved** (generated; ledger G3.PM, given S0.* and S3.N): with
`conservativeEquivC` and composition, which no signature enters, `M_c^gen` is the full subcategory
of `M_c^N` on the generated types (IK report l. 445). -/
theorem conservativeArrows_holds : conservativeArrows :=
  ⟨conservativeArrows_at _, conservativeArrows_at _⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
