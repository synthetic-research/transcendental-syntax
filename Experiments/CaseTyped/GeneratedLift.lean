import Experiments.CaseTyped.Behaviours

/-!
# R_c⁺: the generated types read in any sort signature, and the shapes of conservativity

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module defines, over any sort signature `S`, how a
generated type, a location of generated types and an assignment of generated types to atoms are
read in `S`, and states the three shapes of conservativity on that fragment. It is the base owner
of the extension of the generated sorts that the review of #542 asks (6171532939, item 7: "Move
the generic lift, unlift and conservativity infrastructure out of Naturals to an owner for
generated-sort extension, then the generic embedding spec/proofs can live below both instances"),
and the review of #548 sets next (6173764333, item 6). Its proofs are
`CaseTyped.GeneratedLiftProofs`'.

**What `S` ranges over.** A sort signature: base sorts, and base constructors with their sorts and
the codes of their symbols. The raw signature of terms, R00's `signature`, is the same for every
`S`; nothing here abstracts over the syntax of terms, or is claimed of an extension of it.

**What it defines**, over a sort signature `S`.
- *The lift of a generated type* (`liftGenSort S`): `1`, sums and products, unchanged;
  `genSignature` has no base sort.
- *The lift of a location* (`liftGenLocation S`): the same sites, each case-typed one with its
  type lifted, and the R00 sites unchanged.
- *The lift of an assignment of atoms* (`liftGenAtoms S`): each case-typed atom's type lifted, and
  the R00 atoms unchanged.

**What it states**, each as a `def … : Prop` over `S`, the shape of a statement.
- `ConservativeVerdicts S`: at every location of the generated types and R00 sites, read in `S`, a
  member and a test pass in `S` exactly when they pass in R_c⁺.
- `ConservativeEquivC S`: `≃_c` is the same at such a location and at its lift.
- `ConservativeArrows S`: the members of `⊢ A^⊥, B` and the case-defined arrows are the same at
  every assignment of generated types and R00 atoms and at its lift.

All three are proved for every sort signature in `CaseTyped.GeneratedLiftProofs`
(`conservativeVerdicts_at`, `conservativeEquivC_at`, `conservativeArrows_at`).

**Where they were, and their old names.** Until the helpers' consolidation these were
`CaseTyped.Naturals.Targets`', P3's specification, in the namespace `Naturals`. They are defined
here under the same names in the base namespace, and `CaseTyped.Naturals.Targets` keeps each old
name as a thin wrapper at its type: `Naturals.liftGenSort S` is `liftGenSort S`, and so on for the
six. P3's targets `Naturals.conservativeVerdicts`, `Naturals.conservativeEquivC` and
`Naturals.conservativeArrows`, at N and at lists over 2, stay there.

**Source contract.** The P3 reports, read-only in the Gate 0 notes (reports/IF-final-report.md,
reports/IK-final-report.md): IF report §1.11, ll. 423–426: "With sorted constructors, a typed
constellation at finite-type or R00 sites contains no N- or L2-position … So verdicts and ≃_c on
the finite types are unchanged"; IK report §1.9, ll. 443–445: "M_c^gen is the full subcategory of
M_c^N on the finite types, with the same hom-sets, ≃_c and composition". The reviews of #542
(6171532939, item 7) and of #548 (6173764333, item 6), quoted above, for the placement.

**What is not claimed.**
- Any statement at a location with a site of a sort outside the generated types: there two
  signatures differ, as they should.
- Anything about N or lists over 2: the extensions' targets are theirs.
- Conservativity over R00 (plan §1.2 (f)), a different statement: it compares R_c⁺ with R00, not
  two signatures of R_c⁺.
- That every sort of `S` with finitely many closed values is a lift: no statement here reads the
  values of a sort.

**Choices made here.**
- *The names are the extension's, in the base namespace*, so that the definitions and the
  statements moved here keep their text, and the old names in `Naturals` are wrappers of these.
- *Definitions apart from their proofs*: `CaseTyped.Naturals.Targets`, a statement module, defines
  its old names from these, and imports no proof.

**Choice.** No `Classical.choice`. The three lifts use no axiom; the three shapes use `propext` and
`Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Support: `liftGenSort`, `liftGenLocation`, `liftGenAtoms`,
`ConservativeVerdicts` and `ConservativeEquivC` (G3.IC); `ConservativeArrows` (G3.PM). Each row is
the old name's, with this module and the base scope. Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.Behaviours`, for `EquivC`, `arrowSequent` and `CaseArrow`, and through it
`CaseTyped.Shadows` (`PSh`), `CaseTyped.Constellations` (`Location`) and `CaseTyped.Sorts`
(`genSignature`, `CaseSort`). No module of an extension, no proof module and no calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The generated types, read in a signature -/

/-- **A generated type as a type of an extended signature** (support; ledger G3.IC): `1`, sums and
products, unchanged; `genSignature` has no base sort. `Naturals.liftGenSort` is this, under its
name in `CaseTyped.Naturals.Targets`. -/
def liftGenSort (S : SortSignature) : CaseSort genSignature.Base → CaseSort S.Base
  | .one => .one
  | .sum a b => .sum (liftGenSort S a) (liftGenSort S b)
  | .prod a b => .prod (liftGenSort S a) (liftGenSort S b)
  | .base b => nomatch (b : Empty)

/-- **A location of the generated types, read in an extended signature** (support; ledger G3.IC):
the same sites, each case-typed one with its type lifted, and the R00 sites unchanged.
`Naturals.liftGenLocation` is this. -/
def liftGenLocation (S : SortSignature) (L : Location genSignature) : Location S where
  sites := L.sites
  sortAt := fun ℓ => (L.sortAt ℓ).map (liftGenSort S)

/-- **An assignment of generated types to atoms, read in an extended signature** (support; ledger
G3.IC): each case-typed atom's type lifted, and the R00 atoms unchanged. `Naturals.liftGenAtoms`
is this. -/
def liftGenAtoms (S : SortSignature) (κ : Nat → Option (CaseSort genSignature.Base)) :
    Nat → Option (CaseSort S.Base) :=
  fun i => (κ i).map (liftGenSort S)

/-! ## The shapes of conservativity -/

/-- **Pair verdicts are unchanged on the generated fragment** (support, the statement's shape;
ledger G3.IC): at every location of the generated types and R00 sites, read in `S`, a member and a
test pass in `S` exactly when they pass in R_c⁺. Proved for every `S`
(`CaseTyped.GeneratedLiftProofs`: `conservativeVerdicts_at`). `Naturals.ConservativeVerdicts` is
this. -/
def ConservativeVerdicts (S : SortSignature) : Prop :=
  ∀ (L : Location genSignature) (M T : RawConstellation signature),
    PSh (liftGenLocation S L) M T ↔ PSh L M T

/-- **`≃_c` is unchanged on the generated fragment** (support, the statement's shape; ledger
G3.IC). Proved for every `S` (`CaseTyped.GeneratedLiftProofs`: `conservativeEquivC_at`).
`Naturals.ConservativeEquivC` is this. -/
def ConservativeEquivC (S : SortSignature) : Prop :=
  ∀ (L : Location genSignature) (f g : RawConstellation signature),
    EquivC (liftGenLocation S L) f g ↔ EquivC L f g

/-- **The members of `⊢ A^⊥, B` and the case-defined arrows are unchanged on the generated
fragment** (support, the statement's shape; ledger G3.PM), at every assignment of generated types
and R00 atoms. Composition is unchanged by definition: `CompositeExecution` does not mention the
signature. Proved for every `S` (`CaseTyped.GeneratedLiftProofs`: `conservativeArrows_at`).
`Naturals.ConservativeArrows` is this. -/
def ConservativeArrows (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (f : RawConstellation signature),
    (arrowSequent (liftGenAtoms S κ) a b f ↔ arrowSequent κ a b f) ∧
      (CaseArrow (liftGenAtoms S κ) a b f ↔ CaseArrow κ a b f)

end TranscendentalSyntax.MLL.CaseTyped
