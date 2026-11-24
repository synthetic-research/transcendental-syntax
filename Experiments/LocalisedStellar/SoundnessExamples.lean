import Experiments.LocalisedStellar.Soundness

/-!
# The localised stellar model: examples of soundness

Instances of `LocalisedStellar.Soundness` ((V0) in #58, C3) at two MIX-free derivations, with no
metatheory of their own. Like the model's other examples, they live in `Experiments` beside the
model (role X): `Calibration` calibrates the published sources, and does not import experimental
modules.

- **The compound sequent** `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` (`compoundSequent`). Its MIX-free derivation
  `compoundDerivation` (`⊗` on two axioms, then `⅋`) has as polarised vehicle the typed linking's
  `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)]`, by definition (`compoundDerivation_oneVehicle`), so that
  vehicle is a member of `⟦⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥⟧ᵒ` (`compoundVehicle_mem_sequent`).
- **The nested sequent** `⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` (`nestedSequent`). Its MIX-free
  derivation `nestedDerivation` has as polarised vehicle the typed identity linking's
  `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)] ⊎ [+u₂(X), −v₂(X)]` (`nestedDerivation_oneVehicle`), a member
  of the nested sequent's interpretation (`nestedVehicle_mem_sequent`).

The research probes proved these two memberships first by hand (`ProbeV0Tree.typed_osequent`,
`ProbeV0Nested.nested_osequent`); here they are instances of soundness, and the direct proofs are
not promoted.

**Copies of `Calibration`'s fixtures.** `compoundSequent` is `ProofLikeTypingExamples.Γx`, its
leaves `u₀`, `u₁`, `v₀` and `v₁` are that module's `a`, `b`, `c` and `d`, and the roots `root₀` and
`root₁` are `PartitionOrthogonalityExamples.u` and `v`, as values. They are defined again here, as
the probes define them, because the model's modules do not import `Calibration`.

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed. Statements of the
research probes `Probe/V0Compound.lean` and `Probe/V0Nested.lean` (their sequents and vehicles),
`Probe/V0SoundnessScope.lean` (its two derivations) and `Probe/V0SequentSoundness.lean` (its two
instances), on branch `research/c3-v0-completeness`, unchanged, under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

/-! ## The compound sequent `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` -/

/-- The roots `(0, ε)` and `(1, ε)`. -/
abbrev root₀ : SequentVertex := (0, [])
abbrev root₁ : SequentVertex := (1, [])

/-- The leaves `u₀ = (0, l)`, `u₁ = (0, r)` of `X₀ ⊗ X₁` and `v₀ = (1, l)`, `v₁ = (1, r)` of
`X₀^⊥ ⅋ X₁^⊥`. -/
abbrev u₀ : SequentVertex := child root₀ .left
abbrev u₁ : SequentVertex := child root₀ .right
abbrev v₀ : SequentVertex := child root₁ .left
abbrev v₁ : SequentVertex := child root₁ .right

/-- **The compound sequent** `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`. -/
abbrev compoundSequent : List Formula :=
  [.tensor (.atom 0) (.atom 1), .par (.negAtom 0) (.negAtom 1)]

/-- **The typed linking's vehicle**: `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)]`. -/
abbrev compoundVehicle : RawConstellation signature := oneLinkingVehicle [(u₀, v₀), (u₁, v₁)]

/-- **A MIX-free derivation of `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`**: `⊗` on two axioms, exchanges, `⅋`, an
exchange. -/
def compoundDerivation : Derivation compoundSequent :=
  .exch [] (.par (.exch [.negAtom 0] (.exch [] (.tensor (.ax 0) (.ax 1)))))

theorem compoundDerivation_mixFree : compoundDerivation.MixFree := ⟨trivial, trivial⟩

/-- **Its polarised vehicle is `compoundVehicle`.** -/
theorem compoundDerivation_oneVehicle : compoundDerivation.oneVehicle = compoundVehicle := rfl

/-- **The typed linking's vehicle is a member of `⟦⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥⟧ᵒ`**: soundness at
`compoundDerivation`. -/
theorem compoundVehicle_mem_sequent : sequent compoundSequent compoundVehicle :=
  compoundDerivation_oneVehicle ▸
    oneVehicle_mem_sequent compoundDerivation compoundDerivation_mixFree

/-! ## The nested sequent `⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` -/

/-- `X₀ ⊗ X₁` sits at `(0, l)`, `X₀^⊥ ⅋ X₁^⊥` at `(1, l)`. -/
abbrev innerLeft : SequentVertex := child root₀ .left
abbrev innerRight : SequentVertex := child root₁ .left

/-- `(X₀ ⊗ X₁) ⅋ X₂` and `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`. -/
abbrev nestedLeft : Formula := .par (.tensor (.atom 0) (.atom 1)) (.atom 2)
abbrev nestedRight : Formula := .tensor (.par (.negAtom 0) (.negAtom 1)) (.negAtom 2)
/-- **The nested identity sequent** `⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`. -/
abbrev nestedSequent : List Formula := [nestedLeft, nestedRight]

/-- **The typed identity linking's vehicle**:
`[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)] ⊎ [+u₂(X), −v₂(X)]`. -/
abbrev nestedVehicle : RawConstellation signature :=
  oneLinkingVehicle [(child innerLeft .left, child innerRight .left),
    (child innerLeft .right, child innerRight .right), (child root₀ .right, child root₁ .right)]

/-- **A MIX-free derivation of the nested sequent**: `⊗` on two axioms, `⅋`, `⊗` with a third axiom
(both premises with nonempty contexts), exchanges, `⅋` in the context `nestedRight`. -/
def nestedDerivation : Derivation nestedSequent :=
  .par (.exch [.tensor (.atom 0) (.atom 1)] (.exch []
    (.tensor (.par (.exch [.negAtom 0] (.exch [] (.tensor (.ax 0) (.ax 1)))))
      (.exch [] (.ax 2)))))

theorem nestedDerivation_mixFree : nestedDerivation.MixFree := ⟨⟨trivial, trivial⟩, trivial⟩

/-- **Its polarised vehicle is `nestedVehicle`.** -/
theorem nestedDerivation_oneVehicle : nestedDerivation.oneVehicle = nestedVehicle := rfl

/-- **The typed identity linking's vehicle is a member of the nested sequent's interpretation**:
soundness at `nestedDerivation`. -/
theorem nestedVehicle_mem_sequent : sequent nestedSequent nestedVehicle :=
  nestedDerivation_oneVehicle ▸ oneVehicle_mem_sequent nestedDerivation nestedDerivation_mixFree

end TranscendentalSyntax.MLL.LocalisedStellarExamples
