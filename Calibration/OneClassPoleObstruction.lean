import TranscendentalSyntax.LocatedBehaviours

/-!
# A one-class observation cannot be a pole over a base universe

A calibration for #58's C3 programme, on the question that #329's review (section 3) and
#331's review raised: can the located semantics characterise MLL without MIX? The located
semantics identifies its universe with its pole: `𝒰_L` is a base universe
(`PreBehaviour.BaseUniverse`: closed under unions with no link across) and the pole of `O_L`
(`PreBehaviour.IsPole`, through `Locations.isPole_universeAt`). This module shows that no
observation that counts at most one class can take `O_L`'s place in that architecture.

- **Two classes across a union** (`not_atMostOneClass_disjointUnion`). If
  `X` and `Y` have no link across for `S` and each has a correct saturated class for `S`, then
  `X ⊎ Y` has two distinct classes: #195's `inl` and `inr` split back to the two sides
  (`RayInjectiveCorrectSaturatedDiagram.split_inl`, `split_inr`).
- **A pole whose relation counts at most one class is no base universe, beyond the trivial**
  (`not_baseUniverse_of_atMostOneClass`). If `U` is the pole of `O`, `U`
  is a base universe, and `O X Y` asks `X ⊎ Y` to have at most one class, then no two members
  of `U` with no link across both have a class. The base universe puts their union in `U`,
  the pole makes the two orthogonal, and the union has two classes. The closure under unions
  with no link across is the field that #297's MIX law (`tensorIn_subset_localParAt`) and the
  pre-tensor's membership of `𝒰_L` (`Locations.pretensor_universeAt`) consume.
- **ES2022's `⊥^1`, counting classes, is the relation of no pole**
  (`not_isPole_orthogonalOneClasses`): a pole's empty test asks `∅ ⊥ ∅`, and `∅ ⊎ ∅` has no
  class (`not_class_empty`).

This motivates, but does not prove necessary or sufficient, separating the carrier universe (which
may contain `∅` and stay closed under unions with no link across, for MIX and composition) from
the observation of success (which may exclude `∅`), for an MLL-only observation counting one class
as in ES2022 Def 5.1's `⊥^1`. `PreBehaviour.IsPole` cannot name the exactly-one pole at all, even on
a proper subset `P ⊂ U`, because it asks for an empty test. `not_baseUniverse_of_atMostOneClass` is a
conditional nondegeneracy obstruction (it needs two class-bearing members with no link across),
and `AtMostOneClass` allows zero classes, so it is not `⊥^1`. This is a
statement about the library's architecture, in the counting-classes reading, on the
ray-injective reconstruction of ES2022's execution. It does not show that an MLL-only located
semantics is impossible, nor that `mixAxioms`'s vehicle fails a one-class located test
(true by hand, not proved here); it is not ES2022 Thm 6.12 or Thm 6.14, which use `⊥^1` among
all constellations, with no universe.
-/

namespace TranscendentalSyntax.SourceStellar.OneClassPoleObstruction

variable {σ : Signature}

/-- **At most one correct saturated class** for `S`: any two coincide. -/
def AtMostOneClass (Φ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S, d = d'

/-- **Two classes across a union with no link across**: a class of `X` and a class of `Y` are
two distinct classes of `X ⊎ Y`, since splitting takes them back to different sides. -/
theorem not_atMostOneClass_disjointUnion {X Y : RawConstellation σ}
    {S : Bool → Nat → Prop} (h : X.NoLinkAcross Y S)
    (cX : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw X) S)
    (cY : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Y) S) :
    ¬ AtMostOneClass (X.disjointUnion Y) S := by
  intro hone
  have e := congrArg (RayInjectiveCorrectSaturatedDiagram.split h)
    (hone (RayInjectiveCorrectSaturatedDiagram.inl Y h cX)
      (RayInjectiveCorrectSaturatedDiagram.inr X h cY))
  rw [RayInjectiveCorrectSaturatedDiagram.split_inl,
    RayInjectiveCorrectSaturatedDiagram.split_inr] at e
  cases e

/-- **Exactly one class is at most one.** -/
theorem atMostOneClass_of_singleClass {Φ : RawConstellation σ}
    {S : Bool → Nat → Prop} (h : Φ.SingleClass S) : AtMostOneClass Φ S := by
  obtain ⟨d, hd⟩ := h
  intro d₁ d₂
  rw [hd d₁, hd d₂]

/-- **A pole whose relation counts at most one class is no base universe, beyond the trivial**:
if `U` is the pole of `O` and a base universe for `S`, and `O X Y` asks `X ⊎ Y` to have at most
one class for `S`, then two members of `U` with no link across cannot both have a class. -/
theorem not_baseUniverse_of_atMostOneClass {U : PreBehaviour σ}
    {O : RawConstellation σ → RawConstellation σ → Prop} {S : Bool → Nat → Prop}
    (hP : PreBehaviour.IsPole U O) (hU : PreBehaviour.BaseUniverse S U)
    (hO : ∀ X Y, O X Y → AtMostOneClass (X.disjointUnion Y) S)
    {X Y : RawConstellation σ} (hX : U X) (hY : U Y) (h : X.NoLinkAcross Y S)
    (cX : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw X) S)
    (cY : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Y) S) : False :=
  not_atMostOneClass_disjointUnion h cX cY
    (hO X Y ((hP.iff X Y).mpr (hU.disjointUnion h hX hY)))

/-- **ES2022's `⊥^1`, counting classes, is the relation of no pole**: a pole has `∅` as a test
in its universe, so `∅ ⊥ ∅`, but `∅ ⊎ ∅` presents `∅`, which has no class. -/
theorem not_isPole_orthogonalOneClasses (U : PreBehaviour σ) (S : Bool → Nat → Prop) :
    ¬ PreBehaviour.IsPole U (OrthogonalOneClasses S) := by
  intro hP
  have h : (emptyConstellation σ).SingleClass S :=
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right _)
      (hP.hasEmptyTest.2 _ hP.hasEmptyTest.1)
  obtain ⟨d, -⟩ := h
  exact not_class_empty S d

end TranscendentalSyntax.SourceStellar.OneClassPoleObstruction
