import Experiments.LocalisedStellar.ErasedSeparation
import Experiments.LocalisedStellar.MemberCount
import Experiments.LocalisedStellar.ArrowStarPolycategory

/-!
# Research probe (#58, C3), review 29: the statements of D2 and D4

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

The headline statements of agent D's Theorems D2 and D4 (EV/judgment-target-Ib/agentD/final-report.md,
§§1, 3 and 5; the #58 record issuecomment-7224838632), written in Lean before any proof, as
propositions. The theorems that prove them are checked against these definitions
(`Probe.AdmissibleSeparation`, `Probe.ReusableObjects`).

**The definitions.**
- `AdmissibleShaped Θ Φ` (D, §1): located at the leaves `L` of `Θ`; every site ray of the members'
  sign of its leaf, at most one at each leaf and at least one; every star holds a site ray; plain
  rays allowed; and finite support, which every member has and D's constellations have implicitly.
- `payloadAt` and `BlocksVariant` (Fact 0's second condition): for each star, one permutation of
  the variables carries its payload at each of its leaves to the other constellation's payload there.
- `IsNegPar A` (D4 (iii)): `A` is a `⅋` of negative literals, any bracketing, any atoms.
- `copyArrow A` and `discardArrow A`: D4's `δ_A = ⊎ⱼ[+j@in(xⱼ), −j@a(xⱼ), −j@b(xⱼ)]` over
  `A^⊥, A, A` at the roots `0, 1, 2`, and `ε_A = ⊎ⱼ[+j@e(wⱼ)]` over `A^⊥` at the root `0`, one star
  per leaf route `j` of `A`.
- `CounitCocomm hMGU A δ ε` (D4 (i)): admissible `δ ∈ 𝐀(A; A, A)` and `ε ∈ 𝐀(A; )` with the counit
  law at the second output, `ε ∘_b δ = id_A`, and cocommutativity, `σ·δ = δ`, up to `~E`.
- `CommParComonoid hMGU A δ ε` (D4 (ii)): both counit laws, coassociativity and cocommutativity, up
  to `~ps` (`PlainSiteEquivalent`, the equality of 𝐀). Composites are Shulman's `∘^r_A` on
  representatives (`repComp`), the exchange action is naming by the permutation (`named σ.pos`),
  and the identity is the canonical identity at the roots (`rootIdent`).

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar

/-! ## D2: the shape, Fact 0, and the separation -/

section Shape

/-- **Admissible-shaped over `Θ`** (agent D, §1): located at the leaves of `Θ`; exactly one site ray
at each leaf, of the members' sign there (`sign`, `uniq`, `cover`); every star holds a site ray.
Plain rays are allowed, and the payloads are arbitrary plain terms. The support is finite, as for
every member of `Θ` (D's constellations are finite families). -/
structure AdmissibleShaped (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  /-- Its support is finite. -/
  support : ∃ N, Φ.SupportBelow N
  /-- Every ray is a site ray at a leaf, with a plain payload, or plain. -/
  located : Located (placedSites Θ) Φ
  /-- Every site ray has the members' sign of its site. -/
  sign : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
    Φ.rayRef k p = some (siteRay b ℓ t) → b = placedSign Θ ℓ
  /-- At most one site ray at each site. -/
  uniq : AtMostOneRayPerSite Φ (placedSign Θ)
  /-- At least one at each leaf. -/
  cover : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Φ (placedSign Θ) k ℓ
  /-- Every star holds a site ray. -/
  holds : ∀ k, (Φ k).isSome → ∃ ℓ, HoldsSite Φ (placedSign Θ) k ℓ

instance : Nonempty (Term signature) := ⟨X⟩

/-- **The payload at a leaf**: that of the ray of sign `s ℓ` at `ℓ`, chosen (unique when there is
at most one such ray). -/
noncomputable def payloadAt (Φ : RawConstellation signature) (s : StableSite → Bool)
    (ℓ : StableSite) : Term signature :=
  Classical.epsilon fun t => ∃ k p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)

/-- **The payload tuples of the blocks are variants** (Fact 0): for each star `k` of `Φ`, one
permutation of the variables carries `Φ`'s payload at each leaf of `k` to `Φ'`'s payload there. -/
def BlocksVariant (Θ : Placement) (Φ Φ' : RawConstellation signature) : Prop :=
  ∀ k, (Φ k).isSome → ∃ ν : VariablePermutation, ∀ ℓ, HoldsSite Φ (placedSign Θ) k ℓ →
    payloadAt Φ' (placedSign Θ) ℓ = Term.rename ν.forward (payloadAt Φ (placedSign Θ) ℓ)

end Shape

section D2Statements

/-- **D's note** (§1): every admissible member of a nonempty placement is admissible-shaped. -/
def ShapedOfAdmissibleStatement : Prop :=
  ∀ (Θ : Placement) (Φ : RawConstellation signature), Θ ≠ [] → IsAdmissibleArrow Θ Φ →
    AdmissibleShaped Θ Φ

/-- **Fact 0** (D, §1): on admissible-shaped constellations, `~E` is equality of the star
partitions together with variant payload tuples, block by block. -/
def Fact0Statement : Prop :=
  ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature),
    AdmissibleShaped Θ Φ₁ → AdmissibleShaped Θ Φ₂ →
      (ErasedEquivalent Φ₁ Φ₂ ↔
        starPartition Φ₁ (placedSign Θ) = starPartition Φ₂ (placedSign Θ) ∧ BlocksVariant Θ Φ₁ Φ₂)

/-- **Theorem D2 (a)** (D, §3.1): for a nonempty apart placement, two admissible-shaped
constellations are `~E` exactly when every test of `𝒰ᵒ_L` is orthogonal to both or to neither. -/
def D2aStatement : Prop :=
  ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature), PlacedApart Θ → Θ ≠ [] →
    AdmissibleShaped Θ Φ₁ → AdmissibleShaped Θ Φ₂ →
      (ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
        (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂))

/-- **Theorem D2 (b), the `T₁` form, as D states it** (§3.1): with equally many stars, two
admissible-shaped constellations that are not `~E` are separated in both directions. -/
def D2bStatement : Prop :=
  ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature) (M : Nat), PlacedApart Θ → Θ ≠ [] →
    AdmissibleShaped Θ Φ₁ → AdmissibleShaped Θ Φ₂ → Φ₁.SupportBelow M → Φ₂.SupportBelow M →
      starCount M Φ₁ = starCount M Φ₂ → ¬ ErasedEquivalent Φ₁ Φ₂ →
        (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
          ¬ Orthogonal (placedSites Θ) T Φ₂) ∧
        (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
          ¬ Orthogonal (placedSites Θ) T Φ₁)

/-- **Theorem D2 (b) without the count of stars**: the same conclusion for any two
admissible-shaped constellations that are not `~E`. Stronger than `D2bStatement`. -/
def D2bStrongStatement : Prop :=
  ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature), PlacedApart Θ → Θ ≠ [] →
    AdmissibleShaped Θ Φ₁ → AdmissibleShaped Θ Φ₂ → ¬ ErasedEquivalent Φ₁ Φ₂ →
      (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
        ¬ Orthogonal (placedSites Θ) T Φ₂) ∧
      (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
        ¬ Orthogonal (placedSites Θ) T Φ₁)

/-- **The corollary for admissible arrows** (D, §3.1): (a), and the `T₁` form, which needs no
count since admissible arrows have `k⊗ + 1` stars (`admissible_starCount`). -/
def D2AdmissibleStatement : Prop :=
  ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature), Θ ≠ [] →
    IsAdmissibleArrow Θ Φ₁ → IsAdmissibleArrow Θ Φ₂ →
      (ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
        (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂)) ∧
      (¬ ErasedEquivalent Φ₁ Φ₂ →
        (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
          ¬ Orthogonal (placedSites Θ) T Φ₂) ∧
        (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
          ¬ Orthogonal (placedSites Θ) T Φ₁))

end D2Statements

/-! ## D4: the reusable objects -/

section D4Definitions

/-- **A `⅋` of negative literals** (D4 (iii)), with any bracketing and any atoms. -/
inductive IsNegPar : Formula → Prop
  | negAtom (i : Nat) : IsNegPar (.negAtom i)
  | par {A B : Formula} : IsNegPar A → IsNegPar B → IsNegPar (.par A B)

/-- **The star of `δ_A` at the leaf route `π`**: `[+π@0(X), −π@1(X), −π@2(X)]`. -/
def copyStar (π : List Branch) : RawStar signature :=
  listStar [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
    siteRay false (.address (2, π)) X]

/-- **`δ_A`** over `A^⊥, A, A` at the roots `0, 1, 2`: one copy star per leaf route of `A`. -/
def copyArrow (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map copyStar)

/-- **`ε_A`** over `A^⊥` at the root `0`: the generic point `[+π@0(X)]` at each leaf route. -/
def discardArrow (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => unaryStar (siteRay true (.address (0, π)) X))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **D4 (i)**: admissible `δ ∈ 𝐀(A; A, A)` and `ε ∈ 𝐀(A; )`, with one counit law, `ε ∘_b δ = id_A`
(the cut at the last entry of `δ`), and cocommutativity, `σ·δ = δ` (the exchange of the two
outputs), both up to `~E`. -/
def CounitCocomm (A : Formula) (δ ε : RawConstellation signature) : Prop :=
  IsAdmissibleArrow (rootPlacement [A.dual, A, A] 0) δ ∧
    IsAdmissibleArrow (rootPlacement [A.dual] 0) ε ∧
    ErasedEquivalent (repComp hMGU A [] [] [A.dual, A] [] ε δ) (rootIdent A) ∧
    ErasedEquivalent (named (ListIso.swap [A.dual] [A] [A] []).pos δ) δ

/-- **D4 (ii)**: a commutative `⅋`-comonoid in 𝐀, every law up to `~ps`: the two counit laws
(`ε ∘_a δ`, `ε ∘_b δ`), coassociativity (`δ ∘_a δ`, its entries `A•, b₁, a₂, b₂` put in the order
`A•, a₂, b₂, b₁`, against `δ ∘_b δ`, with the entries `A•, a₁, a₂, b₂`) and cocommutativity. -/
def CommParComonoid (A : Formula) (δ ε : RawConstellation signature) : Prop :=
  IsAdmissibleArrow (rootPlacement [A.dual, A, A] 0) δ ∧
    IsAdmissibleArrow (rootPlacement [A.dual] 0) ε ∧
    PlainSiteEquivalent (repComp hMGU A [] [] [A.dual] [A] ε δ) (rootIdent A) ∧
    PlainSiteEquivalent (repComp hMGU A [] [] [A.dual, A] [] ε δ) (rootIdent A) ∧
    PlainSiteEquivalent
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos (repComp hMGU A [] [A, A] [A.dual] [A] δ δ))
      (repComp hMGU A [] [A, A] [A.dual, A] [] δ δ) ∧
    PlainSiteEquivalent (named (ListIso.swap [A.dual] [A] [A] []).pos δ) δ

end D4Definitions

section D4Statements

/-- **Theorem D4** (D, §5): for a formula `A` (MLL without units), (i) ⇔ (iii) and (ii) ⇔ (iii); the
structure is then unique, up to `~E` under (i) and up to `~ps` under (ii). -/
def D4Statement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula),
    ((∃ δ ε, CounitCocomm hMGU A δ ε) ↔ IsNegPar A) ∧
    ((∃ δ ε, CommParComonoid hMGU A δ ε) ↔ IsNegPar A) ∧
    (∀ δ ε, CounitCocomm hMGU A δ ε →
      ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A)) ∧
    (∀ δ ε, CommParComonoid hMGU A δ ε →
      PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A))

/-- **D4, the forward half** (iii) ⇒ (ii), with the canonical structure. -/
def D4ForwardStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula),
    IsNegPar A → CommParComonoid hMGU A (copyArrow A) (discardArrow A)

end D4Statements

end TranscendentalSyntax.MLL.ProbeR00
