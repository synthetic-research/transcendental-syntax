import Experiments.CaseTyped.Naturals.Grid
import Experiments.CaseTyped.Naturals.Formation
import Experiments.CaseTyped.Targets

/-!
# R_c⁺ with N: P3's target statements and the sources' computed cases

(Header written last.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Item 1: conservativity on the overlap with the base -/

/-- **A generated type as a type of an extended signature** (support; ledger G3.IC): `1`, sums and
products, unchanged; `genSignature` has no base sort. -/
def liftGenSort (S : SortSignature) : CaseSort genSignature.Base → CaseSort S.Base
  | .one => .one
  | .sum a b => .sum (liftGenSort S a) (liftGenSort S b)
  | .prod a b => .prod (liftGenSort S a) (liftGenSort S b)
  | .base b => nomatch (b : Empty)

/-- **A location of the generated types, read in an extended signature** (support; ledger G3.IC):
the same sites, each case-typed one with its type lifted, and the R00 sites unchanged. -/
def liftGenLocation (S : SortSignature) (L : Location genSignature) : Location S where
  sites := L.sites
  sortAt := fun ℓ => (L.sortAt ℓ).map (liftGenSort S)

/-- **An assignment of generated types to atoms, read in an extended signature** (support; ledger
G3.IC): each case-typed atom's type lifted, and the R00 atoms unchanged. -/
def liftGenAtoms (S : SortSignature) (κ : Nat → Option (CaseSort genSignature.Base)) :
    Nat → Option (CaseSort S.Base) :=
  fun i => (κ i).map (liftGenSort S)

/-- **Pair verdicts are unchanged on the generated fragment** (support, the statement's shape;
ledger G3.IC): at every location of the generated types and R00 sites, read in `S`, a member and a
test pass in `S` exactly when they pass in R_c⁺. -/
def ConservativeVerdicts (S : SortSignature) : Prop :=
  ∀ (L : Location genSignature) (M T : RawConstellation signature),
    PSh (liftGenLocation S L) M T ↔ PSh L M T

/-- **`≃_c` is unchanged on the generated fragment** (support, the statement's shape; ledger G3.IC).
-/
def ConservativeEquivC (S : SortSignature) : Prop :=
  ∀ (L : Location genSignature) (f g : RawConstellation signature),
    EquivC (liftGenLocation S L) f g ↔ EquivC L f g

/-- **The members of `⊢ A^⊥, B` and the case-defined arrows are unchanged on the generated
fragment** (support, the statement's shape; ledger G3.PM), at every assignment of generated types
and R00 atoms. Composition is unchanged by definition: `CompositeExecution` does not mention the
signature. -/
def ConservativeArrows (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (f : RawConstellation signature),
    (arrowSequent (liftGenAtoms S κ) a b f ↔ arrowSequent κ a b f) ∧
      (CaseArrow (liftGenAtoms S κ) a b f ↔ CaseArrow κ a b f)

/-- **Conservativity, the verdicts** (target; ledger G3.IC; IF report §1.11, ll. 423–426: "With
sorted constructors, a typed constellation at finite-type or R00 sites contains no N- or
L2-position … So verdicts and ≃_c on the finite types are unchanged"; IK report §1.9, ll. 443–444;
VIF report §1.8, ll. 241–244; VIK report l. 40 and ll. 230–231): adding N, or lists over 2, to the
signature leaves every pair verdict at a location of generated types and R00 sites as it was. The
plan's first target of an extension (§3: "Each starts with its conservativity theorem on the overlap
with the base"). Both sides are R_c⁺, with the same constellations and the same test carriers:
unlike conservativity over R00 (plan §1.2 (f)), no fragment of the payloads needs naming. -/
def conservativeVerdicts : Prop :=
  ConservativeVerdicts natSignature ∧ ConservativeVerdicts listTwoSignature

/-- **Conservativity, `≃_c`** (target; ledger G3.IC; IF report l. 106 and ll. 425–426; IK report
l. 112, "On finite types, verdicts and ≃_c are unchanged"): stated apart from the verdicts, as the
review of #477 asks of conservativity claims ("Equality of whole orthogonals or of contextual
equivalences is a separate claim"). -/
def conservativeEquivC : Prop :=
  ConservativeEquivC natSignature ∧ ConservativeEquivC listTwoSignature

/-- **Conservativity, the arrows** (target; ledger G3.PM; IK report §1.9, l. 445: "M_c^gen is the
full subcategory of M_c^N on the finite types, with the same hom-sets, ≃_c and composition. So
M_c^gen ≃ FinSet_{≠∅} is unchanged"; IF report l. 426; VIK report l. 40): the members of `⊢ A^⊥, B`
and the case-defined arrows between generated types are the same in both signatures. With
`conservativeEquivC`, and composition, which no signature enters, `M_c^gen` is the full subcategory
of `M_c^N` on the finite types. -/
def conservativeArrows : Prop :=
  ConservativeArrows natSignature ∧ ConservativeArrows listTwoSignature

/-! ## Item 1: the base theorems at N, by instance

The base states these targets at the generated types (`genSignature`). Each is restated here over a
signature `S` (`…At S`), with its base statement the instance at `genSignature`, by `rfl`
(`…_eq_…At`), and the N-target the instance at `natSignature`. The base's targets stated for every
signature hold at N by instance with no restatement: `lemmaB`, `negativeTestRejection`, `exactness`
(with `finiteCtors_nat` and `basesInhabited_nat`), `dEqualsDc`, `polarGalois`, `pshSymm`,
`b18TestFamilies` and `arrowSequentTests` (with `basesInhabited_nat`). -/

/-- **IC2's statement over a signature** (support; ledger G3.IC): `copoints` with `S` for
`genSignature`. -/
def copointsAt (S : SortSignature) : Prop :=
  ∀ (τ : CaseSort S.Base) (o : StableSite) (T : RawConstellation signature),
    (coPoints τ o T ↔ TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
          DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G))) ∧
    (coPoints τ o T → EquivC (Location.single o τ) T (emptyConstellation signature) ∨
      EquivC (Location.single o τ) T (discardStar o))

/-- (support; ledger G3.IC) `copoints` is `copointsAt` at the generated types. -/
theorem copoints_eq_copointsAt : copoints = copointsAt genSignature := rfl

/-- **IC2 at N, the co-points** (target; ledger G3.IC; IK report §1.0, l. 137, at every type of
`M_c^N`: "The co-points are ∅, the total consumers and the exhaustive disjoint splits. A blank star
is impossible, because every guard has a closed instance"; IF report l. 82–83 and §1.2, ll.
152–154, at N: "∅ and the exhaustive splits D_m … Up to ≃_c there are two: ∅ and ε"; VIF report
l. 36): at every type of `M_c^N`, the co-points are `∅` and the nonempty exhaustive disjoint
families of consumers, up to pads, and each is `≃_c` to `∅` or to `ε`. The second clause at types
other than N is the base's argument, VH's η-ref, which holds at infinite sorts (VIK report l. 106:
"Step 4 grounds ψ(π) using Z2 only"). -/
def copointsNat : Prop := copointsAt natSignature

/-- **IC3's statement over a signature** (support; ledger G3.IC): `typeMembers` with `S`. -/
def typeMembersAt (S : SortSignature) : Prop :=
  ∀ (τ : CaseSort S.Base) (o : StableSite) (Φ : RawConstellation signature),
    caseType τ o Φ ↔ UniverseOne (Location.single o τ) Φ ∧
      ∃ Γ t, InT S Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t)

/-- (support; ledger G3.IC) `typeMembers` is `typeMembersAt` at the generated types. -/
theorem typeMembers_eq_typeMembersAt : typeMembers = typeMembersAt genSignature := rfl

/-- **IC1 and G1 at N, the members of a type** (target; ledger G3.IC; IK report §1.0, l. 138, at
every type of `M_c^N`: "Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}"; IF report ll. 79–80 and l. 149, at N:
"Bas_N^⊥⊥ = T_N, with the generic and partial points. Every member of every non-empty X^⊥⊥ is a
single-star point"; IF report l. 382, at N × N, "with the correlated points"; VIF report l. 35):
the members of `⟦τ⟧` at every type of `M_c^N` are its points `[−o(t)]`, `t ∈ T_τ`, up to pads. -/
def typeMembersNat : Prop := typeMembersAt natSignature

/-- **IC6's statement over a signature** (support; ledger G3.IC): `memberIffExhaustive` with `S`. -/
def memberIffExhaustiveAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    κ a = some A → κ b = some B → ∀ f, RcAdmissible κ (arrowPlacement a b) f →
      (arrowSequent κ a b f ↔ ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f)

/-- (support; ledger G3.IC) `memberIffExhaustive` is `memberIffExhaustiveAt` at the generated
types. -/
theorem memberIffExhaustive_eq_memberIffExhaustiveAt :
    memberIffExhaustive = memberIffExhaustiveAt genSignature := rfl

/-- **IK's A1, member iff exhaustive, at N** (target; ledger G3.IC; IK report l. 44 and §1.1,
ll. 146–161: "For all types A and B of M_c^N, an admissible arrow is a member of ⊢ A^⊥, B iff it
is exhaustive … No step uses the size of V_A or V_B"; VIK report l. 23; IF report l. 386 at
N × N): IC6 at every pair of types of `M_c^N`. -/
def memberIffExhaustiveNat : Prop := memberIffExhaustiveAt natSignature

/-- **D1-a's statement over a signature** (support; ledger G3.PM): `arrowMembersRcShaped` with
`S`. -/
def arrowMembersRcShapedAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    κ a = some A → κ b = some B → ∀ f, arrowSequent κ a b f →
      RcShaped κ (arrowPlacement a b) f ∧ ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f

/-- (support; ledger G3.PM) `arrowMembersRcShaped` is `arrowMembersRcShapedAt` at the generated
types. -/
theorem arrowMembersRcShaped_eq_arrowMembersRcShapedAt :
    arrowMembersRcShaped = arrowMembersRcShapedAt genSignature := rfl

/-- **DT's D1-a at N** (target; ledger G3.PM; IK report §1.3, ll. 221–222: "Where finiteness does
not enter: D1-a uses closed points against ∅ and ε"; VIK report §1.4, l. 138, "None uses the size of
a sort"): every member of `⊢ A^⊥, B` between types of `M_c^N` is R_c-shaped and exhaustive. -/
def arrowMembersRcShapedNat : Prop := arrowMembersRcShapedAt natSignature

/-- **D1-b's statement over a signature** (support; ledger G3.PM): `equivCIffRel` with `S`. -/
def equivCIffRelAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    κ a = some A → κ b = some B → ∀ f g, RcShaped κ (arrowPlacement a b) f →
      RcShaped κ (arrowPlacement a b) g → (∃ k, (f k).isSome) → (∃ k, (g k).isSome) →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)

/-- (support; ledger G3.PM) `equivCIffRel` is `equivCIffRelAt` at the generated types. -/
theorem equivCIffRel_eq_equivCIffRelAt : equivCIffRel = equivCIffRelAt genSignature := rfl

/-- **DT's D1-b at N** (target; ledger G3.PM; IK report §1.3, ll. 223–227: "D1-b and D1-d. DT's
normal form holds as stated … Lemma 0 is A_N(ii)"; VIK report l. 27 and l. 138): on non-empty
R_c-shaped candidates between types of `M_c^N`, `≃_c` is equality of the relations. On the
R_c-admissible arrows it is IK's Result S (`separationNat`). -/
def equivCIffRelNat : Prop := equivCIffRelAt natSignature

/-- **D-4's statement over a signature** (support; ledger G3.PM): `copyLaw` with `S`. -/
def copyLawAt (S : SortSignature) : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (A B : CaseSort S.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          EquivC ((Location.single (rootSite 0) A).union
            ((Location.single (leafSite 3 .left) B).union
              (Location.single (leafSite 3 .right) B))) E₁ E₂) ↔
        ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') ∧
      ((∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
          EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0))) ↔
        ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f)

/-- (support; ledger G3.PM) `copyLaw` is `copyLawAt` at the generated types. -/
theorem copyLaw_eq_copyLawAt : copyLaw = copyLawAt genSignature := rfl

/-- **DT's copy and discard laws at N** (target; ledger G3.PM; IK report l. 57–62 and §1.3,
ll. 217–219: "DT's D4 equivalences hold up to ≃_c … D2 and D3: fibre sizes are ∏|V|, now possibly
ℵ₀, and the one-value sorts are still the products of 1"; VIK report l. 27 and ll. 142–146): at
types of `M_c^N`, copy holds up to `≃_c` iff every fibre of `R_f` has at most one element, and
discard iff `f` is exhaustive. -/
def copyLawNat : Prop := copyLawAt natSignature

/-- **The copy law's non-vacuity over a signature** (support; ledger G3.PM): `copyLawExecutions`
with `S`. -/
def copyLawExecutionsAt (S : SortSignature) : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (A B : CaseSort S.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∃ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
          ∀ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
            MemberUniverse ((Location.single (rootSite 0) A).union
              ((Location.single (leafSite 3 .left) B).union
                (Location.single (leafSite 3 .right) B))) E₁) ∧
      ((∃ E₂, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂) ∧
          ∀ E₂, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
            MemberUniverse ((Location.single (rootSite 0) A).union
              ((Location.single (leafSite 3 .left) B).union
                (Location.single (leafSite 3 .right) B))) E₂) ∧
      ((∃ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E) ∧
          ∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
            MemberUniverse (Location.single (rootSite 0) A) E)

/-- (support; ledger G3.PM) `copyLawExecutions` is `copyLawExecutionsAt` at the generated types. -/
theorem copyLawExecutions_eq_copyLawExecutionsAt :
    copyLawExecutions = copyLawExecutionsAt genSignature := rfl

/-- **The copy law's executions at N exist and lie in the universe** (target; ledger G3.PM; the
review of #474's rule that a law over executions comes with their existence, as `copyLawExecutions`
for `copyLaw`; IK report §1.3, ll. 246–248, the executed copies at N): `copyLawNat` cannot hold by
vacuity. -/
def copyLawExecutionsNat : Prop := copyLawExecutionsAt natSignature

/-- **D-3's non-vacuity over a signature** (support; ledger G3.PM): `compositionExecutions` with
`S`. -/
def compositionExecutionsAt (S : SortSignature) : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      (∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁) ∧
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
        ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) ∧
      ∀ E, CompositeExecution b f g E → MemberUniverse (arrowLocation κ a c) E

/-- (support; ledger G3.PM) `compositionExecutions` is `compositionExecutionsAt` at the generated
types. -/
theorem compositionExecutions_eq_compositionExecutionsAt :
    compositionExecutions = compositionExecutionsAt genSignature := rfl

/-- **Composites of arrows of `M_c^N` exist and lie in the universe** (target; ledger G3.PM; IK
report §1.4, ll. 266–270; VIK report l. 191 and §1.5): the non-vacuity of the laws below. -/
def compositionExecutionsNat : Prop := compositionExecutionsAt natSignature

/-- **Lemma A's statement over a signature** (support; ledger G3.PM): `compositionLemmaA` with `S`.
-/
def compositionLemmaAAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ → ∀ E,
        WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
          IsExecution DualD (fun _ => False)
            (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E) ∧
      ∀ E, CompositeExecution b f g E → CaseArrow κ a c E ∧
        ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
            ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z

/-- (support; ledger G3.PM) `compositionLemmaA` is `compositionLemmaAAt` at the generated types. -/
theorem compositionLemmaA_eq_compositionLemmaAAt :
    compositionLemmaA = compositionLemmaAAt genSignature := rfl

/-- **IK's A4, Lemma A at N** (target; ledger G3.PM; IK report §1.4, ll. 266–270: "For arrows f
and g of M_c^N, the executed wired cut g∘f is an arrow: typed, by A_N(iii); determinate, with
non-unifiable guards …; exhaustive, and it computes ḡ∘f̄; nothing is frozen"; VIK report l. 190;
IK's K1, l. 286): composition by execution keeps the arrows of `M_c^N`, and computes the composite
function. With `separationNat` (faithful) this is the functor of IK's K2 (`pmAdequacy`). -/
def compositionLemmaANat : Prop := compositionLemmaAAt natSignature

/-- **Congruence's statement over a signature** (support; ledger G3.PM): `compositionCongr` with
`S`. -/
def compositionCongrAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f f' g g', CaseArrow κ a b f → CaseArrow κ a b f' → CaseArrow κ b c g →
      CaseArrow κ b c g' → EquivC (arrowLocation κ a b) f f' →
      EquivC (arrowLocation κ b c) g g' →
      ∀ E E', CompositeExecution b f g E → CompositeExecution b f' g' E' →
        EquivC (arrowLocation κ a c) E E'

/-- (support; ledger G3.PM) `compositionCongr` is `compositionCongrAt` at the generated types. -/
theorem compositionCongr_eq_compositionCongrAt :
    compositionCongr = compositionCongrAt genSignature := rfl

/-- **`≃_c` is a congruence for composition at N** (target; ledger G3.PM; IK report l. 272:
"Congruence: f ≃_c f′ ⟹ f̄ = f̄′ ⟹ (g∘f)‾ = (g∘f′)‾ ⟹ g∘f ≃_c g∘f′, by S both times"). -/
def compositionCongrNat : Prop := compositionCongrAt natSignature

/-- **The unit laws' statement over a signature** (support; ledger G3.PM): `compositionUnits` with
`S`. -/
def compositionUnitsAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (A B : CaseSort S.Base), κ a = some A → κ b = some B →
    ∀ ι : RawConstellation signature,
      ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) X]] →
      CaseArrow κ a a ι ∧ ∀ f, CaseArrow κ a b f →
        (∀ E, CompositeExecution a ι f E → EquivC (arrowLocation κ a b) E f) ∧
        ∀ E, CompositeExecution b f ι E → EquivC (arrowLocation κ a b) E f

/-- (support; ledger G3.PM) `compositionUnits` is `compositionUnitsAt` at the generated types. -/
theorem compositionUnits_eq_compositionUnitsAt :
    compositionUnits = compositionUnitsAt genSignature := rfl

/-- **The identity is a unit at N** (target; ledger G3.PM; IK report l. 271: "Laws: associativity
and units, with the single-star identity, hold up to ~ps"; only `≃_c` is claimed here). -/
def compositionUnitsNat : Prop := compositionUnitsAt natSignature

/-- **Associativity's statement over a signature** (support; ledger G3.PM): `compositionAssoc` with
`S`. -/
def compositionAssocAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c d : Nat)
    (A B C D : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some D → ∀ f g h, CaseArrow κ a b f → CaseArrow κ b c g → CaseArrow κ c d h →
      ∀ E₁ E₂ E₃ E₄, CompositeExecution b f g E₁ → CompositeExecution c E₁ h E₂ →
        CompositeExecution c g h E₃ → CompositeExecution b f E₃ E₄ →
        EquivC (arrowLocation κ a d) E₂ E₄

/-- (support; ledger G3.PM) `compositionAssoc` is `compositionAssocAt` at the generated types. -/
theorem compositionAssoc_eq_compositionAssocAt :
    compositionAssoc = compositionAssocAt genSignature := rfl

/-- **Composition is associative at N** (target; ledger G3.PM; IK report l. 271; only `≃_c` is
claimed, not `~ps`): with `compositionUnitsNat`, IK's K1, "M_c^N is a category" (IK report l. 286).
-/
def compositionAssocNat : Prop := compositionAssocAt natSignature

/-! ## Item 2: exactness at N, N + N, 1 + N, 2 × N and lists over 2, and its failure at N × N -/

/-- **Theorem 2's formula holds at N, N + N, 1 + N, 2 × N and every finite type** (target; ledger
G3.exact; IF report §1.3, l. 191: "Exact: N, N + N, 1 + N, 2 × N, L2, and every finite sort"; IF
report ll. 157–166, Theorem 2_N; VIF report ll. 13–16 and l. 86; IF record 7238256438 §2): at
every site, for every set of points, finite or infinite, `X^⊥⊥` is given by instance sets. By the
base's `exactness` (proved), each case is condition (iii): no term of the type repeats a variable
of an infinite sort. -/
def exactNaturalSorts : Prop :=
  ∀ o : StableSite,
    theorem2Formula natSignature sortNat o ∧
      theorem2Formula natSignature (.sum sortNat sortNat) o ∧
      theorem2Formula natSignature (.sum .one sortNat) o ∧
      theorem2Formula natSignature (.prod sortTwo sortNat) o ∧
      ∀ τ : CaseSort natSignature.Base, FiniteSort natSignature τ → theorem2Formula natSignature τ o

/-- **Theorem 2's formula holds at lists over 2** (target; ledger G3.exact; IF report l. 191 and
§1.7, l. 330: "It is exact: each term has one L2-position, and only variables of sort 2 are
shared"; VIF report l. 86 and l. 238). -/
def exactListsOverTwo : Prop := ∀ o : StableSite, theorem2Formula listTwoSignature sortList o

/-- **Theorem 2's formula fails at N × N** (target; ledger G3.exact; IF report §1.3, l. 192: "Not
exact: N × N (pair(x, x))"; §1.8 (a), ll. 357–361, SC's counterexample; VIF report l. 31 and ll.
184–186; IF record §2): at every site there is a set of points of `N × N` whose biorthogonal is not
given by instance sets. SC's set is the fixture `Fixtures.fixtureDiagonalInClosure`. -/
def notExactNatPair : Prop :=
  ∀ o : StableSite, ¬ theorem2Formula natSignature (.prod sortNat sortNat) o

/-! ## Item 3: the split lemma, Lemma L and Result S -/

/-- **The split lemma** (target; ledger G3.PM; IK report §1.2, ll. 174–177, Lemma N1: "A finite set
of pairwise non-unifiable terms of T_N covers ℕ iff it is split_k = {sⁱ(0) : i < k} ∪ {s^k(y)}";
IF report l. 142, Lemma R_N: "A split is exhaustive iff it is some D_m"; VIK report l. 24 and
l. 128): a well-sorted family of pairwise non-unifiable guards of `N` is exhaustive iff it is, up
to order, the numerals below some `k` and one tail `s^k(y)`. -/
def splitLemma : Prop :=
  ∀ G : GuardFamily natSignature, WellSortedFamily natSignature sortNat G →
    DisjointFamily natSignature G →
    (ExhaustiveFamily natSignature sortNat G ↔
      ∃ k y, (G.map Prod.snd).Perm ((List.range k).map numeral ++ [succIter k (.var y)]))

/-- **The realisable sets of N** (target; ledger G3.IC; IF report l. 142, Lemma R_N: "The
realisable subsets of ℕ are exactly the non-empty finite and cofinite sets"; IF record 7238256438,
l. 11; VIF report l. 36): a set of values of `N` is `⟦G⟧` for a nonempty disjoint family of guards
iff it is nonempty and finite or cofinite. -/
def realisableNat : Prop :=
  ∀ Y : Term signature → Prop, Realisable natSignature sortNat Y ↔
    (∀ v, Y v → IsValue natSignature sortNat v) ∧ (∃ v, Y v) ∧
      ((∃ m, ∀ n, Y (numeral n) → n < m) ∨ ∃ m, ∀ n, m ≤ n → Y (numeral n))

/-- **Lemma L, linearisation** (target; ledger G3.PM; IK report §1.5, ll. 288–295: "In a finite
exhaustive family of pairwise non-unifiable patterns of τ, no pattern repeats a variable of infinite
sort"; VIK report l. 19 and §1.1, ll. 53–69, all five steps; IF report l. 193, "IK's Lemma L is a
corollary" of the exactness theorem): at every type of `M_c^N`. -/
def linearisation : Prop :=
  ∀ (τ : CaseSort natSignature.Base) (G : GuardFamily natSignature),
    WellSortedFamily natSignature τ G → DisjointFamily natSignature G →
    ExhaustiveFamily natSignature τ G → ∀ g ∈ G, ¬ RepeatsInfiniteVar natSignature g.1 g.2

/-- **Result S, separation at N** (target; ledger G3.PM; IK report §1.2, ll. 179–190: "For
determinate admissible f and g, possibly partial: f ≃_c g iff f̄ = ḡ as partial functions", with
TFb's probes for (⇒) and, for (⇐), η-refinement to common guards, expansion of the non-`N`
variables and the term lemma; VIK report l. 21 and §1.2, ll. 97–116): on R_c-admissible arrows
between types of `M_c^N`, exhaustive or not, `≃_c` is equality of the computed functions. It is
`equivCIffRelNat` on the admissible arrows; IK's proof is a different route. -/
def separationNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base),
    κ a = some A → κ b = some B → ∀ f g, RcAdmissible κ (arrowPlacement a b) f →
      RcAdmissible κ (arrowPlacement a b) g →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)

/-- **The term lemma** (target; ledger G3.PM; IK report l. 188: "terms over N-sorted variables that
agree on every closed instance are equal. At N positions, s^a(x) and s^b(y) are separated by some
instance"; VIK report l. 104): two terms of one type, all of whose variables have sort `N`, with
the same closed instances under every closed sorted substitution, are equal. Result S and the
uniqueness of the canonical grid form rest on it. -/
def termLemma : Prop :=
  ∀ (Γ : SortCtx natSignature) (τ : CaseSort natSignature.Base) (t t' : Term signature),
    InT natSignature Γ τ t → InT natSignature Γ τ t' →
    (∀ x, t.HasVar x ∨ t'.HasVar x → Γ x = some sortNat) →
    (∀ σ, ClosedSorted natSignature Γ σ → Term.subst σ t = Term.subst σ t') → t = t'

/-! ## Item 4: `M_c^N ≅ PM` -/

/-- **`R` is a function of `PM(A, B)`** (support; ledger G3.PM; IK report l. 79: "PM(A, B) is the set
of functions V_A → V_B given by a finite partition of V_A into instance sets of linear patterns,
with output terms over each pattern's variables"): finitely many cells, each a linear pattern of `A`
with an output term of `B` over its variables, the patterns pairwise non-unifiable and covering
`V_A`; `R` relates each instance of a pattern to the same instance of its output. -/
def IsPMFunction (A B : CaseSort natSignature.Base) (R : Term signature → Term signature → Prop) :
    Prop :=
  ∃ cells : List (SortCtx natSignature × Term signature × Term signature),
    (∀ c ∈ cells, InT natSignature c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT natSignature c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) ∧
    DisjointFamily natSignature (cells.map fun c => (c.1, c.2.1)) ∧
    ExhaustiveFamily natSignature A (cells.map fun c => (c.1, c.2.1)) ∧
    ∀ x y, R x y ↔ ∃ c ∈ cells, ∃ σ, ClosedSorted natSignature c.1 σ ∧
      Term.subst σ c.2.1 = x ∧ Term.subst σ c.2.2 = y

/-- **K2, `M_c^N ≅ PM`** (target, the image and the objects; ledger G3.PM; IK report l. 78 and §1.5,
ll. 299–304: "Φ : M_c^N → Set, τ ↦ V_τ, [f] ↦ f̄, is: a functor, by A4; faithful, by S; injective
on objects: V_τ determines τ. Its image is PM. Image ⊆ PM is Lemma L. PM ⊆ image holds because a PM
presentation is admissible and exhaustive, hence a member (A1). So M_c^N ≅ PM"; VIK report l. 18,
"confirmed", and ll. 89–95; IK record 7238107856 §1):
- *injective on objects*: two types of `M_c^N` with the same values are equal;
- *image ⊆ PM*: the relation of every case-defined arrow `A → B` is a function of `PM(A, B)`;
- *PM ⊆ image*: every function of `PM(A, B)` is the relation of a case-defined arrow.
With `separationNat` (faithful) and `compositionLemmaANat` (the functor), this is IK's isomorphism
of categories. -/
def pmAdequacy : Prop :=
  (∀ τ τ' : CaseSort natSignature.Base,
      (∀ v, IsValue natSignature τ v ↔ IsValue natSignature τ' v) → τ = τ') ∧
    ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat)
      (A B : CaseSort natSignature.Base), κ a = some A → κ b = some B →
      (∀ f, CaseArrow κ a b f →
        IsPMFunction A B (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f)) ∧
      ∀ R, IsPMFunction A B R → ∃ f, CaseArrow κ a b f ∧
        ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔ R x y

/-- **IK's A2, the arrows out of N** (target; ledger G3.PM; IK report §1.2, ll. 192–199: "(a) Every
arrow is ~ps [sⁱ(0) ↦ b_i (i < k)] ⊎ [s^k(x) ↦ t(x)], with b_i ∈ V_B and vars(t) ⊆ {x}. This
follows from N1, determinacy and typing"; IK record §1, "a head of k constants followed by one tail
s^k(x) ↦ t(x)"; VIK report l. 24, "N1 and A2 … confirmed"): every case-defined arrow `N → B`
computes `k` constants followed by one tail `k + n ↦ t(n)`, `t` a term of `B` over one variable of
sort `N`. Stated on the relation, not up to `~ps`: a member may carry pads in its arrow stars, which
`~ps` counts (see the reading choices). B4's J1.6 and the hom-sets `M(N, F)` (eventually constant)
and `M(N, N)` (eventually constant or a translation) follow. -/
def arrowsOutOfNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (B : CaseSort natSignature.Base),
    κ a = some sortNat → κ b = some B → ∀ f, CaseArrow κ a b f →
      ∃ (k : Nat) (heads : Nat → Term signature) (Γ : SortCtx natSignature) (t : Term signature),
        (∀ i, i < k → IsValue natSignature B (heads i)) ∧ Γ 0 = some sortNat ∧
        InT natSignature Γ B t ∧ (∀ x, t.HasVar x → x = 0) ∧
        ∀ x z, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x z ↔
          (∃ i, i < k ∧ x = numeral i ∧ z = heads i) ∨
            ∃ n, x = numeral (k + n) ∧ z = Term.subst (fun _ => numeral n) t

/-! ## Item 5: Kleene's closed form -/

/-- **`v` lies in `U_X`**, the union of the instance sets of `X`'s points (support; ledger
G3.Kleene; IF report l. 19: "U_X := ⋃_{x∈X} ⟦x⟧"). -/
def CoversValue (S : SortSignature) (X : SortCtx S → Term signature → Prop) (v : Term signature) :
    Prop :=
  ∃ Γ x, X Γ x ∧ InstanceSet S Γ x v

/-- **φ's formula** (target; ledger G3.Kleene; IF report ll. 201–205: "For every W ⊆ T_N:
({z} ∪ s(W))^⊥⊥ = {z} ∪ s(W^⊥⊥) ∪ (Var iff U_W = ℕ)", by Theorem 2_N; IF report l. 30; VIF report
§1.2, ll. 91–94, confirmed): `φ(W)` holds `z`, the successors of `W^⊥⊥`, and the generic point
exactly when `W`'s instance sets cover every number. -/
def phiFormula : Prop :=
  ∀ (o : StableSite) (W : SortCtx natSignature → Term signature → Prop),
    (∀ Γ w, W Γ w → InT natSignature Γ sortNat w) →
    ∀ Γ t, InT natSignature Γ sortNat t →
      (phi o W Γ t ↔ t = zeroTerm ∨
        (∃ t', t = succTerm t' ∧ pointClosure natSignature sortNat o W Γ t') ∨
        ((∃ y, t = .var y) ∧ ∀ n, CoversValue natSignature W (numeral n)))

/-- **φ preserves non-empty joins** (target; ledger G3.Kleene; IF report l. 34 and l. 209: "φ(⊔D) =
⊔φ(D) for every non-empty family D in 𝔅_N", Pavaux's Prop 25 analogue; VIF report ll. 96–99, which
notes that it fails for the empty family): the join in `𝔅_N` is the closure of the union. -/
def phiContinuous : Prop :=
  ∀ (o : StableSite) (D : (SortCtx natSignature → Term signature → Prop) → Prop),
    (∃ X, D X) → (∀ X, D X → IsPointBehaviour natSignature sortNat o X) →
    ∀ Γ t, phi o (pointClosure natSignature sortNat o (fun Γ' w => ∃ X, D X ∧ X Γ' w)) Γ t ↔
      pointClosure natSignature sortNat o (fun Γ' w => ∃ X, D X ∧ phi o X Γ' w) Γ t

/-- **φ is TFa's sum `1 + X`, transported along `fold`** (target; ledger G3.Kleene; IF report l. 29
and ll. 196–198: "fold … maps instance sets to instance sets, and realisable sets onto realisable
sets … So fold transports point behaviours: φ(X) = fold((inl T_1 ∪ inr X)^⊥⊥), up to ≃_c"; VIF
report l. 95): a point of `N` is in `φ(X)` iff its instance set is the image under `fold` of the
instance set of a member of `(inl T_1 ∪ inr X)^⊥⊥` at `{o : 1 + N}`. "Up to `≃_c`" is read by
instance sets, the equality of points (IC4). -/
def phiFoldTransport : Prop :=
  ∀ (o : StableSite) (X : SortCtx natSignature → Term signature → Prop),
    (∀ Γ t, X Γ t → InT natSignature Γ sortNat t) →
    ∀ Γ t, InT natSignature Γ sortNat t →
      (phi o X Γ t ↔ ∃ Γ' u, pointClosure natSignature (.sum .one sortNat) o (inlOrInr X) Γ' u ∧
        ∀ v, InstanceSet natSignature Γ t v ↔ ∃ c, InstanceSet natSignature Γ' u c ∧ FoldsTo c v)

/-- **Kleene's stages from `∅`** (target; ledger G3.Kleene; IF report l. 35 and l. 212, Theorem K:
"φⁿ(∅) = {sᵏ(z) : k < n}"; VIF report l. 20 and ll. 100–102, computed for n ≤ 6): the `n`-th stage
is the numerals below `n`. -/
def kleeneStages : Prop :=
  ∀ (o : StableSite) (n : Nat) (Γ : SortCtx natSignature) (t : Term signature),
    phiIter o (fun _ _ => False) n Γ t ↔ ∃ k, k < n ∧ t = numeral k

/-- **Kleene's closed form** (target; ledger G3.Kleene; IF report l. 36 and ll. 212–213, Theorem K:
"(⋃φⁿ(∅))^⊥⊥ = T_N = lfp φ. The closure adds exactly {sⁿ(y) : n ≥ 0}"; IF record §1; VIF report
l. 20; P3 synthesis 7238924693 §1): the closure of the union of the stages is all of `T_N`, and
what it adds to the numerals is exactly the partial and generic points `sⁿ(y)`. -/
def kleeneClosure : Prop :=
  ∀ (o : StableSite) (Γ : SortCtx natSignature) (t : Term signature),
    (pointClosure natSignature sortNat o (fun Γ' w => ∃ n, phiIter o (fun _ _ => False) n Γ' w) Γ t ↔
        InT natSignature Γ sortNat t) ∧
      ((pointClosure natSignature sortNat o
            (fun Γ' w => ∃ n, phiIter o (fun _ _ => False) n Γ' w) Γ t ∧
          ¬ ∃ n, phiIter o (fun _ _ => False) n Γ t) ↔
        ∃ n y, Γ y = some sortNat ∧ t = succIter n (.var y))

/-- **`T_N` is φ's only pre-fixed point** (target; ledger G3.Kleene; IF report l. 37 and l. 214: "If
φ(X) ⊆ X, then Bas_N ⊆ X, so T_N ⊆ X. Hence T_N is the only pre-fixed point and the only fixed
point"; F4, l. 64, "lfp = gfp = T_N in 𝔅_N"; VIF report l. 20 and l. 100): in the lattice `𝔅_N`
of point behaviours. So `T_N` is also the only fixed point, and `lfp φ = gfp φ = T_N` there. Not in
the lattice of all behaviours at `{o}` (IF report l. 315, with VIF's repair, l. 232). -/
def kleeneUniquePrefixedPoint : Prop :=
  ∀ (o : StableSite) (X : SortCtx natSignature → Term signature → Prop),
    IsPointBehaviour natSignature sortNat o X → (∀ Γ t, phi o X Γ t → X Γ t) →
      ∀ Γ t, X Γ t ↔ InT natSignature Γ sortNat t

/-- **From the generic seed, no closure is needed** (target; ledger G3.Kleene; IF report ll. 45–48
and ll. 242–245: "{v}^⊥⊥ = {t : ⟦t⟧ = ℕ} = {v}; φⁿ({v}) = {sᵏ(z) : k < n} ∪ {sᵏ(y) : k ≤ n}, and
each iterate is exhaustive; the union is T_N, the top"; VIF report l. 23 and l. 115): `{v}` is
closed, the stages from it are explicit, and their union is already `T_N`. This is where Pavaux's
Theorem 30 holds (IF report l. 45); from `∅` it fails (`kleeneClosure`). -/
def kleeneFromGeneric : Prop :=
  ∀ o : StableSite,
    (∀ Γ t, pointClosure natSignature sortNat o genericSeed Γ t ↔ genericSeed Γ t) ∧
      (∀ n Γ t, phiIter o genericSeed n Γ t ↔ (∃ k, k < n ∧ t = numeral k) ∨
        ∃ k y, k ≤ n ∧ Γ y = some sortNat ∧ t = succIter k (.var y)) ∧
      ∀ Γ t, InT natSignature Γ sortNat t → ∃ n, phiIter o genericSeed n Γ t

/-- **The tail criterion** (target; ledger G3.Kleene; IF report l. 49 and §1.5 (c), l. 252: "For
any increasing chain (A_n) in 𝔅_N, with A = ⋃A_n: A ∈ 𝔅_N iff, for every m with ↑m ⊆ U_A and some
member's instance set inside ↑m, ↑m ⊆ U_{A_n} for some n"; VIF report l. 24 and ll. 119–122, both
directions): the exact R_c⁺ replacement of Pavaux's Theorem 30 at N. -/
def tailCriterion : Prop :=
  ∀ (o : StableSite) (A : Nat → SortCtx natSignature → Term signature → Prop),
    (∀ n, IsPointBehaviour natSignature sortNat o (A n)) → (∀ n Γ t, A n Γ t → A (n + 1) Γ t) →
    (IsPointBehaviour natSignature sortNat o (fun Γ t => ∃ n, A n Γ t) ↔
      ∀ m, (∀ k, m ≤ k → ∃ n, CoversValue natSignature (A n) (numeral k)) →
        (∃ n Γ x, A n Γ x ∧ ∀ v, InstanceSet natSignature Γ x v → ∃ k, m ≤ k ∧ v = numeral k) →
        ∃ n, ∀ k, m ≤ k → CoversValue natSignature (A n) (numeral k))

/-- **A list spine** `cons(t₁, …, cons(t_k, e))` (support; ledger G3.Kleene; IF report l. 329). -/
def spine : List (Term signature) → Term signature → Term signature
  | [], e => e
  | a :: ts, e => consTerm a (spine ts e)

/-- **The generic seed `{w}` of lists** (support; ledger G3.Kleene; IF report l. 334). -/
def listGenericSeed : SortCtx listTwoSignature → Term signature → Prop :=
  fun Γ t => ∃ w, t = .var w ∧ Γ w = some sortList

/-- **Kleene's stages for lists over 2** (target; ledger G3.Kleene; IF report l. 72 and l. 331:
"φ_Lⁿ(∅) is the closed-spine terms of length < n, correlated ones included: x:x:[] enters at
n = 3"; VIF report l. 238, every stage checked for n ≤ 3): the `n`-th stage is the spines ending in
`nil` with fewer than `n` heads, the heads any terms of `T_2`, shared variables included. -/
def listsKleeneStages : Prop :=
  ∀ (o : StableSite) (n : Nat) (Γ : SortCtx listTwoSignature) (t : Term signature),
    phiListIter o (fun _ _ => False) n Γ t ↔
      ∃ ts : List (Term signature), ts.length < n ∧
        (∀ a ∈ ts, InT listTwoSignature Γ sortTwo a) ∧ t = spine ts nilTerm

/-- **Kleene's closed form for lists over 2** (target; ledger G3.Kleene; IF report l. 73 and
ll. 332–333: "The union is the closed-spine terms. Its closure is T_{L2}: it adds exactly the
open-ended spines"): the closure of the stages' union is `T_{L2}`, and it adds exactly the spines
ending in a variable of sort `L2`, the analogue of Pavaux's ✠-ended lists. -/
def listsKleeneClosure : Prop :=
  ∀ (o : StableSite) (Γ : SortCtx listTwoSignature) (t : Term signature),
    (pointClosure listTwoSignature sortList o
        (fun Γ' w => ∃ n, phiListIter o (fun _ _ => False) n Γ' w) Γ t ↔
      InT listTwoSignature Γ sortList t) ∧
    ((pointClosure listTwoSignature sortList o
          (fun Γ' w => ∃ n, phiListIter o (fun _ _ => False) n Γ' w) Γ t ∧
        ¬ ∃ n, phiListIter o (fun _ _ => False) n Γ t) ↔
      ∃ (ts : List (Term signature)) (w : Nat), (∀ a ∈ ts, InT listTwoSignature Γ sortTwo a) ∧
        Γ w = some sortList ∧ t = spine ts (.var w))

/-- **For lists over 2, from the generic seed no closure is needed** (target; ledger G3.Kleene; IF
report l. 74 and l. 334: "From {w}. φ_L({w}) = {w, [], a:w, b:w, x:w}, and the union is T_{L2} with
no closure needed"; VIF report l. 238): every term of `T_{L2}` is in some stage from `{w}`. -/
def listsKleeneFromGeneric : Prop :=
  ∀ (o : StableSite) (Γ : SortCtx listTwoSignature) (t : Term signature),
    InT listTwoSignature Γ sortList t → ∃ n, phiListIter o listGenericSeed n Γ t

/-- **TFa's sum formula at N + N** (target; ledger G3.IC; IF report l. 75 and §1.7, l. 342: "TFa's
sum formula holds for all G, H ∈ 𝔅_N: (inl G ∪ inr H)^⊥⊥ = inl G ∪ inr H ∪ (Var iff U_G = U_H =
ℕ)"; VIF report l. 41 and l. 239, 30 random pairs): for point behaviours `G` and `H` of `N` at
`{o}`, the closure of their injections at `{o : N + N}` adds only the generic point, and only when
both cover every number. -/
def sumFormulaNatNat : Prop :=
  ∀ (o : StableSite) (G H : SortCtx natSignature → Term signature → Prop),
    IsPointBehaviour natSignature sortNat o G → IsPointBehaviour natSignature sortNat o H →
    ∀ Γ t, pointClosure natSignature (.sum sortNat sortNat) o
        (fun Γ' u => (∃ g, G Γ' g ∧ u = inlTerm g) ∨ ∃ h, H Γ' h ∧ u = inrTerm h) Γ t ↔
      InT natSignature Γ (.sum sortNat sortNat) t ∧
        ((∃ g, G Γ g ∧ t = inlTerm g) ∨ (∃ h, H Γ h ∧ t = inrTerm h) ∨
          ((∃ y, t = .var y) ∧ (∀ n, CoversValue natSignature G (numeral n)) ∧
            ∀ n, CoversValue natSignature H (numeral n)))

end TranscendentalSyntax.MLL.CaseTyped.Naturals
