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

end TranscendentalSyntax.MLL.CaseTyped.Naturals
