/-!
# R_c⁺: strict 2-groupoids, their actions, the total category and `B²(Z/m)`, independently

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module defines, from the categorical definitions and with
none of the central tables' modules imported, the data that the review of #556 asks the supplied
tables to be compared with (review 6177271465, items 5 and 6): "independent categorical decoding
and comparison". It defines and does not prove: the laws of each structure are a predicate on its
data, and every target about them is stated in `CaseTyped.CentralComparison`; all but
`centralComparison_normalisation` and `centralComparison_baseChange` are proved in
`CaseTyped.CentralComparisonProofs`. The only proofs here are the small lemmas that the
constructions of §4 need for their typing, each a support row.

**What it defines,** in the order of the categorical definitions. All in the namespace
`CentralTwoCategories`.
1. *Strict 2-categories, flat* (`TwoCategoryData`): objects, 1-cells and 2-cells as three types,
   with sources, targets, identities, composition of 1-cells, and vertical and horizontal
   composition of 2-cells, each a total function. The laws of a strict 2-category
   (`TwoCategoryData.IsStrict`) are asked at composable cells only: the 1-cells a category, the
   2-cells between parallel 1-cells a category under vertical composition, horizontal composition a
   functor (the interchange law and identities), associative and unital. A strict 2-groupoid
   (`TwoCategoryData.IsStrictTwoGroupoid`) has besides every 1-cell and every 2-cell invertible,
   an inverse asked to exist. `IsIdentity1` and `IsIdentity2` name the identity cells.
2. *Strict actions on groupoids, flat* (`ActionData`, `ActionData.IsStrict`): the fibres `A(x)`
   all in one groupoid, each point over an object and each arrow inside one fibre; each 1-cell
   `u : x → y` a functor `A_u : A(x) → A(y)`; each 2-cell `θ : u ⇒ u′` a natural transformation
   `A_θ : A_u ⇒ A_u′`; and the assignment a strict 2-functor `Γ → Gpd`: identities and the two
   compositions are kept, the horizontal one as `(A_η * A_θ)_a = (A_η)_(A_u′ a) ∘ A_w((A_θ)_a)`.
   `ActionData.IsIdentity` names the identity arrows.
3. *The total category `∫_Γ A`* (`total`), in H8-13b's form: objects `(x, a)`, a point `a` over
   `x`, written as the point; arrows `(u, h) : (x, a) → (y, b)` with `h : A_u a → b`
   (`TotalArrow`); and 2-cells `θ : (u, h) ⇒ (u′, k)` over `θ : u ⇒ u′` exactly when
   `h = k ∘ (A_θ)_a` (`TotalCell`). Composition is `(w, k) ∘ (u, h) = (w u, k ∘ A_w h)`, and the
   2-cells compose as their bases do. Its vertical arrows `V_h = (1, h)` (`TotalArrow.vertical`),
   its lifts `ℓ_u(a) = (u, 1)` (`TotalArrow.lift`), and its canonical 2-cells
   `θ̂_a : (u, (A_θ)_a) ⇒ (u′, 1)` (`TotalCell.canonical`).
4. *`B²(Z/m)`* (`bTwo`), for `m > 0`: one object, one 1-cell, and the 2-cells the numbers below
   `m`, both compositions the addition of `Z/m`.
5. *Normal-unit pseudofunctors into `B²(Z/m)`* (`PseudofunctorData`,
   `PseudofunctorData.NormalUnit`): with one object and one 1-cell in the target, a pseudofunctor
   is a compositor `C(g, f) ∈ Z/m` at each composable pair and a 2-action `L(θ) ∈ Z/m` at each
   2-cell. Its laws, those of a pseudofunctor read in `B²(Z/m)`: normal units, `C(1, f) = 0 =
   C(f, 1)`; identities of 2-cells kept, `L(1_f) = 0`; the compositor's associativity
   `C(g, f) + C(h, g f) = C(h, g) + C(h g, f)`; the vertical law `L(η ∘ θ) = L(η) + L(θ)`; and the
   horizontal naturality of the compositor, `L(φ * θ) + C(g, f) = C(g′, f′) + L(φ) + L(θ)` for
   `φ : g ⇒ g′` and `θ : f ⇒ f′` (H8-13b, l. 25).
6. *Factorisation-normal* pseudofunctors on `∫_Γ A` (`PseudofunctorData.FactorisationNormal`), a
   separate predicate: the compositor vanishes on the canonical factorisation `V_h ∘ ℓ_u(a)` of
   every arrow (H8-13c, l. 29).
7. *Icons* (`IsIcon`), Lack's Definition 3.1 read in `B²(Z/m)`, between two pseudofunctors that
   agree on objects, as all into `B²(Z/m)` do.
8. *H8-13c's currying and uncurrying* (`curryC`, `curryB`, `curryT`, `curryZ`; `uncurry`): the
   record `c`, `b`, `t`, `z` read off a pseudofunctor at the canonical cells, and the
   reconstruction formulas `C_N((w,k),(u,h)) = c(k, A_w h) + b_w(h) + t_(w,u)(a)` and
   `L_N(θ) = −z_θ(a) − c(k, (A_θ)_a)`.
9. *Normalisation* (`correction`, `normalise`): H8-13c's cochain `B(f) = C(V_h, ℓ_u(a))` and
   `N β = (C + δB, L + B(source) − B(target))`.
10. *Strict base change* (`StrictMapData`, `StrictMapData.IsStrict`, `StrictMapData.totalArrow`,
   `StrictMapData.totalCell`, `precompose`): a strict 2-functor `σ : Δ → Γ` with a map of actions
   over it, the strict functor `σ⁺ : ∫_Δ A_Δ → ∫_Γ A_Γ` that it induces, and `β ∘ σ⁺`.

**Choices made here,** where the definitions leave something open.
- *Flat presentations, total operations.* Each structure is a few types with total functions, and
  its laws are asked at composable cells only: the essentially algebraic presentation, with no
  dependent hom-types. So a composite of cells that are not composable is some cell, constrained
  by no law. The tables' encoding is the same, and the decoding of `CaseTyped.CentralComparison`
  keeps their entries there.
- *Inverses are asked to exist,* not given as data, as in `CentralTables.StrictLaws`.
- *The fibres are one groupoid over the objects*: a point lies over one object, and an arrow's two
  ends over the same one. `A_u` is read at the points and arrows over the source of `u`.
- *The variance, matched with Buckley's §2.2* (arXiv:1212.6283, Construction 2.2.1): Buckley
  takes `F : B^coop → 2Cat`, contravariant on 1-cells and on 2-cells, with 1-cells
  `(f, f′) : (x, x′) → (y, y′)` where `f′ : x′ → F f(y′)` maps *into* the transported object, and
  `P_F : el F → B` a split 2-fibration whose chosen lifts `(f, 1)` are cartesian. Here
  `A : Γ → Gpd` is covariant on 1-cells and on 2-cells, an arrow `(u, h)` has `h : A_u a → b`
  mapping *out of* the transported point, and the lifts `ℓ_u(a) = (u, 1)` are cocartesian (the
  opposite variance, H8-13b's). The fibres are groupoids, so a 2-cell's second component is no
  2-cell of a fibre but the equation `h = k ∘ (A_θ)_a`, Buckley's `α′` being an identity.
- *The total category's compositions are total functions too*: at cells that are not composable
  they return their first argument, which no law reads. Deciding composability needs decidable
  equality of points, 1-cells and arrows, which `total` takes as instances; no choice is used.
- *`Z/m` is `Fin m`*, with the addition, negation and subtraction of `Fin m`; a value of a
  compositor or a 2-action is a number below `m`. The pseudofunctor laws are equalities in
  `Fin m`, and "zero" is the value `0`, so no instance `NeZero m` is asked; `bTwo` asks `0 < m`.
- *Pseudofunctors into `B²(Z/m)` are unpacked*: a compositor at composable pairs, with the proof of
  composability as an argument, and a 2-action. The laws quantify over the proofs that their
  composites are composable, which hold in a strict 2-category.
- *An icon is Lack's* (arXiv:0711.4657, Definition 3.1, with (ON0), (ICON1) and (ICON2)): for
  each 1-cell `f` a 2-cell `α_f : F f ⇒ G f` of `B²(Z/m)`, natural in the 2-cells, compatible
  with the compositors, and the identity at identity 1-cells, the units of both being normal.
  Every icon into `B²(Z/m)` is invertible (Lack's Proposition 4.2), its inverse `−α`.
- *Strict base change asks no pullback*: `StrictMapData.IsStrict` asks a strict 2-functor and a
  map of actions over it, commuting with the fibres' operations, the actions on points and arrows
  and the components; it does not ask the action of `Δ` to be the pullback of `Γ`'s, which is
  H8-13c's setting (`A_Δ = A_Γ σ`) and a special case.

**What is not claimed.**
- Any target: this module states none; `CaseTyped.CentralComparison` states them.
- That the tables are any of this: the decoding and the comparison are
  `CaseTyped.CentralComparison`'s.
- A general notion of pseudofunctor between two strict 2-categories: only those into `B²(Z/m)`,
  unpacked. Nothing for an arbitrary target `W`.
- A comparison of mapping bicategories, or of transformations between names (H8-13c: "not claiming
  full equivalence of mapping bicategories on transformations of names"); no classification up to
  icons or cohomology, and no quotient by icons.
- A strictification (Lumsdaine–Warren, arXiv:1411.1736, need comprehension and weakly stable
  constructors before one); no stellar execution; nothing about dependent or higher types,
  identity types or univalence. It closes none of C3, B1.5 or H8.
- Ganter–Usher's central extensions (arXiv:1407.6849 v2, Example 3.1, p. 8), H8-13a's parameter
  object and H8-13b's generic evaluation `S~` are background, not defined here.

**Source contract.**
- The review of #556 (review 6177271465), items 5 and 6 (as the brief quotes them): "Require
  WellFormed + StrictLaws + m>0 to decode the finite tables as a strict finite 2-groupoid with
  strictly invertible 1-cells and a strict groupoid-valued action; verify the exact table/map laws
  against independently defined categorical data. Construct the total category, independently
  define normal-unit, factorization-normal pseudofunctors into B²(Z/m), with horizontal
  naturality, vertical law and compositor associativity." And: "keep normalization of units
  distinct from normalization of canonical vertical-after-lift factorization; arbitrary
  normal-unit pseudofunctors require normalization with an invertible icon, not literal equality
  or automatic quotient by icons."
- The review of #553 (review 6175901374), item 5: "The covariant convention must be made explicit
  relative to Buckley's contravariant construction."
- H8-13 (#58 record 7341828593), §b, ll. 17–25: the total category, the 2-cells "(θ,τ) when
  h=kα_a", composition, and the pseudofunctor laws, "horizontal lift composition gives exactly
  C_e(target pair)+e(θ₂)+e(θ₁)=e(θ₂*θ₁)+C_e(source pair)"; §c, ll. 29–39: "A normal pseudofunctor
  β:T→B²M is a normalized compositor C and a 2-action L respecting vertical composition,
  horizontal naturality", the factorisation "f=(u,h)=V_h L_u(a)", "Normalize by cochain
  B(f)=C(V_h,L_u(a)); C_N=C+δB, L_N(θ:f⇒g)=L(θ)+B(f)-B(g)", "B is the invertible icon Nβ⇒β",
  the cochains "b_u(h)=C_N(L_u(b),V_h)" and "t=C_N(L_w,L_u)", the 2-cell label "-L_N of that
  comparison", and the reconstruction formulas, l. 36 and l. 38.
- H8-15 (#58 record 7342327667), §b, l. 24: the order of the horizontal component, "τ_η at Au' a
  AFTER F_w(τθ_a)", as `CentralTables.ComponentsStrict` has it.
- Buckley, arXiv:1212.6283, §2.2, Construction 2.2.1 and Proposition 2.2.2, read for the variance
  above. Lack, arXiv:0711.4657, §3, Definition 3.1, and §4, Proposition 4.2, read for icons.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are structures
and functions, the total category decides composability with the instances it takes, and the
typing lemmas use at most `propext`.

**Ledger** (plan §4). Scope: base. Supplied here: every structure, predicate and construction
(L.encoding), the independent data of the comparison. Support: the typing lemmas of the total
category's constructions (L.encoding, lean proved). No generated row and no target: the targets
are `CaseTyped.CentralComparison`'s.

**Imports.** None: no module of the project. In particular none of the central tables' modules
(`CaseTyped.CentralLaws` and those after it), so that the definitions are independent of them.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralTwoCategories

/-! ## 1. Strict 2-categories and strict 2-groupoids -/

/-- **The data of a strict 2-category, flat** (supplied; ledger L.encoding; the review of #556,
review 6177271465, item 6: "a strict finite 2-groupoid with strictly invertible 1-cells"): three
types, of objects, 1-cells and 2-cells; the source and target object of a 1-cell, the identity
1-cell of an object and the composite `w ∘ u` of two 1-cells; the source and target 1-cell of a
2-cell, the identity 2-cell of a 1-cell, and the vertical composite `η ∘ θ` and the horizontal
composite `η * θ` of two 2-cells. Each operation is a total function: its laws, asked at
composable cells, are `TwoCategoryData.IsStrict`. -/
structure TwoCategoryData where
  /-- The objects. -/
  Obj : Type
  /-- The 1-cells. -/
  Cell1 : Type
  /-- The 2-cells. -/
  Cell2 : Type
  /-- The source object of a 1-cell. -/
  src1 : Cell1 → Obj
  /-- The target object of a 1-cell. -/
  tgt1 : Cell1 → Obj
  /-- The identity 1-cell of an object. -/
  id1 : Obj → Cell1
  /-- The composite `w ∘ u` of two 1-cells, `w` after `u`. -/
  comp1 : Cell1 → Cell1 → Cell1
  /-- The source 1-cell of a 2-cell. -/
  src2 : Cell2 → Cell1
  /-- The target 1-cell of a 2-cell. -/
  tgt2 : Cell2 → Cell1
  /-- The identity 2-cell of a 1-cell. -/
  id2 : Cell1 → Cell2
  /-- The vertical composite `η ∘ θ` of two 2-cells, `η` after `θ`. -/
  vcomp : Cell2 → Cell2 → Cell2
  /-- The horizontal composite `η * θ` of two 2-cells, from `w ∘ u` to `w′ ∘ u′` for `η : w ⇒ w′`
  and `θ : u ⇒ u′`. -/
  hcomp : Cell2 → Cell2 → Cell2

namespace TwoCategoryData

/-- **A strict 2-category** (supplied; ledger L.encoding; the review of #556, item 6): the laws of
a strict 2-category, at composable cells, in the order of the definition.
- The 1-cells are a category: identities go from their object to it, composites from the first
  source to the last target, and composition is unital and associative.
- The 2-cells go between parallel 1-cells, and are a category under vertical composition.
- Horizontal composition goes from `w ∘ u` to `w′ ∘ u′`, is unital at the identity 2-cells of the
  identity 1-cells and associative, keeps identity 2-cells, and satisfies the interchange law
  `(η′ ∘ η) * (θ′ ∘ θ) = (η′ * θ′) ∘ (η * θ)`: it is a functor.

Two 2-cells are horizontally composable when their source 1-cells are. -/
structure IsStrict (G : TwoCategoryData) : Prop where
  /-- The identity 1-cell of `x` starts at `x`. -/
  src1_id1 : ∀ x, G.src1 (G.id1 x) = x
  /-- The identity 1-cell of `x` ends at `x`. -/
  tgt1_id1 : ∀ x, G.tgt1 (G.id1 x) = x
  /-- A composite starts where its first 1-cell does. -/
  src1_comp1 : ∀ w u, G.src1 w = G.tgt1 u → G.src1 (G.comp1 w u) = G.src1 u
  /-- A composite ends where its second 1-cell does. -/
  tgt1_comp1 : ∀ w u, G.src1 w = G.tgt1 u → G.tgt1 (G.comp1 w u) = G.tgt1 w
  /-- Identities are right units. -/
  comp1_id1 : ∀ u, G.comp1 u (G.id1 (G.src1 u)) = u
  /-- Identities are left units. -/
  id1_comp1 : ∀ u, G.comp1 (G.id1 (G.tgt1 u)) u = u
  /-- Composition of 1-cells is associative. -/
  comp1_assoc : ∀ v w u, G.src1 v = G.tgt1 w → G.src1 w = G.tgt1 u →
    G.comp1 v (G.comp1 w u) = G.comp1 (G.comp1 v w) u
  /-- The two 1-cells of a 2-cell start at one object. -/
  src1_src2 : ∀ θ, G.src1 (G.src2 θ) = G.src1 (G.tgt2 θ)
  /-- The two 1-cells of a 2-cell end at one object. -/
  tgt1_src2 : ∀ θ, G.tgt1 (G.src2 θ) = G.tgt1 (G.tgt2 θ)
  /-- The identity 2-cell of `u` starts at `u`. -/
  src2_id2 : ∀ u, G.src2 (G.id2 u) = u
  /-- The identity 2-cell of `u` ends at `u`. -/
  tgt2_id2 : ∀ u, G.tgt2 (G.id2 u) = u
  /-- A vertical composite starts where its first 2-cell does. -/
  src2_vcomp : ∀ η θ, G.src2 η = G.tgt2 θ → G.src2 (G.vcomp η θ) = G.src2 θ
  /-- A vertical composite ends where its second 2-cell does. -/
  tgt2_vcomp : ∀ η θ, G.src2 η = G.tgt2 θ → G.tgt2 (G.vcomp η θ) = G.tgt2 η
  /-- Identity 2-cells are right units of vertical composition. -/
  vcomp_id2 : ∀ θ, G.vcomp θ (G.id2 (G.src2 θ)) = θ
  /-- Identity 2-cells are left units of vertical composition. -/
  id2_vcomp : ∀ θ, G.vcomp (G.id2 (G.tgt2 θ)) θ = θ
  /-- Vertical composition is associative. -/
  vcomp_assoc : ∀ ζ η θ, G.src2 ζ = G.tgt2 η → G.src2 η = G.tgt2 θ →
    G.vcomp ζ (G.vcomp η θ) = G.vcomp (G.vcomp ζ η) θ
  /-- A horizontal composite starts at the composite of the sources. -/
  src2_hcomp : ∀ η θ, G.src1 (G.src2 η) = G.tgt1 (G.src2 θ) →
    G.src2 (G.hcomp η θ) = G.comp1 (G.src2 η) (G.src2 θ)
  /-- A horizontal composite ends at the composite of the targets. -/
  tgt2_hcomp : ∀ η θ, G.src1 (G.src2 η) = G.tgt1 (G.src2 θ) →
    G.tgt2 (G.hcomp η θ) = G.comp1 (G.tgt2 η) (G.tgt2 θ)
  /-- The identity 2-cell of an identity 1-cell is a right unit of horizontal composition. -/
  hcomp_id2 : ∀ θ, G.hcomp θ (G.id2 (G.id1 (G.src1 (G.src2 θ)))) = θ
  /-- The identity 2-cell of an identity 1-cell is a left unit of horizontal composition. -/
  id2_hcomp : ∀ θ, G.hcomp (G.id2 (G.id1 (G.tgt1 (G.src2 θ)))) θ = θ
  /-- Horizontal composition is associative. -/
  hcomp_assoc : ∀ ζ η θ, G.src1 (G.src2 ζ) = G.tgt1 (G.src2 η) →
    G.src1 (G.src2 η) = G.tgt1 (G.src2 θ) → G.hcomp ζ (G.hcomp η θ) = G.hcomp (G.hcomp ζ η) θ
  /-- Horizontal composition keeps identity 2-cells. -/
  hcomp_id2_id2 : ∀ w u, G.src1 w = G.tgt1 u → G.hcomp (G.id2 w) (G.id2 u) = G.id2 (G.comp1 w u)
  /-- The interchange law. -/
  interchange : ∀ η' η θ' θ, G.src2 η' = G.tgt2 η → G.src2 θ' = G.tgt2 θ →
    G.src1 (G.src2 η) = G.tgt1 (G.src2 θ) →
      G.hcomp (G.vcomp η' η) (G.vcomp θ' θ) = G.vcomp (G.hcomp η' θ') (G.hcomp η θ)

/-- **A strict 2-groupoid** (supplied; ledger L.encoding; the review of #556, item 6: "a strict
finite 2-groupoid with strictly invertible 1-cells"): a strict 2-category whose 1-cells and
2-cells are strictly invertible. Each inverse is asked to exist: a 1-cell the other way whose two
composites are identities, and a 2-cell the other way whose two vertical composites are
identities. -/
structure IsStrictTwoGroupoid (G : TwoCategoryData) : Prop extends IsStrict G where
  /-- Every 1-cell has an inverse. -/
  inv1 : ∀ u, ∃ v, G.src1 v = G.tgt1 u ∧ G.tgt1 v = G.src1 u ∧
    G.comp1 v u = G.id1 (G.src1 u) ∧ G.comp1 u v = G.id1 (G.tgt1 u)
  /-- Every 2-cell has a vertical inverse. -/
  inv2 : ∀ θ, ∃ η, G.src2 η = G.tgt2 θ ∧ G.tgt2 η = G.src2 θ ∧
    G.vcomp η θ = G.id2 (G.src2 θ) ∧ G.vcomp θ η = G.id2 (G.tgt2 θ)

/-- **An identity 1-cell** (supplied; ledger L.encoding; H8-15b, l. 17, "normalized unit
coordinates"): the identity 1-cell of its source. -/
def IsIdentity1 (G : TwoCategoryData) (u : G.Cell1) : Prop := u = G.id1 (G.src1 u)

/-- **An identity 2-cell** (supplied; ledger L.encoding; H8-15b, l. 17): the identity 2-cell of
its source. -/
def IsIdentity2 (G : TwoCategoryData) (θ : G.Cell2) : Prop := θ = G.id2 (G.src2 θ)

end TwoCategoryData

/-! ## 2. Strict actions on groupoids -/

/-- **The data of an action of a 2-category on groupoids, flat** (supplied; ledger L.encoding; the
review of #556, item 6: "a strict groupoid-valued action"; H8-13c, l. 29, "A=Eρ"): the fibres
`A(x)` all in one, their points and arrows two types, each point over an object of `Γ`, with
sources, targets, identities and composites `k ∘ h`; the image `A_u a` of a point and `A_u h` of
an arrow under a 1-cell `u`; and the component `(A_θ)_a` of a 2-cell `θ` at a point `a`. The laws,
at the points and arrows over the source of the cells, are `ActionData.IsStrict`. -/
structure ActionData (G : TwoCategoryData) where
  /-- The points: the objects of all the fibres. -/
  Point : Type
  /-- The arrows of all the fibres. -/
  Arrow : Type
  /-- The object of `Γ` that a point lies over: the `x` whose fibre `A(x)` has it. -/
  over : Point → G.Obj
  /-- The source point of an arrow. -/
  src : Arrow → Point
  /-- The target point of an arrow. -/
  tgt : Arrow → Point
  /-- The identity arrow of a point. -/
  id : Point → Arrow
  /-- The composite `k ∘ h` of two arrows, `k` after `h`. -/
  comp : Arrow → Arrow → Arrow
  /-- The image `A_u a` of a point under a 1-cell. -/
  actPoint : G.Cell1 → Point → Point
  /-- The image `A_u h` of an arrow under a 1-cell. -/
  actArrow : G.Cell1 → Arrow → Arrow
  /-- The component `(A_θ)_a` of a 2-cell at a point, from `A_u a` to `A_u′ a` for `θ : u ⇒ u′`. -/
  component : G.Cell2 → Point → Arrow

namespace ActionData

variable {G : TwoCategoryData}

/-- **A strict action on groupoids** (supplied; ledger L.encoding; the review of #556, item 6: "a
strict groupoid-valued action"; H8-15b, l. 17, "strict A=Eρ:Γ→FinGpd"): the laws of a strict
2-functor `Γ → Gpd`, in the order of the definition.
- *The fibres are groupoids*: an arrow's two ends lie over one object; identities go from their
  point to it, composites from the first source to the last target; composition is unital and
  associative; and every arrow has an inverse.
- *Each 1-cell `u : x → y` is a functor `A_u : A(x) → A(y)`*: it sends a point over `x` to one
  over `y`, an arrow over `x` to one between the images of its ends, identities to identities and
  composites to composites.
- *Strict on 1-cells*: `A_(1_x)` is the identity, and `A_(w ∘ u) = A_w A_u`, on points and on
  arrows.
- *Each 2-cell `θ : u ⇒ u′` is a natural transformation `A_θ : A_u ⇒ A_u′`*: its component at `a`
  goes from `A_u a` to `A_u′ a`, and `(A_θ)_b ∘ A_u h = A_u′ h ∘ (A_θ)_a` for `h : a → b`.
- *Strict on 2-cells*: `A_(1_u)` is the identity transformation, `A_(η ∘ θ) = A_η ∘ A_θ`, and
  `A_(η * θ) = A_η * A_θ`, the horizontal composite of transformations,
  `(A_(η*θ))_a = (A_η)_(A_u′ a) ∘ A_w((A_θ)_a)` for `η : w ⇒ w′` and `θ : u ⇒ u′`.

A point is read over the source of `u` when its object is the source of `u`, and an arrow when its
source point is. -/
structure IsStrict (A : ActionData G) : Prop where
  /-- An arrow's two ends lie over one object. -/
  over_src_tgt : ∀ h, A.over (A.src h) = A.over (A.tgt h)
  /-- The identity of `a` starts at `a`. -/
  src_id : ∀ a, A.src (A.id a) = a
  /-- The identity of `a` ends at `a`. -/
  tgt_id : ∀ a, A.tgt (A.id a) = a
  /-- A composite starts where its first arrow does. -/
  src_comp : ∀ k h, A.src k = A.tgt h → A.src (A.comp k h) = A.src h
  /-- A composite ends where its second arrow does. -/
  tgt_comp : ∀ k h, A.src k = A.tgt h → A.tgt (A.comp k h) = A.tgt k
  /-- Identities are right units. -/
  comp_id : ∀ h, A.comp h (A.id (A.src h)) = h
  /-- Identities are left units. -/
  id_comp : ∀ h, A.comp (A.id (A.tgt h)) h = h
  /-- Composition of arrows is associative. -/
  comp_assoc : ∀ l k h, A.src l = A.tgt k → A.src k = A.tgt h →
    A.comp l (A.comp k h) = A.comp (A.comp l k) h
  /-- Every arrow has an inverse. -/
  inv : ∀ h, ∃ k, A.src k = A.tgt h ∧ A.tgt k = A.src h ∧
    A.comp k h = A.id (A.src h) ∧ A.comp h k = A.id (A.tgt h)
  /-- `A_u` sends a point over the source of `u` to one over its target. -/
  over_actPoint : ∀ u a, A.over a = G.src1 u → A.over (A.actPoint u a) = G.tgt1 u
  /-- `A_u h` starts at the image of the source of `h`. -/
  src_actArrow : ∀ u h, A.over (A.src h) = G.src1 u →
    A.src (A.actArrow u h) = A.actPoint u (A.src h)
  /-- `A_u h` ends at the image of the target of `h`. -/
  tgt_actArrow : ∀ u h, A.over (A.src h) = G.src1 u →
    A.tgt (A.actArrow u h) = A.actPoint u (A.tgt h)
  /-- `A_u` keeps identities. -/
  actArrow_id : ∀ u a, A.over a = G.src1 u → A.actArrow u (A.id a) = A.id (A.actPoint u a)
  /-- `A_u` keeps composites. -/
  actArrow_comp : ∀ u k h, A.over (A.src h) = G.src1 u → A.src k = A.tgt h →
    A.actArrow u (A.comp k h) = A.comp (A.actArrow u k) (A.actArrow u h)
  /-- The identity 1-cell acts as the identity on points. -/
  actPoint_id1 : ∀ a, A.actPoint (G.id1 (A.over a)) a = a
  /-- The identity 1-cell acts as the identity on arrows. -/
  actArrow_id1 : ∀ h, A.actArrow (G.id1 (A.over (A.src h))) h = h
  /-- `A_(w ∘ u) = A_w A_u` on points. -/
  actPoint_comp1 : ∀ w u a, G.src1 w = G.tgt1 u → A.over a = G.src1 u →
    A.actPoint (G.comp1 w u) a = A.actPoint w (A.actPoint u a)
  /-- `A_(w ∘ u) = A_w A_u` on arrows. -/
  actArrow_comp1 : ∀ w u h, G.src1 w = G.tgt1 u → A.over (A.src h) = G.src1 u →
    A.actArrow (G.comp1 w u) h = A.actArrow w (A.actArrow u h)
  /-- The component of `θ : u ⇒ u′` at `a` starts at `A_u a`. -/
  src_component : ∀ θ a, A.over a = G.src1 (G.src2 θ) →
    A.src (A.component θ a) = A.actPoint (G.src2 θ) a
  /-- The component of `θ : u ⇒ u′` at `a` ends at `A_u′ a`. -/
  tgt_component : ∀ θ a, A.over a = G.src1 (G.src2 θ) →
    A.tgt (A.component θ a) = A.actPoint (G.tgt2 θ) a
  /-- Naturality: `(A_θ)_b ∘ A_u h = A_u′ h ∘ (A_θ)_a`, for `h : a → b`. -/
  naturality : ∀ θ h, A.over (A.src h) = G.src1 (G.src2 θ) →
    A.comp (A.component θ (A.tgt h)) (A.actArrow (G.src2 θ) h) =
      A.comp (A.actArrow (G.tgt2 θ) h) (A.component θ (A.src h))
  /-- The components of an identity 2-cell are identities. -/
  component_id2 : ∀ u a, A.over a = G.src1 u → A.component (G.id2 u) a = A.id (A.actPoint u a)
  /-- The component of a vertical composite is the composite of the components. -/
  component_vcomp : ∀ η θ a, G.src2 η = G.tgt2 θ → A.over a = G.src1 (G.src2 θ) →
    A.component (G.vcomp η θ) a = A.comp (A.component η a) (A.component θ a)
  /-- The component of a horizontal composite: `(A_η)_(A_u′ a) ∘ A_w((A_θ)_a)`. -/
  component_hcomp : ∀ η θ a, G.src1 (G.src2 η) = G.tgt1 (G.src2 θ) →
    A.over a = G.src1 (G.src2 θ) →
      A.component (G.hcomp η θ) a =
        A.comp (A.component η (A.actPoint (G.tgt2 θ) a)) (A.actArrow (G.src2 η) (A.component θ a))

/-- **An identity arrow** (supplied; ledger L.encoding; H8-15b, l. 17, "normalized unit
coordinates"): the identity arrow of its source. -/
def IsIdentity (A : ActionData G) (h : A.Arrow) : Prop := h = A.id (A.src h)

end ActionData

/-! ## 3. The total category `∫_Γ A` (H8-13b) -/

/-- **An arrow of the total category** (supplied; ledger L.encoding; #58 record 7341828593, H8-13b,
l. 17: "arrows (u,F,h:E(u)a→b)"; H8-13c, l. 29, "T=∫_Γ A"): `(u, h) : (x, a) → (y, b)`, a 1-cell
`u : x → y` of `Γ` and an arrow `h : A_u a → b` of the fibre over `y`, kept with its source point
`a`, which lies over the source of `u`. Its source object is `a`, and its target `b`, the target of
`h`. -/
@[ext]
structure TotalArrow (G : TwoCategoryData) (A : ActionData G) where
  /-- The source point `a`. -/
  point : A.Point
  /-- The 1-cell `u`. -/
  cell : G.Cell1
  /-- The arrow `h : A_u a → b`. -/
  arrow : A.Arrow
  /-- The point lies over the source of the 1-cell. -/
  over_point : A.over point = G.src1 cell
  /-- The arrow starts at `A_u a`. -/
  src_arrow : A.src arrow = A.actPoint cell point

/-- **A 2-cell of the total category** (supplied; ledger L.encoding; H8-13b, l. 17: "cells
(θ,τ) when h=kα_a"; the review of #556, item 6): `θ : (u, h) ⇒ (u′, k)`, over a 2-cell
`θ : u ⇒ u′` of `Γ`, between two arrows with one source point `a`, exactly when
`h = k ∘ (A_θ)_a`. The fibres are groupoids, so the second component is this equation and no
2-cell of a fibre. -/
@[ext]
structure TotalCell (G : TwoCategoryData) (A : ActionData G) where
  /-- The 2-cell `θ` of `Γ` below. -/
  base : G.Cell2
  /-- The source arrow `(u, h)`. -/
  source : TotalArrow G A
  /-- The target arrow `(u′, k)`. -/
  target : TotalArrow G A
  /-- The source arrow lies over the source of `θ`. -/
  source_cell : source.cell = G.src2 base
  /-- The target arrow lies over the target of `θ`. -/
  target_cell : target.cell = G.tgt2 base
  /-- The two arrows start at one point. -/
  point_eq : source.point = target.point
  /-- `h = k ∘ (A_θ)_a`. -/
  arrow_eq : source.arrow = A.comp target.arrow (A.component base source.point)

section Typing

variable {G : TwoCategoryData} {A : ActionData G}

/-- **The arrow of a total arrow starts over the target of its 1-cell** (support; ledger
L.encoding): `A_u a` lies over the target of `u`. -/
theorem TotalArrow.over_src (hA : A.IsStrict) (f : TotalArrow G A) :
    A.over (A.src f.arrow) = G.tgt1 f.cell := by
  rw [f.src_arrow]
  exact hA.over_actPoint _ _ f.over_point

/-- **The target of a total arrow lies over the target of its 1-cell** (support; ledger
L.encoding). -/
theorem TotalArrow.over_tgt (hA : A.IsStrict) (f : TotalArrow G A) :
    A.over (A.tgt f.arrow) = G.tgt1 f.cell :=
  (hA.over_src_tgt f.arrow).symm.trans (f.over_src hA)

/-- **Composable total arrows lie over composable 1-cells** (support; ledger L.encoding): if `g`
starts where `f` ends, the 1-cell of `g` starts where that of `f` ends. -/
theorem TotalArrow.cells_composable (hA : A.IsStrict) {g f : TotalArrow G A}
    (hc : g.point = A.tgt f.arrow) : G.src1 g.cell = G.tgt1 f.cell := by
  rw [← g.over_point, hc]
  exact f.over_tgt hA

/-- **The arrow of the first of two composable total arrows lies over the second's 1-cell**
(support; ledger L.encoding): so `A_w h` is read. -/
theorem TotalArrow.over_src_of_composable (hA : A.IsStrict) {g f : TotalArrow G A}
    (hc : g.point = A.tgt f.arrow) : A.over (A.src f.arrow) = G.src1 g.cell :=
  (f.over_src hA).trans (TotalArrow.cells_composable hA hc).symm

/-- **The arrows of a composite are composable** (support; ledger L.encoding): for `(w, k)` after
`(u, h)`, `k` starts where `A_w h` ends. -/
theorem TotalArrow.arrows_composable (hA : A.IsStrict) {g f : TotalArrow G A}
    (hc : g.point = A.tgt f.arrow) : A.src g.arrow = A.tgt (A.actArrow g.cell f.arrow) := by
  rw [hA.tgt_actArrow _ _ (TotalArrow.over_src_of_composable hA hc), ← hc, g.src_arrow]

/-- **The source point of a total 2-cell lies over the source of its base** (support; ledger
L.encoding). -/
theorem TotalCell.over_point (Θ : TotalCell G A) :
    A.over Θ.source.point = G.src1 (G.src2 Θ.base) := by
  rw [Θ.source.over_point, Θ.source_cell]

/-- **The target arrow of a total 2-cell and the component are composable** (support; ledger
L.encoding): `k` starts where `(A_θ)_a` ends. -/
theorem TotalCell.target_composable (hA : A.IsStrict) (Θ : TotalCell G A) :
    A.src Θ.target.arrow = A.tgt (A.component Θ.base Θ.source.point) := by
  rw [Θ.target.src_arrow, hA.tgt_component _ _ Θ.over_point, Θ.target_cell, Θ.point_eq]

/-- **The two arrows of a total 2-cell end at one point** (support; ledger L.encoding): a 2-cell
goes between parallel arrows. -/
theorem TotalCell.tgt_eq (hA : A.IsStrict) (Θ : TotalCell G A) :
    A.tgt Θ.source.arrow = A.tgt Θ.target.arrow := by
  rw [Θ.arrow_eq, hA.tgt_comp _ _ (Θ.target_composable hA)]

end Typing

section Constructions

variable {G : TwoCategoryData} {A : ActionData G}

/-- **The identity arrow of the total category** (supplied; ledger L.encoding; H8-13b, l. 19,
"Identities and inverses inherited"): `(1_x, 1_a) : (x, a) → (x, a)`. -/
def TotalArrow.identity (hG : G.IsStrict) (hA : A.IsStrict) (a : A.Point) : TotalArrow G A :=
  ⟨a, G.id1 (A.over a), A.id a, (hG.src1_id1 _).symm,
    (hA.src_id a).trans (hA.actPoint_id1 a).symm⟩

/-- **The composite of two composable total arrows** (supplied; ledger L.encoding; H8-13b, l. 19;
H8-13c, l. 36): `(w, k) ∘ (u, h) = (w ∘ u, k ∘ A_w h)`, from the source of `(u, h)`. -/
def TotalArrow.comp (hG : G.IsStrict) (hA : A.IsStrict) (g f : TotalArrow G A)
    (hc : g.point = A.tgt f.arrow) : TotalArrow G A :=
  ⟨f.point, G.comp1 g.cell f.cell, A.comp g.arrow (A.actArrow g.cell f.arrow),
    f.over_point.trans (hG.src1_comp1 _ _ (TotalArrow.cells_composable hA hc)).symm, by
      rw [hA.src_comp _ _ (TotalArrow.arrows_composable hA hc),
        hA.src_actArrow _ _ (TotalArrow.over_src_of_composable hA hc), f.src_arrow,
        hA.actPoint_comp1 _ _ _ (TotalArrow.cells_composable hA hc) f.over_point]⟩

/-- **The identity 2-cell of a total arrow** (supplied; ledger L.encoding): over the identity
2-cell of its 1-cell, whose components are identities. -/
def TotalCell.identity (hG : G.IsStrict) (hA : A.IsStrict) (f : TotalArrow G A) :
    TotalCell G A :=
  ⟨G.id2 f.cell, f, f, (hG.src2_id2 _).symm, (hG.tgt2_id2 _).symm, rfl, by
    rw [hA.component_id2 _ _ f.over_point, ← f.src_arrow, hA.comp_id]⟩

/-- **The vertical composite of two total 2-cells** (supplied; ledger L.encoding; H8-13b, l. 19,
"2-cell vertical composition follows from composition of τ"): `η ∘ θ` over the vertical composite
of the bases, for `θ : f ⇒ g` and `η : g ⇒ g′`. -/
def TotalCell.vcomp (hG : G.IsStrict) (hA : A.IsStrict) (η θ : TotalCell G A)
    (hc : η.source = θ.target) : TotalCell G A :=
  have hb : G.src2 η.base = G.tgt2 θ.base :=
    η.source_cell.symm.trans ((congrArg TotalArrow.cell hc).trans θ.target_cell)
  have hp : η.source.point = θ.source.point :=
    (congrArg TotalArrow.point hc).trans θ.point_eq.symm
  ⟨G.vcomp η.base θ.base, θ.source, η.target,
    θ.source_cell.trans (hG.src2_vcomp _ _ hb).symm,
    η.target_cell.trans (hG.tgt2_vcomp _ _ hb).symm,
    hp.symm.trans η.point_eq, by
      have hθη : θ.target.arrow = η.source.arrow := (congrArg TotalArrow.arrow hc).symm
      have hcηθ : A.src (A.component η.base θ.source.point) =
          A.tgt (A.component θ.base θ.source.point) := by
        rw [hA.src_component _ _ (hp ▸ η.over_point), hA.tgt_component _ _ θ.over_point, hb]
      have hk : A.src η.target.arrow = A.tgt (A.component η.base θ.source.point) :=
        hp ▸ η.target_composable hA
      rw [hA.component_vcomp _ _ _ hb θ.over_point, θ.arrow_eq, hθη, η.arrow_eq, hp,
        hA.comp_assoc _ _ _ hk hcηθ]⟩

/-- **The horizontal composite of two total 2-cells** (supplied; ledger L.encoding; H8-13b, l. 19,
"horizontal follows from naturality of second transformation"): `φ * θ` over the horizontal
composite of the bases, between the composites of the sources and of the targets, for `θ` and `φ`
whose source arrows are composable. -/
def TotalCell.hcomp (hG : G.IsStrict) (hA : A.IsStrict) (φ θ : TotalCell G A)
    (hc : φ.source.point = A.tgt θ.source.arrow) : TotalCell G A :=
  have hc' : φ.target.point = A.tgt θ.target.arrow :=
    φ.point_eq.symm.trans (hc.trans (θ.tgt_eq hA))
  have hcell : G.src1 (G.src2 φ.base) = G.tgt1 (G.src2 θ.base) := by
    rw [← φ.source_cell, ← θ.source_cell]
    exact TotalArrow.cells_composable hA hc
  ⟨G.hcomp φ.base θ.base, TotalArrow.comp hG hA φ.source θ.source hc,
    TotalArrow.comp hG hA φ.target θ.target hc', by
      show G.comp1 φ.source.cell θ.source.cell = _
      rw [hG.src2_hcomp _ _ hcell, φ.source_cell, θ.source_cell], by
      show G.comp1 φ.target.cell θ.target.cell = _
      rw [hG.tgt2_hcomp _ _ hcell, φ.target_cell, θ.target_cell], θ.point_eq, by
      -- `l ∘ A_w h = (m ∘ A_w′ k) ∘ (β_(A_u′ a) ∘ A_w α_a)`, by naturality of `β` at `k`.
      show A.comp φ.source.arrow (A.actArrow φ.source.cell θ.source.arrow) =
        A.comp (A.comp φ.target.arrow (A.actArrow φ.target.cell θ.target.arrow))
          (A.component (G.hcomp φ.base θ.base) θ.source.point)
      -- `a`, `b` the points; `k`, `m` the target arrows; `α`, `β` the components; `w = src2 φ`.
      have hθ := θ.over_point
      have hb : φ.source.point = A.tgt θ.target.arrow := hc.trans (θ.tgt_eq hA)
      have hsrck : A.src θ.target.arrow = A.actPoint (G.tgt2 θ.base) θ.source.point := by
        rw [θ.target.src_arrow, θ.target_cell, θ.point_eq]
      have hk : A.over (A.src θ.target.arrow) = G.src1 (G.src2 φ.base) := by
        rw [← φ.source_cell]
        exact TotalArrow.over_src_of_composable hA hb
      have hk' : A.over (A.src θ.target.arrow) = G.src1 (G.tgt2 φ.base) :=
        hk.trans (hG.src1_src2 _)
      have hα : A.over (A.src (A.component θ.base θ.source.point)) =
          G.src1 (G.src2 φ.base) := by
        rw [hA.src_component _ _ hθ, hA.over_actPoint _ _ hθ]
        exact hcell.symm
      have hkα : A.src θ.target.arrow = A.tgt (A.component θ.base θ.source.point) :=
        θ.target_composable hA
      have hβ : A.over (A.actPoint (G.tgt2 θ.base) θ.source.point) = G.src1 (G.src2 φ.base) :=
        hsrck ▸ hk
      -- the naturality of `β` at `k : A_u′ a → b`
      have hnat := hA.naturality φ.base θ.target.arrow hk
      rw [← hb, hsrck] at hnat
      have hmX : A.src φ.target.arrow = A.tgt (A.component φ.base φ.source.point) :=
        φ.target_composable hA
      have hXY : A.src (A.component φ.base φ.source.point) =
          A.tgt (A.actArrow (G.src2 φ.base) θ.target.arrow) := by
        rw [hA.src_component _ _ φ.over_point, hA.tgt_actArrow _ _ hk, ← hb]
      have hYZ : A.src (A.actArrow (G.src2 φ.base) θ.target.arrow) =
          A.tgt (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point)) := by
        rw [hA.src_actArrow _ _ hk, hA.tgt_actArrow _ _ hα, hkα]
      have hXYZ : A.src (A.component φ.base φ.source.point) =
          A.tgt (A.comp (A.actArrow (G.src2 φ.base) θ.target.arrow)
            (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point))) := by
        rw [hA.tgt_comp _ _ hYZ]
        exact hXY
      have hPQ : A.src (A.actArrow (G.tgt2 φ.base) θ.target.arrow) =
          A.tgt (A.component φ.base (A.actPoint (G.tgt2 θ.base) θ.source.point)) := by
        rw [hA.src_actArrow _ _ hk', hA.tgt_component _ _ hβ, hsrck]
      have hQZ : A.src (A.component φ.base (A.actPoint (G.tgt2 θ.base) θ.source.point)) =
          A.tgt (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point)) := by
        rw [hA.src_component _ _ hβ, hA.tgt_actArrow _ _ hα, hA.tgt_component _ _ hθ]
      have hmP : A.src φ.target.arrow = A.tgt (A.actArrow (G.tgt2 φ.base) θ.target.arrow) := by
        rw [φ.target.src_arrow, hA.tgt_actArrow _ _ hk', ← hb, φ.target_cell, φ.point_eq]
      have hPQZ : A.src (A.actArrow (G.tgt2 φ.base) θ.target.arrow) =
          A.tgt (A.comp (A.component φ.base (A.actPoint (G.tgt2 θ.base) θ.source.point))
            (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point))) := by
        rw [hA.tgt_comp _ _ hQZ]
        exact hPQ
      calc A.comp φ.source.arrow (A.actArrow φ.source.cell θ.source.arrow)
          = A.comp (A.comp φ.target.arrow (A.component φ.base φ.source.point))
              (A.comp (A.actArrow (G.src2 φ.base) θ.target.arrow)
                (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point))) := by
            rw [φ.arrow_eq, θ.arrow_eq, φ.source_cell, hA.actArrow_comp _ _ _ hα hkα]
        _ = A.comp φ.target.arrow (A.comp (A.component φ.base φ.source.point)
              (A.comp (A.actArrow (G.src2 φ.base) θ.target.arrow)
                (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point)))) :=
            (hA.comp_assoc _ _ _ hmX hXYZ).symm
        _ = A.comp φ.target.arrow (A.comp (A.comp (A.component φ.base φ.source.point)
              (A.actArrow (G.src2 φ.base) θ.target.arrow))
                (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point))) := by
            rw [hA.comp_assoc _ _ _ hXY hYZ]
        _ = A.comp φ.target.arrow (A.comp (A.comp (A.actArrow (G.tgt2 φ.base) θ.target.arrow)
              (A.component φ.base (A.actPoint (G.tgt2 θ.base) θ.source.point)))
                (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point))) := by
            rw [hnat]
        _ = A.comp φ.target.arrow (A.comp (A.actArrow (G.tgt2 φ.base) θ.target.arrow)
              (A.comp (A.component φ.base (A.actPoint (G.tgt2 θ.base) θ.source.point))
                (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point)))) := by
            rw [hA.comp_assoc _ _ _ hPQ hQZ]
        _ = A.comp (A.comp φ.target.arrow (A.actArrow (G.tgt2 φ.base) θ.target.arrow))
              (A.comp (A.component φ.base (A.actPoint (G.tgt2 θ.base) θ.source.point))
                (A.actArrow (G.src2 φ.base) (A.component θ.base θ.source.point))) :=
            hA.comp_assoc _ _ _ hmP hPQZ
        _ = _ := by rw [hA.component_hcomp _ _ _ hcell hθ, φ.target_cell]⟩

end Constructions

/-! ## 4. The total category, and its vertical arrows, lifts and canonical 2-cells -/

section Total

variable {G : TwoCategoryData} {A : ActionData G}

/-- **Total arrows have decidable equality** (supplied; ledger L.encoding): two are equal when
their points, 1-cells and arrows are, the proofs being irrelevant. -/
instance TotalArrow.decEq [DecidableEq A.Point] [DecidableEq G.Cell1] [DecidableEq A.Arrow] :
    DecidableEq (TotalArrow G A) := fun f g =>
  if h : f.point = g.point ∧ f.cell = g.cell ∧ f.arrow = g.arrow then
    isTrue (TotalArrow.ext h.1 h.2.1 h.2.2)
  else isFalse fun e => h ⟨congrArg _ e, congrArg _ e, congrArg _ e⟩

end Total

/-- **The total category `∫_Γ A`** (supplied; ledger L.encoding; #58 record 7341828593, H8-13b,
l. 17: "Put S=∫_U Eπ (H8-7, groupoid fibres). Its objects ((v,c),a), arrows (u,F,h:E(u)a→b), cells
(θ,τ) when h=kα_a"; H8-13c, l. 29; the review of #556, item 6: "Construct the total category"):
objects the points, `(x, a)` with `x` the object under `a`; arrows `TotalArrow`; 2-cells
`TotalCell`; composition `(w, k) ∘ (u, h) = (w ∘ u, k ∘ A_w h)`; and the 2-cells composed as their
bases. The three compositions are total functions, as `TwoCategoryData`'s are: at cells that are
not composable they return their first argument, which no law reads; composability is decided by
the instances. Its laws are a target (`centralComparison_total`, proved), from those of `Γ` and
`A`. -/
def total (G : TwoCategoryData) (A : ActionData G) [DecidableEq A.Point] [DecidableEq G.Cell1]
    [DecidableEq A.Arrow] (hG : G.IsStrict) (hA : A.IsStrict) : TwoCategoryData where
  Obj := A.Point
  Cell1 := TotalArrow G A
  Cell2 := TotalCell G A
  src1 f := f.point
  tgt1 f := A.tgt f.arrow
  id1 := TotalArrow.identity hG hA
  comp1 g f := if h : g.point = A.tgt f.arrow then TotalArrow.comp hG hA g f h else g
  src2 Θ := Θ.source
  tgt2 Θ := Θ.target
  id2 := TotalCell.identity hG hA
  vcomp η θ := if h : η.source = θ.target then TotalCell.vcomp hG hA η θ h else η
  hcomp φ θ := if h : φ.source.point = A.tgt θ.source.arrow then TotalCell.hcomp hG hA φ θ h else φ

section Canonical

variable {G : TwoCategoryData} {A : ActionData G}

/-- **The vertical arrow `V_h`** (supplied; ledger L.encoding; H8-13c, l. 29: "Let V_h be vertical
arrow"): `(1_x, h) : (x, a) → (x, b)` for an arrow `h : a → b` of the fibre over `x`. -/
def TotalArrow.vertical (hG : G.IsStrict) (hA : A.IsStrict) (h : A.Arrow) : TotalArrow G A :=
  ⟨A.src h, G.id1 (A.over (A.src h)), h, (hG.src1_id1 _).symm, (hA.actPoint_id1 _).symm⟩

/-- **The lift `ℓ_u(a)`** (supplied; ledger L.encoding; H8-13c, l. 29: "L_u(a) canonical lift in
T"; l. 31, "canonical zero-labelled base lifts in T~ by ℓ_u(a)"): `(u, 1) : (x, a) → (y, A_u a)`
for a 1-cell `u : x → y` and a point `a` over `x`. -/
def TotalArrow.lift (hA : A.IsStrict) (u : G.Cell1) (a : A.Point) (ha : A.over a = G.src1 u) :
    TotalArrow G A :=
  ⟨a, u, A.id (A.actPoint u a), ha, hA.src_id _⟩

/-- **The canonical 2-cell `θ̂_a`** (supplied; ledger L.encoding; H8-13c, l. 31: "a lifted 2-cell
τ_a ℓ_u(a)⇒ℓ_u'(a) over canonical comparison (u,α_a)⇒(u',id)"): `θ̂_a : (u, (A_θ)_a) ⇒ (u′, 1)`
over `θ : u ⇒ u′`, at a point `a` over the source of `u`. Its target is the lift `ℓ_u′(a)`. -/
def TotalCell.canonical (hG : G.IsStrict) (hA : A.IsStrict) (θ : G.Cell2) (a : A.Point)
    (ha : A.over a = G.src1 (G.src2 θ)) : TotalCell G A :=
  ⟨θ, ⟨a, G.src2 θ, A.component θ a, ha, hA.src_component θ a ha⟩,
    TotalArrow.lift hA (G.tgt2 θ) a (ha.trans (hG.src1_src2 θ)), rfl, rfl, rfl, by
      show A.component θ a = A.comp (A.id (A.actPoint (G.tgt2 θ) a)) (A.component θ a)
      rw [← hA.tgt_component θ a ha, hA.id_comp]⟩

/-- **The canonical factorisation is composable** (support; ledger L.encoding): `V_h` starts where
`ℓ_u(a)` ends, `A_u a`. -/
theorem TotalArrow.factor_composable (hG : G.IsStrict) (hA : A.IsStrict) (f : TotalArrow G A) :
    (TotalArrow.vertical hG hA f.arrow).point =
      A.tgt (TotalArrow.lift hA f.cell f.point f.over_point).arrow := by
  show A.src f.arrow = A.tgt (A.id (A.actPoint f.cell f.point))
  rw [hA.tgt_id, f.src_arrow]

end Canonical

/-! ## 5. `B²(Z/m)`, and normal-unit pseudofunctors into it -/

/-- **`B²(Z/m)`** (supplied; ledger L.encoding; the review of #556, item 6: "B²(Z/m)"; H8-13a,
l. 7: "M finite abelian, B²M one object, one 1-cell, 2-cells M (both compositions addition)"), for
`m > 0`: one object, one 1-cell, and the 2-cells `Z/m`, the numbers below `m`, both compositions
the addition of `Z/m` and the identity `0`. Its laws are a target (`centralComparison_total`,
proved). -/
def bTwo (m : Nat) (hm : 0 < m) : TwoCategoryData where
  Obj := Unit
  Cell1 := Unit
  Cell2 := Fin m
  src1 _ := ()
  tgt1 _ := ()
  id1 _ := ()
  comp1 _ _ := ()
  src2 _ := ()
  tgt2 _ := ()
  id2 _ := ⟨0, hm⟩
  vcomp η θ := η + θ
  hcomp η θ := η + θ

/-- **The data of a pseudofunctor into `B²(Z/m)`** (supplied; ledger L.encoding; H8-13c, l. 29: "A
normal pseudofunctor β:T→B²M is a normalized compositor C and a 2-action L"): the target having
one object and one 1-cell, the object and 1-cell parts are trivial, and the data are a compositor
`C(g, f) ∈ Z/m` at each composable pair, `g` after `f`, the proof of composability an argument,
and a 2-action `L(θ) ∈ Z/m` at each 2-cell. Equality of data is equality of these two
functions. -/
structure PseudofunctorData (K : TwoCategoryData) (m : Nat) where
  /-- The compositor `C(g, f)`, the 2-cell `β g ∘ β f ⇒ β (g ∘ f)` of `B²(Z/m)`. -/
  compositor : (g f : K.Cell1) → K.src1 g = K.tgt1 f → Fin m
  /-- The 2-action `L(θ)`, the 2-cell `β θ` of `B²(Z/m)`. -/
  action : K.Cell2 → Fin m

namespace PseudofunctorData

variable {K : TwoCategoryData} {m : Nat}

/-- **A normal-unit pseudofunctor into `B²(Z/m)`** (supplied; ledger L.encoding; the review of
#556, item 6: "independently define normal-unit, factorization-normal pseudofunctors into
B²(Z/m), with horizontal naturality, vertical law and compositor associativity"; H8-13b, l. 25;
H8-13c, l. 29): the laws of a pseudofunctor, read in `B²(Z/m)`, whose 2-cells compose by
addition both ways.
- *Normal units*: the unitors are identities, so the compositor is `0` at an identity on either
  side; and identity 2-cells are kept, `L(1_f) = 0`.
- *The compositor's associativity*: `C(g, f) + C(h, g ∘ f) = C(h, g) + C(h ∘ g, f)`.
- *The vertical law*: `L(η ∘ θ) = L(η) + L(θ)`.
- *Horizontal naturality of the compositor*: `L(φ * θ) + C(g, f) = C(g′, f′) + L(φ) + L(θ)`, for
  `θ : f ⇒ f′` and `φ : g ⇒ g′` (H8-13b: "C_e(target pair)+e(θ₂)+e(θ₁)=e(θ₂*θ₁)+C_e(source
  pair)").

Each law quantifies over the proofs that its composites are composable. This is the definition,
apart from the seven laws of `CaseTyped.CentralLaws`: nothing here reads a table. -/
structure NormalUnit (β : PseudofunctorData K m) : Prop where
  /-- The compositor is `0` at an identity after an arrow. -/
  unit_left : ∀ f (h : K.src1 (K.id1 (K.tgt1 f)) = K.tgt1 f),
    (β.compositor (K.id1 (K.tgt1 f)) f h).val = 0
  /-- The compositor is `0` at an arrow after an identity. -/
  unit_right : ∀ f (h : K.src1 f = K.tgt1 (K.id1 (K.src1 f))),
    (β.compositor f (K.id1 (K.src1 f)) h).val = 0
  /-- Identity 2-cells are kept. -/
  action_id2 : ∀ f, (β.action (K.id2 f)).val = 0
  /-- The compositor's associativity. -/
  assoc : ∀ e g f (heg : K.src1 e = K.tgt1 g) (hgf : K.src1 g = K.tgt1 f)
    (h₁ : K.src1 e = K.tgt1 (K.comp1 g f)) (h₂ : K.src1 (K.comp1 e g) = K.tgt1 f),
      β.compositor g f hgf + β.compositor e (K.comp1 g f) h₁ =
        β.compositor e g heg + β.compositor (K.comp1 e g) f h₂
  /-- The vertical law. -/
  vertical : ∀ η θ, K.src2 η = K.tgt2 θ → β.action (K.vcomp η θ) = β.action η + β.action θ
  /-- Horizontal naturality of the compositor. -/
  horizontal : ∀ φ θ (hs : K.src1 (K.src2 φ) = K.tgt1 (K.src2 θ))
    (ht : K.src1 (K.tgt2 φ) = K.tgt1 (K.tgt2 θ)),
      β.action (K.hcomp φ θ) + β.compositor (K.src2 φ) (K.src2 θ) hs =
        β.compositor (K.tgt2 φ) (K.tgt2 θ) ht + β.action φ + β.action θ

end PseudofunctorData

/-- **An icon** (supplied; ledger L.encoding; Lack, arXiv:0711.4657, Definition 3.1, read in
`B²(Z/m)`; the review of #556, item 6: "normalization with an invertible icon, not literal
equality or automatic quotient by icons"): between two pseudofunctors into `B²(Z/m)`, which agree
on objects as every two do, a 2-cell `α_f : F f ⇒ G f` of `B²(Z/m)` for each 1-cell `f`,
- natural in the 2-cells, (ON0): `L_G(θ) + α(f) = α(f′) + L_F(θ)` for `θ : f ⇒ f′`;
- compatible with the compositors, (ICON1): `α(g ∘ f) + C_F(g, f) = C_G(g, f) + α(g) + α(f)`;
- and compatible with the units, (ICON2), which are normal: `α(1_x) = 0`.

Every icon into `B²(Z/m)` is invertible (Lack's Proposition 4.2), with the inverse `−α`; an icon
is data beside the two pseudofunctors, and no equality of them. -/
structure IsIcon {K : TwoCategoryData} {m : Nat} (α : K.Cell1 → Fin m)
    (F F' : PseudofunctorData K m) : Prop where
  /-- (ICON2) At identities, the identity. -/
  unit : ∀ x, (α (K.id1 x)).val = 0
  /-- (ICON1) Compatible with the compositors. -/
  compositor : ∀ g f (h : K.src1 g = K.tgt1 f),
    α (K.comp1 g f) + F.compositor g f h = F'.compositor g f h + α g + α f
  /-- (ON0) Natural in the 2-cells. -/
  naturality : ∀ θ, F'.action θ + α (K.src2 θ) = α (K.tgt2 θ) + F.action θ

section Normal

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow] {hG : G.IsStrict} {hA : A.IsStrict} {m : Nat}

/-- **A factorisation-normal pseudofunctor** (supplied; ledger L.encoding; the review of #556,
item 6; H8-13c, l. 29: "Each f=(u,h)=V_h L_u(a) … C_N(V_h,L_u)=0"; l. 31, "Assume
factorization-normal"): on the total category, the compositor vanishes on the canonical
factorisation `V_h ∘ ℓ_u(a)` of every arrow `(u, h)`. A predicate apart from the normal units
(`PseudofunctorData.NormalUnit`): the two normalisations are kept apart. -/
def PseudofunctorData.FactorisationNormal (β : PseudofunctorData (total G A hG hA) m) : Prop :=
  ∀ f : TotalArrow G A,
    (β.compositor (TotalArrow.vertical hG hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point)
      (TotalArrow.factor_composable hG hA f)).val = 0

/-! ### H8-13c's currying: the record read off a pseudofunctor -/

/-- **`c(k, h)`, read off a pseudofunctor** (supplied; ledger L.encoding; H8-13c, l. 31:
"Vertical fibres of T~ are the extensions A(x)_{c_x} with c_x restriction of C_N"; the review of
#556, item 6, via the brief: "c_x(k, h) = C(V_k, V_h)"): the compositor at the vertical arrows
`V_k` and `V_h`, for composable arrows of a fibre. -/
def curryC (β : PseudofunctorData (total G A hG hA) m) (k h : A.Arrow) (hkh : A.src k = A.tgt h) :
    Fin m :=
  β.compositor (TotalArrow.vertical hG hA k) (TotalArrow.vertical hG hA h) hkh

/-- **`b_u(h)`, read off a pseudofunctor** (supplied; ledger L.encoding; H8-13c, l. 31: "Its
cochain is b_u(h)=C_N(L_u(b),V_h)"): the compositor at `ℓ_u(b)` after `V_h`, for `h : a → b` over
the source of `u`. -/
def curryB (β : PseudofunctorData (total G A hG hA) m) (u : G.Cell1) (h : A.Arrow)
    (hh : A.over (A.src h) = G.src1 u) : Fin m :=
  β.compositor (TotalArrow.lift hA u (A.tgt h) ((hA.over_src_tgt h).symm.trans hh))
    (TotalArrow.vertical hG hA h) rfl

/-- **`t_(w,u)(a)`, read off a pseudofunctor** (supplied; ledger L.encoding; H8-13c, l. 33: "its
label is -t_(w,u)(a) where t=C_N(L_w,L_u)"): the compositor at the two lifts `ℓ_w(A_u a)` after
`ℓ_u(a)`. -/
def curryT (β : PseudofunctorData (total G A hG hA) m) (w u : G.Cell1) (a : A.Point)
    (hwu : G.src1 w = G.tgt1 u) (ha : A.over a = G.src1 u) : Fin m :=
  β.compositor (TotalArrow.lift hA w (A.actPoint u a) ((hA.over_actPoint u a ha).trans hwu.symm))
    (TotalArrow.lift hA u a ha) (hA.tgt_id _).symm

/-- **`z_θ(a)`, read off a pseudofunctor** (supplied; ledger L.encoding; H8-13c, l. 31: "Its label
is -L_N of that comparison"): minus the 2-action at the canonical 2-cell `θ̂_a`. -/
def curryZ (β : PseudofunctorData (total G A hG hA) m) (θ : G.Cell2) (a : A.Point)
    (ha : A.over a = G.src1 (G.src2 θ)) : Fin m :=
  -(β.action (TotalCell.canonical hG hA θ a ha))

/-! ### H8-13c's uncurrying: the reconstruction formulas -/

/-- **The pseudofunctor data of a record, by the reconstruction formulas** (supplied; ledger
L.encoding; #58 record 7341828593, H8-13c, l. 36: "C_N((w,k),(u,h))=c_z(k,A(w)h)+b_w(h)+
t_(w,u)(a)"; l. 38: "L_N(θtot)=-z_a-c_y(k,α_a)"): for `(u, h)` from `a` and `(w, k)` after it, the
compositor `c(k, A_w h) + b_w(h) + t_(w,u)(a)`; and for `θ : (u, h) ⇒ (u′, k)` from `a`, the
2-action `−z_θ(a) − c(k, (A_θ)_a)`. The record is four functions on the cells, read only at the
indices these formulas name; whether the result is a pseudofunctor is a target, proved at
checked tables for the decoded codes (`centralComparison_equivalence`). -/
def uncurry (c : A.Arrow → A.Arrow → Fin m) (b : G.Cell1 → A.Arrow → Fin m)
    (t : G.Cell1 → G.Cell1 → A.Point → Fin m) (z : G.Cell2 → A.Point → Fin m) :
    PseudofunctorData (total G A hG hA) m where
  compositor g f _ :=
    c g.arrow (A.actArrow g.cell f.arrow) + b g.cell f.arrow + t g.cell f.cell f.point
  action Θ := -(z Θ.base Θ.source.point) - c Θ.target.arrow (A.component Θ.base Θ.source.point)

/-! ### Normalisation -/

/-- **The correcting cochain `B`** (supplied; ledger L.encoding; H8-13c, l. 29: "Normalize by
cochain B(f)=C(V_h,L_u(a))"): at an arrow `(u, h)` from `a`, the compositor at its canonical
factorisation `V_h ∘ ℓ_u(a)`. -/
def correction (β : PseudofunctorData (total G A hG hA) m) (f : TotalArrow G A) : Fin m :=
  β.compositor (TotalArrow.vertical hG hA f.arrow) (TotalArrow.lift hA f.cell f.point f.over_point)
    (TotalArrow.factor_composable hG hA f)

/-- **The normalisation `N β`** (supplied; ledger L.encoding; H8-13c, l. 29: "C_N=C+δB,
L_N(θ:f⇒g)=L(θ)+B(f)-B(g)"): the compositor `C(g, f) + B(g) + B(f) − B(g ∘ f)` and the 2-action
`L(θ) + B(f) − B(g)` for `θ : f ⇒ g`. That it is factorisation-normal, with `B` an invertible icon
`N β ⇒ β`, is `centralComparison_normalisation`, proved; it is no quotient and no equality with
`β`. -/
def normalise (β : PseudofunctorData (total G A hG hA) m) :
    PseudofunctorData (total G A hG hA) m where
  compositor g f h := β.compositor g f h + correction β g + correction β f -
    correction β ((total G A hG hA).comp1 g f)
  action Θ := β.action Θ + correction β Θ.source - correction β Θ.target

end Normal

/-! ## 6. Strict base change -/

/-- **The data of a strict map of actions** (supplied; ledger L.encoding; H8-13c, l. 39: "strict
σ:Δ→Γ"; the review of #556, item 6: "naturality under strict base change via induced total
functors, with explicit pullback/action hypotheses"): a map `σ` of the objects, 1-cells and
2-cells of `Δ` to those of `Γ`, and of the points and arrows of `A_Δ` to those of `A_Γ`. Its laws
are `StrictMapData.IsStrict`. -/
structure StrictMapData {Δ Γ : TwoCategoryData} (AΔ : ActionData Δ) (AΓ : ActionData Γ) where
  /-- The map of objects. -/
  obj : Δ.Obj → Γ.Obj
  /-- The map of 1-cells. -/
  cell1 : Δ.Cell1 → Γ.Cell1
  /-- The map of 2-cells. -/
  cell2 : Δ.Cell2 → Γ.Cell2
  /-- The map of points. -/
  point : AΔ.Point → AΓ.Point
  /-- The map of arrows. -/
  arrow : AΔ.Arrow → AΓ.Arrow

namespace StrictMapData

variable {Δ Γ : TwoCategoryData} {AΔ : ActionData Δ} {AΓ : ActionData Γ}

/-- **A strict 2-functor with a map of actions over it** (supplied; ledger L.encoding; H8-13c,
l. 39; H8-15c, l. 31: "Aσ strictly respects compositions, endpoints, identities and 2-actions"):
- *the base hypotheses*: `σ` is a strict 2-functor `Δ → Γ`, keeping sources, targets, identities
  and the three compositions, at composable cells;
- *the action hypotheses*: `σ` maps the fibres of `A_Δ` to those of `A_Γ` over the map of objects,
  keeping sources, targets, identities and composites of arrows, and it commutes with the actions
  on points and arrows and with the components, at the points and arrows over the cells' sources.

No pullback is asked: the fibres of `A_Δ` need not be those of `A_Γ`, as they are in H8-13c's
setting, `A_Δ = A_Γ σ`. -/
structure IsStrict (σ : StrictMapData AΔ AΓ) : Prop where
  /-- Sources of 1-cells. -/
  src1 : ∀ u, σ.obj (Δ.src1 u) = Γ.src1 (σ.cell1 u)
  /-- Targets of 1-cells. -/
  tgt1 : ∀ u, σ.obj (Δ.tgt1 u) = Γ.tgt1 (σ.cell1 u)
  /-- Identity 1-cells. -/
  id1 : ∀ x, σ.cell1 (Δ.id1 x) = Γ.id1 (σ.obj x)
  /-- Composites of 1-cells. -/
  comp1 : ∀ w u, Δ.src1 w = Δ.tgt1 u → σ.cell1 (Δ.comp1 w u) = Γ.comp1 (σ.cell1 w) (σ.cell1 u)
  /-- Sources of 2-cells. -/
  src2 : ∀ θ, σ.cell1 (Δ.src2 θ) = Γ.src2 (σ.cell2 θ)
  /-- Targets of 2-cells. -/
  tgt2 : ∀ θ, σ.cell1 (Δ.tgt2 θ) = Γ.tgt2 (σ.cell2 θ)
  /-- Identity 2-cells. -/
  id2 : ∀ u, σ.cell2 (Δ.id2 u) = Γ.id2 (σ.cell1 u)
  /-- Vertical composites. -/
  vcomp : ∀ η θ, Δ.src2 η = Δ.tgt2 θ → σ.cell2 (Δ.vcomp η θ) = Γ.vcomp (σ.cell2 η) (σ.cell2 θ)
  /-- Horizontal composites. -/
  hcomp : ∀ η θ, Δ.src1 (Δ.src2 η) = Δ.tgt1 (Δ.src2 θ) →
    σ.cell2 (Δ.hcomp η θ) = Γ.hcomp (σ.cell2 η) (σ.cell2 θ)
  /-- Points go over the image of their object. -/
  over : ∀ a, σ.obj (AΔ.over a) = AΓ.over (σ.point a)
  /-- Sources of arrows. -/
  src : ∀ h, σ.point (AΔ.src h) = AΓ.src (σ.arrow h)
  /-- Targets of arrows. -/
  tgt : ∀ h, σ.point (AΔ.tgt h) = AΓ.tgt (σ.arrow h)
  /-- Identity arrows. -/
  id : ∀ a, σ.arrow (AΔ.id a) = AΓ.id (σ.point a)
  /-- Composites of arrows. -/
  comp : ∀ k h, AΔ.src k = AΔ.tgt h → σ.arrow (AΔ.comp k h) = AΓ.comp (σ.arrow k) (σ.arrow h)
  /-- The action on points. -/
  actPoint : ∀ u a, AΔ.over a = Δ.src1 u →
    σ.point (AΔ.actPoint u a) = AΓ.actPoint (σ.cell1 u) (σ.point a)
  /-- The action on arrows. -/
  actArrow : ∀ u h, AΔ.over (AΔ.src h) = Δ.src1 u →
    σ.arrow (AΔ.actArrow u h) = AΓ.actArrow (σ.cell1 u) (σ.arrow h)
  /-- The components. -/
  component : ∀ θ a, AΔ.over a = Δ.src1 (Δ.src2 θ) →
    σ.arrow (AΔ.component θ a) = AΓ.component (σ.cell2 θ) (σ.point a)

/-- **`σ⁺` on total arrows** (supplied; ledger L.encoding; H8-13c, l. 39: "All extraction uses
canonical factorizations/cells preserved by strict σ:Δ→Γ"): `(u, h)` from `a` to
`(σ u, σ h)` from `σ a`. -/
def totalArrow (σ : StrictMapData AΔ AΓ) (hσ : σ.IsStrict) (f : TotalArrow Δ AΔ) :
    TotalArrow Γ AΓ :=
  ⟨σ.point f.point, σ.cell1 f.cell, σ.arrow f.arrow, by
    rw [← hσ.over, f.over_point, hσ.src1], by
    rw [← hσ.src, f.src_arrow, hσ.actPoint _ _ f.over_point]⟩

/-- **`σ⁺` on total 2-cells** (supplied; ledger L.encoding; H8-13c, l. 39): over `σ θ`, between
the images of the two arrows. -/
def totalCell (σ : StrictMapData AΔ AΓ) (hσ : σ.IsStrict) (hAΔ : AΔ.IsStrict)
    (Θ : TotalCell Δ AΔ) : TotalCell Γ AΓ :=
  ⟨σ.cell2 Θ.base, σ.totalArrow hσ Θ.source, σ.totalArrow hσ Θ.target, by
    show σ.cell1 Θ.source.cell = _
    rw [Θ.source_cell, hσ.src2], by
    show σ.cell1 Θ.target.cell = _
    rw [Θ.target_cell, hσ.tgt2], congrArg σ.point Θ.point_eq, by
    show σ.arrow Θ.source.arrow = AΓ.comp (σ.arrow Θ.target.arrow)
      (AΓ.component (σ.cell2 Θ.base) (σ.point Θ.source.point))
    rw [Θ.arrow_eq, hσ.comp _ _ (Θ.target_composable hAΔ), hσ.component _ _ Θ.over_point]⟩

/-- **`β ∘ σ⁺`** (supplied; ledger L.encoding; H8-13c, l. 39: "curry(βσ⁺)=curry(β)σ and
N(βσ⁺)=(Nβ)σ⁺"): the compositor of `β` at the images of a composable pair, and its 2-action at the
image of a 2-cell. -/
def precompose [DecidableEq AΔ.Point] [DecidableEq Δ.Cell1] [DecidableEq AΔ.Arrow]
    [DecidableEq AΓ.Point] [DecidableEq Γ.Cell1] [DecidableEq AΓ.Arrow] {hΔ : Δ.IsStrict}
    {hAΔ : AΔ.IsStrict} {hΓ : Γ.IsStrict} {hAΓ : AΓ.IsStrict} {m : Nat}
    (β : PseudofunctorData (total Γ AΓ hΓ hAΓ) m) (σ : StrictMapData AΔ AΓ) (hσ : σ.IsStrict) :
    PseudofunctorData (total Δ AΔ hΔ hAΔ) m where
  compositor g f h := β.compositor (σ.totalArrow hσ g) (σ.totalArrow hσ f) (by
    show σ.point g.point = AΓ.tgt (σ.arrow f.arrow)
    rw [← hσ.tgt]
    exact congrArg σ.point h)
  action Θ := β.action (σ.totalCell hσ hAΔ Θ)

end StrictMapData

end CentralTwoCategories

end TranscendentalSyntax.MLL.CaseTyped
