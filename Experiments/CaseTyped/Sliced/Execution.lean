import Experiments.CaseTyped.Sliced.Universe

/-!
# E-sl: `Ex_sl`, execution with one labelled bundle per shadow class, and `~ps` up to relabelling

The sliced extension E-sl of R_c⁺ (P1b of #58, C3) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. This module carries GC's sliced execution
`Ex_sl`, as VGC repairs it, and the comparisons and syntax the targets read: `~ps` up to
relabelling, the sliced wired cut, `f ⅋ f`, and the joint refinement and `f ⊗ g` with their labels.
Definitions only: nothing is proved here.

**`Ex_sl`** (GC report l. 163: "Ex_sl(Φ): the stars ⇓δ, for δ correct and saturated, grouped by
shadow. Each class with at least 2 elements is one labelled bundle, whose label is its shadow.
Forgetting labels gives Ex"; DT/GC record 7236434619 §2, l. 72: "Ex_sl is execution plus one
labelled bundle per shadow class of the result, singleton classes included"; the plan's §1.3:
"Ex_sl: execution plus one labelled bundle per shadow class, singletons included, on tree
components"). `IsSlicedExecution R Lcut L Φ E` says that `E` is one:
- `E`'s stars are an execution of `Φ`'s, as the base's `IsExecution` says it, clause by clause: one
  star for each diagram class of correct saturated `R`-diagrams, a variant of the frozen output of a
  representative under a principal solution. So forgetting labels gives an execution;
- every star of `E` has a label, and two stars share one exactly when their representatives have one
  trace shadow over `Φ`'s bundles (`SideBundle`): one labelled bundle per shadow class, singletons
  included;
- `Φ`'s skeleton over its bundles is a forest (`SlicedSkeletonForest`): `Ex_sl` "is defined only on
  tree cut components" (VGC report l. 127; VGC record 7237143897 §3, l. 47).

**Where VGC corrects GC, VGC's reading is taken** (the brief; VGC report §2, ll. 315–334):
- *Singletons are labelled.* GC labels the classes of at least two diagrams only (report l. 163).
  VGC refutes it in general: "the grouping rule leaves singleton classes unlabelled, and R_c then
  re-infers them" (report l. 106), its counterexample (B*)(i) (ll. 175–181), and repairs it: "Label
  every shadow class, singletons included" (l. 319). The counterexample is
  `Fixtures.fixtureSingletonLabels`.
- *Tree components only* (VGC report l. 127, among the supplied items GC did not list). GC states
  its theorems on tree components (R5, l. 126; (B*), l. 201) without making the restriction part of
  `Ex_sl`. Kept after the review of #508 (decision 6: "retain angelic count and supplied tree
  domain").
- *Units, and `Ex_sl = Ex` on determinate arrows, hold up to relabelling* (VGC report l. 147, l. 234
  and repair 4, l. 324): "If f is an inferred split, f∘id returns it labelled; for example η₂∘id is
  the labelled η₂. So units hold on the nose only under GC's ~ps, and strictly only up to
  relabelling". `~ps` up to relabelling is `PresentationUpToRelabelling`.

**`~ps` up to relabelling** (the plan's §1.3, "~ps up to relabelling"; VGC report l. 8: "~ps is
GC's loose form, which does not distinguish a labelled bundle from an inferred split with the same
stars. 'Strict' ~ps does distinguish them"; GC report l. 7: "equal sliced presentations up to
renaming and order"): a bijection of the stars, each a variant of its image (renaming and order),
that keeps the skeleton vertices: two stars lie in one vertex, one bundle or one star, exactly when
their images do (`SameVertex`). A labelled bundle and an inferred split with the same stars are one
vertex each, so they are not told apart; nor are a labelled singleton and a free star.

**Choices made here, where the sources leave them open.**
- *The link relation is a parameter*, as in the base's `IsExecution`, and stays one (the review of
  #508, decision 3: "keep link relation parameter and prove restricted cut agreement"). The sliced
  wired cut uses ES2022's `D`, as B21 does (`SlicedWiredCutExecution`), so that forgetting labels
  gives the base's `WiredCutExecution`. On the cut unions of single-leaf candidates, and of a point
  against one, `D` and `D_c` should link the same rays, the wire's payloads being variables (H
  report l. 189; VH report §1.2 (a)); that is the target `slicedCutLinkAgreement`
  (`CaseTyped.Sliced.Targets`), stated on those cuts and not globally: the base's target
  `dEqualsDc` is for R_c-admissible factors, and candidates with overlapping guards are not. Where
  the sources execute a constellation with internal links at case-typed sites, they do it under
  `D_c`: VGC's counter "enumerates saturated, connected, ray-injective diagrams straight from ES2022
  over D_c" (report l. 338), and its (B*)(i) has two classes, which it has under `D_c` and not under
  `D` (`Fixtures.fixtureSingletonLabels`).
- *The bundles of an executed constellation are all on one side* (`SideBundle`): its labelled
  bundles, renamed apart by label hygiene, and R_c's splits inferred among its unlabelled stars.
- *Labels are names*: `Ex_sl` fixes which stars share a label, not the label's value. GC's "whose
  label is its shadow" is read as the class, not as a code of the shadow.
- *The joint refinement of sliced constellations* (`SlicedJointRefinement`) is the base's
  `IsJointRefinement` with all the joint stars in one label: GC's `f⊗g`, "by joint refinement"
  (report l. 251), is one vertex, as a single-leaf candidate is, and an inferred split could not
  carry its overlapping guards.
- *`f ⊗ g`* (`SlicedTensor`) is the base's `ProdTwice` with two arrows and `Ex_sl`: the labelled
  joint refinement of an `Ex_sl` of `f ∘ π₁` and one of `g ∘ π₂`.

**Source contract.** GC's report (reports/GC-final-report.md: R6, ll. 149–172; R5, ll. 125–147;
R7, ll. 174–190; R11, l. 251) and VGC's (reports/VGC-final-report.md: l. 8; §1.2, ll. 99–129;
§1.3, l. 147; §1.4, ll. 173–181; §1.6, l. 234; §2, ll. 315–334; §3, l. 338), read-only in the
Gate 0 notes folder, with the DT/GC record 7236434619 §2 (C2, ll. 72–76) and VGC's record
7237143897 (§3, ll. 35–47); TFb's report for R7's joint refinement (ll. 165–170) and its open
problem 1 (l. 407: "A 'sliced' execution that keeps shadows, as in Seiller's additives, might
restore it").

**What is not claimed.** That an `Ex_sl` exists, is unique up to presentation, lies in `𝒰_c^nd`, or
is `Ex` up to relabelling on determinate arrows: those are targets (R7's
`slicedCompositionExecutions`, `slicedConservativeExecution` and its converse
`slicedExecutionLifting`). That the tree domain gives a finite output outside the shaped fragment
that the targets state: it is a domain, not a theorem (the review of #508, item 2). `Ex_sl` has one
star per diagram class and one label per shadow class, which is coarser: a label class is not one
output star per shadow. That Seiller's sliced execution
yields it: VGC: "'Derived from the sources' should read 'motivated by'. Seiller's slices are global
sums indexed by slice pairs, while Ex_sl's bundles are local and grouped by shadow" (report l. 129).
GC's dead constellation (R13), which needs an internal site, is not defined.

**Choice.** `IsSlicedExecution`, `SlicedWiredCutExecution` and `SlicedTensor` use
`Classical.choice`, through the base's `LinkDiagram.outputStar` (R00's `freezeRay`);
`SlicedConstellation.relocate` and `slicedParTwice` use it through `SiteRelocation.relocate`. The
skeleton, `PresentationUpToRelabelling`, `slicedCutUnion` and `SlicedJointRefinement` use none.

**Ledger** (plan §4). Scope: sliced. Supplied here: S1.sl (the synthesis's §4, l. 79: "Ex_sl and the
labelled bundles"; GC report ll. 149–172; VGC report ll. 99–129, 315–334): `Ex_sl` with its domain,
the one-sided bundles, the skeleton over bundles and its forests, `~ps` up to relabelling, the
sliced wired cut, `f ⅋ f`, the labelled joint refinement and `f ⊗ g`. The base's syntax that they
wire (R00's wiring, the projections, the joint refinement) stays S1.wire and S1.syntax, in the base.
Generated here: nothing.

**Imports.** `CaseTyped.Sliced.Universe`, and through it the base's `CaseTyped.Execution`
(`IsExecution`'s parts, `cutUnion`'s wiring, `cutSites`, `projFirstStar`, `projSecondStar`,
`IsJointRefinement`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Sliced

open SourceStellar

variable {S : SortSignature}

/-! ## One side's bundles, relocation -/

/-- **The bundles of one sliced constellation, all on one side** (ledger S1.sl; GC report l. 163):
star `k` of `Φ` is in `(false, β)` when it lies in `β`, a label class or R_c's split inferred among
`Φ`'s unlabelled stars. `Ex_sl` groups the diagrams of `Φ` by trace shadows over these. -/
def SideBundle (L : Location S) (Φ : SlicedConstellation) (k : Nat) (β : Bool × SliceBundle) :
    Prop :=
  β.1 = false ∧ Φ.InBundle L k β.2

/-- **A sliced constellation, relocated** (ledger S1.sl): its stars relocated by `ρ`, each keeping
its index and its label. -/
noncomputable def SlicedConstellation.relocate (ρ : SiteRelocation) (Φ : SlicedConstellation) :
    SlicedConstellation :=
  ⟨ρ.relocate Φ.stars, Φ.label⟩

/-! ## The skeleton over bundles, and its forests

The base's skeleton graph (F3, `CaseTyped.TreeComponents`: `SkelLink`, `SkelNonBacktracking`,
`SkeletonForest`), read over a bundle relation and a link relation: its vertices are the bundles and
the stars in none, its edges the linked pairs of keys. `Ex_sl`'s domain is the constellations whose
skeleton is a forest, each component a tree (VGC report l. 127). -/

/-- **The skeleton vertex of a key** (ledger S1.sl): a bundle's, or a ray's star. -/
def SlicedKey.vertex : SlicedKey → SlicedVertex
  | .bundle β _ _ => .bundle β
  | .ray k _ => .star k

/-- **Two skeleton keys are linked** under `R` (ledger S1.sl; the base's `SkelLink` over bundles): a
ray of the first is linked by `R` to a ray of the second. One edge, however many pairs of rays it
holds. -/
def SlicedSkelLink (X : RawConstellation signature) (R : LinkRelation)
    (B : Nat → Bool × SliceBundle → Prop) (K K' : SlicedKey) : Prop :=
  ∃ k p j q, SlicedKeyOf X B k p K ∧ SlicedKeyOf X B j q K' ∧
    ∃ x y, X.rayRef k p = some x ∧ X.rayRef j q = some y ∧ R x y

/-- **A walk of the skeleton that does not go back** (ledger S1.sl; the base's
`SkelNonBacktracking` over bundles): linked key pairs, each leaving where the previous one arrived,
none traversing back the edge just traversed. -/
def SlicedSkelNonBacktracking (X : RawConstellation signature) (R : LinkRelation)
    (B : Nat → Bool × SliceBundle → Prop) :
    SlicedVertex → SlicedVertex → List (SlicedKey × SlicedKey) → Prop
  | _, _, [] => False
  | V, W, [d] => SlicedSkelLink X R B d.1 d.2 ∧ d.1.vertex = V ∧ d.2.vertex = W
  | V, W, d :: d' :: ds => SlicedSkelLink X R B d.1 d.2 ∧ d.1.vertex = V ∧
      d'.1.vertex = d.2.vertex ∧ d' ≠ (d.2, d.1) ∧ SlicedSkelNonBacktracking X R B d.2.vertex W
        (d' :: ds)

/-- **The skeleton over bundles is a forest** (ledger S1.sl; the base's `SkeletonForest`; VGC report
l. 127, "Ex_sl is defined only on tree cut components"): no closed walk of positive length goes
round it without going back. Loops and parallel edges count as cycles. -/
def SlicedSkeletonForest (X : RawConstellation signature) (R : LinkRelation)
    (B : Nat → Bool × SliceBundle → Prop) : Prop :=
  ∀ V ds, ¬ SlicedSkelNonBacktracking X R B V V ds

/-! ## `Ex_sl` -/

/-- **`E` is a sliced execution `Ex_sl(Φ)` under `R`, frozen at `Lcut`** (ledger S1.sl; GC report
l. 163; DT/GC record 7236434619 §2, l. 72; VGC report ll. 99–106 and repair 2, ll. 319–322; the
plan's §1.3): on a constellation whose skeleton over its bundles is a forest (VGC report l. 127),
the stars of `E` are an execution of `Φ`'s, clause by clause the base's `IsExecution`, and their
labels are one per shadow class over `Φ`'s bundles (`SideBundle` at `L`), singletons included: every
star labelled, two stars with one label exactly when their representatives have one trace shadow.
It is a relation, as `IsExecution` is: no representative, unifier or label value is chosen. -/
def IsSlicedExecution (R : LinkRelation) (Lcut : StableSite → Prop) (L : Location S)
    (Φ E : SlicedConstellation) : Prop :=
  SlicedSkeletonForest Φ.stars R (SideBundle L Φ) ∧
    ∃ rep : E.stars.Occurrence → LinkDiagram Φ.stars R,
      (∀ o, (rep o).CorrectSaturated) ∧
      (∀ o o', (rep o).IsoRel (rep o') → o = o') ∧
      (∀ δ : LinkDiagram Φ.stars R, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o)) ∧
      (∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
        (E.stars.starAt o).Variant ((rep o).outputStar u Lcut)) ∧
      (∀ o : E.stars.Occurrence, (E.label o.val).isSome) ∧
      ∀ o o' : E.stars.Occurrence, E.label o.val = E.label o'.val ↔
        SlicedShadowEquiv Φ.stars R (SideBundle L Φ) (rep o) (rep o')

/-- **The sliced cut union `f ⊎ K ⊎ g`** (ledger S1.sl; B21, R00's wiring of the cut of `A`, with
`A` at `w` in `f` and `A^⊥` at `w'` in `g`): the base's `cutUnion`, labels renamed apart (label
hygiene), the wiring unlabelled. Its stars are `cutUnion A w w' f.stars g.stars`. -/
def slicedCutUnion (A : Formula) (w w' : SequentVertex) (f g : SlicedConstellation) :
    SlicedConstellation :=
  (f.union
    (SlicedConstellation.unlabelled (ofPairs (LocalisedStellar.cutWirePairs A w w')))).union g

/-- **The sliced wired cut, executed** (ledger S1.sl; B21 with `Ex_sl`; GC report l. 177, "Ex_sl is
one bundle {[+p(π_kψ), −q(u_jψ)] : the chain (k, j) is correct}"): `E` is an `Ex_sl` of the sliced
cut union under ES2022's `D`, frozen at the cut sites, with the bundles that `L` infers. -/
def SlicedWiredCutExecution (L : Location S) (A : Formula) (w w' : SequentVertex)
    (f g E : SlicedConstellation) : Prop :=
  IsSlicedExecution DualD (cutSites A w w') L (slicedCutUnion A w w' f g) E

/-! ## `~ps` up to relabelling -/

/-- **Stars `k` and `k'` of `Φ` lie in one skeleton vertex** (ledger S1.sl): they are one star, or
in one bundle, a label class or an inferred split. -/
def SameVertex (L : Location S) (Φ : SlicedConstellation) (k k' : Nat) : Prop :=
  k = k' ∨ ∃ β, Φ.InBundle L k β ∧ Φ.InBundle L k' β

/-- **`Φ ~ps Ψ` up to relabelling** (ledger S1.sl; the plan's §1.3, "~ps up to relabelling"; VGC
report l. 8, GC's loose `~ps`, and repair 4, l. 324; GC report l. 7, "equal sliced presentations up
to renaming and order"): a bijection of the stars, each a variant of its image, under which two
stars lie in one skeleton vertex exactly when their images do. The labels' values, and whether a
vertex is a label class or an inferred split, are forgotten. -/
def PresentationUpToRelabelling (L : Location S) (Φ Ψ : SlicedConstellation) : Prop :=
  ∃ b : IndexBijection Φ.stars.Occurrence Ψ.stars.Occurrence,
    (∀ o, (Φ.stars.starAt o).Variant (Ψ.stars.starAt (b.forward o))) ∧
    ∀ o o', SameVertex L Φ o.val o'.val ↔ SameVertex L Ψ (b.forward o).val (b.forward o').val

/-! ## The syntax of the copy laws, with labels -/

/-- **`f ⅋ f`, sliced** (ledger S1.sl; B22's `parTwice`, labels renamed apart): two copies of `f`,
relocated by `ρ₀` and `ρ₁`; label hygiene keeps the copies' bundles apart. -/
noncomputable def slicedParTwice (ρ₀ ρ₁ : SiteRelocation) (f : SlicedConstellation) :
    SlicedConstellation :=
  (f.relocate ρ₀).union (f.relocate ρ₁)

/-- **The labelled joint refinement `⟨g₁, g₂⟩`** (ledger S1.sl; TFb's R7, TFb report l. 168, the
base's `IsJointRefinement`; GC report l. 251, "f⊗g by joint refinement"): `F`'s stars are a joint
refinement of `g₁`'s and `g₂`'s, and all of them carry one label, one bundle, whose guards may
overlap. -/
def SlicedJointRefinement (i o₁ o₂ o : StableSite) (g₁ g₂ F : SlicedConstellation) : Prop :=
  IsJointRefinement i o₁ o₂ o g₁.stars g₂.stars F.stars ∧
    ∃ lab, ∀ c : F.stars.Occurrence, F.label c.val = some lab

/-- **`F` is `f ⊗ g`, sliced** (ledger S1.sl; GC report l. 251, "× is symmetric monoidal (f⊗g by
joint refinement)"; VGC report l. 228; the base's `ProdTwice` with two arrows and `Ex_sl`): a
labelled joint refinement, from `p` to `o'`, of an `Ex_sl` of `f ∘ π₁` and one of `g ∘ π₂`, each the
sliced wired cut of the projection's output `w`, where `A` sits, against the arrow's input `w'`; `o`
is both arrows' output. `L₁` and `L₂` are the two cut unions' locations, which infer their splits.
`f × f` is `SlicedTensor … f f`. -/
def SlicedTensor (L₁ L₂ : Location S) (A : Formula) (p : StableSite) (w w' : SequentVertex)
    (o o' : StableSite) (f g F : SlicedConstellation) : Prop :=
  ∃ G₁ G₂, SlicedWiredCutExecution L₁ A w w'
      (SlicedConstellation.unlabelled (projFirstStar p (.address w))) f G₁ ∧
    SlicedWiredCutExecution L₂ A w w'
      (SlicedConstellation.unlabelled (projSecondStar p (.address w))) g G₂ ∧
    SlicedJointRefinement p o o o' G₁ G₂ F

end TranscendentalSyntax.MLL.CaseTyped.Sliced
