import Experiments.LocalisedStellar.MemberCount

/-!
# The localised stellar model: admissible arrows between negative ⅋-products (Lemma S)

**Lemma S** (`negParArrow_shape`). Let `N` and every formula of `Θ` be negative `⅋`-products,
`⅋`s of negative literals `Xᵢ^⊥` with any bracketing (`IsNegPar`), and let `Φ` be an admissible
arrow over `(N^⊥, a) :: Θ`, so an arrow from `N` to the formulas of `Θ`. Then every star of `Φ`
holds exactly one leaf of `N^⊥`; every leaf of the placement is held by exactly one star, with
exactly one ray of its sign and none of the other; and `Φ` has exactly as many stars as `N` has
leaves. So each output leaf lies in exactly one star, and that star holds exactly one input leaf.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses. The leaves of a formula `C` at an address `w` are its sites,
`formulaSites C w`, and those of a placement are `placedSites`. A star `k` of `Φ` holds a site `ℓ`
when it has a site ray at `ℓ` of the members' sign there, `HoldsSite Φ (placedSign Θ) k ℓ`.
- `negParArrow_shape`, Lemma S. Hypotheses: `hN : IsNegPar N`, `hΘN : ∀ c ∈ Θ, IsNegPar c.1` and
  `h : IsAdmissibleArrow ((N.dual, a) :: Θ) Φ`, whose arrow part (`IsArrow`) gives the apartness
  of the addresses (`PlacedApart`) and the membership (`placed`). Five conclusions, for the signs
  `placedSign ((N.dual, a) :: Θ)`:
  1. every star (`(Φ k).isSome`) holds a leaf `x` of `N^⊥` at `a`, and every leaf of `N^⊥` that
     it holds is `x`;
  2. every site `ℓ` of the placement is held by some star `k`, and by no other;
  3. at every such site, two site rays of the site's sign, at positions `(k, p)` and `(k', p')`,
     are one: `(k, p) = (k', p')`;
  4. at every such site, `Φ` has no site ray of the other sign
     (`¬ HasSiteRay Φ (!placedSign … ℓ) ℓ`);
  5. for every bound `M` of its support (`Φ.SupportBelow M`) and every bound `B` of the keys of
     the placement's sites, `starCount M Φ = leafCount N`.
- `placed_literal_star_holds_other`, the general form. Hypotheses: `hC : C.IsAtomic = true` (`C`
  is a literal, `Xᵢ` or `Xᵢ^⊥`), `hΘ : PlacedApart ((C, w) :: Θ)`, `hne : Θ ≠ []` and
  `h : placed ((C, w) :: Θ) Φ`: any member, admissible or not, and any formulas in `Θ`.
  Conclusion: a star `k` that holds the leaf of `C`
  (`hk : HoldsSite Φ (placedSign ((C, w) :: Θ)) k (.address w)`) also holds a site of `Θ`. So in
  a member of `⊢ X, A` (an arrow `X^⊥ → A`), the star of the input leaf holds a leaf of `A`.
- `placed_input_exists`. Hypotheses: `hΘN : ∀ c ∈ Θ, IsNegPar c.1`,
  `hΘ : PlacedApart ((C, a) :: Θ)` and `h : placed ((C, a) :: Θ) Φ`, with `C` any formula and `Φ`
  any member. Conclusion: every star (`hk : (Φ k).isSome`) holds a leaf of `C`.
- `placed_negPar_input_unique`. Hypotheses: `hN : IsNegPar N`,
  `hΘ : PlacedApart ((N.dual, a) :: Θ)` and `h : placed ((N.dual, a) :: Θ) Φ`, with any formulas
  in `Θ` and `Φ` any member. Conclusion: two leaves `x` and `y` of `N^⊥` (`hxN`, `hyN`) held by
  one star `k` (`hx`, `hy`) are equal.

**The parts need less.** Both statements on input leaves hold for every member, admissible or not.
Every star holds an input leaf as soon as the outputs are negative `⅋`-products, whatever the input
formula (`placed_input_exists`); no star holds two input leaves as soon as the input is one,
whatever the outputs (`placed_negPar_input_unique`). The first is stronger than the hand
statement (issuecomment-7228052142).

**The supporting results**, public, as the promotion's map keeps them:
- `IsNegPar`, one inductive, with the constructors `IsNegPar.negAtom` (`Xᵢ^⊥`) and `IsNegPar.par`
  (the `⅋` of two negative `⅋`-products). Later parts of the promotion use it as it is here.
- Its witness partitions. Those of `N` at `w` are one block holding all its leaves
  (`wit_negPar_block`); those of `N^⊥` are singletons (`wit_dual_negPar_eq`); and so are the
  members of the dual witness family of a placement of negative `⅋`-products
  (`dualWitFamily_negPar_eq`).
- Its counts. A negative `⅋`-product has no tensor (`tensorCount_negPar`), and nor has a placement
  of them (`placedTensors_negPar`); its dual has one tensor fewer than it has leaves
  (`tensorCount_dual_negPar`).
- The signs of its leaves. Every leaf of a negative `⅋`-product is negative
  (`IsNegPar.route_negative`: `isNegativeRoute A π = true` for `π ∈ A.leafRoutes`), and every leaf
  of its dual is positive (`IsNegPar.dual_route_positive`). Both were E3's, in
  `LocalisedStellar.ReusableObjects`; PR E8 of the promotion moved them here unchanged, beside
  `IsNegPar`, so that the multi-link composite (`LocalisedStellar.MultiCut`) uses them without D4's
  machinery. From #468's C2 on, the composite's lemma on the wires that uses them,
  `MultiCut.rayRef_wiring_negPar`, is `LocalisedStellar.GeneralMultiCut`'s.
- Two facts about the main library's partitions, with no constellation in them.
  `Tree.not_double`: for two partitions `P` and `Q` (`hP`, `hQ`) whose incidence multigraph is a
  tree below `N` (`ht : Tree N P Q`), two distinct sites with keys below `N` never lie in one block
  of both. `Connected.closed`: when the incidence multigraph of `P` and `Q` is connected
  (`hc : Connected P Q`), a set of sites closed under both (`hPU`, `hQU`) that holds a site of
  the domain (`hu₀`, `hd₀`) holds every site of the domain.
- Members. A site held by a star of a member is a site of the placement
  (`placed_holdsSite_mem`, for any member, with no apartness); and, at apart addresses over a
  nonempty placement with every site's key below `N`, for every member `W` of the dual witness
  family (`hW : DualWitFamily Θ W`), `W` and
  the star partition are partitions, `W` holds exactly the placement's sites, and their incidence
  multigraph is a tree below `N` (`placed_tree`, from `placed_starPartition_orth`).
- `literal_facts`: for a literal `C`, its one leaf is its address, and every witness partition of
  `C^⊥` is the one block `{w}`.

**The proof.** The star partition of a member is a tree with every member `W` of the dual witness
family (`placed_starPartition_orth`, `LocalisedStellar.SequentStarPartitions`). For the placements
here `W` has one block holding the leaves of `N^⊥`, since the witness partitions of a `⅋` of
literals fuse (`wit_negPar_block`), and singleton blocks at the other leaves, since those of a `⊗`
of literals are unions (`wit_dual_negPar_eq`). No star holds two input leaves: that would be a
double link, a cycle of the incidence multigraph (`Tree.not_double`, from the main library's
`SitePartition.forest_mono` and `SitePartition.not_forest_of_leafless`). Every star holds an input
leaf: otherwise its sites would form a set closed under both partitions (`Connected.closed`), a
component of their own. The count is `admissible_starCount` (`LocalisedStellar.MemberCount`), with
no tensor in `Θ` and `leafCount N − 1` in `N^⊥`; the coverage of every leaf and the signs are the
admissibility of each formula (`AdmissibleAt.complete`, `admissibleAt_iff_leafSign`).
`member_count` alone does not give the first point: it excludes the single star `{p₁, p₂, q}` but
not the partition `{p₁, p₂}, {q}`.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. The headlines take their members at apart addresses (`PlacedApart`), and Lemma
S has its outputs negative `⅋`-products. No most general unifiers are used: no `hMGU` appears.
The general form and the two statements on input leaves hold for every member, admissible or not.

**What is not claimed.**
- Anything about arrows whose input or outputs are not negative `⅋`-products, beyond the general
  form and the two statements on input leaves above.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification: ES2022 takes orthogonals among all constellations, with all colours.
- Anything about composites: these are facts about the members of one placement.
- A result of the sources: Lemma S is new mathematics from #58's research.

**The public surface.** The four headlines above, and the supporting results: `IsNegPar` (with
`IsNegPar.negAtom` and `IsNegPar.par`), `wit_negPar_block`, `wit_dual_negPar_eq`,
`dualWitFamily_negPar_eq`, `tensorCount_negPar`, `tensorCount_dual_negPar`,
`placedTensors_negPar`, `IsNegPar.route_negative` and `IsNegPar.dual_route_positive` (moved here by
E8), `Tree.not_double`, `Connected.closed`, `placed_holdsSite_mem`, `placed_tree` and
`literal_facts`. No declaration of the module is private.

**Axioms** (`#print axioms`) of the two moved theorems: `propext` and `Quot.sound`, as in
`LocalisedStellar.ReusableObjects`, their types and values unchanged by the move.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
The two facts about partitions are about the main library's partitions only, but all their uses
are in this module, so they stay beside it, as the promotion's map places them.

**The records** (#58). Lemma S is agent K's, by hand; agent F re-derived it from
`placed_starPartition_orth` and `admissible_starCount` (issuecomment-7225925637). Agent L2 proved
it in Lean, with the general form and the two statements on input leaves
(issuecomment-7228052142). At the literals it gives K3 its one star: every admissible arrow
`Yᵢ → Yᵢ′` is one star holding both leaves (`literal_arrow_one_star`, issuecomment-7228641003),
which K3 on the literals uses for fullness (issuecomment-7229628964); those results come in later
parts of the promotion. That record says that (M2) forces a one-star arrow; in the Lean
statements the one star comes from Lemma S, through `literal_arrow_one_star`, and (M2) then gives
its two rays, as agent PP's package corrects it. Review 32 (issuecomment-7235747978) decided to
promote the R00 results; agent PP's package (issuecomment-7236523004), review 33
(issuecomment-7236752909) and PP's addendum (issuecomment-7237456343) set their names and
contracts.

**Changes from the research proofs.** 16 of the 17 declarations of the probe
`Probe/R00LemmaS.lean` of branch `research/c3-r00-products` at 408998d (blob 6da5dd9, unchanged
since its one commit, 7d0e1e0), with their statements and proofs unchanged but for the names: the
probe's namespace `MLL.LocalisedStellar.ProbeR00` is the model's, `MLL.LocalisedStellar`, and
`lemmaS` is `negParArrow_shape`. The 17th, `holdsSite_isSome` (a star that holds a site is a
star), restated the model's `holds_isSome`, with the same binders; a comparison of type hashes
with the main branch found it. It is not ported: `holds_isSome` moves unchanged from
`LocalisedStellar.ErasedSeparation` to `LocalisedStellar.StarPartitions`, which defines
`HoldsSite`, and the later parts of the promotion use it there. In the docstrings, the two
citations of the agents' own reports (K's §4.1 and F's §1) are shortened to the agents, whose #58
records are above, and `placedTensors_negPar` gains one. The module header is new.
`IsNegPar.route_negative` and `IsNegPar.dual_route_positive` come from E3's probe
`Probe/ReusableObjects.lean` of the same branch, by way of `LocalisedStellar.ReusableObjects`, with
their names, statements and proofs unchanged; their docstrings record the move.

**Imports.** The module imports `LocalisedStellar.MemberCount`, as the probe did. It owns the
counts that the proof uses (`admissible_starCount`, `starCount`, `leafCount`, `tensorCount`,
`placedTensors`), at most one ray per site (`placed_atMostOneRayPerSite`) and the coverage of a
leaf as the star partition (`leafCoverage_iff_starPartition`). Every other module that owns a
declaration the proofs use is in its import closure, so the build needs no other import: in the
model, `StarPartitions`, `SequentStarPartitions`, `Admissibility`, `ExternalCoverage` (also
`isNegativeRoute` and `isNegativeRoute_dual`, for the two moved theorems, so the move adds no
import), `CutArrows`, `FrozenWires`, `Placements`, `Interpretation` and `Core`; in the main
library, the partitions of `PartitionOrthogonality`, `PartitionTreeCount`, `CellNetPartitions` and
`DerivationPartitions`, and the placements, sites, signs, formulas and terms below them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Wit DualWitFamily union single
  fuse wit_basic forest_mono not_forest_of_leafless dualWitFamily_basic exists_dualWitFamily
  placed_keys_bounded formulaSites_nonempty)

/-! ## Negative ⅋-products and their witness partitions -/

section NegPar

/-- **A negative `⅋`-product**: a `⅋` of negative literals `Xᵢ^⊥`, with any bracketing. -/
inductive IsNegPar : Formula → Prop
  | negAtom (i : Nat) : IsNegPar (.negAtom i)
  | par {A B : Formula} : IsNegPar A → IsNegPar B → IsNegPar (.par A B)

/-- **The witness partitions of a negative `⅋`-product are one block**: at a `⅋` the two blocks
fuse. -/
theorem wit_negPar_block : ∀ {N : Formula}, IsNegPar N → ∀ {w : SequentVertex} {W : Part},
    Wit N w W → ∀ {x y : StableSite}, formulaSites N w x → formulaSites N w y → W x y
  | _, .negAtom _, w, W, hW, x, y, hx, hy => by
      have hW' : W = single (.address w) := hW
      subst hW'
      exact ⟨hx, hy⟩
  | _, .par hA hB, w, _, ⟨W₁, W₂, x₀, y₀, h₁, h₂, hx₀, hy₀, e⟩, x, y, hx, hy => by
      subst e
      have b₁ := (wit_basic h₁).2.1 x₀ hx₀
      have b₂ := (wit_basic h₂).2.1 y₀ hy₀
      obtain hx | hx := hx <;> obtain hy | hy := hy
      · exact .inl (wit_negPar_block hA h₁ hx hy)
      · exact .inr (.inr (.inl ⟨wit_negPar_block hA h₁ hx b₁, wit_negPar_block hB h₂ hy b₂⟩))
      · exact .inr (.inr (.inr ⟨wit_negPar_block hB h₂ hx b₂, wit_negPar_block hA h₁ hy b₁⟩))
      · exact .inr (.inl (wit_negPar_block hB h₂ hx hy))

/-- **The witness partitions of the dual of a negative `⅋`-product are singletons**: the dual is a
`⊗` of atoms, and at a `⊗` the partitions are united. -/
theorem wit_dual_negPar_eq : ∀ {N : Formula}, IsNegPar N → ∀ {w : SequentVertex} {W : Part},
    Wit N.dual w W → ∀ {x y : StableSite}, W x y → x = y
  | _, .negAtom _, w, W, hW, _, _, hxy => by
      have hW' : W = single (.address w) := hW
      subst hW'
      exact hxy.1.trans hxy.2.symm
  | _, .par hA hB, _, _, ⟨_, _, h₁, h₂, e⟩, _, _, hxy => by
      subst e
      exact hxy.elim (wit_dual_negPar_eq hA h₁) (wit_dual_negPar_eq hB h₂)

/-- **The dual witness family of a placement of negative `⅋`-products has singleton blocks.** -/
theorem dualWitFamily_negPar_eq : ∀ {Θ : Placement}, (∀ c ∈ Θ, IsNegPar c.1) → ∀ {W : Part},
    DualWitFamily Θ W → ∀ {x y : StableSite}, W x y → x = y
  | [], _, W, hW, _, _, hxy => by
      have hW' : W = SitePartition.empty := hW
      subst hW'
      exact hxy.elim
  | (_, _) :: _, hΘ, _, ⟨_, _, h₁, h₂, e⟩, _, _, hxy => by
      subst e
      exact hxy.elim (wit_dual_negPar_eq (hΘ _ List.mem_cons_self) h₁)
        (dualWitFamily_negPar_eq (fun c hc => hΘ c (List.mem_cons_of_mem _ hc)) h₂)

/-- **A negative `⅋`-product has no tensor.** -/
theorem tensorCount_negPar : ∀ {N : Formula}, IsNegPar N → tensorCount N = 0
  | _, .negAtom _ => rfl
  | _, .par hA hB => by
      simp only [tensorCount, tensorCount_negPar hA, tensorCount_negPar hB]

/-- **The tensors of its dual are one fewer than its leaves.** -/
theorem tensorCount_dual_negPar : ∀ {N : Formula}, IsNegPar N →
    tensorCount N.dual + 1 = leafCount N
  | _, .negAtom _ => rfl
  | _, .par hA hB => by
      have eA := tensorCount_dual_negPar hA
      have eB := tensorCount_dual_negPar hB
      simp only [Formula.dual, tensorCount, leafCount]
      omega

/-- **A placement of negative `⅋`-products has no tensor.** -/
theorem placedTensors_negPar : ∀ {Θ : Placement}, (∀ c ∈ Θ, IsNegPar c.1) → placedTensors Θ = 0
  | [], _ => rfl
  | (C, w) :: Θ, hΘ => by
      have e₁ : tensorCount C = 0 := tensorCount_negPar (hΘ (C, w) List.mem_cons_self)
      have e₂ := placedTensors_negPar (Θ := Θ) fun c hc => hΘ c (List.mem_cons_of_mem _ hc)
      simp only [placedTensors, List.map_cons, List.sum_cons] at e₂ ⊢
      omega

/-- **Every leaf of a `⅋` of negative literals is negative.** Moved here unchanged, with
`IsNegPar.dual_route_positive`, from `LocalisedStellar.ReusableObjects` by PR E8 of the R00
promotion, beside `IsNegPar`. -/
theorem IsNegPar.route_negative : ∀ {A : Formula}, IsNegPar A → ∀ {π : List Branch},
    π ∈ A.leafRoutes → LocalisedStellar.isNegativeRoute A π = true
  | _, .negAtom _, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      rfl
  | _, .par hB hC, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
      · exact hB.route_negative hπ'
      · exact hC.route_negative hπ'

/-- **Every leaf of its dual is positive.** Moved here unchanged, with `IsNegPar.route_negative`,
from `LocalisedStellar.ReusableObjects` by PR E8 of the R00 promotion. -/
theorem IsNegPar.dual_route_positive {A : Formula} (hA : IsNegPar A) {π : List Branch}
    (h : π ∈ A.leafRoutes) : LocalisedStellar.isNegativeRoute A.dual π = false := by
  rw [isNegativeRoute_dual A h, hA.route_negative h]
  rfl

end NegPar

/-! ## Two facts on trees of partitions -/

section Trees

variable {N : Nat} {P Q : Part}

/-- **No double link**: in a tree of two partitions, two distinct sites never lie in one block of
both. The two blocks and the two sites would close a cycle (`not_forest_of_leafless`, on the
partitions cut down to the two sites, `forest_mono`). -/
theorem Tree.not_double (hP : IsPart P) (hQ : IsPart Q) (ht : Tree N P Q) {x y : StableSite}
    (hx : x.key < N) (hy : y.key < N) (hxy : x ≠ y) (hp : P x y) (hq : Q x y) : False := by
  let R : Part := fun u v => (u = x ∨ u = y) ∧ (v = x ∨ v = y)
  have hR : IsPart R := ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, _⟩ ⟨_, c⟩ => ⟨a, c⟩⟩
  have sP : ∀ u v, R u v → P u v := by
    rintro u v ⟨rfl | rfl, rfl | rfl⟩
    · exact hP.left hp
    · exact hp
    · exact hP.symm hp
    · exact hP.right hp
  have sQ : ∀ u v, R u v → Q u v := by
    rintro u v ⟨rfl | rfl, rfl | rfl⟩
    · exact hQ.left hq
    · exact hq
    · exact hQ.symm hq
    · exact hQ.right hq
  have hdom : ∀ u, Dom R R u → u = x ∨ u = y := fun u hu => hu.elim (·.1) (·.1)
  refine not_forest_of_leafless hR hR (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => ?_) (x₀ := x) (.inl ⟨.inl rfl, .inl rfl⟩) (forest_mono hP hQ sP sQ ht.forest)
  · rcases hdom u hu with rfl | rfl
    · exact hx
    · exact hy
  · rcases hdom u hu with rfl | rfl
    · exact ⟨⟨.inl rfl, .inl rfl⟩, ⟨.inl rfl, .inl rfl⟩⟩
    · exact ⟨⟨.inr rfl, .inr rfl⟩, ⟨.inr rfl, .inr rfl⟩⟩
  · rcases hu.1 with rfl | rfl
    · exact ⟨y, ⟨.inl rfl, .inr rfl⟩, fun e => hxy e.symm⟩
    · exact ⟨x, ⟨.inr rfl, .inl rfl⟩, hxy⟩
  · rcases hu.1 with rfl | rfl
    · exact ⟨y, ⟨.inl rfl, .inr rfl⟩, fun e => hxy e.symm⟩
    · exact ⟨x, ⟨.inr rfl, .inl rfl⟩, hxy⟩

/-- **A set of sites closed under both partitions holds the whole domain once it meets it**, when
the incidence multigraph is connected: it is a union of components. -/
theorem Connected.closed (hc : Connected P Q) {U : StableSite → Prop}
    (hPU : ∀ u v, U u → P u v → U v) (hQU : ∀ u v, U u → Q u v → U v) {u₀ : StableSite}
    (hu₀ : U u₀) (hd₀ : Dom P Q u₀) {x : StableSite} (hx : Dom P Q x) : U x := by
  have key : ∀ a b, BlockPath P Q a b → U a → U b := by
    intro a b h
    induction h with
    | left h => exact fun ha => hPU _ _ ha h
    | right h => exact fun ha => hQU _ _ ha h
    | trans _ _ ih₁ ih₂ => exact fun ha => ih₂ (ih₁ ha)
  exact key _ _ (hc u₀ x hd₀ hx) hu₀

end Trees

/-! ## The tree of a member -/

section Members

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **A site held by a star of a member is a site of the placement.** -/
theorem placed_holdsSite_mem (h : placed Θ Φ) {k : Nat} {ℓ : StableSite}
    (hk : HoldsSite Φ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  (h.1.2 : Located (placedSites Θ) Φ).mem_of_starPartition (starPartition_self hk)

/-- **The facts of the tree of a member with a member `W` of the dual witness family**: both are
partitions, `W` is a partition of the placement's sites, and the incidence multigraph is a tree. -/
theorem placed_tree (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : placed Θ Φ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part} (hW : DualWitFamily Θ W) :
    IsPart W ∧ (∀ ℓ, W ℓ ℓ ↔ placedSites Θ ℓ) ∧ IsPart (starPartition Φ (placedSign Θ)) ∧
      Tree N W (starPartition Φ (placedSign Θ)) := by
  obtain ⟨pW, dW, cW⟩ := dualWitFamily_basic hΘ hW
  exact ⟨pW, fun ℓ => ⟨dW ℓ, cW ℓ⟩, isPart_starPartition (placed_atMostOneRayPerSite hΘ h),
    placed_starPartition_orth hΘ hne hN h W hW⟩

end Members

/-! ## The general form: the star of a literal's leaf holds another site -/

section General

variable {C : Formula} {w : SequentVertex} {Θ : Placement} {Φ : RawConstellation signature}

/-- **The leaf of a literal**, and the witness partitions of its dual: one block, `{w}`. -/
theorem literal_facts (hC : C.IsAtomic = true) :
    (∀ ℓ, formulaSites C w ℓ ↔ ℓ = .address w) ∧
      ∀ {W : Part}, Wit C.dual w W → W = single (.address w) := by
  cases C with
  | atom i => exact ⟨fun _ => Iff.rfl, fun h => h⟩
  | negAtom i => exact ⟨fun _ => Iff.rfl, fun h => h⟩
  | tensor a b => cases hC
  | par a b => cases hC

/-- **Lemma S, general form** (agent F's). In a member of `(C, w), Θ`, with `C` a literal and `Θ`
not empty, at apart addresses, every star that holds the leaf of `C` also holds a site of `Θ`.
Otherwise `{w}` would be a component of its own of the tree of the star partition with the dual
witness family. -/
theorem placed_literal_star_holds_other (hC : C.IsAtomic = true) (hΘ : PlacedApart ((C, w) :: Θ))
    (hne : Θ ≠ []) (h : placed ((C, w) :: Θ) Φ) {k : Nat}
    (hk : HoldsSite Φ (placedSign ((C, w) :: Θ)) k (.address w)) :
    ∃ ℓ, placedSites Θ ℓ ∧ HoldsSite Φ (placedSign ((C, w) :: Θ)) k ℓ := by
  obtain ⟨hsites, hwit⟩ := literal_facts (w := w) hC
  obtain ⟨N, hN⟩ := placed_keys_bounded ((C, w) :: Θ)
  obtain ⟨W, hW⟩ := exists_dualWitFamily ((C, w) :: Θ)
  obtain ⟨pW, dW, pP, ht⟩ := placed_tree hΘ (List.cons_ne_nil _ _) h hN hW
  have hu := placed_atMostOneRayPerSite hΘ h
  have hapart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
    fun ℓ h₁ h₂ => formulaSites_apart_placed hΘ.head ℓ h₁ h₂
  have hw : formulaSites C w (.address w) := (hsites _).mpr rfl
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ ℓ, placedSites Θ ℓ → ¬ HoldsSite Φ (placedSign ((C, w) :: Θ)) k ℓ :=
    fun ℓ h₁ h₂ => hno ⟨ℓ, h₁, h₂⟩
  obtain ⟨W₁, W₂, h₁, h₂, rfl⟩ := hW
  have e₁ := hwit h₁
  subst e₁
  have hd₂ : ∀ ℓ, W₂ ℓ ℓ → placedSites Θ ℓ := (dualWitFamily_basic hΘ.tail h₂).2.1
  have hW₂ : IsPart W₂ := (dualWitFamily_basic hΘ.tail h₂).1
  -- `{w}` is closed under both partitions
  have hUW : ∀ u v, u = .address w → union (single (.address w)) W₂ u v → v = .address w := by
    rintro u v rfl (hv | hv)
    · exact hv.2
    · exact (hapart _ hw (hd₂ _ (hW₂.left hv))).elim
  have hUP : ∀ u v, u = .address w → starPartition Φ (placedSign ((C, w) :: Θ)) u v →
      v = .address w := by
    rintro u v rfl ⟨k', h₁', h₂'⟩
    obtain rfl := hu.star_eq hk h₁'
    rcases placed_holdsSite_mem h h₂' with ⟨c, hc, hcv⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (hsites _).mp hcv
    · exact (hno' v ⟨c, hc, hcv⟩ h₂').elim
  obtain ⟨ℓ, hℓ⟩ := exists_placedSites_of_ne_nil hne
  have hℓ' : placedSites ((C, w) :: Θ) ℓ := by
    obtain ⟨c, hc, hcℓ⟩ := hℓ
    exact ⟨c, List.mem_cons_of_mem _ hc, hcℓ⟩
  have hdℓ : Dom (union (single (.address w)) W₂)
      (starPartition Φ (placedSign ((C, w) :: Θ))) ℓ :=
    .inl ((dW ℓ).mpr hℓ')
  have e := Connected.closed ht.connected hUW hUP (u₀ := .address w) rfl
    (.inr (starPartition_self hk)) hdℓ
  exact hapart _ hw (e ▸ hℓ)

end General

/-! ## Lemma S between negative ⅋-products -/

section Shape

variable {N : Formula} {a : SequentVertex} {Θ : Placement} {Φ : RawConstellation signature}

/-- **No star holds two input leaves**: in a member of `(N^⊥, a), Θ`, with `N` a negative
`⅋`-product, the leaves of `N^⊥` lie in one block of every dual witness partition, so two of them
in one star would be a double link. -/
theorem placed_negPar_input_unique (hN : IsNegPar N) (hΘ : PlacedApart ((N.dual, a) :: Θ))
    (h : placed ((N.dual, a) :: Θ) Φ) {k : Nat} {x y : StableSite}
    (hx : HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k x)
    (hy : HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k y)
    (hxN : formulaSites N.dual a x) (hyN : formulaSites N.dual a y) : x = y := by
  obtain ⟨M, hM⟩ := placed_keys_bounded ((N.dual, a) :: Θ)
  obtain ⟨W, hW⟩ := exists_dualWitFamily ((N.dual, a) :: Θ)
  obtain ⟨pW, dW, pP, ht⟩ := placed_tree hΘ (List.cons_ne_nil _ _) h hM hW
  refine Classical.byContradiction fun hxy => ?_
  obtain ⟨W₁, W₂, h₁, h₂, e⟩ := hW
  rw [Formula.dual_dual] at h₁
  rw [SitePartition.sites_dual] at hxN hyN
  have hWxy : W x y := e ▸ .inl (wit_negPar_block hN h₁ hxN hyN)
  have hmem : ∀ ℓ, formulaSites N a ℓ → placedSites ((N.dual, a) :: Θ) ℓ := fun ℓ hℓ =>
    ⟨_, List.mem_cons_self, by rw [SitePartition.sites_dual]; exact hℓ⟩
  exact Tree.not_double pW pP ht (hM _ (hmem _ hxN)) (hM _ (hmem _ hyN)) hxy hWxy ⟨k, hx, hy⟩

/-- **Every star holds a leaf of the first formula**: in a member of `(C, a), Θ`, with every formula
of `Θ` a negative `⅋`-product and `C` any formula, a star with no leaf of `C` would hold only
singleton blocks of the dual witness partition, and its sites would be a component of their own.
So in a member from any formula to negative `⅋`-products every star holds an input leaf; nothing
is asked of `C`. -/
theorem placed_input_exists {C : Formula} (hΘN : ∀ c ∈ Θ, IsNegPar c.1)
    (hΘ : PlacedApart ((C, a) :: Θ)) (h : placed ((C, a) :: Θ) Φ) {k : Nat}
    (hk : (Φ k).isSome) :
    ∃ x, formulaSites C a x ∧ HoldsSite Φ (placedSign ((C, a) :: Θ)) k x := by
  obtain ⟨M, hM⟩ := placed_keys_bounded ((C, a) :: Θ)
  obtain ⟨W, hW⟩ := exists_dualWitFamily ((C, a) :: Θ)
  obtain ⟨pW, dW, pP, ht⟩ := placed_tree hΘ (List.cons_ne_nil _ _) h hM hW
  have hu := placed_atMostOneRayPerSite hΘ h
  obtain ⟨ℓ₀, hℓ₀⟩ := placed_holdsSite hΘ (List.cons_ne_nil _ _) h hk
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ x, formulaSites C a x →
      ¬ HoldsSite Φ (placedSign ((C, a) :: Θ)) k x := fun x h₁ h₂ => hno ⟨x, h₁, h₂⟩
  obtain ⟨W₁, W₂, h₁, h₂, rfl⟩ := hW
  have hd₁ : ∀ ℓ, W₁ ℓ ℓ → formulaSites C.dual a ℓ := (wit_basic h₁).2.1
  have hW₁ : IsPart W₁ := (wit_basic h₁).1
  let U : StableSite → Prop := HoldsSite Φ (placedSign ((C, a) :: Θ)) k
  have hUW : ∀ u v, U u → union W₁ W₂ u v → U v := by
    rintro u v hu' (hv | hv)
    · have := hd₁ _ (hW₁.left hv)
      rw [SitePartition.sites_dual C] at this
      exact (hno' u this hu').elim
    · rw [← dualWitFamily_negPar_eq hΘN h₂ hv]
      exact hu'
  have hUP : ∀ u v, U u → starPartition Φ (placedSign ((C, a) :: Θ)) u v → U v := by
    rintro u v hu' ⟨k', h₁', h₂'⟩
    obtain rfl := hu.star_eq hu' h₁'
    exact h₂'
  obtain ⟨p, hp⟩ := formulaSites_nonempty C a
  have hdp : Dom (union W₁ W₂) (starPartition Φ (placedSign ((C, a) :: Θ))) p :=
    .inl ((dW p).mpr ⟨_, List.mem_cons_self, hp⟩)
  exact hno' p hp (Connected.closed ht.connected hUW hUP hℓ₀ (.inr (starPartition_self hℓ₀)) hdp)

/-- **Lemma S**, agent K's. Let `N` and every formula of `Θ` be negative `⅋`-products, and `Φ` an
admissible arrow over `(N^⊥, a), Θ`, so an arrow from `N` to the formulas of `Θ`. Then:
1. every star of `Φ` holds exactly one leaf of `N^⊥`;
2. every leaf of the placement is held by exactly one star;
3. at every leaf `Φ` has exactly one ray of the leaf's sign, and none of the other sign;
4. `Φ` has exactly as many stars as `N` has leaves.

So each output leaf `q` lies in exactly one star, and that star holds exactly one input leaf,
`φ(q)`; and every other ray is plain (`Located`). -/
theorem negParArrow_shape (hN : IsNegPar N) (hΘN : ∀ c ∈ Θ, IsNegPar c.1)
    (h : IsAdmissibleArrow ((N.dual, a) :: Θ) Φ) :
    (∀ k, (Φ k).isSome → ∃ x, formulaSites N.dual a x ∧
        HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k x ∧
        ∀ y, formulaSites N.dual a y → HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k y →
          y = x) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ →
        ∃ k, HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k ℓ ∧
          ∀ k', HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k' ℓ → k' = k) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ∀ {k p k' p' : Nat} {t t' : Term signature},
        Φ.rayRef k p = some (siteRay (placedSign ((N.dual, a) :: Θ) ℓ) ℓ t) →
        Φ.rayRef k' p' = some (siteRay (placedSign ((N.dual, a) :: Θ) ℓ) ℓ t') →
          (k, p) = (k', p')) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ →
        ¬ HasSiteRay Φ (!placedSign ((N.dual, a) :: Θ) ℓ) ℓ) ∧
      (∀ {M B : Nat}, Φ.SupportBelow M →
        (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ℓ.key < B) → starCount M Φ = leafCount N) := by
  have hΘ := h.arrow.apart
  have hm := h.arrow.mem
  have hu := placed_atMostOneRayPerSite hΘ hm
  refine ⟨fun k hk => ?_, fun ℓ hℓ => ?_, fun ℓ _ => hu.eq, fun ℓ hℓ => ?_,
    fun hM hB => ?_⟩
  · obtain ⟨x, hx, hkx⟩ := placed_input_exists hΘN hΘ hm hk
    exact ⟨x, hx, hkx, fun y hy hky => placed_negPar_input_unique hN hΘ hm hky hkx hy hx⟩
  · obtain ⟨c, hc, hcℓ⟩ := hℓ
    have hsign := placedSign_eq_leafSign hΘ hc hcℓ
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hcℓ
    obtain ⟨-, k, ⟨p, t, hk⟩, -⟩ :=
      leafCoverage_iff_starPartition.mp ((h.admissible c hc).complete π hπ)
    have hk' : HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k (.address (c.2.1, c.2.2 ++ π)) :=
      ⟨p, t, by rw [hsign]; exact hk⟩
    exact ⟨k, hk', fun k' hk'' => hu.star_eq hk'' hk'⟩
  · obtain ⟨c, hc, hcℓ⟩ := hℓ
    have hsign := placedSign_eq_leafSign hΘ hc hcℓ
    rw [hsign]
    intro hs
    have := ((admissibleAt_iff_leafSign.mp (h.admissible c hc)) ℓ hcℓ _).mp hs
    cases e : leafSign c.1 c.2 ℓ <;> simp [e] at this
  · have hc := admissible_starCount hΘ (List.cons_ne_nil _ _) h hM hB
    have e₁ := tensorCount_dual_negPar hN
    have e₂ := placedTensors_negPar hΘN
    simp only [placedTensors, List.map_cons, List.sum_cons] at hc e₂
    omega

end Shape

end TranscendentalSyntax.MLL.LocalisedStellar
