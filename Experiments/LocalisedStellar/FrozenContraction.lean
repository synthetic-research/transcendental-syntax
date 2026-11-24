import Experiments.LocalisedStellar.ConnectivityLifting
import Experiments.LocalisedStellar.ForestExecution
import Experiments.LocalisedStellar.Freezing

/-!
# The localised stellar model: members and tests across a frozen contraction

Executing a constellation for the colours of some sites, and freezing what is left at these sites,
gives members of a behaviour at the other sites, and brings orthogonality to its tests back, in the
localised stellar model ((V0) in #58, C3). The statements are about any behaviour: they are the step
that the block decomposition (`LocalisedStellar.BlockDecomposition`) and the frozen cuts
(`LocalisedStellar.CutTrees`, `LocalisedStellar.FrozenCut`, `LocalisedStellar.TwoCutTrees`) share.
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.** Let `R` be located at `L₁ ∪ L₂`, with `L₁` and `L₂` apart. Its *frozen
contraction* is `freeze L₁ (contracted hMGU R (siteColours L₁))`.
- *One-class trees.* If `R ⊎ u` is a one-class tree, `R` is a solvable forest for the colours of any
  `L₁` (`solvableForest_of_oneClassTree`). If moreover `u` is located at `L₂`, the union of the
  frozen contraction and `u` is a one-class tree with finitely many classes
  (`frozen_oneClassTree`), so the two are orthogonal at `L₂` (`frozen_orthogonal`), and the frozen
  contraction lies in `𝒰ᵒ_{L₂}` (`frozen_universe`).
- *Preservation* (`frozen_mem`): if every `R ⊎ u`, `u` in `T`, is a one-class tree, then the frozen
  contraction is a member of `P`, for a `P` that contains every constellation of `𝒰ᵒ_{L₂}`
  orthogonal at `L₂` to all of `T`, and `T` inhabited and located at `L₂`.
  ```lean
  theorem frozen_mem (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
      {P T : PreBehaviour signature} (hT : ∀ u, T u → Located L₂ u)
      (hP : ∀ Ψ', Universe L₂ Ψ' → (∀ u, T u → Orthogonal L₂ u Ψ') → P Ψ')
      (hpres : ∀ u, T u → OneClassTree (R.disjointUnion u)) (hne : ∃ u, T u) :
      P (freeze L₁ (contracted hMGU R (siteColours L₁)))
  ```
- *Reflection* (`orthogonal_of_frozen`): if the frozen contraction is a member of `P`, then `R` is
  orthogonal at `L₁ ∪ L₂` to every test `u` of `P` at `L₂` with `R ⊎ u` acyclic, provided that `R`
  is a solvable forest for the colours of `L₁`, and that the members and tests of `P` make acyclic
  and connected unions.
  ```lean
  theorem orthogonal_of_frozen (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R) {N : Nat}
      (H : SolvableForest R (siteColours L₁) N) {P : PreBehaviour signature}
      (hfrozen : P (freeze L₁ (contracted hMGU R (siteColours L₁))))
      (htree : ∀ Ψ', P Ψ' → ∀ u, neg L₂ P u →
        DependencyAcyclic (Ψ'.disjointUnion u) selectStable ∧
          ∀ o o' : (Ψ'.disjointUnion u).Occurrence,
            (Ψ'.disjointUnion u).LinkReach selectStable o.val o'.val)
      (hu : neg L₂ P u) (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable) :
      Orthogonal (sitesUnion L₁ L₂) R u
  ```
  On one-class trees (`oneClassTree_of_frozen`): if `R` is a solvable forest for the colours of
  `L₁`, `u` is located at `L₂`, `R ⊎ u` is acyclic, and the union of `u` with the frozen contraction
  is a one-class tree, so is `R ⊎ u`.

**The proof** (#58 issuecomment-7127004433, the final assembly).
- *Preservation.* `preservation_contracted` keeps the tree, and `freeze_contracted_transfer` moves
  it to the frozen contraction. The linear base of the frozen contraction is the left side of that
  of its union with one `u`.
- *Reflection.* The test is orthogonal to the frozen contraction, so their union has at most one
  partner per ray and one class; it is connected by the hypothesis on members and tests.
  `freeze_contracted_transfer` moves the three back to the contraction, and `reflection_contracted`
  to `R ⊎ u`. On one-class trees, connectivity lifts too (`connected_of_frozen`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, counted, and the
  dependency graph, its acyclicity and its reach.
- Item 2 [H4]: located rays and their links.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Item 6 [H1]: relative negation, in `orthogonal_of_frozen` only.
Most general unifiers (`hMGU`, as in the library's execution) are used wherever the contraction is
mentioned, so not in `solvableForest_of_oneClassTree`.

**Changes from the research proofs.** The statements are those of the probe, under the same names.
Its one-class trees are in `LocalisedStellar.OneClassTrees`, and its `located_disjointUnion` is
`Located.disjointUnion_same`. `oneClassTree_of_frozen` is new: the step that the probes make for the
tree of a cut and for that of two.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. That the unions are one-class trees, or
acyclic, is assumed; it is to be proved for each behaviour.

**Not here.** The behaviours to which this is applied: the interpretations of sequents, in
`LocalisedStellar.BlockDecomposition`, and their cuts, in `LocalisedStellar.FrozenCut` and
`LocalisedStellar.TwoCuts`. Statements of the research probe `Probe/AssocCore.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Preservation: the frozen contraction is a member -/

section Preservation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature}

/-- **A one-class tree `R ⊎ u` makes `R` a solvable forest** for the colours of any `L₁`. -/
theorem solvableForest_of_oneClassTree (h : OneClassTree (R.disjointUnion u)) :
    ∃ N, SolvableForest R (siteColours L₁) N := by
  obtain ⟨N, hN⟩ := h.supportBelow
  obtain ⟨κ, hκ⟩ := h.solvable
  exact ⟨N, solvableForest_of_tree hN h.partner h.acyclic hκ⟩

/-- **One-class trees are preserved, frozen**: if `R ⊎ u` is a one-class tree, so is the union of
`u` with the contraction of `R` for `L₁` frozen at `L₁`. The union has finitely many classes too,
and the frozen contraction is located at `L₂`. -/
theorem frozen_oneClassTree (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
    (hu : Located L₂ u) (h : OneClassTree (R.disjointUnion u)) :
    OneClassTree ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u) ∧
      ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).FiniteClasses
        selectStable ∧
      Located L₂ (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := preservation_contracted hMGU hR hu (noSelectedRay_of_apart hap hu)
    h.partner h.acyclic h.connected h.single
  obtain ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, hloc⟩ := freeze_contracted_transfer hMGU hap hR hu
  exact ⟨⟨i₁.mpr g₁, i₄.mpr g₂, i₅.mpr g₃, i₃.mpr g₅⟩, i₂.mpr g₄, hloc⟩

/-- **Preservation, as orthogonality**: if `R ⊎ u` is a one-class tree, `u` and the frozen
contraction are orthogonal at `L₂`. -/
theorem frozen_orthogonal (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
    (hu : Located L₂ u) (h : OneClassTree (R.disjointUnion u)) :
    Orthogonal L₂ u (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨ht, hfin, hloc⟩ := frozen_oneClassTree hMGU hap hR hu h
  exact Orthogonal.symm
    ⟨⟨⟨ht.supportBelow, ht.partner, hfin⟩, Located.disjointUnion_same hloc hu⟩, ht.single⟩

/-- **The frozen contraction lies in `𝒰ᵒ_{L₂}`**, from one one-class tree `R ⊎ u`: its support, at
most one partner and finitely many classes come from those of its union with `u`, restricted to the
left. -/
theorem frozen_universe (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
    (hu : Located L₂ u) (h : OneClassTree (R.disjointUnion u)) :
    Universe L₂ (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨ht, -, hloc⟩ := frozen_oneClassTree hMGU hap hR hu h
  obtain ⟨N, hN⟩ := ht.supportBelow
  obtain ⟨κ, hκ⟩ := ht.solvable
  have hp : ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).AtMostOnePartner
      selectStable := ht.partner
  have hone : (freeze L₁ (contracted hMGU R (siteColours L₁))).AtMostOnePartner selectStable :=
    (RawConstellation.RayEmbedding.inl _ u).atMostOnePartner hp
  have hac := DependencyAcyclic.left_of_disjointUnion ht.acyclic
  have hκ' : (freeze L₁ (contracted hMGU R (siteColours L₁))).LinksSolvedBySubstitutions
      selectStable (fun i => κ (2 * i)) := fun s s' hd =>
    hκ (s.relabel (RawConstellation.disjointUnion_even _ u _))
      (s'.relabel (RawConstellation.disjointUnion_even _ u _)) hd
  have hN' := supportBelow_left hN
  exact ⟨⟨⟨N, hN'⟩, hone, hone.finiteClasses_of_linksSolvedBySubstitutions hN' hκ' hac⟩, hloc⟩

/-- **Preservation: the frozen contraction is a member of `P`**, for a pre-behaviour `P` that
contains every constellation of `𝒰ᵒ_{L₂}` orthogonal at `L₂` to all of `T`, where `T` is inhabited,
its constellations are located at `L₂`, and `R ⊎ u` is a one-class tree for each `u` in `T`. -/
theorem frozen_mem (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
    {P T : PreBehaviour signature} (hT : ∀ u, T u → Located L₂ u)
    (hP : ∀ Ψ', Universe L₂ Ψ' → (∀ u, T u → Orthogonal L₂ u Ψ') → P Ψ')
    (hpres : ∀ u, T u → OneClassTree (R.disjointUnion u)) (hne : ∃ u, T u) :
    P (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨u₀, hu₀⟩ := hne
  exact hP _ (frozen_universe hMGU hap hR (hT u₀ hu₀) (hpres u₀ hu₀))
    (fun u hu => frozen_orthogonal hMGU hap hR (hT u hu) (hpres u hu))

end Preservation

/-! ## Reflection: the tests of a frozen member -/

section Reflection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature}

/-- **Reflection: the tests of a frozen member are orthogonal to the constellation.** Let `R` be a
solvable forest for the colours of `L₁` whose contraction, frozen at `L₁`, is a member of `P`, and
let the union of a member of `P` and a test of `P` at `L₂` always be acyclic with every star
reaching every star. Then `R` is orthogonal at `L₁ ∪ L₂` to every test `u` of `P` at `L₂` for which
`R ⊎ u` is acyclic. -/
theorem orthogonal_of_frozen (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R) {N : Nat}
    (H : SolvableForest R (siteColours L₁) N) {P : PreBehaviour signature}
    (hfrozen : P (freeze L₁ (contracted hMGU R (siteColours L₁))))
    (htree : ∀ Ψ', P Ψ' → ∀ u, neg L₂ P u →
      DependencyAcyclic (Ψ'.disjointUnion u) selectStable ∧
        ∀ o o' : (Ψ'.disjointUnion u).Occurrence,
          (Ψ'.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hu : neg L₂ P u) (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable) :
    Orthogonal (sitesUnion L₁ L₂) R u := by
  have hO := hu.2 _ hfrozen
  obtain ⟨-, hconn⟩ := htree _ hfrozen u hu
  obtain ⟨⟨i₁, -, i₃, -, i₅⟩, -⟩ := freeze_contracted_transfer hMGU hap hR hu.1.2
  obtain ⟨hone, hfin, hsc, -⟩ := reflection_contracted hMGU hR hu.1.2
    (noSelectedRay_of_apart hap hu.1.2) H hacyc (i₁.mp hO.1.1.2.1) (i₅.mp hconn) (i₃.mp hO.2)
  obtain ⟨Nu, hNu⟩ := hu.1.1.1
  exact ⟨⟨⟨⟨_, RawConstellation.SupportBelow.disjointUnion H.support hNu⟩, hone, hfin⟩,
    Located.disjointUnion_same hR (hu.1.2.mono fun _ h => .inr h)⟩, hsc⟩

include hMGU in
/-- **Reflection, as one-class trees**: if `R` is a solvable forest for the colours of `L₁`, `R ⊎ u`
is acyclic, and the union of `u` with the contraction of `R` for `L₁` frozen at `L₁` is a one-class
tree, so is `R ⊎ u`. -/
theorem oneClassTree_of_frozen (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
    (hu : Located L₂ u) {N : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (h : OneClassTree ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u)) :
    OneClassTree (R.disjointUnion u) := by
  obtain ⟨⟨i₁, -, i₃, -, i₅⟩, -⟩ := freeze_contracted_transfer hMGU hap hR hu
  obtain ⟨hone, -, hsc, -⟩ := reflection_contracted hMGU hR hu (noSelectedRay_of_apart hap hu) H
    hacyc (i₁.mp h.partner) (i₅.mp h.connected) (i₃.mp h.single)
  exact ⟨hone, hacyc, connected_of_frozen hMGU hap hR hu H h.connected, hsc⟩

end Reflection

end TranscendentalSyntax.MLL.LocalisedStellar
