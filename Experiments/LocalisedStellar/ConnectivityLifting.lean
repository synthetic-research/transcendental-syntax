import Experiments.LocalisedStellar.Freezing

/-!
# The localised stellar model: lifting connectivity along a contraction

If every star reaches every star after one side of an interaction has been executed for the colours
of some sites, then every star reaches every star before, in the localised stellar model ((V0) in
#58, C3). Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.** Let `R` be a solvable forest for the colours of `L₁`, located, let `u` be
located with no ray at the sites of `L₁`, and write `Ψ = contracted hMGU R (siteColours L₁)`.
- If every star of `Ψ ⊎ u` reaches every star, so does every star of `R ⊎ u`
  (`connected_of_contracted`). Neither acyclicity nor one class is asked of `Ψ ⊎ u` or `R ⊎ u`.
- The same from the frozen contraction `(freeze L₁ Ψ) ⊎ u` (`connected_of_frozen`), when `R` is
  located at `L₁ ∪ L₂` and `u` at `L₂`, apart from `L₁`.

**The proof** (#58 issuecomment-7127816790, step 6). Each star of `Ψ` is a class of `R`, whose stars
reach each other, and each link of `Ψ ⊎ u` lifts to a link of `R ⊎ u`, as instances unify only where
the originals do. Frozen, the two connectivities are the same (`freeze_contracted_transfer`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the correct saturated classes of the library's ray-injective execution, through the
  contracted constellation, and the reach of the dependency graph for `selectStable`.
- Item 2 [H4]: located rays and their links, through `LocalisedStellar.SiteColours`.
No universe, orthogonality, behaviour or test enters. Most general unifiers (`hMGU`) are used, for
`Ψ`.

**Changes from the research proofs.** The statements are those of the probe, under the same names.

**Scope.** Located constellations of `LocalisedStellar.Core`, under the library's ray-injective
execution. Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed. The
converse, for trees with one class, is part of `preservation_contracted`.

Statements of the research probe `Probe/ConnectivityLift.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Lifting connectivity -/

section Lifting

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}

/-- **Connectivity lifts along the contraction.** If `R` is a solvable forest for the colours of
`L₁`, `R` and `u` are located, `u` has no ray at the sites of `L₁`, and every star reaches every
star in the union of `u` with the contracted constellation of `R`, then every star reaches every
star in `R ⊎ u`. -/
theorem connected_of_contracted (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {N : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hG : ∀ o o' : ((contracted hMGU R (siteColours L₁)).disjointUnion u).Occurrence,
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkReach selectStable o.val o'.val) :
    ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val := by
  intro o o'
  have h := hG ⟨_, (contracted_union_isSome_iff hMGU _).mpr (isSome_unionIndex H o.property)⟩
    ⟨_, (contracted_union_isSome_iff hMGU _).mpr (isSome_unionIndex H o'.property)⟩
  exact linkReach_of_freeRayExecution_union H hR hu hu₁
    (RawConstellation.LinkReach.of_linkedRefs (fun a b v w ha hb hd =>
      freeRayExecution_union_linkedRefs_of_contracted hMGU (a := a) (b := b)
        ⟨v, w, ha, hb, hd⟩) h) o.property o'.property rfl rfl

/-- **Connectivity lifts from the frozen contraction**: the same with the contracted constellation
frozen at `L₁`, when `R` is located at `L₁ ∪ L₂` and `u` at `L₂`, apart from `L₁`
(`freeze_contracted_transfer` makes the two connectivities equivalent). -/
theorem connected_of_frozen {L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    (hR : Located (sitesUnion L₁ L₂) R) (hu : Located L₂ u) {N : Nat}
    (H : SolvableForest R (siteColours L₁) N)
    (hG : ∀ o o' : ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).Occurrence,
      ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).LinkReach selectStable
        o.val o'.val) :
    ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val := by
  obtain ⟨⟨-, -, -, -, i₅⟩, -⟩ := freeze_contracted_transfer hMGU hap hR hu
  exact connected_of_contracted hMGU hR hu (noSelectedRay_of_apart hap hu) H (i₅.mp hG)

end Lifting

end TranscendentalSyntax.MLL.LocalisedStellar
