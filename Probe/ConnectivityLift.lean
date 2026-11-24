import Probe.TreeExecutionFreeze

/-!
# Probe (research only, #58 C3): connectivity lifts along the contraction

Stage A2 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`). In track
C's located setting (`R` located at any sites `L`, `u` located at any sites `L'` with no ray of the
colours `B₁ = siteColours L₁` of a set `L₁` of sites), for a solvable forest `R` for `B₁`
(`SolvableForest`, as in C1) and its explicit contraction `Ψ = contracted hMGU R B₁`:

**A2** (`connected_of_contracted`). If every two stars of `Ψ ⊎ u` reach each other, then every two
stars of `R ⊎ u` reach each other. The same with the frozen contraction `freeze L₁ Ψ` in place of
`Ψ` (`connected_of_frozen`), when `R` is located at `L₁ ∪ L₂₃` and `u` at `L₂₃`, apart from `L₁`.

The argument (the connectivity step of track C's `reflection_contracted`, stated on its own):
- the stars of `Ψ ⊎ u` are those of the free-ray contraction `Fr ⊎ u` (`isSome_g_iff`), at the same
  references, and its links are links of `Fr ⊎ u` (`hc_linkedRefs_of_g`), since instances that unify
  have originals that unify; so `Fr ⊎ u` is connected (`linkReach_of_linkedRefs`);
- each link of `Fr ⊎ u` lifts to a link of `R ⊎ u` between stars that go to its two stars
  (`Contraction.Lifts`), and the stars of `R` that go to one star, a component of `R`'s `B₁`-links,
  reach each other (`f_linkReach`).

No acyclicity, partner condition, class count or orthogonality is needed, and nothing here mentions
formulas, behaviours, placements or tests: the statement is about located raw constellations of the
model and the contraction of a solvable forest. The `SolvableForest` and `hMGU` (for `contracted`)
are the only hypotheses beyond the locations. It is the lemma the semantic-cut programme needs too.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze
  noSelectedRay_of_apart hc_linkedRefs_of_g isSome_g_iff isSome_starOcc f_linkReach
  linkReach_of_linkedRefs freeze_contracted)

section Lift

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}

/-- **A2, connectivity lifts along the contraction.** If `R` is a solvable forest for the colours of
`L₁`, `u` has no ray of them, and every two stars of `Ψ ⊎ u` reach each other, for the contraction
`Ψ` of `R`, then every two stars of `R ⊎ u` reach each other. -/
theorem connected_of_contracted (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {N : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hG : ∀ o o' : ((contracted hMGU R (siteColours L₁)).disjointUnion u).Occurrence,
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkReach selectStable o.val o'.val) :
    ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val := by
  intro o o'
  have hGH := fun a b (h : ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs
    selectStable a b) => hc_linkedRefs_of_g hMGU h
  have h := hG ⟨_, (isSome_g_iff hMGU _).mpr (isSome_starOcc H o.property)⟩
    ⟨_, (isSome_g_iff hMGU _).mpr (isSome_starOcc H o'.property)⟩
  exact f_linkReach H hR hu hu₁ (linkReach_of_linkedRefs hGH h) o.property o'.property rfl rfl

/-- **A2 for the frozen contraction**: the same, for `freeze L₁ Ψ`, when `R` is located at
`L₁ ∪ L₂₃` and `u` at `L₂₃`, apart from `L₁` (track C's `freeze_contracted` makes the two
connectivities equivalent). -/
theorem connected_of_frozen {L₂₃ : StableSite → Prop} (hap : Apart L₁ L₂₃)
    (hR : Located (sitesUnion L₁ L₂₃) R) (hu : Located L₂₃ u) {N : Nat}
    (H : SolvableForest R (siteColours L₁) N)
    (hG : ∀ o o' : ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).Occurrence,
      ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).LinkReach selectStable
        o.val o'.val) :
    ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val := by
  obtain ⟨⟨-, -, -, -, i₅⟩, -⟩ := freeze_contracted hMGU hap hR hu
  exact connected_of_contracted hMGU hR hu (noSelectedRay_of_apart hap hu) H (i₅.mp hG)

end Lift

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
