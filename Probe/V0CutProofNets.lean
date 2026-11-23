import Probe.V0Cut

/-!
# Probe (experiment only, #58 C3): cut for (V0), with proof nets as premises

Item R1 of `research/c3/notes/c3-v0-cut.md`: C1 (`ProbeV0Cut.cut_execution`,
`ProbeV0Cut.cut_osequent`) with typed MLL-correct linkings in place of derivations. A corollary,
through the library's MLL sequentialisation.

**The premises.** Linkings `L₁` of the leaves of `⊢ A, Γ` and `L₂` of those of `⊢ A^⊥, Δ`, at their
root placements, each joining dual atoms (`JoinsDual`) with a `CorrectMLL` structure (every
switching graph a tree, so no MIX). Their polarised vehicles are those of the oriented linkings, the
leaf of `Xᵢ` first in each pair (Library `orient`, as Probe-prev `correctMLL_osequent` takes them),
moved to C1's placements as Library `placedCorrect_left_of_correctMIX` and
`placedCorrect_right_of_correctMIX` move linkings (`moveLeft`, `moveRight`). The orientation is
needed: `JoinsDual` allows either end first, and the polarised vehicle sees the order (Library
`oneLinkingVehicle_not_swap`). For pairs that already have the leaf of `Xᵢ` first, `orient` is the
identity (Library `orient_eq_self`).

**The proof.** #329's sequentialisation (`exists_mixFree_derivation_of_correctMLL`) gives MIX-free
derivations whose linkings are `L₁`, `L₂` up to orientation and order. At C1's placements their
links are the moved oriented linkings up to order, with no flips (`perm_cutLeft`, `perm_cutRight`),
so the composites present each other, and so do their executions. C1 concludes.

Scope: C1's. `𝒰ᵒ`, counting classes, the library's ray-injective execution under `hMGU`, stable
sites, equivalence of presentations, `osequent` at the root placement of `⊢ Γ, Δ`. (V0) is
experimental; (c) stays the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0CutProofNets

open SourceStellar ProofLikeStructure ProbeV0Obj ProbeV0SequentSoundness ProbeV0Cut

variable {Γ Δ : List Formula} {A : Formula}

/-! ## The premises at C1's placements -/

/-- **A linking of `⊢ A, Γ` moved to `cutLeft`**: `A` from `0` to `n = |Γ| + |Δ|`, `Γ` down by
one, as Library `placedCorrect_left_of_correctMIX` moves it. -/
def moveLeft (Γ Δ : List Formula) (L : Links) : Links :=
  L.map fun e => (cycleVertex (Γ.length + Δ.length) e.1, cycleVertex (Γ.length + Δ.length) e.2)

/-- **A linking of `⊢ A^⊥, Δ` moved to `cutRight`**: `A^⊥` from `0` to `n + 1`, `Δ` from `1, …` to
`|Γ|, …`, as Library `placedCorrect_right_of_correctMIX` moves it. -/
def moveRight (Γ Δ : List Formula) (L : Links) : Links :=
  L.map fun e => (shiftVertex (Γ.length + Δ.length + 1) Γ.length e.1,
    shiftVertex (Γ.length + Δ.length + 1) Γ.length e.2)

/-- **A derivation's links at `cutLeft` are its linking, moved.** -/
theorem links_cutLeft (d' : Derivation (A :: Γ)) :
    d'.links (cutLeft Γ Δ A) = moveLeft Γ Δ d'.linking := by
  have hΘ : (rootPlacement (A :: Γ) 0).map
      (fun c => (c.1, cycleVertex (Γ.length + Δ.length) c.2)) = cutLeft Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    rw [rootPlacement_cycle _ Γ 1 (by omega) (by omega)]
    rfl
  rw [← hΘ, Derivation.links_map _ (fun _ _ => rfl)]
  rfl

/-- **A derivation's links at `cutRight` are its linking, moved.** -/
theorem links_cutRight (d : Derivation (A.dual :: Δ)) :
    d.links (cutRight Γ Δ A) = moveRight Γ Δ d.linking := by
  have hΘ : (rootPlacement (A.dual :: Δ) 0).map
      (fun c => (c.1, shiftVertex (Γ.length + Δ.length + 1) Γ.length c.2)) = cutRight Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    rw [rootPlacement_shift _ _ Δ 0]
    rfl
  rw [← hΘ, Derivation.links_map _ (fun _ _ => rfl)]
  rfl

/-- **A derivation's linking is the oriented linking of its proof net, up to order, with no
flips**, when the two linkings agree up to orientation and order: a derivation's links have the
leaf of `Xᵢ` first (Library `orient_signed`, `Derivation.orient_linking`). -/
theorem perm_orient {Θ : List Formula} (d : Derivation Θ) {L : Links} (h : LinkEquiv d.linking L) :
    d.linking.Perm (orient Θ L) := by
  have hs := orient_signed h d.joinsDual
  rwa [d.orient_linking] at hs

/-- **At `cutLeft`, a derivation's links are its net's oriented linking moved, up to order.** -/
theorem perm_cutLeft (d' : Derivation (A :: Γ)) {L : Links} (h : LinkEquiv d'.linking L) :
    (d'.links (cutLeft Γ Δ A)).Perm (moveLeft Γ Δ (orient (A :: Γ) L)) := by
  rw [links_cutLeft]
  exact (perm_orient d' h).map _

/-- **At `cutRight`, a derivation's links are its net's oriented linking moved, up to order.** -/
theorem perm_cutRight (d : Derivation (A.dual :: Δ)) {L : Links} (h : LinkEquiv d.linking L) :
    (d.links (cutRight Γ Δ A)).Perm (moveRight Γ Δ (orient (A.dual :: Δ) L)) := by
  rw [links_cutRight]
  exact (perm_orient d h).map _

/-! ## R1: the cut of two proof nets -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **R1, the execution: the polarised cut of two proof nets executes to the vehicle of a MIX-free
derivation of `⊢ Γ, Δ`.** Let `L₁` link the leaves of `⊢ A, Γ` and `L₂` those of `⊢ A^⊥, Δ`, each
joining dual atoms with a `CorrectMLL` structure. Placed as C1 places derivations, with `P` and
`Q` the polarised vehicles of their oriented linkings and `K^pol_A` the polarised cut wiring,
`Ex(P ⊎ K^pol_A ⊎ Q)` presents `d₀.oneVehicle` for a MIX-free derivation `d₀` of `⊢ Γ, Δ`, counting
classes, multiplicities included. #329's sequentialisation gives MIX-free derivations of the two
premises (`exists_mixFree_derivation_of_correctMLL`), whose polarised vehicles at C1's placements
present `P` and `Q` (`perm_cutLeft`, `perm_cutRight`); `ProbeV0Cut.cut_execution` concludes. -/
theorem cut_execution_nets {L₁ L₂ : Links}
    (hL₁ : IsLinking (A :: Γ) L₁) (hd₁ : JoinsDual (A :: Γ) L₁)
    (hc₁ : (structureOf (A :: Γ) L₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) L₂) (hd₂ : JoinsDual (A.dual :: Δ) L₂)
    (hc₂ : (structureOf (A.dual :: Δ) L₂).CorrectMLL = true) :
    ∃ d₀ : Derivation (Γ ++ Δ), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU
        (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
          (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
          (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂))))
        selectStable).PresentationEquivalent d₀.oneVehicle := by
  obtain ⟨d', hm', h₁⟩ :=
    exists_mixFree_derivation_of_correctMLL (List.cons_ne_nil _ _) hL₁ hd₁ hc₁
  obtain ⟨d, hm, h₂⟩ :=
    exists_mixFree_derivation_of_correctMLL (List.cons_ne_nil _ _) hL₂ hd₂ hc₂
  obtain ⟨d₀, hm₀, ⟨e⟩⟩ := cut_execution hMGU d' hm' d hm
  obtain ⟨a⟩ := oneLinkingVehicle_presentationEquivalent (perm_cutLeft (Δ := Δ) d' h₁).symm
  obtain ⟨b⟩ := oneLinkingVehicle_presentationEquivalent (perm_cutRight (Γ := Γ) d h₂).symm
  obtain ⟨x⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    ((a.disjointUnion (RawConstellation.PresentationEquiv.refl
      (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)))).disjointUnion b)
  exact ⟨d₀, hm₀, ⟨x.trans e⟩⟩

/-- **R1: the polarised cut of two proof nets is in `⟦⊢ Γ, Δ⟧ᵒ`.** With `L₁`, `L₂`, `P`, `Q` and
`K^pol_A` as in `cut_execution_nets`, `Ex(P ⊎ K^pol_A ⊎ Q)` lies in `osequent (Γ ++ Δ)`, at the
root placement of `⊢ Γ, Δ`: (V0)'s cut-free soundness (`sequent_osequent`) for the MIX-free
derivation that `cut_execution_nets` gives, moved along the presentation (`osequent_of_equiv`). -/
theorem cut_osequent_nets {L₁ L₂ : Links}
    (hL₁ : IsLinking (A :: Γ) L₁) (hd₁ : JoinsDual (A :: Γ) L₁)
    (hc₁ : (structureOf (A :: Γ) L₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) L₂) (hd₂ : JoinsDual (A.dual :: Δ) L₂)
    (hc₂ : (structureOf (A.dual :: Δ) L₂).CorrectMLL = true) :
    osequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂))))
      selectStable) := by
  obtain ⟨d₀, hm₀, ⟨e⟩⟩ := cut_execution_nets hMGU hL₁ hd₁ hc₁ hL₂ hd₂ hc₂
  exact osequent_of_equiv (sequent_osequent d₀ hm₀) e.symm

end TranscendentalSyntax.MLL.ProbeV0CutProofNets
