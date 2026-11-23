import TranscendentalSyntax.PolarisedCutComposite
import TranscendentalSyntax.CutPlacementTransport

/-!
# The polarised cut of two MIX-free derivations, or two MLL proof nets, by execution

#58 (C3, the (V0) cut experiment). A theorem about execution on the library's polarised
representation of linkings, with no basis, universe, orthogonality or behaviour. The two premises of
a cut on `A`, `⊢ A, Γ` and `⊢ A^⊥, Δ`, are placed as #330 places them (`cutLeft`: `A` at
`n = |Γ| + |Δ|`, `Γ` at `0, …`; `cutRight`: `A^⊥` at `n + 1`, `Δ` at `|Γ|, …`), and given by their
polarised vehicles `P` and `Q` (`oneLinkingVehicle`, #350's star `[+s_u(X), −s_v(X)]` for each
link `(u, v)`, the leaf of `Xᵢ` first). They are cut by the polarised cut wiring `K^pol_A`
(`oneCutWiring`).

**The polarised cut wiring is a reconstruction, not ES2022's Def 4.17 vehicle.** ES2022 writes axioms
as unordered links, and its vehicle `Φ^ax_S` (Def 4.17, p. 36) puts two address rays in each axiom
star, not polarised this way; its cut is `Φ^cut_S`, one star per cut, coloured `−c` against the
vehicle's `+c`. `K^pol_A` is #312's `K_A` (`cutWiring`, a leafwise elaboration motivated by ES2022
Def 4.17, not a proved translation of it: one negative star `[−(k, π)(X), −(m, π)(X)]` per leaf
route `π` of `A`) with each star's sign flipped at its negative leaf (`oneCutWiring_eq_flipAt`), the
leaf of `Xᵢ^⊥` among `A`'s leaf at `(k, π)` and `A^⊥`'s at `(m, π)` (`cutNegSites`). So its wire at
`π` is `[−(k, π)(X), +(m, π)(X)]` where `A` has `Xᵢ`, and `[+(k, π)(X), −(m, π)(X)]` where `A` has
`Xᵢ^⊥`: one positive and one negative ray, as the polarised vehicle's wires have.
- In the cut's own labels (`A` at `k`, `A^⊥` at `m`), each wire is negative at its leaf of `Xᵢ` and
  positive at its leaf of `Xᵢ^⊥`, the other way round from the premises' polarised vehicles, so at
  every leaf of the interface its ray is dual to the premise's ray there.
- Read in `⊢ A^⊥, A`, with `A^⊥` at `k` and `A` at `m`, where each leaf carries the dual literal,
  each wire is positive at its leaf of `Xᵢ` and negative at its leaf of `Xᵢ^⊥`, as the polarised
  vehicle's wires are.

`PolarisedCutExecutionExamples` computes `K^pol_A` at an atom, a negative atom and a tensor. Neither
`K^pol_A` nor the polarised vehicles are source definitions, and no Lean simulation relates them to
Def 4.17's `±c` content.

**What is proved.**
- `cut_execution`: for MIX-free derivations `d'` of `⊢ A, Γ` and `d` of `⊢ A^⊥, Δ`, with `P` and
  `Q` the polarised vehicles of their links at `cutLeft` and `cutRight`, `Ex(P ⊎ K^pol_A ⊎ Q)`
  presents `d₀.oneVehicle`, the polarised vehicle of some MIX-free derivation `d₀` of `⊢ Γ, Δ`.
- `cut_execution_nets`: the same for MLL proof nets, linkings `L₁` of the leaves of `⊢ A, Γ` and
  `L₂` of those of `⊢ A^⊥, Δ`, each joining dual atoms with a `CorrectMLL` structure (#315's
  `structureOf`; every switching graph a tree, so no MIX). Their polarised vehicles are those of
  the canonically oriented linkings (#353's `orient`, the leaf of `Xᵢ` first in each pair), moved to
  the cut placements (`moveLeft`, `moveRight`): the polarised vehicle sees the order of a pair's
  ends (`oneLinkingVehicle_not_swap`).

Here `Ex` is the library's ray-injective execution (`rayInjectiveExecutionRaw`, which ES2022
Def 2.16 does not ask for) under `hMGU`, for the site colours of #294's stable sites
(`selectStable`), counting classes: each correct saturated class gives one star. The result is
stated up to `PresentationEquivalent`, a bijection of occurrences, so multiplicities are included.
The derivation `d₀` is given by an existential; in the proof its linking is #351's composed linking
up to orientation and order, which the statement does not record.

**The proof** (`cut_execution`), from #347's and #351's results for the unpolarised composite:
- the polarised composite is #347's composite flipped at the negative leaves of the whole cut
  placement (`oneCompositePairs_eq`), so #347's contractions, flipped, contract it
  (`pairReduces_flipPairAt`), its ends stay distinct (`pairEnds_map_flipPairAt_nodup`), and the
  flipped composed linking has no link (`linkless_flipPairAt`);
- #351's multigraph forest of the composite (`multiForest_cutComposite`), which does not see the
  signs (`vertexEdges_map_flipPairAt`), gives finitely many classes
  (`finiteClasses_of_multiForest`);
- #347's `PairReduces.execution` computes the execution, the constellation of #351's composed
  linking `L` flipped; `L` is a linking of `⊢ Γ, Δ` joining dual atoms and `CorrectMIX`
  (`exists_correct_composition`);
- `⊢ Γ, Δ` is not empty, since the composite has a star (`Derivation.links_ne_nil`) and a
  contraction never ends at the empty list (`pairReduces_nil`), so #327's sequentialisation gives a
  derivation `d₀` of `⊢ Γ, Δ` whose linking is `L` up to orientation and order
  (`exists_derivation_of_correctMIX`);
- `d₀` is MIX-free by the library's edge count (`mixFree_of_cut`, through `Derivation.edges_length`):
  a MIX rule would cost one edge, and `|L| = |L₁| + |L₂| − #leaves(A)` leaves none to spare;
- the flipped `L` presents `d₀`'s polarised vehicle (`flipped_vehicle`): `d₀`'s links have their
  leaf of `Xᵢ` first.

`cut_execution_nets` follows through #329's MLL sequentialisation
(`exists_mixFree_derivation_of_correctMLL`): at the cut placements, the links of the MIX-free
derivations it gives are the nets' oriented linkings moved, up to order (`perm_cutLeft`,
`perm_cutRight`), so the two composites present each other
(`oneLinkingVehicle_presentationEquivalent`), and so do their executions
(`rayInjectiveExecutionRaw_presentationEquiv`).

**What this is not.**
- Not ES2022's cut theorem as printed, neither Thm 4.19 nor Thm 6.7 or 6.12: the inputs are
  polarised vehicles of linkings with `K^pol_A`, not Def 4.17's `Φ^ax_S ⊎ Φ^cut_S` and not its `±c`
  content, and the statement is about execution only.
- Not cut elimination for proof structures, not more than one cut, and not arbitrary constellations
  or members of an interpretation: the premises are MIX-free derivations or `CorrectMLL` linkings.
- The semantic cut corollaries, membership of `Ex(P ⊎ K^pol_A ⊎ Q)` in the interpretation of
  `⊢ Γ, Δ`, belong to the localised stellar model ((V0), `Experiments/LocalisedStellar`, a later
  PR of #58's C3 promotion), not to this module.

The statements and hypotheses are those of the research probes `Probe/V0Cut.lean` and
`Probe/V0CutProofNets.lean` (`research/c3-v0-completeness`), unchanged but for the library's names,
and so are the proofs.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

variable {Γ Δ : List Formula} {A : Formula}

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The polarised cut of two MIX-free derivations executes to the vehicle of a MIX-free
derivation of `⊢ Γ, Δ`.** Let `d'` derive `⊢ A, Γ` and `d` derive `⊢ A^⊥, Δ`, with no MIX, placed
as #330 places them (`A` at `n = |Γ| + |Δ|`, `A^⊥` at `n + 1`, `Γ, Δ` at their root indices), `P`
and `Q` their polarised vehicles and `K^pol_A` the polarised cut wiring. Then `Ex(P ⊎ K^pol_A ⊎ Q)`
presents `d₀.oneVehicle` for a MIX-free derivation `d₀` of `⊢ Γ, Δ`, counting classes,
multiplicities included. The proof: the polarised composite is the flip at the negative leaves of
#347's composite (`oneCompositePairs_eq`), so #347's contractions, flipped, contract it
(`pairReduces_flipPairAt`); #351's multigraph forest gives finitely many classes
(`finiteClasses_of_multiForest`, which does not see signs); #347's `PairReduces.execution` computes
the execution; #351's composed linking is a derivation's (#327), MIX-free by the edge count
(`mixFree_of_cut`), and the flipped linking presents its polarised vehicle (`flipped_vehicle`). -/
theorem cut_execution (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    ∃ d₀ : Derivation (Γ ++ Δ), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable).PresentationEquivalent
        d₀.oneVehicle := by
  have h₁ := d'.placedCorrect_left (Δ := Δ)
  have h₂ := d.placedCorrect_right (Γ := Γ)
  obtain ⟨L, hL, hlink, hd, hc, -⟩ := exists_correct_composition h₁ h₂ hMGU
  -- `⊢ Γ, Δ` is not empty: the composite has a star and contracts to `L`'s.
  have hne : Γ ++ Δ ≠ [] := by
    intro h0
    have hL0 : L = [] := by
      have := hlink.length_eq
      rw [h0] at this
      simp only [leafVertices, List.length_nil] at this
      rw [show (L.flatMap fun e => [e.1, e.2]) = linkEnds L from rfl, length_linkEnds] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have h00 := pairReduces_nil hL (by rw [hL0]; rfl)
    unfold cutCompositePairs at h00
    have := d'.links_ne_nil (cutLeft Γ Δ A) (by simp [map_fst_rootPlacement])
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h00
    exact this h00.1.1
  obtain ⟨d₀, hd₀⟩ := MLL.exists_derivation_of_correctMIX hne hlink hd hc
  refine ⟨d₀, mixFree_of_cut d' hm' d hm hlink d₀ hd₀, ?_⟩
  have hnd := cutCompositePairs_nodup (PlacedCorrect.ends_left h₁) (PlacedCorrect.ends_right h₂)
    cut_leaves_nodup
  have hpr := pairReduces_flipPairAt (N := cutAllNegSites Γ Δ A) hL
  rw [← oneCompositePairs_eq d' d] at hpr
  have hnd' : (pairEnds (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).Nodup := by
    rw [oneCompositePairs_eq]
    exact pairEnds_map_flipPairAt_nodup hnd
  have hf : (ofPairs (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).FiniteClasses selectStable := by
    refine finiteClasses_of_multiForest hnd' ?_
    rw [oneCompositePairs_eq, vertexEdges_map_flipPairAt]
    exact (multiForest_cutComposite h₁ h₂ fun _ => false).of_append_left
  obtain ⟨⟨ex⟩, -⟩ :=
    PairReduces.execution hMGU hpr (linkless_flipPairAt (linkless_linkPairs L)) hnd' hf
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (oneCompose_presentationEquiv (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))
  obtain ⟨b⟩ := flipped_vehicle (A := A) d₀ hd₀
  exact ⟨a.trans (ex.trans b)⟩

/-- **The polarised cut of two MLL proof nets executes to the vehicle of a MIX-free derivation of
`⊢ Γ, Δ`.** Let `L₁` link the leaves of `⊢ A, Γ` and `L₂` those of `⊢ A^⊥, Δ`, each joining dual
atoms with a `CorrectMLL` structure. Placed as `cut_execution` places derivations, with `P` and `Q`
the polarised vehicles of their oriented linkings and `K^pol_A` the polarised cut wiring,
`Ex(P ⊎ K^pol_A ⊎ Q)` presents `d₀.oneVehicle` for a MIX-free derivation `d₀` of `⊢ Γ, Δ`, counting
classes, multiplicities included. #329's sequentialisation gives MIX-free derivations of the two
premises (`exists_mixFree_derivation_of_correctMLL`), whose polarised vehicles at the cut placements
present `P` and `Q` (`perm_cutLeft`, `perm_cutRight`); `cut_execution` concludes. -/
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

end TranscendentalSyntax.MLL
