import Probe.PolycategorySwitchingPartition
import TranscendentalSyntax.PartitionTreeGraph
import TranscendentalSyntax.CellSequentialisation
import TranscendentalSyntax.LocalYeo

/-!
# Probe (research only, #58 C3): every correct G-net is the net of a cut-free G-derivation (WP3)

WP3 of the Lean design for the generalised sequentialisation (`lit/seq-design.md` §§4.6–4.7),
after track D. Every result is [Lean].

**The cell net of a G-net is correct and connected** (`GNet.toCNet_correct`, §4.6). For each
layer-2 switching `σ`, Track D's `GNet.tree_of_switching`, at the library's switching partition
of `σ.toLibrary` (a `PlacedSwitchPart` by `placedSwitchPart_sequentSwitchingPartition`), gives
`Tree N S (starPartition …)`. WP4's bridge `Tree.isTree_kernelGraph` turns it into a tree kernel
graph, with the namings of §4.5:
- `L`: the leaf sites of the cells, cell by cell (`cellSites`, distinct by `cellSites_nodup`);
- `f`: the component of a site (`compOfSite`), so `hP` is `sequentSwitchingPartition_iff`, the
  leaf sites of the placement being those of the cells (`CNet.mem_cellSites_iff`);
- `g`: the name of a site's cell (`siteCell`), so `hQ` is `GNet.starPartition_iff`.
With these namings the kernel graph is literally layer 2's `incidence` (`kernelGraph_eq_incidence`),
so every incidence multigraph is a tree (`GNet.incidence_isTree`): acyclic and connected.

**Every correct G-net is the net of a cut-free G-derivation, up to `~E`** (`GNet.exists_gderiv_of`,
§4.7), for a non-empty conclusion, given layer 2's `CellNets.Sequentialises`:
1. the cell net is correct and connected (§4.6), and the roots are apart (`zip_rootAddrs_apart`);
2. sequentialisation gives `d₀ : CDeriv GSig Γ` whose cells at the roots are a permutation of the
   net's;
3. `d₀.toGDeriv` is cut-free, and its G-net's stars are its net (`GDeriv.gnet_stars`), the stars
   of its blocks, which are the cells of `d₀` at the roots (`blocks_toGDeriv`);
4. permuted lists present one constellation (`RawConstellation.ofList_perm`), and the cells'
   stars present the G-net's (`GNet.toCNet_stars`);
5. presentation equivalence gives `~ps` (`PlainSiteEquivalent.of_equivalent`), hence `~E`
   (`SameErased.of_plainSite`).

**With layer 2's theorem** (`GNet.exists_gderiv`): the same, with `CellNets.sequentialises`
applied to `LocalYeo.principle` for `hS`.

Scope: G-nets on the root placement of a non-empty `Γ`; `hMGU` only through `GDeriv.gnet`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)

/-! ## The incidence multigraphs of a G-net's cell net are trees (§4.6) -/

section Correct

variable {S : CellNets.CellSig} {Θc : CellNets.Plc}

/-- **The addresses of a cell net's cells are those of its leaves.** -/
theorem CNet.map_snd_leaves (N : CellNets.CNet S Θc) :
    (N.cells.flatMap CellNets.PCell.leaves).map Prod.snd = N.cells.flatMap fun c => c.addrs := by
  rw [List.map_flatMap]
  exact flatMap_congr_mem fun c hc =>
    List.map_snd_zip (by rw [N.length_eq c hc]; exact Nat.le_refl _)

theorem cellSites_eq (cells : List (CellNets.PCell S)) :
    cellSites cells = (cells.flatMap fun c => c.addrs).map fun a => .address a.toVertex := by
  rw [cellSites, List.map_flatMap]

/-- **The leaf sites of a cell net are those of its placement.** -/
theorem CNet.mem_cellSites_iff (N : CellNets.CNet S Θc) (x : StableSite) :
    x ∈ cellSites N.cells ↔ x ∈ Θc.leaves.map fun c => .address c.2.toVertex := by
  have e : Θc.leaves.map (fun c => StableSite.address c.2.toVertex) =
      (Θc.leaves.map Prod.snd).map fun a => .address a.toVertex := by
    rw [List.map_map]
    rfl
  rw [cellSites_eq, e, ← CNet.map_snd_leaves N]
  exact ((N.cover.map Prod.snd).map _).mem_iff

/-- **The leaf sites of a cell net with distinct addresses are distinct.** -/
theorem cellSites_nodup {cells : List (CellNets.PCell S)}
    (hnd : (cells.flatMap fun c => c.addrs).Nodup) : (cellSites cells).Nodup := by
  rw [cellSites_eq]
  exact List.pairwise_map.mpr (hnd.imp fun hne e => hne (toVertex_injective (StableSite.address.inj e)))

/-- **The kernel graph of the component and the cell of a site is the incidence multigraph.**
With the namings of §4.5, `kernelGraph` is literally layer 2's `incidence`. -/
theorem kernelGraph_eq_incidence {cells : List (CellNets.PCell S)}
    (hnd : (cells.flatMap fun c => c.addrs).Nodup) (σ : CellNets.Switching)
    {f : StableSite → CellNets.Addr} (hf : ∀ a, f (.address a.toVertex) = Θc.compOf σ a) :
    SitePartition.kernelGraph (cellSites cells) f (siteCell cells) =
      CellNets.incidence Θc cells σ := by
  unfold SitePartition.kernelGraph cellSites CellNets.incidence
  rw [List.map_flatMap]
  refine flatMap_congr_mem fun c hc => ?_
  rw [List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply, siteCell_of_mem hnd hc ha, hf]

variable {Θ : Placement} {Γ : List Formula}

/-- **The leaf sites of a G-net's cells are leaves of the placement.** -/
theorem GNet.placedSites_of_mem_cellSites (N : GNet (rootPlacement Γ 0)) {ℓ : StableSite}
    (h : ℓ ∈ cellSites N.toCNet.cells) : placedSites (rootPlacement Γ 0) ℓ := by
  obtain ⟨c, hc, a, ha, rfl⟩ := mem_cellSites_iff.mp h
  obtain ⟨o, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, t, hx⟩ := (N.holdsSite_iff (rootPlacement_apart Γ 0) o _).mpr ⟨a, ha, rfl⟩
  obtain ⟨ℓ, w, hℓ, -, e⟩ := N.side.side.isSiteRay hx
  obtain ⟨-, rfl, -⟩ := siteRay_inj e
  exact hℓ

/-- **The component of a site is layer 2's `compOf` at its address.** -/
theorem compOfSite_address (σ : CellNets.Switching) (Γ : List Formula) (a : CellNets.Addr) :
    compOfSite σ Γ (.address a.toVertex) =
      CellNets.Plc.compOf (Γ.zip (CellNets.rootAddrs 0 Γ.length)) σ a := by
  show CellNets.Plc.compOf _ σ (vertexToAddr a.toVertex) = _
  rw [vertexToAddr_toVertex]

/-- **Every incidence multigraph of a G-net's cell net is a tree.** By Track D's
`GNet.tree_of_switching` at the library's switching partition of the switching, read through
WP4's bridge with the namings of §4.5. -/
theorem GNet.incidence_isTree (N : GNet (rootPlacement Γ 0)) (σ : CellNets.Switching) :
    (CellNets.incidence (Γ.zip (CellNets.rootAddrs 0 Γ.length)) N.toCNet.cells σ).IsTree := by
  have hnd := N.toCNet_addrs_nodup
  obtain ⟨K, hK⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
  have hT := N.tree_of_switching hK (placedSwitchPart_sequentSwitchingPartition σ.toLibrary Γ 0)
  rw [← kernelGraph_eq_incidence hnd σ (compOfSite_address σ Γ)]
  refine SitePartition.Tree.isTree_kernelGraph (cellSites_nodup hnd)
    (fun ℓ h => hK ℓ (N.placedSites_of_mem_cellSites h)) (fun x y => ?_)
    (N.starPartition_iff) hT
  rw [sequentSwitchingPartition_iff, CNet.mem_cellSites_iff N.toCNet, CNet.mem_cellSites_iff N.toCNet]
  rfl

/-- **A G-net's cell net is correct and connected** (§4.6). -/
theorem GNet.toCNet_correct (N : GNet (rootPlacement Γ 0)) :
    N.toCNet.Correct ∧ N.toCNet.Connected :=
  ⟨fun σ => (N.incidence_isTree σ).2.1, fun σ => (N.incidence_isTree σ).2.2⟩

end Correct

/-! ## Every correct G-net is the net of a cut-free G-derivation (§4.7) -/

section Final

/-- **The roots are apart.** -/
theorem zip_rootAddrs_apart : ∀ (Γ : List Formula) (k : Nat),
    CellNets.Plc.Apart (Γ.zip (CellNets.rootAddrs k Γ.length))
  | [], _ => List.Pairwise.nil
  | A :: Γ, k => by
      rw [List.length_cons, rootAddrs_succ, List.zip_cons_cons]
      refine List.Pairwise.cons (fun c hc => ?_) (zip_rootAddrs_apart Γ (k + 1))
      obtain ⟨j, hj, -⟩ := mem_zip_rootAddrs hc
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        · have := h.1
          rw [hj] at this
          simp only at this
          omega

/-- **Every correct G-net is, up to presentation, the net of a cut-free G-derivation**, with
sequentialisation as an argument. This is static: it needs no `hMGU`, since nothing executes. The
derivation's net (`GDeriv.net`, its blocks as stars) is a presentation of the G-net's stars. -/
theorem GNet.exists_gderiv_net_of (hS : CellNets.Sequentialises) {Γ : List Formula}
    (hΓ : Γ ≠ []) (N : GNet (rootPlacement Γ 0)) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars := by
  obtain ⟨hC, hK⟩ := N.toCNet_correct
  obtain ⟨d₀, hperm⟩ := hS GSig Γ (CellNets.rootAddrs 0 Γ.length)
    (by simp [CellNets.rootAddrs]) (zip_rootAddrs_apart Γ 0) hΓ N.toCNet hC hK
  refine ⟨d₀.toGDeriv, d₀.toGDeriv_cutFree, ?_⟩
  obtain ⟨e₁⟩ := RawConstellation.ofList_perm (hperm.map fun c => netBlockStar (toBlock c))
  obtain ⟨e₂⟩ := N.toCNet_stars
  refine ⟨?_⟩
  unfold GDeriv.net
  rw [blocks_toGDeriv, List.map_map]
  exact e₁.trans e₂.symm

/-- **Every correct G-net is, up to presentation, the net of a cut-free G-derivation**, with no
hypothesis: §4.7 with layer 2's sequentialisation from layer 1's principle, and no `hMGU`. -/
theorem GNet.exists_gderiv_net {Γ : List Formula} (hΓ : Γ ≠ []) (N : GNet (rootPlacement Γ 0)) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars :=
  GNet.exists_gderiv_net_of (CellNets.sequentialises LocalYeo.principle) hΓ N

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every correct G-net is the net of a cut-free G-derivation**, up to `~E` (A2-onto), with
sequentialisation as an argument (§4.7). -/
theorem GNet.exists_gderiv_of (hS : CellNets.Sequentialises) {Γ : List Formula} (hΓ : Γ ≠ [])
    (N : GNet (rootPlacement Γ 0)) :
    ∃ (d : GDeriv Γ) (hd : d.CutFree), SameErased (d.gnet hMGU hd).stars N.stars := by
  obtain ⟨d, hd, h₁⟩ := GNet.exists_gderiv_net_of hS hΓ N
  refine ⟨d, hd, ?_⟩
  rw [GDeriv.gnet_stars]
  exact SameErased.of_plainSite (PlainSiteEquivalent.of_equivalent h₁)

/-- **Every correct G-net is the net of a cut-free G-derivation**, up to `~E` (A2-onto): §4.7 with
layer 2's sequentialisation (`CellNets.sequentialises`) from layer 1's principle
(`LocalYeo.principle`). -/
theorem GNet.exists_gderiv {Γ : List Formula} (hΓ : Γ ≠ []) (N : GNet (rootPlacement Γ 0)) :
    ∃ (d : GDeriv Γ) (hd : d.CutFree), SameErased (d.gnet hMGU hd).stars N.stars :=
  GNet.exists_gderiv_of hMGU (CellNets.sequentialises LocalYeo.principle) hΓ N

end Final

end TranscendentalSyntax.MLL.ProbeMultiplicative
