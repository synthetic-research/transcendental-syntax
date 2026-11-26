import Experiments.LocalisedStellar.SwitchingComponents
import Experiments.LocalisedStellar.DerivationNets
import TranscendentalSyntax.CellSequentialisation
import TranscendentalSyntax.PartitionTreeGraph

/-!
# The localised stellar model: every correct G-net is the net of a cut-free G-derivation

**Correctness, statically.** For a G-shaped constellation on the root placement of `Γ` whose star
partition is a tree with every switching partition at one bound of the keys, the cell net is
correct and connected (`GShape.toCNet_correct`). For each layer-2 switching `σ`, the tree against
the library's switching partition of `switchingToLibrary σ` (a switching of the placement by
`placedSwitchPart_sequentSwitchingPartition`) is turned into a tree kernel graph by
`PartitionTreeGraph`'s bridge, with the sites named by their cells (`cellSites`, `siteCell`) and by
their components (`compOfSite`). With these namings the kernel graph is literally layer 2's
`incidence` (`kernelGraph_eq_incidence`), so every incidence multigraph is a tree
(`GShape.incidence_isTree`). For a G-net the trees come from Lemma Sw (`GNet.tree_of_switching`),
so its cell net is correct and connected (`GNet.incidence_isTree`, `GNet.toCNet_correct`).

**Sequentialisation, statically** (`GShape.exists_gderiv_net`, `GNet.exists_gderiv_net`): for a
non-empty `Γ`, every G-shaped constellation whose cell net is correct and connected (so, by the
above, every one with trees against the switchings), and every correct G-net, is, up to
presentation, the net of a cut-free G-derivation. With no further hypothesis and no `hMGU`:
1. the cell net is correct and connected, and the roots are apart (`zip_rootAddrs_apart`);
2. layer 2's sequentialisation (`CellNets.sequentialises`, from the Local Yeo principle
   `LocalYeo.principle`) gives `d₀ : CDeriv GSig Γ` whose cells at the roots are a permutation of
   the net's;
3. `GDeriv.ofCDeriv d₀` is cut-free, and its net is the stars of its blocks, which are the cells of
   `d₀` at the roots (`blocks_ofCDeriv`);
4. permuted lists present one constellation, and the cells' stars present the constellation
   (`GShape.toCNet_stars`).

The `_of` forms (`GShape.exists_gderiv_net_of`, `GNet.exists_gderiv_net_of`) take layer 2's
sequentialisation as an argument. There is no G-net on the empty sequent (`GNet.nil_elim`), so
every G-net, over every list, is presented by the net of a cut-free derivation
(`GNet.exists_gderiv_net'`).

**Stellar interpretation: the surjectivity of A2** (`GNet.exists_gderiv`, `GNet.exists_gderiv_of`):
every correct G-net is, up to `~E`, the executing G-net of a cut-free derivation (`GDeriv.gnet`,
whose stars are its net, `GDeriv.gnet_stars`). It adds `hMGU`, the first explicit argument, only
through `GDeriv.gnet`; presentation equivalence gives `~ps`, hence `~E`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7169802351, with layer 2's sequentialisation as a hypothesis;
issuecomment-7170124244, with layer 2's theorem; issuecomment-7170320520, the static form).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.SwitchingComponents`, `LocalisedStellar.GNetCells`,
`LocalisedStellar.GCellDerivations` and `LocalisedStellar.DerivationNets`, and the main library's
`CellSequentialisation`, `LocalYeo` and `PartitionTreeGraph`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategorySequentialisation.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5,
with `GNet.nil_elim` and `GNet.exists_gderiv_net'` of the probe
`Probe/PolycategoryCorrespondence.lean` (the same branch), unchanged but for these:
- `d₀.toGDeriv` is written `GDeriv.ofCDeriv d₀`, `σ.toLibrary` is written `switchingToLibrary σ`,
  and `blocks_toGDeriv` is `blocks_ofCDeriv` (see `LocalisedStellar.GCellDerivations` and
  `LocalisedStellar.SwitchingComponents`); `SameErased` is `ErasedEquivalent`;
- not ported, as no promoted result uses it: `GNet.placedSites_of_mem_cellSites`;
- section headings and docstrings no longer cite research notes; one line is rewrapped;
- since promotion package 8's PR 8A′, it imports `LocalisedStellar.DerivationNets` directly: it
  reached it through `LocalisedStellar.GCellDerivations`, which imports
  `LocalisedStellar.GDerivationBlocks` in its place.

**Scope.** G-nets and G-shaped constellations on the root placement of a non-empty `Γ` (with
`GNet.nil_elim` and `GNet.exists_gderiv_net'` for the empty one); `hMGU` only through
`GDeriv.gnet`. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The incidence multigraphs of a G-net's cell net are trees -/

section Correct

variable {S : CellNets.CellSig} {Θc : CellNets.Plc}

/-- **The addresses of a cell net's cells are those of its leaves.** -/
theorem CNet.map_snd_leaves (N : CellNets.CNet S Θc) :
    (N.cells.flatMap CellNets.PCell.leaves).map Prod.snd = N.cells.flatMap fun c => c.addrs := by
  rw [List.map_flatMap]
  exact CellNets.flatMap_congr_mem fun c hc =>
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
  exact List.pairwise_map.mpr
    (hnd.imp fun hne e => hne (CellNets.Addr.toVertex_injective (StableSite.address.inj e)))

/-- **The kernel graph of the component and the cell of a site is the incidence multigraph.**
With the sites named by their cells (`cellSites`, `siteCell`) and by their components (`f`),
`kernelGraph` is literally layer 2's `incidence`. -/
theorem kernelGraph_eq_incidence {cells : List (CellNets.PCell S)}
    (hnd : (cells.flatMap fun c => c.addrs).Nodup) (σ : CellNets.Switching)
    {f : StableSite → CellNets.Addr} (hf : ∀ a, f (.address a.toVertex) = Θc.compOf σ a) :
    SitePartition.kernelGraph (cellSites cells) f (siteCell cells) =
      CellNets.incidence Θc cells σ := by
  unfold SitePartition.kernelGraph cellSites CellNets.incidence
  rw [List.map_flatMap]
  refine CellNets.flatMap_congr_mem fun c hc => ?_
  rw [List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply, siteCell_of_mem hnd hc ha, hf]

variable {Θ : Placement} {Γ : List Formula} {Ψ : RawConstellation signature}

/-- **The leaf sites of a G-shaped constellation's cells are leaves of the placement.** -/
theorem GShape.placedSites_of_mem_cellSites (hG : GShape (rootPlacement Γ 0) Ψ) {ℓ : StableSite}
    (h : ℓ ∈ cellSites hG.toCNet.cells) : placedSites (rootPlacement Γ 0) ℓ := by
  obtain ⟨c, hc, a, ha, rfl⟩ := mem_cellSites_iff.mp h
  obtain ⟨o, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, t, hx⟩ := (hG.holdsSite_iff (rootPlacement_apart Γ 0) o _).mpr ⟨a, ha, rfl⟩
  obtain ⟨ℓ, w, hℓ, -, e⟩ := hG.side.isSiteRay hx
  obtain ⟨-, rfl, -⟩ := siteRay_inj e
  exact hℓ

/-- **The component of a site is layer 2's `compOf` at its address.** -/
theorem compOfSite_address (σ : CellNets.Switching) (Γ : List Formula) (a : CellNets.Addr) :
    compOfSite σ Γ (.address a.toVertex) =
      CellNets.Plc.compOf (Γ.zip (CellNets.rootAddrs 0 Γ.length)) σ a := by
  show CellNets.Plc.compOf _ σ (vertexToAddr a.toVertex) = _
  rw [vertexToAddr_toVertex]

/-- **Every incidence multigraph of a G-shaped constellation's cell net is a tree**, when the star
partition is a tree with every switching partition at one bound `K` of the keys: at the library's
switching partition of the switching, read through `PartitionTreeGraph`'s bridge with those
namings. -/
theorem GShape.incidence_isTree (hG : GShape (rootPlacement Γ 0) Ψ) {K : Nat}
    (hK : ∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < K)
    (hT : ∀ S, PlacedSwitchPart (rootPlacement Γ 0) S →
      SitePartition.Tree K S (starPartition Ψ (placedSign (rootPlacement Γ 0))))
    (σ : CellNets.Switching) :
    (CellNets.incidence (Γ.zip (CellNets.rootAddrs 0 Γ.length)) hG.toCNet.cells σ).IsTree := by
  have hnd := hG.toCNet_addrs_nodup
  have hT' := hT _ (placedSwitchPart_sequentSwitchingPartition (switchingToLibrary σ) Γ 0)
  rw [← kernelGraph_eq_incidence hnd σ (compOfSite_address σ Γ)]
  refine SitePartition.Tree.isTree_kernelGraph (cellSites_nodup hnd)
    (fun ℓ h => hK ℓ (hG.placedSites_of_mem_cellSites h)) (fun x y => ?_)
    (hG.starPartition_iff) hT'
  rw [sequentSwitchingPartition_iff, CNet.mem_cellSites_iff hG.toCNet,
    CNet.mem_cellSites_iff hG.toCNet]
  rfl

/-- **Every incidence multigraph of a G-net's cell net is a tree.** By
`GNet.tree_of_switching` at the library's switching partition of the switching, read through
`PartitionTreeGraph`'s bridge with those namings. -/
theorem GNet.incidence_isTree (N : GNet (rootPlacement Γ 0)) (σ : CellNets.Switching) :
    (CellNets.incidence (Γ.zip (CellNets.rootAddrs 0 Γ.length)) N.toCNet.cells σ).IsTree := by
  obtain ⟨K, hK⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
  exact N.toGShape.incidence_isTree hK (fun _ hS => N.tree_of_switching hK hS) σ

/-- **A G-shaped constellation's cell net is correct and connected**, when the star
partition is a tree with every switching partition at one bound of the keys. -/
theorem GShape.toCNet_correct (hG : GShape (rootPlacement Γ 0) Ψ) {K : Nat}
    (hK : ∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < K)
    (hT : ∀ S, PlacedSwitchPart (rootPlacement Γ 0) S →
      SitePartition.Tree K S (starPartition Ψ (placedSign (rootPlacement Γ 0)))) :
    hG.toCNet.Correct ∧ hG.toCNet.Connected :=
  ⟨fun σ => (hG.incidence_isTree hK hT σ).2.1, fun σ => (hG.incidence_isTree hK hT σ).2.2⟩

/-- **A G-net's cell net is correct and connected**. -/
theorem GNet.toCNet_correct (N : GNet (rootPlacement Γ 0)) :
    N.toCNet.Correct ∧ N.toCNet.Connected :=
  ⟨fun σ => (N.incidence_isTree σ).2.1, fun σ => (N.incidence_isTree σ).2.2⟩

end Correct

/-! ## Every correct G-net is the net of a cut-free G-derivation -/

section Final

/-- **The roots are apart.** -/
theorem zip_rootAddrs_apart : ∀ (Γ : List Formula) (k : Nat),
    CellNets.Plc.Apart (Γ.zip (CellNets.rootAddrs k Γ.length))
  | [], _ => List.Pairwise.nil
  | A :: Γ, k => by
      rw [List.length_cons, CellNets.rootAddrs_succ, List.zip_cons_cons]
      refine List.Pairwise.cons (fun c hc => ?_) (zip_rootAddrs_apart Γ (k + 1))
      obtain ⟨j, hj, -⟩ := mem_zip_rootAddrs hc
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        · have := h.1
          rw [hj] at this
          simp only at this
          omega

/-- **A G-shaped constellation whose cell net is correct and connected is, up to presentation,
the net of a cut-free G-derivation**, with sequentialisation as an argument. Static: no `hMGU`. -/
theorem GShape.exists_gderiv_net_of (hS : CellNets.Sequentialises) {Γ : List Formula}
    (hΓ : Γ ≠ []) {Ψ : RawConstellation signature} (hG : GShape (rootPlacement Γ 0) Ψ)
    (hC : hG.toCNet.Correct) (hK : hG.toCNet.Connected) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent Ψ := by
  obtain ⟨d₀, hperm⟩ := hS GSig Γ (CellNets.rootAddrs 0 Γ.length)
    (by simp [CellNets.rootAddrs]) (zip_rootAddrs_apart Γ 0) hΓ hG.toCNet hC hK
  refine ⟨(GDeriv.ofCDeriv d₀), (GDeriv.cutFree_ofCDeriv d₀), ?_⟩
  obtain ⟨e₁⟩ := RawConstellation.ofList_perm (hperm.map fun c => netBlockStar (toBlock c))
  obtain ⟨e₂⟩ := hG.toCNet_stars
  refine ⟨?_⟩
  unfold GDeriv.net
  rw [blocks_ofCDeriv, List.map_map]
  exact e₁.trans e₂.symm

/-- **The same, with layer 2's sequentialisation** from layer 1's principle. -/
theorem GShape.exists_gderiv_net {Γ : List Formula} (hΓ : Γ ≠ []) {Ψ : RawConstellation signature}
    (hG : GShape (rootPlacement Γ 0) Ψ) (hC : hG.toCNet.Correct) (hK : hG.toCNet.Connected) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent Ψ :=
  hG.exists_gderiv_net_of (CellNets.sequentialises LocalYeo.principle) hΓ hC hK

/-- **Every correct G-net is, up to presentation, the net of a cut-free G-derivation**, with
sequentialisation as an argument. This is static: it needs no `hMGU`, since nothing executes. The
derivation's net (`GDeriv.net`, its blocks as stars) is a presentation of the G-net's stars. -/
theorem GNet.exists_gderiv_net_of (hS : CellNets.Sequentialises) {Γ : List Formula}
    (hΓ : Γ ≠ []) (N : GNet (rootPlacement Γ 0)) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars :=
  let ⟨hC, hK⟩ := N.toCNet_correct
  N.toGShape.exists_gderiv_net_of hS hΓ hC hK

/-- **Every correct G-net is, up to presentation, the net of a cut-free G-derivation**, with no
hypothesis: layer 2's sequentialisation from layer 1's principle, and no `hMGU`. -/
theorem GNet.exists_gderiv_net {Γ : List Formula} (hΓ : Γ ≠ []) (N : GNet (rootPlacement Γ 0)) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars :=
  GNet.exists_gderiv_net_of (CellNets.sequentialises LocalYeo.principle) hΓ N

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every correct G-net is the net of a cut-free G-derivation**, up to `~E` (the surjectivity of
A2), with sequentialisation as an argument. -/
theorem GNet.exists_gderiv_of (hS : CellNets.Sequentialises) {Γ : List Formula} (hΓ : Γ ≠ [])
    (N : GNet (rootPlacement Γ 0)) :
    ∃ (d : GDeriv Γ) (hd : d.CutFree), ErasedEquivalent (d.gnet hMGU hd).stars N.stars := by
  obtain ⟨d, hd, h₁⟩ := GNet.exists_gderiv_net_of hS hΓ N
  refine ⟨d, hd, ?_⟩
  rw [GDeriv.gnet_stars]
  exact ErasedEquivalent.of_plainSite (PlainSiteEquivalent.of_equivalent h₁)

/-- **Every correct G-net is the net of a cut-free G-derivation**, up to `~E` (the surjectivity of
A2): layer 2's sequentialisation (`CellNets.sequentialises`) from layer 1's principle
(`LocalYeo.principle`). -/
theorem GNet.exists_gderiv {Γ : List Formula} (hΓ : Γ ≠ []) (N : GNet (rootPlacement Γ 0)) :
    ∃ (d : GDeriv Γ) (hd : d.CutFree), ErasedEquivalent (d.gnet hMGU hd).stars N.stars :=
  GNet.exists_gderiv_of hMGU (CellNets.sequentialises LocalYeo.principle) hΓ N

end Final

/-! ## No G-net on the empty sequent, and the net of a derivation for every G-net -/

section Empty

/-- **No G-net on the empty placement**: condition (e) gives a site (`VariableSide.exists_site`). -/
theorem GNet.nil_elim (N : GNet (rootPlacement [] 0)) : False := by
  obtain ⟨ℓ, c, hc, -⟩ := N.side.exists_site (rootPlacement_apart [] 0)
  exact absurd hc (List.not_mem_nil)

/-- **Every G-net is presented by the net of a cut-free derivation**, over every list: for the
empty list there is no G-net. Static. -/
theorem GNet.exists_gderiv_net' {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars := by
  cases Γ with
  | nil => exact (GNet.nil_elim N).elim
  | cons A Γ => exact GNet.exists_gderiv_net (List.cons_ne_nil A Γ) N

end Empty

end TranscendentalSyntax.MLL.LocalisedStellar
