import Experiments.LocalisedStellar.GStaticNetsWithCuts
import Experiments.LocalisedStellar.GStaticCorrectness
import Experiments.LocalisedStellar.GCutElimination

/-!
# The localised stellar model: static composition of G-nets

**The static fusion of two G-nets** (`GNet.fuseBlocks`): the blocks of their cells (`GNet.cells`,
`toBlock`), named as `repComp` names its operands, fused along the cut's wires (`fuseCut`), at root
placements. Nothing executes: there is no `hMGU`, no execution and no cut reduction in it.

**Closure** (`GNet.fuseBlocks_gnet`, `fuseClosed`): the static fusion of two G-nets is G-shaped and
satisfies the tree condition, so it is a G-net.
1. Sequentialisation gives cut-free derivations whose nets present the operands
   (`GNet.exists_gderiv_net'`).
2. Their blocks present the cells (F0′), so their static composite presents the fusion of the
   G-nets (F1′, uniqueness and F0: `fuseCut_congr`).
3. Weak normalisation reduces the cut-form to a cut-free `d` (`GDeriv.exists_cutFree_steps`).
4. The net of `d` presents the static composite (S = C, `steps_cutForm_net`).
5. The net of `d` is G-shaped and satisfies the tree condition (`GDeriv.net_gShape`, and
   `GDeriv.net_treeCondition_of` from Theorem W), and both move along the presentation.

The closure theorems with Theorem W as a hypothesis are `GNet.fuseBlocks_gnet_of` and
`fuseClosed_of`; `GNet.fuseBlocks_gnet` and `fuseClosed` take none: Theorem W is the main library's
`CellNets.witnessOrthogonal`. This is the pattern of `netsTreeCondition_of` and `netsTreeCondition`
in `LocalisedStellar.GStaticCorrectness`. Relocation along a list isomorphism is treated the same
way (`GNet.actBlocks`, `ActClosed`, `GNet.actBlocks_gnet_of`, `GNet.actBlocks_gnet`, `actClosed`),
its closure going through sequentialisation and exchange words.

**Definitions hold no proof of closure.** `GNet.fuse` takes closure as a proposition
(`FuseClosed`), and builds the G-net through `gnet_iff`'s constructor `GNet.ofShape`, with the
fusion as its stars, literally (`GNet.fuse_stars`). So the definitions of `GNet.fuse` and
`netCompP` reduce no cut and sequentialise nothing; only the closure theorems do. `GNet.act` takes
`ActClosed` in the same way (`GNet.act_stars`).

**The operations of the static `∗`-polycategory.** `NetP Γ` is the G-nets at the roots of `Γ` up to
presentation of their stars (`presSetoid`).
- `netCompP`: the class of the static fusion, well defined by F0′, F1′ and uniqueness
  (`GNet.fuse_congr`).
- `netActP`: relocation of the blocks of the cells along the list isomorphism (`GNet.actBlocks`),
  well defined by F0′ and F0 (`GNet.act_congr`). It is functorial (`netActP_refl`,
  `netActP_trans`).
- `netIdentP`: the class of the static G-net of the identity derivation (`GDeriv.gnetStatic`), whose
  stars are its net, the canonical identity (`net_identDeriv`).
- The blocks of a composite and of a relocation present the fused and the relocated blocks
  (`GNet.blocks_fuse`, `GNet.blocks_act`), and G-nets whose blocks present each other present each
  other (`GNet.stars_of_blocks`).

The other laws of `NetP`, and the theorem that it is a `∗`-polycategory with units, are package 8's
PR 8F.

**The identity derivation** (`identDeriv`): the G-derivation of the η-expansion of `⊢ A, A^⊥`, with
`A` at the root `0`. Its blocks are its axiom links (`GDeriv.blocks_ofDerivation`, through
`links_of_movesPlacement`), and its net is the canonical identity (`net_identDeriv`), statically.

**The laws** are `fusionLaws`, which takes no hypothesis (`LocalisedStellar.StaticFusionLaws`).

**Independence.** Static: no execution, no interpretation and no `hMGU`.
- The definitions `GNet.fuseBlocks`, `GNet.fuse`, `GNet.actBlocks`, `GNet.act`, `NetP`, `netCompP`
  and `netActP` use no cut reduction and no sequentialisation. `netIdentP` uses Theorem W's proof,
  through `GDeriv.gnetStatic`, and no cut reduction.
- Only the closure theorems go through sequentialisation, weak normalisation and S = C.
- The module imports the static net with cuts (`LocalisedStellar.GStaticNetsWithCuts`), weak
  normalisation (`LocalisedStellar.GCutElimination`) and the static correctness of G-nets
  (`LocalisedStellar.GStaticCorrectness`). Its import closure holds the localised model's execution
  layer, as that of `LocalisedStellar.GNets`, where G-nets are defined, does. At the level of
  constants, nothing here executes or interprets a cut: no `repComp`, wired cut, frozen
  contraction, interpretation or `hMGU`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GStaticNetsWithCuts`, `LocalisedStellar.GStaticCorrectness` and
`LocalisedStellar.GCutElimination`, through their definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryFusionClosure.lean` up to its section on the laws of the action, but for its
section on `compDS` (package 8's PR 8G), with the identity derivation of the probe
`Probe/PolycategoryCorrespondence.lean` and `GNet.toCNet_stars` of the probe
`Probe/PolycategoryCellNet.lean`, of branch `research/c3-v0-multiplicative` at a415129, unchanged
but for these:
- the names:
  - `compP`, `actP` and `identP` are `netCompP`, `netActP` and `netIdentP`, in every name made from
    them (`netCompP_mk`, `netActP_mk`, `netActP_refl`, `netActP_trans`);
  - the probe's namespace `FusionClosure` is `GNetStaticComposition`;
  - `pe_refl`, `pe_trans` and `bpe_of_eq` are `presentationEquivalent_refl`,
    `presentationEquivalent_trans` and `BlocksPresEquiv.of_eq`;
  - `blk_fuse`, `blk_act`, `blk_act_ofEq` and `stars_of_blk` are `GNet.blocks_fuse`,
    `GNet.blocks_act`, `GNet.blocks_act_ofEq` and `GNet.stars_of_blocks`;
  - `links_of_moves` is `links_of_movesPlacement`, and `main`'s names of the lemmas used
    (`TreeCondition` for `CondE`, `GDeriv.net_treeCondition_of` for `GDeriv.net_condE_of`, and the
    others of the rename map);
- the laws are discharged: the 19 theorems and definitions that took `hF : FusionLaws` take
  nothing, and their proofs use `fusionLaws`; S = C is discharged: the two closure theorems that
  took `hSC : StepsCutFormNetStmt` take nothing for it, and use `steps_cutForm_net`;
- Theorem W: `netIdentP` uses `GDeriv.gnetStatic` for the probe's `GDeriv.gnetStatic_of hW`, and
  takes no hypothesis; the four closure theorems keep it, as `GNet.fuseBlocks_gnet_of`,
  `fuseClosed_of`, `GNet.actBlocks_gnet_of` and `actClosed_of`, and each has a new companion with no
  hypothesis: `GNet.fuseBlocks_gnet`, `fuseClosed`, `GNet.actBlocks_gnet` and `actClosed`;
- the probe's copies of lemmas that `main` has are not ported: `pe_symm` is
  `presentationEquivalent_symm` (`LocalisedStellar.GNetConditions`); `fuseBlocks_congr`,
  `permAddr_trans`, `permAddr_zipIdx`, `permAddr_ofEq`, `map_move_map_move` and `map_move_id` are
  `LocalisedStellar.GStaticNetsWithCuts`' `presEquiv_fuseBlocks_congr` and the lemmas of the same
  names; `bpe_of_perm`, `bpe_map_move` and `bpe_append` are its `BlocksPresEquiv.of_perm`,
  `BlocksPresEquiv.map_move` and `BlocksPresEquiv.append`;
- docstrings no longer cite research sections or labels, call condition (e) the tree condition,
  and say `repComp` for the probes' `compRep`; the lines over 100 characters are rewrapped; the
  header is new.

**Scope.** G-nets and cut-free G-derivations at root placements; the equalities are presentation
equivalence of constellations (`PresentationEquivalent`) and of block lists (`BlocksPresEquiv`). No
semantics is stated here: the agreement of static composition with execution is package 8's PR 8H.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The identity derivation: the η-expansion, statically -/

section Identity

/-- **The block of an axiom link**: its positive end, then its negative end, both with the
variable `0`. -/
def linkBlock (e : SequentVertex × SequentVertex) : Block := [(true, e.1, 0), (false, e.2, 0)]

theorem length_rootPlacement (Γ : List Formula) (k : Nat) :
    (rootPlacement Γ k).length = Γ.length := by
  simpa using congrArg List.length (map_fst_rootPlacement Γ k)

/-- **The ends of a derivation's links are below the roots of its conclusion.** -/
theorem links_lt {Γ : List Formula} (d : Derivation Γ) {e : SequentVertex × SequentVertex}
    (he : e ∈ d.links (rootPlacement Γ 0)) : e.1.1 < Γ.length ∧ e.2.1 < Γ.length := by
  have hp := links_ends d (rootPlacement Γ 0) (map_fst_rootPlacement Γ 0)
  have key : ∀ v ∈ linkEnds (d.links (rootPlacement Γ 0)), v.1 < Γ.length := fun v hv => by
    obtain ⟨c, hc, hv'⟩ := List.mem_flatMap.1 (hp.subset hv)
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hv'
    obtain ⟨j, hj, hjΓ⟩ := mem_rootPlacement Γ 0 hc
    have := (List.getElem?_eq_some_iff.1 hjΓ).1
    simp only [hj]
    omega
  exact ⟨key _ (List.mem_flatMap.2 ⟨e, he, by simp⟩), key _ (List.mem_flatMap.2 ⟨e, he, by simp⟩)⟩

/-- **The links at a moved placement**: when a relocation moves the roots of `L` to `Θ'` as `f`
moves the addresses below them, the links at `Θ'` are the linking moved by `f`. -/
theorem links_of_movesPlacement {L : List Formula} (d : Derivation L) {Θ' : Placement}
    {ρ : SiteRelocation} (hρ : MovesPlacement ρ (rootPlacement L 0) Θ')
    (f : SequentVertex → SequentVertex)
    (hf : ∀ (k : Nat) (π : List Branch), k < L.length →
      ρ.map (.address (k, π)) = .address (f (k, π))) :
    d.links Θ' = (d.links (rootPlacement L 0)).map fun e => (f e.1, f e.2) := by
  have h := links_moves d (map_fst_rootPlacement L 0) hρ
  have h' : (d.links (rootPlacement L 0)).map
      (fun e => (ρ.map (.address e.1), ρ.map (.address e.2))) =
      ((d.links (rootPlacement L 0)).map fun e => (f e.1, f e.2)).map
        fun e => (StableSite.address e.1, StableSite.address e.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun ⟨⟨k₁, π₁⟩, ⟨k₂, π₂⟩⟩ he => ?_
    obtain ⟨h₁, h₂⟩ := links_lt d he
    simp only [Function.comp_apply]
    rw [hf k₁ π₁ h₁, hf k₂ π₂ h₂]
  rw [h'] at h
  exact ((List.map_inj_right fun a b hab => by
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (StableSite.address.inj hab.1) (StableSite.address.inj hab.2)).1 h).symm

/-- **The blocks of the G-derivation of a MIX-free derivation are its axiom links**, each with the
variable `0`. -/
theorem GDeriv.blocks_ofDerivation : ∀ {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree),
    (GDeriv.ofDerivation d hm).blocks = (d.links (rootPlacement Γ 0)).map linkBlock
  | _, .ax _, _ => rfl
  | _, .par (A := A) (B := B) (Γ := Γ) d, hm => by
      have hf : ∀ (k : Nat) (π : List Branch), k < (A :: B :: Γ).length →
          (moveRel (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ)).map (.address (k, π)) =
            .address (parAddr (k, π)) := fun k π hk => by
        match k, hk with
        | 0, h => exact movesPlacement_root (par_movesPlacement A B Γ) h rfl π
        | 1, h => exact movesPlacement_root (par_movesPlacement A B Γ) h rfl π
        | k + 2, h =>
            rw [movesPlacement_root (par_movesPlacement A B Γ) h (c' := (Γ[k]'(by simp at h; omega),
              ((1 + k, []) : SequentVertex)))
              (by simp only [parPlacement, List.getElem?_cons_succ]
                  exact rootPlacement_getElem? Γ 1 k (by simp at h; omega)) π]
            simp only [parAddr, List.nil_append]
            congr 2
            omega
      show (GDeriv.ofDerivation d hm).blocks.map (Block.move parAddr) =
        (d.links (parPlacement A B Γ)).map linkBlock
      rw [GDeriv.blocks_ofDerivation d hm,
        links_of_movesPlacement d (par_movesPlacement A B Γ) parAddr hf,
        List.map_map, List.map_map]
      rfl
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e, hm => by
      have hL : (rootPlacement (Γ ++ Δ) 1).take Γ.length = rootPlacement Γ 1 := by
        rw [rootPlacement_append, List.take_left' (length_rootPlacement Γ 1)]
      have hR : (rootPlacement (Γ ++ Δ) 1).drop Γ.length = rootPlacement Δ (Γ.length + 1) := by
        rw [rootPlacement_append, List.drop_left' (length_rootPlacement Γ 1), Nat.add_comm]
      have hfL : ∀ (k : Nat) (π : List Branch), k < (A :: Γ).length →
          (tensorRelLeft A Γ).map (.address (k, π)) = .address (tensorAddrL (k, π)) :=
        fun k π hk => by
          match k, hk with
          | 0, h => exact movesPlacement_root (tensorRelLeft_movesPlacement A Γ) h rfl π
          | k + 1, h =>
              rw [movesPlacement_root (tensorRelLeft_movesPlacement A Γ) h (c'
                := (Γ[k]'(by simp at h; omega),
                ((1 + k, []) : SequentVertex)))
                (by simp only [List.getElem?_cons_succ]
                    exact rootPlacement_getElem? Γ 1 k (by simp at h; omega)) π]
              simp only [tensorAddrL, List.nil_append]
              congr 2
              omega
      have hfR : ∀ (k : Nat) (π : List Branch), k < (B :: Δ).length →
          (tensorRelRight B Γ Δ).map (.address (k, π)) =
            .address (tensorAddrR Γ.length (k, π)) := fun k π hk => by
        match k, hk with
        | 0, h => exact movesPlacement_root (tensorRelRight_movesPlacement B Γ Δ) h rfl π
        | k + 1, h =>
            rw [movesPlacement_root (tensorRelRight_movesPlacement B Γ Δ) h (c'
              := (Δ[k]'(by simp at h; omega),
              ((Γ.length + 1 + k, []) : SequentVertex)))
              (by simp only [List.getElem?_cons_succ]
                  exact rootPlacement_getElem? Δ (Γ.length + 1) k (by simp at h; omega)) π]
            simp only [tensorAddrR, List.nil_append]
      show (GDeriv.ofDerivation d hm.1).blocks.map (Block.move tensorAddrL) ++
          (GDeriv.ofDerivation e hm.2).blocks.map (Block.move (tensorAddrR Γ.length)) =
        (d.links ((A, child (0, []) .left) :: (rootPlacement (Γ ++ Δ) 1).take Γ.length) ++
          e.links ((B, child (0, []) .right) :: (rootPlacement (Γ ++ Δ) 1).drop Γ.length)).map
            linkBlock
      rw [hL, hR, GDeriv.blocks_ofDerivation d hm.1, GDeriv.blocks_ofDerivation e hm.2,
        links_of_movesPlacement d (tensorRelLeft_movesPlacement A Γ) tensorAddrL hfL,
        links_of_movesPlacement e (tensorRelRight_movesPlacement B Γ Δ) (tensorAddrR Γ.length) hfR,
        List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
      rfl
  | _, .mix _ _, hm => hm.elim
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, hm => by
      have hΘ : swapAt Γ.length (rootPlacement (Γ ++ B :: A :: Δ) 0) =
          rootsAt (exchIso Γ A B Δ).pos := by
        have h := swapAt_append (B, ((0 + Γ.length, []) : SequentVertex))
          (A, ((0 + Γ.length + 1, []) : SequentVertex)) (rootPlacement Δ (0 + Γ.length + 1 + 1))
          (rootPlacement Γ 0)
        rw [length_rootPlacement] at h
        rw [rootPlacement_append, show rootPlacement (B :: A :: Δ) (0 + Γ.length) =
          (B, ((0 + Γ.length, []) : SequentVertex)) ::
            (A, ((0 + Γ.length + 1, []) : SequentVertex)) ::
              rootPlacement Δ (0 + Γ.length + 1 + 1) from rfl, h]
        show _ = rootsAt (Γ.zipIdx ++ [A].zipIdx (Γ.length + [B].length) ++
          [B].zipIdx Γ.length ++ Δ.zipIdx (Γ.length + [B].length + [A].length))
        simp only [rootPlacement_eq_rootsAt, Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil,
          List.length_singleton, rootsAt, List.append_assoc, List.cons_append, List.nil_append,
          List.map_append, List.map_cons]
      have hQ : ((exchIso Γ A B Δ).pos).length = (Γ ++ A :: B :: Δ).length := by
        rw [← List.length_map (f := Prod.fst), (exchIso Γ A B Δ).fst]
      have hf : ∀ (k : Nat) (π : List Branch), k < (Γ ++ A :: B :: Δ).length →
          (moveRel (rootsAt ((exchIso Γ A B Δ).pos.map Prod.fst).zipIdx)
            (rootsAt (exchIso Γ A B Δ).pos)).map (.address (k, π)) =
            .address (permAddr (exchIso Γ A B Δ).pos (k, π)) := fun k π hk => by
        have hk' : k < ((exchIso Γ A B Δ).pos).length := hQ ▸ hk
        rw [movesPlacement_root (exch_movesPlacement Γ A B Δ) hk (c'
          := (((exchIso Γ A B Δ).pos)[k].1,
          ((((exchIso Γ A B Δ).pos)[k].2, []) : SequentVertex)))
          (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk']) π]
        simp [permAddr, List.getElem?_eq_getElem hk']
      show (GDeriv.ofDerivation d hm).blocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos)) =
        (d.links (swapAt Γ.length (rootPlacement (Γ ++ B :: A :: Δ) 0))).map linkBlock
      rw [hΘ, GDeriv.blocks_ofDerivation d hm,
        links_of_movesPlacement d (exch_movesPlacement Γ A B Δ) (permAddr (exchIso Γ A B Δ).pos) hf,
        List.map_map, List.map_map]
      rfl

/-- **The star of a link block is the link's polarised star.** -/
theorem netBlockStar_linkBlock (e : SequentVertex × SequentVertex) :
    netBlockStar (linkBlock e) = oneLinkStar e.1 e.2 := by
  show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **The net of the G-derivation of a MIX-free derivation is its polarised vehicle**, static. -/
theorem GDeriv.net_ofDerivation {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    (GDeriv.ofDerivation d hm).net = d.oneVehicle := by
  show RawConstellation.ofList ((GDeriv.ofDerivation d hm).blocks.map netBlockStar) =
    RawConstellation.ofList ((d.links (rootPlacement Γ 0)).map fun e => oneLinkStar e.1 e.2)
  rw [GDeriv.blocks_ofDerivation, List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => netBlockStar_linkBlock e

/-- **The identity derivation of `A`**: the η-expansion of `⊢ A, A^⊥`
(`Derivation.etaExpansion`), with `A` at the root `0` and `A^⊥` at the root `1`. -/
def identDeriv (A : Formula) : GDeriv [A, A.dual] :=
  GDeriv.ofDerivation (Derivation.etaExpansion A) (Derivation.etaExpansion_mixFree A)

theorem identDeriv_cutFree (A : Formula) : (identDeriv A).CutFree :=
  (GDeriv.degree_ofDerivation _ _).2

/-- **Its net is the canonical identity**, on the nose (static): the wires of the η-expansion. -/
theorem net_identDeriv (A : Formula) :
    (identDeriv A).net = etaWires A (0, []) (1, []) := by
  rw [identDeriv, GDeriv.net_ofDerivation, oneVehicle_etaExpansion]

end Identity

/-! ## Presentations: constellations and blocks -/

section Presentations

theorem presentationEquivalent_refl (Φ : RawConstellation signature) : Φ.PresentationEquivalent Φ :=
  ⟨RawConstellation.PresentationEquiv.refl Φ⟩

theorem presentationEquivalent_trans {Φ Φ' Φ'' : RawConstellation signature}
    (h : Φ.PresentationEquivalent Φ') (h' : Φ'.PresentationEquivalent Φ'') :
    Φ.PresentationEquivalent Φ'' :=
  let ⟨e⟩ := h; let ⟨e'⟩ := h'; ⟨e.trans e'⟩

theorem BlocksPresEquiv.of_eq {bs bs' : List Block} (h : bs = bs') : BlocksPresEquiv bs bs' :=
  BlocksPresEquiv.of_perm (h ▸ List.Perm.refl bs)

/-- **The stars of a G-net are the stars of its cells**, up to presentation. -/
theorem GNet.toCNet_stars {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    N.stars.PresentationEquivalent
      (RawConstellation.ofList (N.toCNet.cells.map fun c => netBlockStar (toBlock c))) :=
  N.toGShape.toCNet_stars

namespace GNetStaticComposition

/-- **The blocks of the cells of a G-net at the roots present it** (`GNet.toCNet_stars`). -/
theorem cells_presents {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    N.stars.PresentationEquivalent (blockNet (N.cells.map toBlock)) := by
  have h := N.toCNet_stars
  unfold blockNet
  rw [List.map_map]
  exact h

end GNetStaticComposition

end Presentations

namespace GNetStaticComposition

/-! ## The laws of fusion, in the forms used here -/

section Laws

/-- **The static composite respects presentations of its operands.** -/
theorem fuseCut_congr {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {g g' f f' : List Block}
    (hg : BlocksPresEquiv g g') (hf : BlocksPresEquiv f f') :
    BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') :=
  presEquiv_fuseBlocks_congr (BlocksPresEquiv.append (BlocksPresEquiv.map_move _ hf)
    (BlocksPresEquiv.map_move _ hg))

/-- **Presentation-equivalent G-nets have presentation-equivalent cells** (F0′). -/
theorem cells_congr {Γ : List Formula} {N N' : GNet (rootPlacement Γ 0)}
    (h : N.stars.PresentationEquivalent N'.stars) :
    BlocksPresEquiv (N.cells.map toBlock) (N'.cells.map toBlock) :=
  fusionLaws.decode _ _ (presentationEquivalent_trans (presentationEquivalent_symm
    (cells_presents N)) (presentationEquivalent_trans h (cells_presents N')))

/-- **A derivation whose net presents a G-net has blocks presenting its cells** (F0′). -/
theorem blocks_cells {Γ : List Formula} {d : GDeriv Γ} {N : GNet (rootPlacement Γ 0)}
    (h : d.net.PresentationEquivalent N.stars) : BlocksPresEquiv d.blocks (N.cells.map toBlock) :=
  fusionLaws.decode _ _ (presentationEquivalent_trans h (cells_presents N))

end Laws

/-! ## The blocks of exchanges -/

section Exchanges

theorem blocks_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).blocks = d.blocks := by
  subst h
  rfl

/-- **An exchange at a position moves the roots of the blocks by its permutation.** -/
theorem blocks_exchAt (i : Nat) {L : List Formula} (d : GDeriv L) :
    (d.exchAt i).blocks = d.blocks.map (Block.move (permAddr (swapIso i L).pos)) := by
  unfold GDeriv.exchAt swapIso
  by_cases h : i + 1 < L.length
  · simp only [h, ↓reduceDIte, blocks_cast]
    show (d.cast _).blocks.map _ = _
    rw [blocks_cast]
    congr 2
    funext v
    rw [permAddr_trans, permAddr_trans, permAddr_ofEq, permAddr_ofEq]
  · simp only [h, ↓reduceDIte, blocks_cast]
    rw [show permAddr (ListIso.ofEq (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm).pos =
      fun v => v from funext (permAddr_ofEq _), map_move_id]

/-- **A word of exchanges moves the roots of the blocks by its permutation.** -/
theorem blocks_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} (d : GDeriv L),
    (d.exchWord V).blocks = d.blocks.map (Block.move (permAddr (wordIso V L).pos))
  | [], L, d => by
      show d.blocks = d.blocks.map (Block.move (permAddr L.zipIdx))
      rw [show permAddr L.zipIdx = fun v => v from funext (permAddr_zipIdx L), map_move_id]
  | i :: V, L, d => by
      show ((d.exchWord V).exchAt i).blocks =
        d.blocks.map (Block.move (permAddr ((wordIso V L).trans (swapIso i _)).pos))
      rw [blocks_exchAt, blocks_exchWord V d, map_move_map_move]
      congr 2
      funext v
      rw [permAddr_trans]

end Exchanges

end GNetStaticComposition

open GNetStaticComposition

/-! ## The static fusion of two G-nets, and its closure -/

section Closure

/-- **The static fusion of two G-nets at the roots**: the blocks of their cells, named as
`repComp` names its operands, fused along the cut's wires. Nothing executes. -/
noncomputable def GNet.fuseBlocks {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    List Block :=
  fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock) (N₁.cells.map toBlock)

/-- **Closure of static fusion, as a proposition**: the static fusion of two G-nets at the roots
is G-shaped and satisfies the tree condition at the roots of the composite. `GNet.fuse` takes it
as an argument, so that the definition of composition holds no proof of closure; `fuseClosed`
proves it. -/
def FuseClosed : Prop :=
  ∀ {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)),
    GShape (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) ∧
      TreeCondition (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁))

/-- **Closure: the static fusion of correct G-nets is a correct G-net**, with Theorem W as a
hypothesis. Sequentialisation gives cut-free derivations of the operands
(`GNet.exists_gderiv_net'`); their blocks present the cells (F0′), so their static composite
presents the fusion of the G-nets (F1′, uniqueness, F0). Weak normalisation reduces the cut-form to
a cut-free `d`, whose net presents the static composite (S = C, `steps_cutForm_net`). The net of
`d` is G-shaped and satisfies the tree condition, and both move along the presentation. Nothing
executes. -/
theorem GNet.fuseBlocks_gnet_of (hW : CellNets.WitnessOrthogonal) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GShape (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) ∧
      TreeCondition (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0)
        (blockNet (GNet.fuseBlocks N₂ N₁)) := by
  obtain ⟨d₁, h₁, e₁⟩ := GNet.exists_gderiv_net' N₁
  obtain ⟨d₂, h₂, e₂⟩ := GNet.exists_gderiv_net' N₂
  obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (cutForm A d₂ d₁)
  have hf := fuseCut_congr (A := A) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂)
    (blocks_cells e₂) (blocks_cells e₁)
  obtain ⟨e⟩ := presentationEquivalent_trans (steps_cutForm_net d₂ h₂ d₁ h₁ hd hs)
    (fusionLaws.bridge _ _ hf)
  exact ⟨(d.net_gShape hd).of_presentationEquiv e,
    (d.net_treeCondition_of hW hd).of_presentationEquiv e⟩

/-- **Closure of static fusion**, from Theorem W, the laws of fusion and S = C. -/
theorem fuseClosed_of (hW : CellNets.WitnessOrthogonal) : FuseClosed :=
  fun N₂ N₁ => GNet.fuseBlocks_gnet_of hW N₂ N₁

/-- **Closure: the static fusion of correct G-nets is a correct G-net**, with no hypothesis:
Theorem W is the main library's `CellNets.witnessOrthogonal`. -/
theorem GNet.fuseBlocks_gnet {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GShape (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) ∧
      TreeCondition (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) :=
  GNet.fuseBlocks_gnet_of CellNets.witnessOrthogonal N₂ N₁

/-- **Closure of static fusion**, with no hypothesis. -/
theorem fuseClosed : FuseClosed :=
  fuseClosed_of CellNets.witnessOrthogonal

/-- **The static fusion of two G-nets, as a G-net** (through `gnet_iff`'s constructor
`GNet.ofShape`): its stars are the static fusion, literally (`GNet.fuse_stars`). -/
noncomputable def GNet.fuse (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GNet (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) :=
  GNet.ofShape (hC N₂ N₁).1 (hC N₂ N₁).2

theorem GNet.fuse_stars (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    (GNet.fuse hC N₂ N₁).stars = blockNet (GNet.fuseBlocks N₂ N₁) :=
  rfl

end Closure

/-! ## The relocation of a G-net along a list isomorphism -/

section Action

/-- **A G-net relocated along a list isomorphism**: the blocks of its cells, each root `k` moved
to `σ.pos[k].2`. -/
noncomputable def GNet.actBlocks {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) : List Block :=
  (N.cells.map toBlock).map (Block.move (permAddr σ.pos))

/-- **Closure of relocation, as a proposition**: a G-net at the roots, relocated along a list
isomorphism, is G-shaped and satisfies the tree condition at the new roots. `GNet.act` takes it as
an argument, as `GNet.fuse` takes `FuseClosed`; `actClosed` proves it. -/
def ActClosed : Prop :=
  ∀ {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)),
    GShape (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) ∧
      TreeCondition (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N))

/-- **The relocation of a correct G-net is a correct G-net**, statically, with Theorem W as a
hypothesis. Sequentialisation gives a cut-free derivation `d` whose net presents the G-net; the
exchange word of a word realising `σ` relocates the blocks of `d` by `σ` (`blocks_exchWord`,
`wordOf_spec`), and the net of a cut-free derivation is G-shaped and satisfies the tree condition;
both move along the presentation (F0′, F0). -/
theorem GNet.actBlocks_gnet_of (hW : CellNets.WitnessOrthogonal)
    {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) :
    GShape (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) ∧
      TreeCondition (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) := by
  obtain ⟨d, hd, e⟩ := GNet.exists_gderiv_net' N
  have hd' : ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).CutFree :=
    GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)
  have hb : ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).blocks =
      d.blocks.map (Block.move (permAddr σ.pos)) := by
    rw [blocks_cast, blocks_exchWord, (wordOf_spec σ).2]
  have hp : BlocksPresEquiv ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).blocks
      (GNet.actBlocks σ N) := by
    rw [hb]
    exact BlocksPresEquiv.map_move _ (blocks_cells e)
  obtain ⟨e'⟩ := fusionLaws.bridge _ _ hp
  exact ⟨(GDeriv.net_gShape _ hd').of_presentationEquiv e',
    (GDeriv.net_treeCondition_of hW _ hd').of_presentationEquiv e'⟩

/-- **Closure of relocation**, from Theorem W and the laws of fusion. -/
theorem actClosed_of (hW : CellNets.WitnessOrthogonal) : ActClosed :=
  fun σ N => GNet.actBlocks_gnet_of hW σ N

/-- **The relocation of a correct G-net is a correct G-net**, with no hypothesis: Theorem W is the
main library's `CellNets.witnessOrthogonal`. -/
theorem GNet.actBlocks_gnet {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) :
    GShape (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) ∧
      TreeCondition (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) :=
  GNet.actBlocks_gnet_of CellNets.witnessOrthogonal σ N

/-- **Closure of relocation**, with no hypothesis. -/
theorem actClosed : ActClosed :=
  actClosed_of CellNets.witnessOrthogonal

/-- **The relocated G-net.** -/
noncomputable def GNet.act (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) : GNet (rootPlacement Γ' 0) :=
  GNet.ofShape (hA σ N).1 (hA σ N).2

theorem GNet.act_stars (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) : (GNet.act hA σ N).stars = blockNet (GNet.actBlocks σ N) :=
  rfl

end Action

/-! ## The static `∗`-polycategory `NetP` -/

section NetP

/-- **Presentation equivalence on the G-nets of a root placement.** -/
def presSetoid (Γ : List Formula) : Setoid (GNet (rootPlacement Γ 0)) where
  r N N' := N.stars.PresentationEquivalent N'.stars
  iseqv := ⟨fun N => presentationEquivalent_refl N.stars, fun h => presentationEquivalent_symm h,
    fun h h' => presentationEquivalent_trans h h'⟩

/-- **The G-nets on the root placement of `Γ`, up to presentation.** -/
def NetP (Γ : List Formula) : Type := Quotient (presSetoid Γ)

/-- **The class of a G-net.** -/
def NetP.mk {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) : NetP Γ :=
  Quotient.mk (presSetoid Γ) N

theorem NetP.mk_eq_iff {Γ : List Formula} {N N' : GNet (rootPlacement Γ 0)} :
    NetP.mk N = NetP.mk N' ↔ N.stars.PresentationEquivalent N'.stars :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[elab_as_elim]
theorem NetP.ind {Γ : List Formula} {P : NetP Γ → Prop}
    (h : ∀ N : GNet (rootPlacement Γ 0), P (NetP.mk N)) (x : NetP Γ) : P x :=
  Quotient.ind h x

/-- **The static fusion respects presentations of its operands** (F0′, F1′, uniqueness, F0). -/
theorem GNet.fuse_congr (hC : FuseClosed) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {N₂ N₂' : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0)}
    {N₁ N₁' : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)}
    (e₂ : N₂.stars.PresentationEquivalent N₂'.stars)
    (e₁ : N₁.stars.PresentationEquivalent N₁'.stars) :
    (GNet.fuse hC N₂ N₁).stars.PresentationEquivalent (GNet.fuse hC N₂' N₁').stars :=
  fusionLaws.bridge _ _ (fuseCut_congr (cells_congr e₂) (cells_congr e₁))

/-- **Static composition**: the class of the static fusion, `[GNet.fuse hC N₂ N₁]`. Well
defined by F0′, F1′ and uniqueness. Nothing executes, and no cut is reduced. -/
noncomputable def netCompP (hC : FuseClosed) (A : Formula)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    NetP (Ψ₁ ++ A.dual :: Ψ₂) → NetP (Δ₁ ++ A :: Δ₂) → NetP (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun N₂ N₁ => NetP.mk (GNet.fuse hC N₂ N₁))
    fun _ _ _ _ e₂ e₁ => Quotient.sound (GNet.fuse_congr hC e₂ e₁)

theorem netCompP_mk (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    netCompP hC A (NetP.mk N₂) (NetP.mk N₁) = NetP.mk (GNet.fuse hC N₂ N₁) :=
  rfl

/-- **Relocation respects presentations** (F0′, F0). -/
theorem GNet.act_congr (hA : ActClosed) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') {N N' : GNet (rootPlacement Γ 0)}
    (e : N.stars.PresentationEquivalent N'.stars) :
    (GNet.act hA σ N).stars.PresentationEquivalent (GNet.act hA σ N').stars :=
  fusionLaws.bridge _ _ (BlocksPresEquiv.map_move _ (cells_congr e))

/-- **The action, statically**: relocation along the list isomorphism. -/
noncomputable def netActP (hA : ActClosed) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') : NetP Γ → NetP Γ' :=
  Quotient.lift (fun N => NetP.mk (GNet.act hA σ N))
    fun _ _ e => Quotient.sound (GNet.act_congr hA σ e)

theorem netActP_mk (hA : ActClosed) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) :
    netActP hA σ (NetP.mk N) = NetP.mk (GNet.act hA σ N) :=
  rfl

/-- **The identities, statically**: the class of the static G-net of the identity derivation
(`GDeriv.gnetStatic_of`), whose stars are its net, the canonical identity (`net_identDeriv`). -/
def netIdentP (A : Formula) : NetP [A, A.dual] :=
  NetP.mk (GDeriv.gnetStatic (identDeriv A) (identDeriv_cutFree A))

end NetP

/-! ## The blocks of composites and relocations -/

section Blocks

/-- **The blocks of the static fusion of two G-nets present the static composite of their blocks**
(F0′). -/
theorem GNet.blocks_fuse (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    BlocksPresEquiv ((GNet.fuse hC N₂ N₁).cells.map toBlock)
      (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock) (N₁.cells.map toBlock)) :=
  fusionLaws.decode _ _ (presentationEquivalent_symm (cells_presents (GNet.fuse hC N₂ N₁)))

/-- **The blocks of a relocated G-net present its relocated blocks** (F0′). -/
theorem GNet.blocks_act (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) :
    BlocksPresEquiv ((GNet.act hA σ N).cells.map toBlock)
      ((N.cells.map toBlock).map (Block.move (permAddr σ.pos))) :=
  fusionLaws.decode _ _ (presentationEquivalent_symm (cells_presents (GNet.act hA σ N)))

/-- **An equality of lists relocates nothing.** -/
theorem GNet.blocks_act_ofEq (hA : ActClosed) {Γ Γ' : List Formula} (h : Γ = Γ')
    (N : GNet (rootPlacement Γ 0)) :
    BlocksPresEquiv ((GNet.act hA (ListIso.ofEq h) N).cells.map toBlock) (N.cells.map toBlock) := by
  have e := GNet.blocks_act hA (ListIso.ofEq h) N
  rwa [show permAddr (ListIso.ofEq h).pos = fun v => v from funext (permAddr_ofEq h),
    map_move_id] at e

/-- **Two G-nets whose blocks present each other present each other** (F0). -/
theorem GNet.stars_of_blocks {Γ : List Formula} {N N' : GNet (rootPlacement Γ 0)}
    (h : BlocksPresEquiv (N.cells.map toBlock) (N'.cells.map toBlock)) :
    N.stars.PresentationEquivalent N'.stars :=
  presentationEquivalent_trans (cells_presents N) (presentationEquivalent_trans
    (fusionLaws.bridge _ _ h) (presentationEquivalent_symm (cells_presents N')))

end Blocks

/-! ## The laws of `NetP`: the action -/

section ActLaws

variable (hA : ActClosed)

/-- **The identity permutation acts trivially.** -/
theorem netActP_refl {Γ : List Formula} (x : NetP Γ) : netActP hA (ListIso.refl Γ) x = x := by
  induction x using NetP.ind with | h N => ?_
  refine NetP.mk_eq_iff.2 (presentationEquivalent_trans ?_ (presentationEquivalent_symm
    (cells_presents N)))
  show (blockNet ((N.cells.map toBlock).map
    (Block.move (permAddr (Γ.zipIdx))))).PresentationEquivalent _
  rw [show permAddr Γ.zipIdx = fun v => v from funext (permAddr_zipIdx Γ), map_move_id]
  exact presentationEquivalent_refl _

/-- **The action is functorial.** -/
theorem netActP_trans {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'')
    (x : NetP Γ) : netActP hA (σ.trans τ) x = netActP hA τ (netActP hA σ x) := by
  induction x using NetP.ind with | h N => ?_
  refine NetP.mk_eq_iff.2 (fusionLaws.bridge _ _ ?_)
  show BlocksPresEquiv ((N.cells.map toBlock).map (Block.move (permAddr (σ.trans τ).pos)))
    (((GNet.act hA σ N).cells.map toBlock).map (Block.move (permAddr τ.pos)))
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _ (BlocksPresEquiv.map_move _
    (GNet.blocks_act hA σ N)) ?_)
  rw [map_move_map_move]
  refine BlocksPresEquiv.of_eq ?_
  congr 2
  funext v
  exact (permAddr_trans σ τ v).symm

end ActLaws

end TranscendentalSyntax.MLL.LocalisedStellar
