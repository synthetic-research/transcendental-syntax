import Experiments.LocalisedStellar.GDerivationComposition
import Experiments.LocalisedStellar.GNetFusion
import Experiments.LocalisedStellar.GNetStarPolycategory

/-!
# The localised stellar model: static fusion presents the execution of the cut

C = E: the static composite of two nets (`fuseCut`, the fusion of their blocks along the cut's
wires, which does not execute) presents the stellar execution of the cut (`repComp`, the wired cut
after naming), under `hMGU`. The laws of fusion are `fusionLaws`, which takes no hypothesis; only
uniqueness, the bridge (F0) and existence are used.

**The headline theorems.**
- **Two generalised axioms** (`fuseCut_ax_plainSite_repComp`). Cut the entry `k` of `e₁` against
  the entry `l` of `e₂`, of dual literals. The static fusion of the two axiom blocks along the cut's
  one wire is `~ps` `repComp … (gStar e₂) (gStar e₁)`. It is stated with the fusion, not with
  `cutMerge`, so that S = C (`axAx_staticBlocks`) and C = E stay separate legs.
- **Cut-free derivations** (`fuseCut_blocks_plainSite_repComp`):
  `fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks` is `~ps` `repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net`.
- **G-nets at the roots** (`fuseCut_plainSite_repComp`), with `GNet.fuseBlocks N₂ N₁` written out as
  the static composite of the blocks of the cells.
- Each holds up to presentation (`fuseCut_blocks_presents_repComp`, `fuseCut_presents_repComp`).
- **Three stars in a path, as one star** (`repComp_ax_plainSite_blockMerge`). At two generalised
  axioms, the execution is `~ps` the one star of `blockMerge` (F5) of the two named axiom blocks:
  its rays are the entries off the interface, and the end variable of `e₂` is renamed to that of
  `e₁`, the others kept apart. More generally, two one-block cut-free derivations cut along a
  literal (`fuseCut_single_blocks_plainSite`, through `CompositionExecution.fuseBlocks_atomic`).
- **`GNet.comp`** (`CompositionExecution.fuseBlocks_presents_comp`): the static fusion of the blocks
  of two G-nets presents the stars of their executed composite, at any apart placement. So the
  executed composition of G-nets, `GNet.comp`, has its own agreement theorem with static fusion.

**The core** (`CompositionExecution.fuseBlocks_presents_wiredCut`). Let `N₁` be a G-net on
`(A, w) :: Γ` and `N₂` on `(A^⊥, v) :: Δ`, all apart, whose stars are the nets of block lists `F`
and `G`. The fusion of `F ++ G` along `cutWires A w v` presents the wired cut. The headline
theorems are its instances at `repComp`'s placement (`repComp_apart`), the operands' blocks named by
`leftNames` and `rightNames` (`CompositionExecution.named_blockNet`).

**The proof.** Decode the frozen contraction of the union `R` (`CompositionExecution.cutUnion`: the
blocks of `F` at `4k`, the wires at `4q + 2`, the blocks of `G` at the odd indices) into blocks
(`CompositionExecution.decodeBlocks`: one block per star, in index order, by `rayDecode`). Show that
they are a fusion (`CompositionExecution.isFusion_decode`), with no law, and conclude by uniqueness
and the bridge.
- **The links of the union** (`CompositionExecution.cutUnion_dual`). Two rays of `R` are partners
  only as the ray of an entry of a block and the ray of a wire at that entry's address, an end of
  the wire; and every such pair is one (`CompositionExecution.link_end`). Two entries are never
  partners, since both have the members' sign at their leaf (`CompositionExecution.entry_sign`);
  nor two wires. Coverage (`CompositionExecution.cutUnion_cover`) holds because both G-nets hold
  each leaf of the cut formula, at most once (`CompositionExecution.entry_unique`).
- **The component map** goes through the class of a block's star (`CompositionExecution.blockCode`).
  Two blocks have one class exactly when they reach each other in `R`, which is exactly when the
  wires join them (`CompositionExecution.linkReach_iff_blockJoin`).
- **The names.** `ν (k, z)` is the variable of the principal substitution of the block's star at
  `z` (`CompositionExecution.blockName`). In one component, two names agree exactly when the links
  of `R` merge the variables (`principalSubst_eq_iff_merged`), which is exactly when the wires link
  them (`CompositionExecution.merged_iff_eqvGen`).
- **The entries.** Each ray of a star of the contraction is the frozen principal image of a free ray
  of its component, the ray of an entry off the interface (`CompositionExecution.frozen_ray_entry`),
  and conversely; the rays of one star are at distinct addresses
  (`CompositionExecution.frozen_ray_address_inj`).

**The operands' G-nets of a cut of derivations** (`leftGNet`, `rightGNet`): the nets of the
operands, named at their places in the composite, are sign-tested (`leftNamed_isSignTestedArrow`,
`rightNamed_isSignTestedArrow`), so they are G-nets whose stars are the named nets
(`leftGNet_stars`, `rightGNet_stars`).

**Boundary.** On non-covering inputs the two sides differ, as expected: the stellar side keeps a
wire ray with no partner, and the specification drops the end. Coverage enters only through the
G-net hypotheses.

**Independence.** Nothing here uses G's cut elimination (`GDeriv.CutRed`, `GDeriv.Step`,
`GDeriv.Steps`, `cutAt`), the static net with cuts (`GDeriv.staticBlocks`), `cutMerge`, or the
static correctness of G-nets (no `TreeCondition`, no Theorem W). It uses execution, `hMGU` and the
G-net hypotheses. Two sources in the area of correctness enter, and neither is cut elimination or
G's static correctness:
- **the G-net form decodes cells through `GShape`**: `GNet.cells` is defined through
  `GNet.toGShape`, and the cells' net is a G-net by `GNet.ofPresentationEquivalent`; these are
  structural definitions;
- **the derivation form inherits the main library's MLL+MIX sequentialisation through the
  interpretation**: its G-nets are `leftGNet` and `rightGNet`, whose correctness comes from A2's
  interpretation clause (`GDeriv.interp_eq_net`).

`hMGU` is an argument wherever the cut executes, the first explicit argument.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GDerivationComposition` and `LocalisedStellar.GNetFusion`, through their
definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryFusionExecution.lean`, with the operands' G-nets of
`Probe/PolycategoryCorrespondence.lean` and `GNet.stars_not_plain` of
`Probe/PolycategoryCompositionThreeWay.lean`, of branch `research/c3-v0-multiplicative` at
a415129, unchanged but for these:
- the names: the probe's namespace `FusionExecution` is `CompositionExecution`; `compRep` is
  `repComp`, `theta` is `principalSubst`, `siteVar` is `siteVariable`, `WireLink` is
  `BlockWireLink` and `signTestedOver` is `isSignTestedArrow`, in every name made from them, but
  `cutUnion_siteVarRays` is `CompositionExecution.cutUnion_blockNet_siteVariableRays`, since
  `LocalisedStellar.GNetFusion`'s `cutUnion_siteVariableRays`, another statement (on G-nets), is
  visible here; and `main`'s names of the lemmas used;
- `GNet.noPlain'` is not ported: it states what `GNet.stars_not_plain` states, with the same
  proof. `GNet.stars_not_plain` is here, with its name, before the namespace
  `CompositionExecution`, and `CompositionExecution.fuseBlocks_presents_comp` uses it;
- the laws are discharged: the theorems that took `hF : FusionLaws` take nothing, and their proofs
  use `fusionLaws`; `hMGU` stays the first explicit argument;
- the probe's copies of lemmas that `main` has are not ported: `blockRay`,
  `presentationEquivalent_trans`, `isFusion_fuseBlocks`, `cells_presents` and `GDeriv.blocks_cast`
  are `LocalisedStellar.StaticFusion`'s `StaticFusion.blockEntryRay`, `presentationEquivalent_trans`
  (`LocalisedStellar.Core`, moved there from `LocalisedStellar.GNetStaticComposition` by PR E3 of
  the R00 promotion), `GNetStaticComposition.cells_presents` and
  `GNetStaticComposition.blocks_cast`, and
  `LocalisedStellar.StaticFusion`'s `isFusion_fuseBlocks`;
- `main`'s forms: the argument order of `principalSubst`; `ClosedClass.named_over` with `hMGU`
  explicit; `erasePlain_eq_self_of_not_plain` with its hypothesis's binders explicit;
  `supportBelow_ofFamily`'s bound by `List.max?` in `CompositionExecution.frozen_supportBelow`'s
  witness; and `MLL.mapRays_eq_self` in the proof of
  `CompositionExecution.presentationEquivalent_of_plainSite`;
- no `decide`: the proof of `CompositionExecution.countP_address_eq_one` filters by
  `fun c => c.2.1 = u` where the probe wrote `fun c => decide (c.2.1 = u)`; both elaborate to the
  same term;
- not ported: `GDeriv.blocks_ax`, which nothing uses, and `fuseCut_presents_comp`, the instance of
  `CompositionExecution.fuseBlocks_presents_comp` at the operands' G-nets of a cut of derivations,
  outside the approved package, whose one optional item is `fuseBlocks_presents_comp`;
- docstrings no longer cite research packages or the design's sections; the lines over 100
  characters are rewrapped; the header is new.

**Scope.** The localised stellar model of `LocalisedStellar.Core`: counting classes, the library's
ray-injective execution, #292's linear base and stable sites; MLL without units; root placements for
the headline theorems, any apart placement for the core. Equality kinds: `~ps`
(`PlainSiteEquivalent`) and presentation equivalence.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-- **The rays of a G-net are site rays, so none is plain.** -/
theorem GNet.stars_not_plain {Θ : Placement} (N : GNet Θ) {k p : Nat} {x : Term signature}
    (hx : N.stars.rayRef k p = some x) : ¬ PlainTerm x := by
  obtain ⟨ℓ, t, -, -, rfl⟩ := N.side.side.isSiteRay hx
  exact siteRay_not_plain

namespace CompositionExecution

/-! ## Blocks as stars -/

section BlockStars

/-- **The entry of a block list at a block and a position.** -/
def entryAt (bs : List Block) (k p : Nat) : Option (Bool × SequentVertex × Nat) :=
  bs[k]?.bind fun b => b[p]?

/-- **The rays of a block net** are the rays of the entries. -/
theorem blockNet_rayRef (bs : List Block) (m p : Nat) :
    (blockNet bs).rayRef m p = (entryAt bs m p).map StaticFusion.blockEntryRay := by
  unfold blockNet entryAt RawConstellation.rayRef RawConstellation.ofList
  rw [List.getElem?_map]
  cases bs[m]? with
  | none => rfl
  | some b =>
      show (if h : p < (b.map _).length then some ((b.map _)[p]'h) else none) = _
      by_cases hp : p < b.length
      · rw [dite_eq_left (by simpa using hp)]
        simp [List.getElem?_eq_getElem hp, StaticFusion.blockEntryRay]
      · rw [dite_eq_right (by simpa using hp)]
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hp)]

theorem mem_getD_iff_entryAt {bs : List Block} {k : Nat} {c : Bool × SequentVertex × Nat} :
    c ∈ bs.getD k [] ↔ ∃ p, entryAt bs k p = some c := by
  unfold entryAt
  rw [List.getD_eq_getElem?_getD]
  cases bs[k]? with
  | none => simp
  | some b =>
      simp only [Option.getD_some, Option.bind_some]
      rw [List.mem_iff_getElem?]

theorem lt_of_entryAt {bs : List Block} {k p : Nat} {c : Bool × SequentVertex × Nat}
    (h : entryAt bs k p = some c) : k < bs.length := by
  unfold entryAt at h
  refine Nat.lt_of_not_le fun hk => ?_
  rw [List.getElem?_eq_none hk] at h
  cases h

theorem getD_eq_getElem_of_lt {bs : List Block} {k : Nat} (hk : k < bs.length) :
    bs.getD k [] = bs[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- **The block of a star**: the decoding of each of its rays. -/
noncomputable def starBlock (s : RawStar signature) : Block :=
  List.ofFn fun p => rayDecode (s.2 p)

/-- **The blocks of a constellation below a bound**, one per star, in index order. -/
noncomputable def decodeBlocks (Φ : RawConstellation signature) (M : Nat) : List Block :=
  (occList Φ M).map fun o => starBlock (Φ.starAt o)

/-- **A star of site rays with variables at addresses is the star of its block.** -/
theorem netBlockStar_starBlock {s : RawStar signature}
    (h : ∀ p, ∃ c, s.2 p = StaticFusion.blockEntryRay c) : netBlockStar (starBlock s) = s := by
  conv => rhs; rw [← listStar_ofFn s]
  unfold netBlockStar starBlock
  rw [List.map_ofFn]
  congr 1
  congr 1
  funext p
  obtain ⟨c, hc⟩ := h p
  simp only [Function.comp_apply, hc, StaticFusion.blockEntryRay, rayDecode_siteRay]

/-- **A finite constellation of site rays with variables at addresses is the net of its
blocks**, up to presentation. -/
theorem decodeBlocks_presentationEquivalent {Φ : RawConstellation signature} {M : Nat}
    (hM : Φ.SupportBelow M)
    (h : ∀ {k p : Nat} {y : Term signature}, Φ.rayRef k p = some y → ∃ c, y
      = StaticFusion.blockEntryRay c) :
    (blockNet (decodeBlocks Φ M)).PresentationEquivalent Φ := by
  have e : (decodeBlocks Φ M).map netBlockStar = (occList Φ M).map Φ.starAt := by
    unfold decodeBlocks
    rw [List.map_map]
    refine List.map_congr_left fun o _ => netBlockStar_starBlock fun p => ?_
    exact h (rayRef_starAt o p)
  unfold blockNet
  rw [e]
  exact presentationEquivalent_symm
    ⟨presentationEquiv_ofList _ _ (occList_nodup _ _) (mem_occList hM)⟩

theorem length_decodeBlocks (Φ : RawConstellation signature) (M : Nat) :
    (decodeBlocks Φ M).length = (occList Φ M).length := List.length_map _

/-- **The entries of a decoded block** are the decodings of the rays of its star. -/
theorem mem_decodeBlocks {Φ : RawConstellation signature} {M i : Nat}
    (hi : i < (decodeBlocks Φ M).length) {e : Bool × SequentVertex × Nat} :
    e ∈ (decodeBlocks Φ M)[i] ↔ ∃ p y, Φ.rayRef ((occList Φ M)[i]'(by
      rwa [length_decodeBlocks] at hi)).val p = some y ∧ rayDecode y = e := by
  unfold decodeBlocks
  simp only [List.getElem_map, starBlock, List.mem_ofFn]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, _, rayRef_starAt _ p, rfl⟩
  · rintro ⟨p, y, hy, rfl⟩
    obtain ⟨hp, rfl⟩ := (rayRef_starAt_iff _).mp hy
    exact ⟨⟨p, hp⟩, rfl⟩

end BlockStars

/-! ## The union of the cut, on blocks -/

section Union

variable {A : Formula} {w v : SequentVertex} {F G : List Block}

/-- **The index in the union of the cut of the block `k` of `F ++ G`**: the blocks of `F` at
`4k`, those of `G` at the odd indices (`cutUnion`, two disjoint unions). -/
def blockIdx (F : List Block) (k : Nat) : Nat :=
  if k < F.length then 2 * (2 * k) else 2 * (k - F.length) + 1

/-- **The index in the union of the cut of the wire `q`.** -/
def wireIdx (q : Nat) : Nat := 2 * (2 * q + 1)

theorem blockIdx_inj {k k' : Nat} (h : blockIdx F k = blockIdx F k') : k = k' := by
  unfold blockIdx at h
  split at h <;> split at h <;> omega

theorem blockIdx_ne_wireIdx (k q : Nat) : blockIdx F k ≠ wireIdx q := by
  unfold blockIdx wireIdx
  split <;> omega

theorem wireIdx_inj {q q' : Nat} (h : wireIdx q = wireIdx q') : q = q' := by
  unfold wireIdx at h
  omega

theorem entryAt_append {k p : Nat} {c : Bool × SequentVertex × Nat}
    (h : entryAt (F ++ G) k p = some c) :
    (k < F.length ∧ entryAt F k p = some c) ∨
      (F.length ≤ k ∧ entryAt G (k - F.length) p = some c) := by
  unfold entryAt at h ⊢
  rcases Nat.lt_or_ge k F.length with hk | hk
  · rw [List.getElem?_append_left hk] at h
    exact .inl ⟨hk, h⟩
  · rw [List.getElem?_append_right hk] at h
    exact .inr ⟨hk, h⟩

/-- **The rays of a block in the union** are the rays of its entries. -/
theorem cutUnion_rayRef_block (k p : Nat) :
    (cutUnion A w v (blockNet F) (blockNet G)).rayRef (blockIdx F k) p =
      (entryAt (F ++ G) k p).map StaticFusion.blockEntryRay := by
  unfold blockIdx
  split
  · rename_i hk
    rw [rayRef_disjointUnion_even, rayRef_disjointUnion_even, blockNet_rayRef]
    unfold entryAt
    rw [List.getElem?_append_left hk]
  · rename_i hk
    rw [rayRef_disjointUnion_odd, blockNet_rayRef]
    unfold entryAt
    rw [List.getElem?_append_right (Nat.le_of_not_lt hk)]

/-- **The rays of a wire in the union.** -/
theorem cutUnion_rayRef_wire (q p : Nat) :
    (cutUnion A w v (blockNet F) (blockNet G)).rayRef (wireIdx q) p =
      (wiring A w v).rayRef q p := by
  unfold wireIdx
  rw [rayRef_disjointUnion_even, rayRef_disjointUnion_odd]

/-- **The rays of the union**: the ray of an entry of a block, or a ray of a wire. -/
theorem cutUnion_rayRef_cases {n p : Nat} {x : Term signature}
    (h : (cutUnion A w v (blockNet F) (blockNet G)).rayRef n p = some x) :
    (∃ k c, n = blockIdx F k ∧ entryAt (F ++ G) k p = some c ∧ x = StaticFusion.blockEntryRay c) ∨
      (∃ q, n = wireIdx q ∧ (wiring A w v).rayRef q p = some x) := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [rayRef_disjointUnion_even] at h
    rcases Nat.mod_two_eq_zero_or_one m with h4 | h4
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      rw [rayRef_disjointUnion_even, blockNet_rayRef] at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      have hj : j < F.length := lt_of_entryAt hc
      refine .inl ⟨j, c, by simp [blockIdx, hj], ?_, rfl⟩
      unfold entryAt at hc ⊢
      rw [List.getElem?_append_left hj]
      exact hc
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      rw [rayRef_disjointUnion_odd] at h
      exact .inr ⟨q, rfl, h⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [rayRef_disjointUnion_odd, blockNet_rayRef] at h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .inl ⟨F.length + m, c, by unfold blockIdx; rw [ite_eq_right (by omega)]; omega, ?_, rfl⟩
    unfold entryAt at hc ⊢
    rw [List.getElem?_append_right (by omega), show F.length + m - F.length = m by omega]
    exact hc

/-- **The stars of the union**: the blocks and the wires. -/
theorem cutUnion_isSome_cases {n : Nat}
    (h : (cutUnion A w v (blockNet F) (blockNet G) n).isSome) :
    (∃ k, k < (F ++ G).length ∧ n = blockIdx F k) ∨
      (∃ q π, n = wireIdx q ∧ A.leafRoutes[q]? = some π) := by
  unfold cutUnion at h
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [RawConstellation.disjointUnion_even] at h
    rcases Nat.mod_two_eq_zero_or_one m with h4 | h4
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      rw [RawConstellation.disjointUnion_even] at h
      have hj : j < F.length := by
        have := RawConstellation.ofList_isSome_iff.mp h
        simpa using this
      exact .inl ⟨j, by simp; omega, by simp [blockIdx, hj]⟩
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      rw [RawConstellation.disjointUnion_odd] at h
      have hq : q < A.leafRoutes.length := by
        have := RawConstellation.ofList_isSome_iff.mp h
        rw [List.length_map, ← cutWirePairs_eq_map,
          List.length_map] at this
        exact this
      exact .inr ⟨q, A.leafRoutes[q], rfl, List.getElem?_eq_getElem hq⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [RawConstellation.disjointUnion_odd] at h
    have hm : m < G.length := by
      have := RawConstellation.ofList_isSome_iff.mp h
      simpa using this
    exact .inl ⟨F.length + m, by simp; omega, by
      unfold blockIdx; rw [ite_eq_right (by omega)]; omega⟩

theorem cutUnion_isSome_block {k : Nat} (hk : k < (F ++ G).length) :
    (cutUnion A w v (blockNet F) (blockNet G) (blockIdx F k)).isSome := by
  unfold blockIdx cutUnion
  split
  · rename_i h
    rw [RawConstellation.disjointUnion_even, RawConstellation.disjointUnion_even]
    exact RawConstellation.ofList_isSome_iff.mpr (by simpa using h)
  · rename_i h
    rw [RawConstellation.disjointUnion_odd]
    exact RawConstellation.ofList_isSome_iff.mpr (by simp at hk ⊢; omega)

end Union

/-! ## The wires of a cut, and their ends -/

section Ends

variable {A : Formula} {w v : SequentVertex}

/-- **The wire ends of a cut are the interface.** -/
theorem atEnd_cutWires_iff {u : SequentVertex} :
    AtEnd (cutWires A w v) u ↔ cutSites A w v (.address u) := by
  unfold AtEnd cutWires
  show _ ↔ formulaSites A w _ ∨ formulaSites A v _
  rw [formulaSites_iff_route, formulaSites_iff_route]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨π, hπ, rfl⟩, h | h⟩
    · exact .inl ⟨π, hπ, by rw [← h]⟩
    · exact .inr ⟨π, hπ, by rw [← h]⟩
  · rintro (⟨π, hπ, h⟩ | ⟨π, hπ, h⟩)
    · exact ⟨_, ⟨π, hπ, rfl⟩, .inl (StableSite.address.inj h).symm⟩
    · exact ⟨_, ⟨π, hπ, rfl⟩, .inr (StableSite.address.inj h).symm⟩

/-- **A link across a wire of a cut**: the first end at a leaf of `A` at `w`, the second at the
same leaf at `v`. -/
theorem blockWireLink_cutWires_iff {bs : List Block} {a c : Nat × Nat} :
    BlockWireLink bs (cutWires A w v) a c ↔ ∃ π ∈ A.leafRoutes, ∃ b₁ b₂ : Bool,
      (b₁, (w.1, w.2 ++ π), a.2) ∈ bs.getD a.1 [] ∧
        (b₂, (v.1, v.2 ++ π), c.2) ∈ bs.getD c.1 [] := by
  unfold BlockWireLink cutWires
  constructor
  · rintro ⟨_, hW, b₁, b₂, h₁, h₂, m₁, m₂⟩
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hW
    exact ⟨π, hπ, b₁, b₂, by rwa [getD_eq_getElem_of_lt h₁], by rwa [getD_eq_getElem_of_lt h₂]⟩
  · rintro ⟨π, hπ, b₁, b₂, m₁, m₂⟩
    have h₁ : a.1 < bs.length := Nat.lt_of_not_le fun h => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at m₁; cases m₁
    have h₂ : c.1 < bs.length := Nat.lt_of_not_le fun h => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at m₂; cases m₂
    exact ⟨_, List.mem_map.mpr ⟨π, hπ, rfl⟩, b₁, b₂, h₁, h₂,
      by rwa [getD_eq_getElem_of_lt h₁] at m₁, by rwa [getD_eq_getElem_of_lt h₂] at m₂⟩

end Ends

/-! ## The blocks of two G-nets at a cut -/

section GNets

/-- **The members' sign at a leaf of either side of a cut** (`true` off both). -/
def cutSign (A : Formula) (w v : SequentVertex) (Γ Δ : Placement) (ℓ : StableSite) : Bool :=
  placedSign ((A, w) :: Γ) ℓ && placedSign ((A.dual, v) :: Δ) ℓ

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
  (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G)

include hap in
/-- **The two sides of a cut have apart leaves.** -/
theorem cut_sites_apart {ℓ : StableSite} (h₁ : placedSites ((A, w) :: Γ) ℓ)
    (h₂ : placedSites ((A.dual, v) :: Δ) ℓ) : False := by
  have h₁' := h₁
  rw [placedSites_cons] at h₁' h₂
  rcases h₂ with h₂ | ⟨d, hd, h₂⟩
  · rw [formulaSites_dual] at h₂
    exact not_right_of_left hap h₁ h₂
  · rcases h₁' with h₁' | ⟨c, hc, h₁'⟩
    · exact not_left_of_right hap ⟨d, List.mem_cons_of_mem _ hd, h₂⟩ h₁'
    · exact (List.pairwise_append.mp hap.tail.tail).2.2 c hc d hd ℓ (formulaSites_below _ _ h₁')
        (formulaSites_below _ _ h₂)

include hap in
theorem cutSign_of_left {ℓ : StableSite} (h : placedSites ((A, w) :: Γ) ℓ) :
    cutSign A w v Γ Δ ℓ = placedSign ((A, w) :: Γ) ℓ := by
  unfold cutSign
  rw [placedSign_of_not_placedSites _ fun h' => cut_sites_apart hap h h', Bool.and_true]

include hap in
theorem cutSign_of_right {ℓ : StableSite} (h : placedSites ((A.dual, v) :: Δ) ℓ) :
    cutSign A w v Γ Δ ℓ = placedSign ((A.dual, v) :: Δ) ℓ := by
  unfold cutSign
  rw [placedSign_of_not_placedSites _ fun h' => cut_sites_apart hap h' h, Bool.true_and]

theorem placedSites_left {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSites ((A, w) :: Γ) (.address (w.1, w.2 ++ π)) :=
  ⟨_, List.mem_cons_self, (formulaSites_iff_route A w).mpr ⟨π, hπ, rfl⟩⟩

theorem placedSites_right {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSites ((A.dual, v) :: Δ) (.address (v.1, v.2 ++ π)) :=
  ⟨_, List.mem_cons_self, by
    show formulaSites A.dual v _
    rw [formulaSites_dual]
    exact (formulaSites_iff_route A v).mpr ⟨π, hπ, rfl⟩⟩

include hap in
/-- **The members' sign at the leaf `w·π` of `A`** is the opposite of the wire's there. -/
theorem cutSign_left {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    cutSign A w v Γ Δ (.address (w.1, w.2 ++ π)) = !isNegativeRoute A π := by
  rw [cutSign_of_left hap (placedSites_left hπ)]
  exact sign_left (placedApart_cutLeft hap) hπ

include hap in
/-- **And at the leaf `v·π` of `A^⊥`.** -/
theorem cutSign_right {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    cutSign A w v Γ Δ (.address (v.1, v.2 ++ π)) = isNegativeRoute A π := by
  rw [cutSign_of_right hap (placedSites_right hπ)]
  exact sign_right (placedApart_cutRight hap) hπ

include hap in
/-- **The leaves of `A` at `w` and at `v` are distinct.** -/
theorem left_ne_right {π π' : List Branch} (hπ : π ∈ A.leafRoutes) (hπ' : π' ∈ A.leafRoutes) :
    (w.1, w.2 ++ π) ≠ (v.1, v.2 ++ π') := fun e =>
  not_right_of_left hap (placedSites_left hπ)
    ((formulaSites_iff_route A v).mpr ⟨π', hπ', by rw [e]⟩)

include e₁ in
/-- **An entry of the first G-net** is at one of its leaves, with the members' sign. -/
theorem entry_left {m p : Nat} {c : Bool × SequentVertex × Nat} (h : entryAt F m p = some c) :
    placedSites ((A, w) :: Γ) (.address c.2.1) ∧
      c.1 = placedSign ((A, w) :: Γ) (.address c.2.1) := by
  have hr : N₁.stars.rayRef m p = some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
    rw [e₁, blockNet_rayRef, h]
    rfl
  obtain ⟨hb, hs, -⟩ := GNet.ray N₁ hr
  exact ⟨hs, hb⟩

include e₂ in
/-- **An entry of the second G-net.** -/
theorem entry_right {m p : Nat} {c : Bool × SequentVertex × Nat} (h : entryAt G m p = some c) :
    placedSites ((A.dual, v) :: Δ) (.address c.2.1) ∧
      c.1 = placedSign ((A.dual, v) :: Δ) (.address c.2.1) := by
  have hr : N₂.stars.rayRef m p = some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
    rw [e₂, blockNet_rayRef, h]
    rfl
  obtain ⟨hb, hs, -⟩ := GNet.ray N₂ hr
  exact ⟨hs, hb⟩

include hap e₁ e₂ in
/-- **The sign of an entry** is the members' sign at its address. -/
theorem entry_sign {k p : Nat} {c : Bool × SequentVertex × Nat}
    (h : entryAt (F ++ G) k p = some c) : c.1 = cutSign A w v Γ Δ (.address c.2.1) := by
  rcases entryAt_append h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨hs, hb⟩ := entry_left e₁ h
    rw [cutSign_of_left hap hs]
    exact hb
  · obtain ⟨hs, hb⟩ := entry_right e₂ h
    rw [cutSign_of_right hap hs]
    exact hb

include hap e₁ e₂ in
/-- **At most one entry at each address**: one ray per leaf in each G-net, and the two sides
apart. -/
theorem entry_unique {k p k' p' : Nat} {c c' : Bool × SequentVertex × Nat}
    (h : entryAt (F ++ G) k p = some c) (h' : entryAt (F ++ G) k' p' = some c')
    (hu : c.2.1 = c'.2.1) : k = k' ∧ p = p' := by
  rcases entryAt_append h with ⟨hk, h⟩ | ⟨hk, h⟩ <;>
    rcases entryAt_append h' with ⟨hk', h'⟩ | ⟨hk', h'⟩
  · obtain ⟨-, hb⟩ := entry_left e₁ h
    obtain ⟨-, hb'⟩ := entry_left e₁ h'
    have hr : N₁.stars.rayRef k p = some (siteRay (placedSign ((A, w) :: Γ) (.address c.2.1))
        (.address c.2.1) (.var c.2.2)) := by
      rw [e₁, blockNet_rayRef, h, ← hb]
      rfl
    have hr' : N₁.stars.rayRef k' p' = some (siteRay (placedSign ((A, w) :: Γ) (.address c.2.1))
        (.address c.2.1) (.var c'.2.2)) := by
      rw [e₁, blockNet_rayRef, h', hu, ← hb']
      rfl
    have e := N₁.side.side.uniq hr hr'
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · exact (cut_sites_apart hap (entry_left e₁ h).1 (hu ▸ (entry_right e₂ h').1)).elim
  · exact (cut_sites_apart hap (hu ▸ (entry_left e₁ h').1) (entry_right e₂ h).1).elim
  · obtain ⟨-, hb⟩ := entry_right e₂ h
    obtain ⟨-, hb'⟩ := entry_right e₂ h'
    have hr : N₂.stars.rayRef (k - F.length) p = some (siteRay
        (placedSign ((A.dual, v) :: Δ) (.address c.2.1)) (.address c.2.1) (.var c.2.2)) := by
      rw [e₂, blockNet_rayRef, h, ← hb]
      rfl
    have hr' : N₂.stars.rayRef (k' - F.length) p' = some (siteRay
        (placedSign ((A.dual, v) :: Δ) (.address c.2.1)) (.address c.2.1) (.var c'.2.2)) := by
      rw [e₂, blockNet_rayRef, h', hu, ← hb']
      rfl
    have e := N₂.side.side.uniq hr hr'
    exact ⟨by have := congrArg Prod.fst e; simp at this; omega, congrArg Prod.snd e⟩

include hap e₁ e₂ in
/-- **At most one entry at each address**, by membership. -/
theorem mem_unique {k k' : Nat} {c c' : Bool × SequentVertex × Nat}
    (h : c ∈ (F ++ G).getD k []) (h' : c' ∈ (F ++ G).getD k' []) (hu : c.2.1 = c'.2.1) :
    k = k' ∧ c = c' := by
  obtain ⟨p, hp⟩ := mem_getD_iff_entryAt.mp h
  obtain ⟨p', hp'⟩ := mem_getD_iff_entryAt.mp h'
  obtain ⟨rfl, rfl⟩ := entry_unique hap e₁ e₂ hp hp' hu
  exact ⟨rfl, Option.some.inj (hp.symm.trans hp')⟩

include e₁ in
/-- **Coverage on the left**: every leaf of `A` at `w` is the address of an entry of the first
G-net. -/
theorem cover_left {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ k p c, entryAt (F ++ G) k p = some c ∧ c.2.1 = (w.1, w.2 ++ π) ∧ k < F.length := by
  obtain ⟨k, p, z, hk⟩ := GNet.holds N₁ (placedSites_left (Γ := Γ) hπ)
  rw [e₁, blockNet_rayRef] at hk
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨-, hℓ, -⟩ := siteRay_inj he
  refine ⟨k, p, c, ?_, StableSite.address.inj hℓ, lt_of_entryAt hc⟩
  unfold entryAt at hc ⊢
  rw [List.getElem?_append_left (lt_of_entryAt hc)]
  exact hc

include e₂ in
/-- **Coverage on the right**: every leaf of `A^⊥` at `v` is the address of an entry of the
second G-net. -/
theorem cover_right {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ k p c, entryAt (F ++ G) k p = some c ∧ c.2.1 = (v.1, v.2 ++ π) ∧ F.length ≤ k := by
  obtain ⟨k, p, z, hk⟩ := GNet.holds N₂ (placedSites_right (Δ := Δ) hπ)
  rw [e₂, blockNet_rayRef] at hk
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨-, hℓ, -⟩ := siteRay_inj he
  refine ⟨F.length + k, p, c, ?_, StableSite.address.inj hℓ, Nat.le_add_right _ _⟩
  unfold entryAt at hc ⊢
  rw [List.getElem?_append_right (by omega), show F.length + k - F.length = k by omega]
  exact hc

end GNets

/-! ## The links of the union of the cut -/

section Links

/-- **The data of two partners**, for site rays with plain payloads: opposite signs, one site, of
the selection. -/
theorem dual_data {L : StableSite → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t t' : Term signature} (ht : PlainTerm t) (ht' : PlainTerm t')
    (hd : Dual (siteColours L) (siteRay b ℓ t) (siteRay b' ℓ' t')) : b = !b' ∧ ℓ = ℓ' ∧ L ℓ := by
  have h := (dual_siteRay_iff ht ht').mp
    ⟨hd.1.mono (siteColours_le_selectStable L), hd.2.1.mono (siteColours_le_selectStable L), hd.2.2⟩
  exact ⟨h.1, h.2.1, (hasSelectedColour_siteRay_iff ht).mp hd.1⟩

theorem mem_of_entryAt {bs : List Block} {k p : Nat} {c : Bool × SequentVertex × Nat}
    {u : SequentVertex} (hc : entryAt bs k p = some c) (hu : c.2.1 = u) :
    (c.1, u, c.2.2) ∈ bs.getD k [] :=
  mem_getD_iff_entryAt.mpr ⟨p, by rw [hc, ← hu]⟩

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
  (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G)

/-- **The rays of the union, by kind**: the ray of an entry of a block, or a ray of a wire at one
of its ends. -/
theorem cutUnion_ray_kind {n p : Nat} {x : Term signature}
    (h : (cutUnion A w v (blockNet F) (blockNet G)).rayRef n p = some x) :
    (∃ k c, n = blockIdx F k ∧ entryAt (F ++ G) k p = some c ∧ x = StaticFusion.blockEntryRay c) ∨
      (∃ q π, n = wireIdx q ∧ A.leafRoutes[q]? = some π ∧
        ((p = 0 ∧ x = siteRay (isNegativeRoute A π) (.address (w.1, w.2 ++ π)) X) ∨
          (p = 1 ∧ x = siteRay (!isNegativeRoute A π) (.address (v.1, v.2 ++ π)) X))) := by
  rcases cutUnion_rayRef_cases h with hb | ⟨q, rfl, hq⟩
  · exact .inl hb
  · obtain ⟨π, hπ, hx⟩ := rayRef_wiring.mp hq
    exact .inr ⟨q, π, rfl, hπ, hx⟩

include hap e₁ e₂ in
/-- **The partners of the union of the cut**: the ray of an entry of a block and a ray of a wire,
at an end of the wire. Two entries are never partners, since their signs at one leaf agree, nor two
wires. -/
theorem cutUnion_dual {i j p p' : Nat} {x y : Term signature}
    (hx : (cutUnion A w v (blockNet F) (blockNet G)).rayRef i p = some x)
    (hy : (cutUnion A w v (blockNet F) (blockNet G)).rayRef j p' = some y)
    (hd : Dual (siteColours (cutSites A w v)) x y) :
    (∃ k c q π, i = blockIdx F k ∧ entryAt (F ++ G) k p = some c ∧ j = wireIdx q ∧
        A.leafRoutes[q]? = some π ∧ (c.2.1 = (w.1, w.2 ++ π) ∨ c.2.1 = (v.1, v.2 ++ π))) ∨
      (∃ k c q π, j = blockIdx F k ∧ entryAt (F ++ G) k p' = some c ∧ i = wireIdx q ∧
        A.leafRoutes[q]? = some π ∧ (c.2.1 = (w.1, w.2 ++ π) ∨ c.2.1 = (v.1, v.2 ++ π))) := by
  rcases cutUnion_ray_kind hx with ⟨k, c, rfl, hc, rfl⟩ | ⟨q, π, rfl, hq, hxw⟩ <;>
    rcases cutUnion_ray_kind hy with ⟨k', c', rfl, hc', rfl⟩ | ⟨q', π', rfl, hq', hyw⟩
  · exfalso
    obtain ⟨hb, hℓ, -⟩ := dual_data (.var _) (.var _) hd
    have hu : c.2.1 = c'.2.1 := StableSite.address.inj hℓ
    have s := entry_sign hap e₁ e₂ hc
    have s' := entry_sign hap e₁ e₂ hc'
    rw [← hu] at s'
    rw [s, s'] at hb
    cases h : cutSign A w v Γ Δ (.address c.2.1) <;> simp [h] at hb
  · rcases hyw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, hℓ, -⟩ := dual_data (.var _) (.var 0) hd
      exact .inl ⟨k, c, q', π', rfl, hc, rfl, hq', .inl (StableSite.address.inj hℓ)⟩
    · obtain ⟨-, hℓ, -⟩ := dual_data (.var _) (.var 0) hd
      exact .inl ⟨k, c, q', π', rfl, hc, rfl, hq', .inr (StableSite.address.inj hℓ)⟩
  · rcases hxw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, hℓ, -⟩ := dual_data (.var 0) (.var _) hd
      exact .inr ⟨k', c', q, π, rfl, hc', rfl, hq, .inl (StableSite.address.inj hℓ).symm⟩
    · obtain ⟨-, hℓ, -⟩ := dual_data (.var 0) (.var _) hd
      exact .inr ⟨k', c', q, π, rfl, hc', rfl, hq, .inr (StableSite.address.inj hℓ).symm⟩
  · exfalso
    have hπ := List.mem_of_getElem? hq
    have hπ' := List.mem_of_getElem? hq'
    rcases hxw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hb, hℓ, -⟩ := dual_data (.var 0) (.var 0) hd
      have e := List.append_cancel_left (congrArg Prod.snd (StableSite.address.inj hℓ))
      subst e
      cases h : isNegativeRoute A π <;> simp [h] at hb
    · obtain ⟨-, hℓ, -⟩ := dual_data (.var 0) (.var 0) hd
      exact left_ne_right hap hπ hπ' (StableSite.address.inj hℓ)
    · obtain ⟨-, hℓ, -⟩ := dual_data (.var 0) (.var 0) hd
      exact left_ne_right hap hπ' hπ (StableSite.address.inj hℓ).symm
    · obtain ⟨hb, hℓ, -⟩ := dual_data (.var 0) (.var 0) hd
      have e := List.append_cancel_left (congrArg Prod.snd (StableSite.address.inj hℓ))
      subst e
      cases h : isNegativeRoute A π <;> simp [h] at hb

include hap e₁ e₂ in
/-- **An entry at an end of a wire is a partner of the wire's ray there**, the site ray of the
opposite sign at the entry's address. -/
theorem link_end {k p q : Nat} {π : List Branch} {c : Bool × SequentVertex × Nat}
    (hc : entryAt (F ++ G) k p = some c) (hq : A.leafRoutes[q]? = some π)
    (hu : c.2.1 = (w.1, w.2 ++ π) ∨ c.2.1 = (v.1, v.2 ++ π)) :
    ∃ j, (cutUnion A w v (blockNet F) (blockNet G)).rayRef (wireIdx q) j =
        some (siteRay (!c.1) (.address c.2.1) X) ∧
      Dual (siteColours (cutSites A w v)) (StaticFusion.blockEntryRay c) (siteRay (!c.1)
        (.address c.2.1) X) := by
  have hπ := List.mem_of_getElem? hq
  rcases hu with hu | hu
  · have hL : cutSites A w v (.address c.2.1) :=
      .inl ((formulaSites_iff_route A w).mpr ⟨π, hπ, by rw [hu]⟩)
    refine ⟨0, ?_, dual_at hL (.var 0)⟩
    rw [cutUnion_rayRef_wire, entry_sign hap e₁ e₂ hc, hu, cutSign_left hap hπ, Bool.not_not]
    exact rayRef_wiring.mpr ⟨π, hq, .inl ⟨rfl, rfl⟩⟩
  · have hL : cutSites A w v (.address c.2.1) :=
      .inr ((formulaSites_iff_route A v).mpr ⟨π, hπ, by rw [hu]⟩)
    refine ⟨1, ?_, dual_at hL (.var 0)⟩
    rw [cutUnion_rayRef_wire, entry_sign hap e₁ e₂ hc, hu, cutSign_right hap hπ]
    exact rayRef_wiring.mpr ⟨π, hq, .inr ⟨rfl, rfl⟩⟩

include hap e₁ e₂ in
/-- **The link of an entry at an end of a wire**, between their variables. -/
theorem varLink_end {k p q : Nat} {π : List Branch} {c : Bool × SequentVertex × Nat}
    (hc : entryAt (F ++ G) k p = some c) (hq : A.leafRoutes[q]? = some π)
    (hu : c.2.1 = (w.1, w.2 ++ π) ∨ c.2.1 = (v.1, v.2 ++ π)) :
    VariableLink (cutUnion A w v (blockNet F) (blockNet G)) (siteColours (cutSites A w v))
      (blockIdx F k, c.2.2) (wireIdx q, 0) := by
  obtain ⟨j, hj, hd⟩ := link_end hap e₁ e₂ hc hq hu
  exact ⟨p, j, c.1, !c.1, .address c.2.1, .address c.2.1,
    by rw [cutUnion_rayRef_block, hc]; rfl, hj, hd⟩

include hap e₁ e₂ in
/-- **The star of an entry at an end of a wire is linked to the wire.** -/
theorem linked_end {k p q : Nat} {π : List Branch} {c : Bool × SequentVertex × Nat}
    (hc : entryAt (F ++ G) k p = some c) (hq : A.leafRoutes[q]? = some π)
    (hu : c.2.1 = (w.1, w.2 ++ π) ∨ c.2.1 = (v.1, v.2 ++ π)) :
    (cutUnion A w v (blockNet F) (blockNet G)).Linked (siteColours (cutSites A w v))
      (blockIdx F k) (wireIdx q) := by
  obtain ⟨j, hj, hd⟩ := link_end hap e₁ e₂ hc hq hu
  exact RawConstellation.linked_of_rayRef (a := (blockIdx F k, p)) (b := (wireIdx q, j))
    (by rw [cutUnion_rayRef_block, hc]; rfl) hj hd

include hap e₁ e₂ in
/-- **Coverage**: every ray of the union at the interface has a partner, since both G-nets hold
every leaf of the cut formula. -/
theorem cutUnion_cover {n p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hx : (cutUnion A w v (blockNet F) (blockNet G)).rayRef n p = some (siteRay b ℓ t))
    (hℓ : cutSites A w v ℓ) :
    ∃ (c : Nat × Nat) (x' : Term signature),
      (cutUnion A w v (blockNet F) (blockNet G)).rayRef c.1 c.2 = some x' ∧
        Dual (siteColours (cutSites A w v)) (siteRay b ℓ t) x' := by
  rcases cutUnion_ray_kind hx with ⟨k, c, rfl, hc, hxc⟩ | ⟨q, π, rfl, hq, hxw⟩
  · obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj hxc
    have hπ : ∃ π ∈ A.leafRoutes, c.2.1 = (w.1, w.2 ++ π) ∨ c.2.1 = (v.1, v.2 ++ π) := by
      rcases hℓ with h | h
      · obtain ⟨π, hπ, e⟩ := (formulaSites_iff_route A w).mp h
        exact ⟨π, hπ, .inl (StableSite.address.inj e)⟩
      · obtain ⟨π, hπ, e⟩ := (formulaSites_iff_route A v).mp h
        exact ⟨π, hπ, .inr (StableSite.address.inj e)⟩
    obtain ⟨π, hπ, hu⟩ := hπ
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hπ
    obtain ⟨j, hj, hd⟩ := link_end hap e₁ e₂ hc hq hu
    exact ⟨(wireIdx q, j), _, hj, hd⟩
  · have hπ := List.mem_of_getElem? hq
    rcases hxw with ⟨rfl, hxw⟩ | ⟨rfl, hxw⟩
    · obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj hxw
      obtain ⟨k, p, c, hc, hu, -⟩ := cover_left e₁ hπ
      have hs := entry_sign hap e₁ e₂ hc
      rw [hu, cutSign_left hap hπ] at hs
      refine ⟨(blockIdx F k, p), StaticFusion.blockEntryRay c, by rw [cutUnion_rayRef_block,
                                                                    hc]; rfl, ?_⟩
      have hd := dual_at (b := isNegativeRoute A π) (z := 0) (t := .var c.2.2) hℓ (.var _)
      unfold StaticFusion.blockEntryRay
      rw [hs, hu]
      exact hd
    · obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj hxw
      obtain ⟨k, p, c, hc, hu, -⟩ := cover_right e₂ hπ
      have hs := entry_sign hap e₁ e₂ hc
      rw [hu, cutSign_right hap hπ] at hs
      refine ⟨(blockIdx F k, p), StaticFusion.blockEntryRay c, by rw [cutUnion_rayRef_block,
                                                                    hc]; rfl, ?_⟩
      have hd := dual_at (b := !isNegativeRoute A π) (z := 0) (t := .var c.2.2) hℓ (.var _)
      rw [Bool.not_not] at hd
      unfold StaticFusion.blockEntryRay
      rw [hs, hu]
      exact hd

end Links

/-! ## Components and merged classes: the union against the specification -/

section Classes

open Classical in
/-- **The holder of an address**: a block and the variable of one of its entries there (`(0, 0)`
if none). -/
noncomputable def holderOf (bs : List Block) (u : SequentVertex) : Nat × Nat :=
  if h : ∃ a : Nat × Nat, ∃ b : Bool, (b, u, a.2) ∈ bs.getD a.1 [] then h.choose else (0, 0)

theorem holderOf_spec {bs : List Block} {u : SequentVertex} {a : Nat × Nat} {b : Bool}
    (h : (b, u, a.2) ∈ bs.getD a.1 []) :
    ∃ b' : Bool, (b', u, (holderOf bs u).2) ∈ bs.getD (holderOf bs u).1 [] := by
  have hex : ∃ a : Nat × Nat, ∃ b : Bool, (b, u, a.2) ∈ bs.getD a.1 [] := ⟨a, b, h⟩
  unfold holderOf
  rw [dite_eq_left hex]
  exact hex.choose_spec

open Classical in
/-- **The block variable of a variable of the union**: a block's variable is itself; a wire's is
the variable of the entry at its end at `w`. -/
noncomputable def unionVar (A : Formula) (w : SequentVertex) (F bs : List Block)
    (x : Nat × Nat) : Nat × Nat :=
  if h : ∃ k, x.1 = blockIdx F k then (h.choose, x.2)
  else holderOf bs (w.1, w.2 ++ A.leafRoutes.getD (x.1 / 4) [])

theorem unionVar_block {A : Formula} {w : SequentVertex} {F bs : List Block} (k z : Nat) :
    unionVar A w F bs (blockIdx F k, z) = (k, z) := by
  have h : ∃ k', (blockIdx F k, z).1 = blockIdx F k' := ⟨k, rfl⟩
  unfold unionVar
  rw [dite_eq_left h]
  exact Prod.ext (blockIdx_inj h.choose_spec).symm rfl

theorem unionVar_wire {A : Formula} {w : SequentVertex} {F bs : List Block} (q z : Nat) :
    unionVar A w F bs (wireIdx q, z) = holderOf bs (w.1, w.2 ++ A.leafRoutes.getD q []) := by
  unfold unionVar
  rw [dite_eq_right fun ⟨k, e⟩ => blockIdx_ne_wireIdx k q e.symm]
  unfold wireIdx
  rw [show 2 * (2 * q + 1) / 4 = q by omega]

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
  (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G)

include hap e₁ e₂ in
theorem holderOf_eq {k p : Nat} {c : Bool × SequentVertex × Nat} {u : SequentVertex}
    (hc : entryAt (F ++ G) k p = some c) (hu : c.2.1 = u) : holderOf (F ++ G) u = (k, c.2.2) := by
  obtain ⟨b', hb'⟩ := holderOf_spec (a := (k, c.2.2)) (mem_of_entryAt hc hu)
  obtain ⟨h₁, h₂⟩ := mem_unique hap e₁ e₂ hb' (mem_of_entryAt hc hu) rfl
  exact Prod.ext h₁ (congrArg (fun c => c.2.2) h₂)

include hap e₁ e₂ in
/-- **What a block reaches in the union is joined to it.** A block it reaches is joined to it
through the wires; a wire it reaches has every block at its ends joined to it. -/
theorem blockJoin_of_linkReach {k : Nat} : ∀ {n : Nat},
    (cutUnion A w v (blockNet F) (blockNet G)).LinkReach (siteColours (cutSites A w v))
      (blockIdx F k) n →
    (∀ k', n = blockIdx F k' → BlockJoin (F ++ G) (cutWires A w v) k k') ∧
      (∀ q π, n = wireIdx q → A.leafRoutes[q]? = some π → ∀ k' p' c',
        entryAt (F ++ G) k' p' = some c' →
        (c'.2.1 = (w.1, w.2 ++ π) ∨ c'.2.1 = (v.1, v.2 ++ π)) →
        BlockJoin (F ++ G) (cutWires A w v) k k') := by
  intro n h
  induction h with
  | refl =>
      refine ⟨fun k' e => ?_, fun q π e => absurd e (blockIdx_ne_wireIdx k q)⟩
      obtain rfl := blockIdx_inj e
      exact .refl _
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      rcases cutUnion_dual hap e₁ e₂ r.rayRef_eq s.rayRef_eq hd with
        ⟨k₀, c, q, π, hj, hc, hn, hq, hu⟩ | ⟨k₀, c, q, π, hn, hc, hj, hq, hu⟩
      · have hk₀ := ih.1 k₀ hj
        refine ⟨fun k' e => absurd (e.symm.trans hn) (blockIdx_ne_wireIdx k' q),
          fun q' π' e hq' k' p' c' hc' hu' => ?_⟩
        obtain rfl := wireIdx_inj (e.symm.trans hn)
        obtain rfl : π' = π := Option.some.inj (hq'.symm.trans hq)
        have hπ := List.mem_of_getElem? hq
        rcases hu with hu | hu <;> rcases hu' with hu' | hu'
        · obtain ⟨rfl, -⟩ := entry_unique hap e₁ e₂ hc hc' (hu.trans hu'.symm)
          exact hk₀
        · exact hk₀.trans (.rel ⟨_, _, blockWireLink_cutWires_iff.mpr
            ⟨π', hπ, c.1, c'.1, mem_of_entryAt hc hu, mem_of_entryAt hc' hu'⟩⟩)
        · exact hk₀.trans (.symm (.rel ⟨_, _, blockWireLink_cutWires_iff.mpr
            ⟨π', hπ, c'.1, c.1, mem_of_entryAt hc' hu', mem_of_entryAt hc hu⟩⟩))
        · obtain ⟨rfl, -⟩ := entry_unique hap e₁ e₂ hc hc' (hu.trans hu'.symm)
          exact hk₀
      · have hk₀ := ih.2 q π hj hq k₀ _ c hc hu
        refine ⟨fun k' e => ?_, fun q' π' e => absurd (hn.symm.trans e) (blockIdx_ne_wireIdx k₀ q')⟩
        obtain rfl := blockIdx_inj (e.symm.trans hn)
        exact hk₀

include hap e₁ e₂ in
/-- **Two blocks reach each other in the union exactly when the wires join them.** -/
theorem linkReach_iff_blockJoin {k k' : Nat} :
    (cutUnion A w v (blockNet F) (blockNet G)).LinkReach (siteColours (cutSites A w v))
      (blockIdx F k) (blockIdx F k') ↔ BlockJoin (F ++ G) (cutWires A w v) k k' := by
  refine ⟨fun h => (blockJoin_of_linkReach hap e₁ e₂ h).1 k' rfl, fun h => ?_⟩
  unfold BlockJoin at h
  induction h with
  | rel h =>
      obtain ⟨z, z', hwl⟩ := h
      obtain ⟨π, hπ, b₁, b₂, m₁, m₂⟩ := blockWireLink_cutWires_iff.mp hwl
      obtain ⟨p₁, hp₁⟩ := mem_getD_iff_entryAt.mp m₁
      obtain ⟨p₂, hp₂⟩ := mem_getD_iff_entryAt.mp m₂
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hπ
      exact (RawConstellation.LinkReach.single (linked_end hap e₁ e₂ hp₁ hq (.inl rfl))).trans
        (RawConstellation.LinkReach.single (linked_end hap e₁ e₂ hp₂ hq (.inr rfl))).symm
  | refl => exact .refl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

include hap e₁ e₂ in
/-- **A link of the union, read on the blocks**, is a link across a wire or nothing. -/
theorem eqvGen_of_varLink {x y : Nat × Nat}
    (h : VariableLink (cutUnion A w v (blockNet F) (blockNet G)) (siteColours
      (cutSites A w v)) x y) :
    EqvGen' (BlockWireLink (F ++ G) (cutWires A w v)) (unionVar A w F (F ++ G) x)
      (unionVar A w F (F ++ G) y) := by
  obtain ⟨p, p', b, b', ℓ, ℓ', hx, hy, hd⟩ := h
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  rcases cutUnion_dual hap e₁ e₂ hx hy hd with
    ⟨k, c, q, π, hi, hc, hj, hq, hu⟩ | ⟨k, c, q, π, hj, hc, hi, hq, hu⟩
  · simp only at hi hj
    subst hi hj
    have hz : x₂ = c.2.2 := by
      rw [cutUnion_rayRef_block, hc] at hx
      have := (siteRay_inj (Option.some.inj hx)).2.2
      injection this with h
      exact h.symm
    rw [unionVar_block, unionVar_wire, List.getD_eq_getElem?_getD, hq, Option.getD_some]
    have hπ := List.mem_of_getElem? hq
    obtain ⟨k₀, p₀, c₀, hc₀, hu₀, -⟩ := cover_left (G := G) e₁ hπ
    rw [holderOf_eq hap e₁ e₂ hc₀ hu₀, hz]
    rcases hu with hu | hu
    · obtain ⟨rfl, rfl⟩ := entry_unique hap e₁ e₂ hc hc₀ (hu.trans hu₀.symm)
      obtain rfl : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
      exact .refl _
    · exact .symm (.rel (blockWireLink_cutWires_iff.mpr
        ⟨π, hπ, c₀.1, c.1, mem_of_entryAt hc₀ hu₀, mem_of_entryAt hc hu⟩))
  · simp only at hi hj
    subst hi hj
    have hz : y₂ = c.2.2 := by
      rw [cutUnion_rayRef_block, hc] at hy
      have := (siteRay_inj (Option.some.inj hy)).2.2
      injection this with h
      exact h.symm
    rw [unionVar_block, unionVar_wire, List.getD_eq_getElem?_getD, hq, Option.getD_some]
    have hπ := List.mem_of_getElem? hq
    obtain ⟨k₀, p₀, c₀, hc₀, hu₀, -⟩ := cover_left (G := G) e₁ hπ
    rw [holderOf_eq hap e₁ e₂ hc₀ hu₀, hz]
    rcases hu with hu | hu
    · obtain ⟨rfl, rfl⟩ := entry_unique hap e₁ e₂ hc hc₀ (hu.trans hu₀.symm)
      obtain rfl : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
      exact .refl _
    · exact .rel (blockWireLink_cutWires_iff.mpr
        ⟨π, hπ, c₀.1, c.1, mem_of_entryAt hc₀ hu₀, mem_of_entryAt hc hu⟩)

include hap e₁ e₂ in
/-- **Two variables of blocks are merged in the union exactly when the wires link them.** -/
theorem merged_iff_eqvGen {a c : Nat × Nat} :
    Merged (VariableLink (cutUnion A w v (blockNet F) (blockNet G)) (siteColours (cutSites A w v)))
        (blockIdx F a.1, a.2) (blockIdx F c.1, c.2) ↔
      EqvGen' (BlockWireLink (F ++ G) (cutWires A w v)) a c := by
  constructor
  · intro h
    have key : ∀ {x y : Nat × Nat}, Merged (VariableLink (cutUnion A w v (blockNet F) (blockNet G))
        (siteColours (cutSites A w v))) x y →
        EqvGen' (BlockWireLink (F ++ G) (cutWires A w v)) (unionVar A w F (F ++ G) x)
          (unionVar A w F (F ++ G) y) := by
      intro x y h
      induction h with
      | rel h => exact eqvGen_of_varLink hap e₁ e₂ h
      | refl => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih ih' => exact .trans ih ih'
    have := key h
    rwa [unionVar_block, unionVar_block] at this
  · intro h
    induction h with
    | rel h =>
        obtain ⟨π, hπ, b₁, b₂, m₁, m₂⟩ := blockWireLink_cutWires_iff.mp h
        obtain ⟨p₁, hp₁⟩ := mem_getD_iff_entryAt.mp m₁
        obtain ⟨p₂, hp₂⟩ := mem_getD_iff_entryAt.mp m₂
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hπ
        exact .trans (.rel (varLink_end hap e₁ e₂ hp₁ hq (.inl rfl)))
          (.symm (.rel (varLink_end hap e₁ e₂ hp₂ hq (.inr rfl))))
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

include hap e₁ e₂ in
/-- **Every star of the union reaches a block**: a wire reaches the entry at its end at `w`. -/
theorem exists_block_reach (o : (cutUnion A w v (blockNet F) (blockNet G)).Occurrence) :
    ∃ k, k < (F ++ G).length ∧
      (cutUnion A w v (blockNet F) (blockNet G)).LinkReach (siteColours (cutSites A w v))
        (blockIdx F k) o.val := by
  rcases cutUnion_isSome_cases o.property with ⟨k, hk, he⟩ | ⟨q, π, he, hq⟩
  · exact ⟨k, hk, by rw [he]; exact .refl⟩
  · obtain ⟨k, p, c, hc, hu, -⟩ := cover_left (G := G) e₁ (List.mem_of_getElem? hq)
    exact ⟨k, lt_of_entryAt hc, by
      rw [he]; exact .single (linked_end hap e₁ e₂ hc hq (.inl hu))⟩

end Classes

/-! ## The contraction, decoded into blocks -/

section Decode

/-- **The variable of a term**, `0` off the variables. -/
def termVar : Term signature → Nat
  | .var y => y
  | _ => 0

theorem blockNet_siteVariableRays (bs : List Block) : SiteVariableRays (blockNet bs) := fun h => by
  rw [blockNet_rayRef] at h
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c.1, .address c.2.1, c.2.2, rfl⟩

theorem cutUnion_blockNet_siteVariableRays (A : Formula) (w v : SequentVertex) (F G : List Block) :
    SiteVariableRays (cutUnion A w v (blockNet F) (blockNet G)) :=
  siteVariableRays_disjointUnion (siteVariableRays_disjointUnion (blockNet_siteVariableRays F)
    (siteVariableRays_wiring A w v)) (blockNet_siteVariableRays G)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {F G : List Block} {M : Nat}
  (H : SolvableForest (cutUnion A w v (blockNet F) (blockNet G)) (siteColours (cutSites A w v)) M)

/-- **The code of the class of the block `k`**: the index of its star in the contraction. -/
noncomputable def blockCode (k : Nat) : Nat :=
  if h : (cutUnion A w v (blockNet F) (blockNet G) (blockIdx F k)).isSome then
    (forestClass H ⟨blockIdx F k, h⟩).val.val.natCode
  else 0

/-- **The name of a variable of a block**: the variable of its principal image. -/
noncomputable def blockName (a : Nat × Nat) : Nat :=
  termVar (principalSubst hMGU H (blockIdx F a.1) a.2)

theorem blockCode_eq {k : Nat} (hk : k < (F ++ G).length) :
    blockCode H k = (forestClass H ⟨blockIdx F k, cutUnion_isSome_block hk⟩).val.val.natCode := by
  unfold blockCode
  rw [dite_eq_left (cutUnion_isSome_block hk)]

theorem principalSubst_block {k : Nat} (hk : k < (F ++ G).length) (z : Nat) :
    principalSubst hMGU H (blockIdx F k) z = .var (blockName hMGU H (k, z)) := by
  obtain ⟨y, hy⟩
    := principalSubst_var hMGU H (cutUnion_blockNet_siteVariableRays A w v F G)
      (siteColours_le_selectStable _)
    ⟨blockIdx F k, cutUnion_isSome_block hk⟩ z
  unfold blockName
  simp only at hy ⊢
  rw [hy]
  rfl

theorem blockCode_eq_iff_reach {k k' : Nat} (hk : k < (F ++ G).length)
    (hk' : k' < (F ++ G).length) :
    blockCode H k = blockCode H k' ↔
      (cutUnion A w v (blockNet F) (blockNet G)).LinkReach (siteColours (cutSites A w v))
        (blockIdx F k) (blockIdx F k') := by
  rw [blockCode_eq H hk, blockCode_eq H hk']
  exact ⟨fun h =>
      (forestClass_eq_iff H _ _).mp (RayInjectiveCorrectSaturatedDiagram.natCode_injective h),
    fun h => by rw [(forestClass_eq_iff H ⟨blockIdx F k, cutUnion_isSome_block hk⟩
      ⟨blockIdx F k', cutUnion_isSome_block hk'⟩).mpr h]⟩

/-- **A free ray of the union is the ray of an entry off the interface**: the wires and the
entries at the interface have partners. -/
theorem free_ray_entry
    (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) {a : Nat × Nat} {x : Term signature}
    (hx : (cutUnion A w v (blockNet F) (blockNet G)).rayRef a.1 a.2 = some x)
    (hfree : ∀ (c : Nat × Nat) (x' : Term signature),
      (cutUnion A w v (blockNet F) (blockNet G)).rayRef c.1 c.2 = some x' →
        ¬ Dual (siteColours (cutSites A w v)) x x') :
    ∃ k c, a.1 = blockIdx F k ∧ entryAt (F ++ G) k a.2 = some c ∧ x = StaticFusion.blockEntryRay c ∧
      ¬ cutSites A w v (.address c.2.1) := by
  rcases cutUnion_ray_kind hx with ⟨k, c, hk, hc, rfl⟩ | ⟨q, π, -, hq, hxw⟩
  · refine ⟨k, c, hk, hc, rfl, fun hL => ?_⟩
    obtain ⟨c', x', hc', hd⟩ := cutUnion_cover hap e₁ e₂ hx hL
    exact hfree c' x' hc' hd
  · exfalso
    have hπ := List.mem_of_getElem? hq
    rcases hxw with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨c', x', hc', hd⟩ := cutUnion_cover hap e₁ e₂ hx
        (.inl ((formulaSites_iff_route A w).mpr ⟨π, hπ, rfl⟩))
      exact hfree c' x' hc' hd
    · obtain ⟨c', x', hc', hd⟩ := cutUnion_cover hap e₁ e₂ hx
        (.inr ((formulaSites_iff_route A v).mpr ⟨π, hπ, rfl⟩))
      exact hfree c' x' hc' hd

/-- **The frozen principal image of the ray of an entry off the interface** is the ray of the
entry renamed. -/
theorem freeze_principalSubst_entry {k : Nat} (hk : k < (F
    ++ G).length) {c : Bool × SequentVertex × Nat}
    (hℓ : ¬ cutSites A w v (.address c.2.1)) :
    freezeRay (cutSites A w v) (Term.subst (principalSubst hMGU H (blockIdx F k))
      (StaticFusion.blockEntryRay c)) =
      StaticFusion.blockEntryRay (c.1, c.2.1, blockName hMGU H (k, c.2.2)) := by
  have e : Term.subst (principalSubst hMGU H (blockIdx F k)) (StaticFusion.blockEntryRay c) =
      StaticFusion.blockEntryRay (c.1, c.2.1, blockName hMGU H (k, c.2.2)) := by
    unfold StaticFusion.blockEntryRay
    rw [subst_siteRay]
    show siteRay c.1 (.address c.2.1) (principalSubst hMGU H (blockIdx F k) c.2.2) = _
    rw [principalSubst_block hMGU H hk]
  rw [e]
  exact freezeRay_of_not_selected fun hs => hℓ ((hasSelectedColour_siteRay_iff (.var _)).mp hs)

include H in
/-- **The frozen contraction has bounded support**: its stars are the classes, each the class of a
star of the union. -/
theorem frozen_supportBelow :
    ∃ M', (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).SupportBelow M' := by
  refine ⟨((((occList (cutUnion A w v (blockNet F) (blockNet G)) M).map (forestClass H)).map
    fun d => d.val.val.natCode).max?.getD 0 + 1), fun k hk => ?_⟩
  unfold frozenContraction freeze at hk
  rw [isSome_mapRays] at hk
  exact supportBelow_ofFamily (fun d => by
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    exact List.mem_map_of_mem (mem_occList H.support o)) k hk

/-- **The block of a ray of the frozen contraction**: the ray of an entry off the interface, its
variable renamed, in a block of the star's class. -/
theorem frozen_ray_entry (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) {k p : Nat} {y : Term signature}
    (hy : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).rayRef k p = some y) :
    ∃ kb pb c, entryAt (F ++ G) kb pb = some c ∧ ¬ cutSites A w v (.address c.2.1) ∧
      blockCode H kb = k ∧ y = StaticFusion.blockEntryRay (c.1, c.2.1, blockName hMGU H (kb, c.2.2))
        := by
  obtain ⟨o, a, x, hk, hr, hx, hfree, rfl⟩ := frozenContraction_ray_origin hMGU H hy
  obtain ⟨kb, c, ha, hc, rfl, hℓ⟩ := free_ray_entry hap e₁ e₂ hx hfree
  have hkb := lt_of_entryAt hc
  refine ⟨kb, a.2, c, hc, hℓ, ?_, by rw [ha]; exact freeze_principalSubst_entry hMGU H hkb hℓ⟩
  rw [← hk, blockCode_eq H hkb]
  have hr' := hr.symm
  rw [ha] at hr'
  rw [(forestClass_eq_iff H _ o).mpr hr']

include H in
/-- **Every ray of the frozen contraction is the ray of an entry.** -/
theorem frozen_ray_blockRay (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) {k p : Nat} {y : Term signature}
    (hy : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).rayRef k p = some y) :
    ∃ c, y = StaticFusion.blockEntryRay c := by
  obtain ⟨-, -, c, -, -, -, rfl⟩ := frozen_ray_entry hMGU H hap e₁ e₂ hy
  exact ⟨_, rfl⟩

include H in
/-- **The rays of one star of the frozen contraction are at distinct addresses**: they are free
rays of the union at distinct ports, each the ray of an entry, and one entry is at each
address. -/
theorem frozen_ray_address_inj (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) {k p p' : Nat}
    {y y' : Term signature}
    (hy : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).rayRef k p = some y)
    (hy' : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).rayRef k p' = some y')
    (hu : (rayDecode y).2.1 = (rayDecode y').2.1) : p = p' := by
  unfold frozenContraction freeze at hy hy'
  rw [RawConstellation.rayRef_mapRays] at hy hy'
  obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨y₀', hy₀', rfl⟩ := Option.map_eq_some_iff.mp hy'
  obtain ⟨d, q, x, hd, rfl, hx, rfl, hfree⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H hy₀
  obtain ⟨d', q', x', hd', rfl, hx', rfl, hfree'⟩
    := exists_freeRayRef_of_contracted_rayRef hMGU H hy₀'
  obtain rfl : d = d' := RayInjectiveCorrectSaturatedDiagram.natCode_injective (hd.trans hd'.symm)
  obtain ⟨kb, c, ha, hc, rfl, hℓ⟩ := free_ray_entry hap e₁ e₂ hx fun b z hz => hfree b z hz
  obtain ⟨kb', c', ha', hc', rfl, hℓ'⟩ := free_ray_entry hap e₁ e₂ hx' fun b z hz => hfree' b z hz
  rw [ha, freeze_principalSubst_entry hMGU H (lt_of_entryAt hc) hℓ, ha',
    freeze_principalSubst_entry hMGU H (lt_of_entryAt hc') hℓ'] at hu
  unfold StaticFusion.blockEntryRay at hu
  rw [rayDecode_siteRay, rayDecode_siteRay] at hu
  obtain ⟨rfl, hp⟩ := entry_unique hap e₁ e₂ hc hc' hu
  exact (freeRayRef_inj H (Prod.ext (ha.trans ha'.symm) hp)).2

end Decode

/-! ## The decoded contraction is a fusion -/

section Fusion

theorem entryAt_eq_getElem?_getD (bs : List Block) (k i : Nat) :
    entryAt bs k i = (bs.getD k [])[i]? := by
  unfold entryAt
  rw [List.getD_eq_getElem?_getD]
  cases bs[k]? <;> simp

theorem mem_compEntries {bs : List Block} {W : List Wire} {f : Nat → Nat} {ν : Nat × Nat → Nat}
    {i : Nat} {e : Bool × SequentVertex × Nat} :
    e ∈ compEntries bs W f ν i ↔ ∃ k, k < bs.length ∧ f k = i ∧ ∃ c ∈ bs.getD k [],
      ¬ AtEnd W c.2.1 ∧ (c.1, c.2.1, ν (k, c.2.2)) = e := by
  unfold compEntries
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨k, ⟨hk, hf⟩, c, ⟨hc, hn⟩, rfl⟩
    exact ⟨k, hk, hf, c, hc, by simpa using hn, rfl⟩
  · rintro ⟨k, hk, hf, c, hc, hn, rfl⟩
    exact ⟨k, ⟨hk, hf⟩, c, ⟨hc, by simpa using hn⟩, rfl⟩

theorem codes_nodup {σ : Signature} (Φ : RawConstellation σ) (M : Nat) :
    ((occList Φ M).map Subtype.val).Nodup :=
  List.pairwise_map.mpr ((occList_nodup Φ M).imp fun h e => h (Subtype.ext e))

theorem idxOf_eq_iff_getElem {l : List Nat} (hnd : l.Nodup) {x i : Nat} (hx : x ∈ l)
    (hi : i < l.length) : l.idxOf x = i ↔ l[i] = x := by
  constructor
  · rintro rfl
    exact List.getElem_idxOf _
  · rintro rfl
    exact hnd.idxOf_getElem i hi

theorem idxOf_inj_of_mem {l : List Nat} {x y : Nat} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have ex : l[l.idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]
  have ey : l[l.idxOf y]? = some y := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hy), List.getElem_idxOf]
  rw [h] at ex
  exact Option.some.inj (ex.symm.trans ey)

theorem getElem_decodeBlocks {Φ : RawConstellation signature} {M i : Nat}
    (hi : i < (decodeBlocks Φ M).length) :
    (decodeBlocks Φ M)[i] = starBlock (Φ.starAt ((occList Φ M)[i]'(by
      rwa [length_decodeBlocks] at hi))) := by
  simp only [decodeBlocks, List.getElem_map]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
  (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) {M : Nat}
  (H : SolvableForest (cutUnion A w v (blockNet F) (blockNet G)) (siteColours (cutSites A w v)) M)

include hap e₁ e₂ in
/-- **The entries of a block are at distinct addresses.** -/
theorem getD_pairwise_address (k : Nat) :
    ((F ++ G).getD k []).Pairwise fun c c' => c.2.1 ≠ c'.2.1 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have h₁ : entryAt (F ++ G) k i = some ((F ++ G).getD k [])[i] := by
    rw [entryAt_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have h₂ : entryAt (F ++ G) k j = some ((F ++ G).getD k [])[j] := by
    rw [entryAt_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact absurd (entry_unique hap e₁ e₂ h₁ h₂ e).2 (Nat.ne_of_lt hij)

include hap e₁ e₂ in
/-- **The entries of a component, off the wire ends, are distinct**: one entry at each address. -/
theorem compEntries_nodup (f : Nat → Nat) (ν : Nat × Nat → Nat) (i : Nat) :
    (compEntries (F ++ G) (cutWires A w v) f ν i).Nodup := by
  unfold compEntries
  refine List.pairwise_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
  · refine List.pairwise_map.mpr ?_
    refine (List.Pairwise.filter _ (getD_pairwise_address hap e₁ e₂ k)).imp ?_
    intro c c' h e
    exact h (congrArg (fun x => x.2.1) e)
  · refine (List.Pairwise.filter _ List.nodup_range).imp ?_
    intro k₁ k₂ hne x hx y hy hxy
    obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hy
    exact hne (mem_unique hap e₁ e₂ (List.mem_filter.mp hc₁).1 (List.mem_filter.mp hc₂).1
      (congrArg (fun x => x.2.1) hxy)).1

/-- **The star of the class of a block is a star of the frozen contraction.** -/
theorem frozen_isSome_blockCode {k : Nat} (hk : k < (F ++ G).length) :
    (frozenContraction hMGU (cutSites A w v) (cutUnion A w v (blockNet F) (blockNet G))
      (blockCode H k)).isSome := by
  unfold frozenContraction freeze
  rw [isSome_mapRays, blockCode_eq H hk,
    contracted_code]
  rfl

include hap e₁ e₂ in
/-- **Every star of the frozen contraction is the star of the class of a block.** -/
theorem frozen_star_blockCode
    (o : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).Occurrence) :
    ∃ k, k < (F ++ G).length ∧ blockCode H k = o.val := by
  have ho : (contracted hMGU (cutUnion A w v (blockNet F) (blockNet G))
      (siteColours (cutSites A w v)) o.val).isSome := by
    have := o.property
    unfold frozenContraction freeze at this
    rwa [isSome_mapRays] at this
  obtain ⟨o₀, he⟩ := (contracted_one_star_per_component hMGU H).1 ⟨o.val, ho⟩
  obtain ⟨k, hk, hr⟩ := exists_block_reach hap e₁ e₂ o₀
  refine ⟨k, hk, ?_⟩
  rw [blockCode_eq H hk, (forestClass_eq_iff H ⟨blockIdx F k, cutUnion_isSome_block hk⟩ o₀).mpr hr]
  exact congrArg Subtype.val he

include hap e₁ e₂ H in
/-- **The decoded frozen contraction is a fusion of the blocks along the wires of the cut**: its
stars are the classes of the union, one per component of the blocks and the wires; each holds the
rays of its blocks off the interface; the principal images name the variables, merged exactly
along the wires. -/
theorem isFusion_decode {M' : Nat}
    (hM' : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))).SupportBelow M') :
    IsFusion (cutWires A w v) (F ++ G) (decodeBlocks (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))) M') := by
  have hnd := codes_nodup (frozenContraction hMGU (cutSites A w v)
    (cutUnion A w v (blockNet F) (blockNet G))) M'
  have hmem : ∀ {k}, k < (F ++ G).length → blockCode H k ∈ (occList (frozenContraction hMGU
      (cutSites A w v) (cutUnion A w v (blockNet F) (blockNet G))) M').map Subtype.val :=
    fun hk => List.mem_map_of_mem (f := Subtype.val)
      (mem_occList hM' ⟨_, frozen_isSome_blockCode hMGU H hk⟩)
  refine ⟨fun k => ((occList (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v (blockNet F) (blockNet G))) M').map Subtype.val).idxOf (blockCode H k),
    blockName hMGU H, fun k hk => ?_, fun i hi => ?_, fun k hk k' hk' => ?_,
    fun a c ha hc hf => ?_, fun i hi => ?_⟩
  · rw [length_decodeBlocks, ← List.length_map (f := Subtype.val)]
    exact List.idxOf_lt_length_of_mem (hmem hk)
  · rw [length_decodeBlocks] at hi
    obtain ⟨k, hk, hc⟩ := frozen_star_blockCode hMGU hap e₁ e₂ H
      ((occList (frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v (blockNet F) (blockNet G))) M')[i])
    refine ⟨k, hk, (idxOf_eq_iff_getElem hnd (hmem hk) (by simpa using hi)).mpr ?_⟩
    rw [List.getElem_map, hc]
  · show _ = _ ↔ _
    constructor
    · intro h
      exact (linkReach_iff_blockJoin hap e₁ e₂).mp
        ((blockCode_eq_iff_reach H hk hk').mp (idxOf_inj_of_mem (hmem hk) (hmem hk') h))
    · intro h
      dsimp only
      rw [(blockCode_eq_iff_reach H hk hk').mpr ((linkReach_iff_blockJoin hap e₁ e₂).mpr h)]
  · have hcode : blockCode H a.1 = blockCode H c.1 := idxOf_inj_of_mem (hmem ha) (hmem hc) hf
    have hr := (blockCode_eq_iff_reach H ha hc).mp hcode
    have ha' := principalSubst_block hMGU H ha a.2
    have hc' := principalSubst_block hMGU H hc c.2
    rw [← merged_iff_eqvGen hap e₁ e₂,
      ← principalSubst_eq_iff_merged hMGU H (cutUnion_blockNet_siteVariableRays A w v F G)
        (siteColours_le_selectStable _)
        (o := ⟨blockIdx F a.1, cutUnion_isSome_block ha⟩)
        (o' := ⟨blockIdx F c.1, cutUnion_isSome_block hc⟩) hr]
    show _ ↔ principalSubst hMGU H (blockIdx F a.1) a.2 = principalSubst hMGU H (blockIdx F c.1) c.2
    rw [ha', hc']
    exact ⟨fun h => by rw [h], fun h => by injection h⟩
  · have hi' : i < (occList (frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v (blockNet F) (blockNet G))) M').length := by
      rwa [length_decodeBlocks] at hi
    have hout : ((decodeBlocks (frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v (blockNet F) (blockNet G))) M')[i]).Nodup := by
      rw [getElem_decodeBlocks hi]
      unfold starBlock
      refine pairwise_ofFn fun p p' hpp' heq => ?_
      have := frozen_ray_address_inj hMGU H hap e₁ e₂ (rayRef_starAt _ p) (rayRef_starAt _ p')
        (congrArg (fun x => x.2.1) heq)
      exact absurd (Fin.ext this) (Fin.ne_of_lt hpp')
    rw [List.perm_ext_iff_of_nodup hout (compEntries_nodup hap e₁ e₂ _ _ i)]
    intro e
    rw [mem_decodeBlocks hi, mem_compEntries]
    have hci : ((occList (frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v (blockNet F) (blockNet G))) M').map Subtype.val)[i]'(by simpa using hi') =
        ((occList (frozenContraction hMGU (cutSites A w v)
          (cutUnion A w v (blockNet F) (blockNet G))) M')[i]).val := List.getElem_map _
    constructor
    · rintro ⟨p, y, hy, rfl⟩
      obtain ⟨kb, pb, c, hc, hℓ, hcode, rfl⟩ := frozen_ray_entry hMGU H hap e₁ e₂ hy
      have hkb := lt_of_entryAt hc
      refine ⟨kb, hkb, ?_, c, mem_getD_iff_entryAt.mpr ⟨pb, hc⟩,
        fun h => hℓ (atEnd_cutWires_iff.mp h), ?_⟩
      · exact (idxOf_eq_iff_getElem hnd (hmem hkb) (by simpa using hi')).mpr (hci.trans hcode.symm)
      · unfold StaticFusion.blockEntryRay
        rw [rayDecode_siteRay]
    · rintro ⟨k, hk, hf, c, hc, hn, rfl⟩
      obtain ⟨pb, hpb⟩ := mem_getD_iff_entryAt.mp hc
      have hx : (cutUnion A w v (blockNet F) (blockNet G)).rayRef (blockIdx F k, pb).1
          (blockIdx F k, pb).2 = some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
        show _ = _
        rw [cutUnion_rayRef_block, hpb]
        rfl
      obtain ⟨p, hp⟩ :=
        frozenContraction_free_ray hMGU H hx (fun h => hn (atEnd_cutWires_iff.mpr h))
      have hcode : blockCode H k = ((occList (frozenContraction hMGU (cutSites A w v)
          (cutUnion A w v (blockNet F) (blockNet G))) M')[i]).val := by
        rw [← hci]
        exact ((idxOf_eq_iff_getElem hnd (hmem hk) (by simpa using hi')).mp hf).symm
      refine ⟨p, siteRay c.1 (.address c.2.1) (principalSubst hMGU H (blockIdx F k) c.2.2), ?_, ?_⟩
      · rw [← hcode, blockCode_eq H hk]
        exact hp
      · rw [principalSubst_block hMGU H hk, rayDecode_siteRay]

include hap e₁ e₂ in
/-- **The contraction of the union of the cut, decoded, is a fusion of the blocks**, and presents
the frozen contraction. -/
theorem exists_fusion_presents :
    ∃ out, IsFusion (cutWires A w v) (F ++ G) out ∧
      (blockNet out).PresentationEquivalent (frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v (blockNet F) (blockNet G))) := by
  have hX : placed ((A, w) :: Γ) (blockNet F) := e₁ ▸ (N₁.signTested (placedApart_cutLeft hap)).1
  have hY : placed ((A.dual, v) :: Δ) (blockNet G) :=
    e₂ ▸ (N₂.signTested (placedApart_cutRight hap)).1
  obtain ⟨⟨M, H⟩, -⟩ := wiredCut_contraction hMGU hap hX hY
  obtain ⟨M', hM'⟩ := frozen_supportBelow hMGU H
  exact ⟨_, isFusion_decode hMGU hap e₁ e₂ H hM',
    decodeBlocks_presentationEquivalent hM' fun hy => frozen_ray_blockRay hMGU H hap e₁ e₂ hy⟩

end Fusion

/-! ## Static fusion presents the execution of the cut -/

section Execution

/-- **`~ps` is presentation equivalence on constellations with no plain ray.** -/
theorem presentationEquivalent_of_plainSite {Φ Φ' : RawConstellation signature}
    (h : PlainSiteEquivalent Φ Φ')
    (hΦ : ∀ {k p : Nat} {x : Term signature}, Φ.rayRef k p = some x → ¬ PlainTerm x)
    (hΦ' : ∀ {k p : Nat} {x : Term signature}, Φ'.rayRef k p = some x → ¬ PlainTerm x) :
    Φ.PresentationEquivalent Φ' := by
  have e : Φ.mapRays forgetSite = Φ :=
    TranscendentalSyntax.MLL.mapRays_eq_self fun r => forgetSite_of_not_plain (hΦ r.rayRef_eq)
  have e' : Φ'.mapRays forgetSite = Φ' :=
    TranscendentalSyntax.MLL.mapRays_eq_self fun r => forgetSite_of_not_plain (hΦ' r.rayRef_eq)
  unfold PlainSiteEquivalent at h
  rwa [e, e'] at h

theorem blockNet_noPlain {bs : List Block} {k p : Nat} {x : Term signature}
    (hx : (blockNet bs).rayRef k p = some x) : ¬ PlainTerm x := by
  rw [blockNet_rayRef] at hx
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact siteRay_not_plain

theorem ofList_entryAt {bs : List Block} {b : Block} {c : Bool × SequentVertex × Nat}
    (hb : b ∈ bs) (hc : c ∈ b) : ∃ m p, entryAt bs m p = some c := by
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hc
  exact ⟨m, p, by unfold entryAt; rw [hm]; exact hp⟩

theorem lt_of_placedSites_rootPlacement {Γ : List Formula} {u : SequentVertex}
    (h : placedSites (rootPlacement Γ 0) (.address u)) : u.1 < Γ.length := by
  obtain ⟨c, hc, hs⟩ := h
  obtain ⟨j, hj, hΓ⟩ := mem_rootPlacement Γ 0 hc
  obtain ⟨ρ, hρ⟩ := formulaSites_below c.1 c.2 hs
  have := congrArg Prod.fst (StableSite.address.inj hρ)
  rw [hj] at this
  simp only [Nat.zero_add] at this
  rw [this]
  exact (List.getElem?_eq_some_iff.mp hΓ).1

/-- **A block list at the roots, named**: the relocation of the naming moves each address below a
root by `permAddr`. -/
theorem named_blockNet {Γ : List Formula} {Q : List (Formula × Nat)} (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) {bs : List Block}
    (hbs : ∀ b ∈ bs, ∀ c ∈ b, c.2.1.1 < Γ.length) :
    named Q (blockNet bs) = blockNet (bs.map (Block.move (permAddr Q))) := by
  have hm :=
    movesPlacement_congr (named_moves' hQ hn) (rootPlacement_eq_rootsAt Γ 0).symm rfl
  have hlen : Q.length = Γ.length := by rw [← hQ, List.length_map]
  unfold named blockNet
  refine relocate_blocks fun b hb c hc => ?_
  have hlt := hbs b hb c hc
  obtain ⟨s, ⟨k, π⟩, z⟩ := c
  have hk : k < Q.length := hlen ▸ hlt
  rw [movesPlacement_root hm hlt (c' := (Q[k].1, ((Q[k].2, []) : SequentVertex)))
    (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk]) π]
  simp [permAddr, List.getElem?_eq_getElem hk]

/-- **The blocks of a G-net presenting a block net are at its leaves.** -/
theorem blocks_lt_of_gnet {Γ : List Formula} {N : GNet (rootPlacement Γ 0)} {bs : List Block}
    (e : N.stars = blockNet bs) : ∀ b ∈ bs, ∀ c ∈ b, c.2.1.1 < Γ.length := by
  intro b hb c hc
  obtain ⟨m, p, hmp⟩ := ofList_entryAt hb hc
  have hr : N.stars.rayRef m p = some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
    rw [e, blockNet_rayRef, hmp]
    rfl
  exact lt_of_placedSites_rootPlacement (GNet.ray N hr).2.1

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Composition respects presentations** in both arguments, on representatives. -/
theorem repComp_congr {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {g g' f f' : RawConstellation signature} (hg : g.PresentationEquivalent g')
    (hf : f.PresentationEquivalent f') :
    (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f).PresentationEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') := by
  obtain ⟨eg⟩ := hg
  obtain ⟨ef⟩ := hf
  exact wiredCut_congr_equivalent hMGU
    ⟨mapRays_equiv (g := (moveRel _ _).ray)
      (fun π t => rename_relocateRay π.forward t) ef⟩
    ⟨mapRays_equiv (g := (moveRel _ _).ray)
      (fun π t => rename_relocateRay π.forward t) eg⟩

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
  (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G)

include hap e₁ e₂ in
/-- **The core: the static fusion of the blocks of two G-nets along the cut presents the frozen
contraction of the union** (the blocks, the cut's wires and the blocks). -/
theorem fuseBlocks_presents_frozenContraction :
    (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).PresentationEquivalent
      (frozenContraction hMGU (cutSites A w v) (cutUnion A w v (blockNet F) (blockNet G))) := by
  obtain ⟨out, hfus, hpres⟩ := exists_fusion_presents hMGU hap e₁ e₂
  exact presentationEquivalent_trans
    (fusionLaws.bridge _ _ (fusionLaws.unique _ _ _ _ (isFusion_fuseBlocks _ _) hfus)) hpres

include hap e₁ e₂ in
/-- **Static fusion presents the wired cut** of two G-nets given by blocks, at any apart
placement. -/
theorem fuseBlocks_presents_wiredCut :
    (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).PresentationEquivalent
      (wiredCut hMGU A w v (blockNet F) (blockNet G)) := by
  have hX : placed ((A, w) :: Γ) (blockNet F) := e₁ ▸ (N₁.signTested (placedApart_cutLeft hap)).1
  have hY : placed ((A.dual, v) :: Δ) (blockNet G) :=
    e₂ ▸ (N₂.signTested (placedApart_cutRight hap)).1
  exact presentationEquivalent_trans (fuseBlocks_presents_frozenContraction hMGU hap e₁ e₂)
    (presentationEquivalent_symm (wiredCut_contraction hMGU hap hX hY).2)

include hap e₁ e₂ in
/-- **Static fusion presents `GNet.comp`**, the G-net of the wired cut. -/
theorem fuseBlocks_presents_comp :
    (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).PresentationEquivalent
      (GNet.comp hMGU hap N₁ N₂).stars := by
  obtain ⟨-, -, hps, -⟩ := gnetComp_fusedBlocks hMGU hap N₁ N₂
  rw [e₁, e₂] at hps
  refine presentationEquivalent_of_plainSite ?_ blockNet_noPlain (GNet.stars_not_plain _)
  exact (PlainSiteEquivalent.of_equivalent
    (fuseBlocks_presents_frozenContraction hMGU hap e₁ e₂)).trans hps.symm

end Execution

/-! ## Namings, cells and casts -/

section Namings

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The net of a cut-free derivation, named**, is the net of its blocks moved by the naming. -/
theorem named_net {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) {Q : List (Formula × Nat)}
    (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup) :
    named Q d.net = blockNet (d.blocks.map (Block.move (permAddr Q))) :=
  named_blockNet hQ hn (GDeriv.blocks_lt d hd)

include hMGU in
/-- **A G-net at the roots, presented by the blocks of its cells and named at its place in a
composite**, is a G-net at that place whose stars are the named blocks. -/
theorem exists_named_gnet {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {Θ : Placement}
    {Q : List (Formula × Nat)} (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup)
    (hp : (rootsAt Q).Perm Θ) :
    ∃ N' : GNet Θ, N'.stars = blockNet ((N.cells.map toBlock).map (Block.move (permAddr Q))) := by
  let N'' := N.ofPresentationEquivalent (GNetStaticComposition.cells_presents N)
  have hbs : ∀ b ∈ N.cells.map toBlock, ∀ c ∈ b, c.2.1.1 < Γ.length :=
    blocks_lt_of_gnet (N := N'') rfl
  have hst := (isSignTestedArrow_closed hMGU).perm hp
    ((isSignTestedArrow_closed hMGU).named_over hMGU (GNet.over N'') hQ hn)
  refine ⟨GNet.ofSignTested hst.1 hst.2, ?_⟩
  show erasePlain (named Q N''.stars) = _
  rw [GNet.ofPresentationEquivalent_stars, named_blockNet hQ hn hbs]
  exact erasePlain_eq_self_of_not_plain fun _ _ _ hx => blockNet_noPlain hx

/-- **A list at a position**: its prefix, the entry, its suffix. -/
theorem split_at {L : List Formula} {k : Nat} (hk : k < L.length) :
    L = L.take k ++ L[k] :: L.drop (k + 1) := by
  conv => lhs; rw [← List.take_append_drop k L]
  rw [List.drop_eq_getElem_cons hk]

/-- **The net of a generalised axiom is its star.** -/
theorem GDeriv.net_ax (e : List GEntry) (h : GAxiom e) : (GDeriv.ax e h).net = gStar e := by
  show RawConstellation.ofList _ = RawConstellation.ofList _
  congr 1
  simp only [GDeriv.blocks, List.map_cons, List.map_nil, netBlockStar, List.map_ofFn]
  rw [← listStar_ofFn ⟨e.length, _⟩]
  rfl

end Namings

/-! ## One wire between two blocks -/

section Atomic

/-- **A block whose entries are at distinct addresses has one entry at the address of one of
them.** -/
theorem countP_address_eq_one {l : Block} {u : SequentVertex}
    (hpw : l.Pairwise fun c c' => c.2.1 ≠ c'.2.1) {c : Bool × SequentVertex × Nat} (hc : c ∈ l)
    (hcu : c.2.1 = u) : l.countP (fun c => c.2.1 = u) = 1 := by
  rw [List.countP_eq_length_filter]
  have hpf := hpw.filter (fun c => c.2.1 = u)
  have hall : ∀ x ∈ l.filter (fun c => c.2.1 = u), x.2.1 = u := fun x hx => by
    simpa using (List.mem_filter.mp hx).2
  have hcf : c ∈ l.filter (fun c => c.2.1 = u) :=
    List.mem_filter.mpr ⟨hc, by simpa using hcu⟩
  generalize l.filter (fun c => c.2.1 = u) = m at hpf hall hcf
  match m, hpf, hall, hcf with
  | [], _, _, h => cases h
  | [_], _, _, _ => rfl
  | x :: y :: _, hp, ha, _ =>
      exact absurd ((ha x (by simp)).trans (ha y (by simp)).symm)
        (List.rel_of_pairwise_cons hp (by simp))

/-- **The block of a generalised axiom**: each entry at its root. -/
def axBlock (e : List GEntry) : Block :=
  List.ofFn fun p : Fin e.length => ((e.get p).1, ((p.val, []) : SequentVertex), (e.get p).2.2)

/-- **A literal of a generalised axiom has one leaf, at its root.** -/
theorem leafRoutes_sequent {e : List GEntry} {k : Nat} (hk : k < (GAxiom.sequent e).length) :
    (GAxiom.sequent e)[k].leafRoutes = [[]] := by
  have hk' : k < e.length := by simpa [GAxiom.sequent] using hk
  simp only [GAxiom.sequent, List.getElem_map]
  cases e[k].1 <;> rfl

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
  {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {b₁ b₂ : Block}
  (e₁ : N₁.stars = blockNet [b₁]) (e₂ : N₂.stars = blockNet [b₂])

include hap e₁ e₂ in
/-- **Two one-block G-nets cut along a literal fuse into one block** (F5): the fusion along the
cut's one wire is the merge of the two blocks along it, up to presentation. Each block holds its
end once, by coverage and one ray per leaf, and the other end not at all. -/
theorem fuseBlocks_atomic (hA : A.leafRoutes = [[]]) :
    BlocksPresEquiv (fuseBlocks (cutWires A w v) ([b₁] ++ [b₂])) [blockMerge w v b₁ b₂] := by
  have hW : cutWires A w v = [(w, v)] := by
    unfold cutWires
    rw [hA]
    simp
  have hπ : ([] : List Branch) ∈ A.leafRoutes := by
    rw [hA]
    exact List.mem_singleton.mpr rfl
  obtain ⟨k₁, p₁, c₁, hc₁, hu₁, hk₁⟩ := cover_left (G := [b₂]) e₁ hπ
  obtain ⟨k₂, p₂, c₂, hc₂, hu₂, hk₂⟩ := cover_right (F := [b₁]) e₂ hπ
  have hk₂' := lt_of_entryAt hc₂
  simp only [List.length_cons, List.length_nil, List.length_append] at hk₁ hk₂ hk₂'
  obtain rfl : k₁ = 0 := by omega
  obtain rfl : k₂ = 1 := by omega
  simp only [List.append_nil] at hu₁ hu₂
  have m₁ : c₁ ∈ ([b₁] ++ [b₂]).getD 0 [] := mem_getD_iff_entryAt.mpr ⟨p₁, hc₁⟩
  have m₂ : c₂ ∈ ([b₁] ++ [b₂]).getD 1 [] := mem_getD_iff_entryAt.mpr ⟨p₂, hc₂⟩
  have hat := fusionLaws.atomic w v b₁ b₂
    (countP_address_eq_one (getD_pairwise_address hap e₁ e₂ 0) m₁ hu₁)
    (fun c hc e => absurd (mem_unique hap e₁ e₂ (k := 1) hc m₁ (e.trans hu₁.symm)).1 (by omega))
    (countP_address_eq_one (getD_pairwise_address hap e₁ e₂ 1) m₂ hu₂)
    (fun c hc e => absurd (mem_unique hap e₁ e₂ (k := 0) hc m₂ (e.trans hu₂.symm)).1 (by omega))
  rw [hW]
  exact fusionLaws.unique _ _ _ _ (isFusion_fuseBlocks _ _) hat

end Atomic

end CompositionExecution

open CompositionExecution

/-! ## The operands' G-nets of a cut of derivations -/

section OperandNets

/-- **Every ray of a derivation's net is a site ray.** -/
theorem GDeriv.net_siteRay {Γ : List Formula} (d : GDeriv Γ) {k p : Nat} {x : Term signature}
    (hx : d.net.rayRef k p = some x) : ∃ b ℓ t, x = siteRay b ℓ t := by
  have hk := RawConstellation.isSome_of_rayRef hx
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  rw [rayRef_of_some hs] at hx
  split at hx
  · obtain ⟨b, -, rfl⟩ : ∃ b ∈ d.blocks, netBlockStar b = s :=
      List.mem_map.mp (List.mem_of_getElem? (show (d.blocks.map netBlockStar)[k]? = some s from hs))
    obtain rfl := Option.some.inj hx
    simp only [netBlockStar, listStar, Fin.getElem_fin, List.getElem_map]
    exact ⟨_, _, _, rfl⟩
  · cases hx

/-- **A named net has no plain ray**: a naming relocates site rays to site rays. -/
theorem GDeriv.named_net_noPlain {Γ : List Formula} (d : GDeriv Γ) (Q : List (Formula × Nat))
    {k p : Nat} {x : Term signature} (hx : (named Q d.net).rayRef k p = some x) :
    ¬ PlainTerm x := by
  have e : (named Q d.net).rayRef k p =
      (d.net.rayRef k p).map (moveRel (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q)).ray :=
    RawConstellation.rayRef_mapRays _ _ k p
  rw [e] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨b, ℓ, t, rfl⟩ := d.net_siteRay hy
  rw [relocate_siteRay]
  exact siteRay_not_plain

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

include hMGU in
/-- **The net of `d₁`, named at its place in a composite along `A`, is sign-tested.** -/
theorem leftNamed_isSignTestedArrow (Ψ₁ Ψ₂ : List Formula) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂))
    (h₁ : d₁.CutFree) :
    IsSignTestedArrow ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
      rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length)) (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) d₁.net) :=
  (isSignTestedArrow_closed hMGU).perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    ((isSignTestedArrow_closed hMGU).named_over hMGU (d₁.interp_eq_net hMGU h₁).1
      (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))

include hMGU in
/-- **And the net of `d₂`, named at its place.** -/
theorem rightNamed_isSignTestedArrow (Δ₁ Δ₂ : List Formula) (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) :
    IsSignTestedArrow ((A.dual, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
      rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
        Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)))
      (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) d₂.net) :=
  (isSignTestedArrow_closed hMGU).perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    ((isSignTestedArrow_closed hMGU).named_over hMGU (d₂.interp_eq_net hMGU h₂).1
      (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))

/-- **The G-net of the first operand of a composite**, at its place: the net of `d₁`, named. -/
noncomputable def leftGNet (Ψ₁ Ψ₂ : List Formula) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂))
    (h₁ : d₁.CutFree) :
    GNet ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
      rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length)) :=
  GNet.ofSignTested (leftNamed_isSignTestedArrow hMGU Ψ₁ Ψ₂ d₁ h₁).1
    (leftNamed_isSignTestedArrow hMGU Ψ₁ Ψ₂ d₁ h₁).2

/-- **The G-net of the second operand**, at its place: the net of `d₂`, named. -/
noncomputable def rightGNet (Δ₁ Δ₂ : List Formula) (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) :
    GNet ((A.dual, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
      rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
        Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length))) :=
  GNet.ofSignTested (rightNamed_isSignTestedArrow hMGU Δ₁ Δ₂ d₂ h₂).1
    (rightNamed_isSignTestedArrow hMGU Δ₁ Δ₂ d₂ h₂).2

/-- **Its stars are the named net itself**: it has no plain ray. -/
theorem leftGNet_stars (Ψ₁ Ψ₂ : List Formula) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    (leftGNet hMGU Ψ₁ Ψ₂ d₁ h₁).stars = named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) d₁.net :=
  erasePlain_eq_self_of_not_plain fun _ _ _ hx => d₁.named_net_noPlain _ hx

theorem rightGNet_stars (Δ₁ Δ₂ : List Formula) (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) :
    (rightGNet hMGU Δ₁ Δ₂ d₂ h₂).stars = named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) d₂.net :=
  erasePlain_eq_self_of_not_plain fun _ _ _ hx => d₂.named_net_noPlain _ hx

end OperandNets

/-! ## The headline theorems: derivations, G-nets at the roots, and two generalised axioms -/

section Headline

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

/-- **C = E for cut-free derivations, up to presentation**: the static composite of their blocks
presents the executed composite of their nets, the wired cut after naming (`repComp`). -/
theorem fuseCut_blocks_presents_repComp (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks)).PresentationEquivalent
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) := by
  have e₁ := (leftGNet_stars hMGU Ψ₁ Ψ₂ d₁ h₁).trans
    (named_net d₁ h₁ (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have e₂ := (rightGNet_stars hMGU Δ₁ Δ₂ d₂ h₂).trans
    (named_net d₂ h₂ (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have h := fuseBlocks_presents_wiredCut hMGU (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) e₁ e₂
  rw [repComp_eq, named_net d₁ h₁ (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂),
    named_net d₂ h₂ (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)]
  exact h

/-- **C = E for cut-free derivations** (for `composition_execution`): the static composite of their
blocks is `~ps` the executed composite of their nets. -/
theorem fuseCut_blocks_plainSite_repComp (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    PlainSiteEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks))
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) :=
  PlainSiteEquivalent.of_equivalent (fuseCut_blocks_presents_repComp hMGU d₂ h₂ d₁ h₁)

/-- **C = E for G-nets at the roots, up to presentation**: the static composite of the blocks of
their cells presents the executed composite of their stars. -/
theorem fuseCut_presents_repComp
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock)
      (N₁.cells.map toBlock))).PresentationEquivalent
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ N₂.stars N₁.stars) := by
  obtain ⟨L₁, e₁⟩ := exists_named_gnet hMGU N₁ (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
  obtain ⟨L₂, e₂⟩ := exists_named_gnet hMGU N₂ (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
  have h := fuseBlocks_presents_wiredCut hMGU (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) e₁ e₂
  have hb₁ := blocks_lt_of_gnet (N
    := N₁.ofPresentationEquivalent (GNetStaticComposition.cells_presents N₁)) rfl
  have hb₂ := blocks_lt_of_gnet (N
    := N₂.ofPresentationEquivalent (GNetStaticComposition.cells_presents N₂)) rfl
  rw [← named_blockNet (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) hb₁,
    ← named_blockNet (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) hb₂,
    ← repComp_eq] at h
  exact presentationEquivalent_trans h
    (repComp_congr hMGU (presentationEquivalent_symm (GNetStaticComposition.cells_presents N₂))
      (presentationEquivalent_symm (GNetStaticComposition.cells_presents N₁)))

/-- **C = E for G-nets at the roots** (with `GNet.fuseBlocks N₂ N₁` written out as the static
composite of the blocks of the cells). -/
theorem fuseCut_plainSite_repComp
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    PlainSiteEquivalent
      (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock) (N₁.cells.map toBlock)))
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ N₂.stars N₁.stars) :=
  PlainSiteEquivalent.of_equivalent (fuseCut_presents_repComp hMGU N₂ N₁)

/-- **C = E at two generalised axioms, with the fusion.**
Cut the entry `k` of `e₁` against the entry `l` of `e₂`, of dual literals. The static fusion of the
two axiom blocks along the cut's one wire is `~ps` the execution of the two stars of the axioms
along the cut: three stars in a path, the contraction has one star, its rays are the rays off the
interface, and the principal images merge the two end variables through the wire's variable. -/
theorem fuseCut_ax_plainSite_repComp {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁)
    (h₂ : GAxiom e₂) {k l : Nat} (hk : k < (GAxiom.sequent e₁).length)
    (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = (GAxiom.sequent e₁)[k].dual) :
    PlainSiteEquivalent
      (blockNet (fuseCut (GAxiom.sequent e₁)[k] ((GAxiom.sequent e₂).take l)
        ((GAxiom.sequent e₂).drop (l + 1)) ((GAxiom.sequent e₁).take k)
        ((GAxiom.sequent e₁).drop (k + 1)) (GDeriv.ax e₂ h₂).blocks (GDeriv.ax e₁ h₁).blocks))
      (repComp hMGU (GAxiom.sequent e₁)[k] ((GAxiom.sequent e₂).take l)
        ((GAxiom.sequent e₂).drop (l + 1)) ((GAxiom.sequent e₁).take k)
        ((GAxiom.sequent e₁).drop (k + 1)) (gStar e₂) (gStar e₁)) := by
  have s₁ := split_at hk
  have s₂ : GAxiom.sequent e₂ = (GAxiom.sequent e₂).take l ++ (GAxiom.sequent e₁)[k].dual ::
      (GAxiom.sequent e₂).drop (l + 1) := by
    rw [← hd]
    exact split_at hl
  have h := fuseCut_blocks_plainSite_repComp hMGU ((GDeriv.ax e₂ h₂).cast s₂)
    (GDeriv.cutFree_cast s₂ trivial) ((GDeriv.ax e₁ h₁).cast s₁) (GDeriv.cutFree_cast s₁ trivial)
  rw [GNetStaticComposition.blocks_cast, GNetStaticComposition.blocks_cast, GDeriv.net_cast,
    GDeriv.net_cast, GDeriv.net_ax,
    GDeriv.net_ax] at h
  exact h

/-- **Two cut-free derivations of one block each, cut along a literal**: their composite is `~ps`
one star, the merge of their two blocks along the cut's wire. -/
theorem fuseCut_single_blocks_plainSite (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {b₁ b₂ : Block}
    (hb₁ : d₁.blocks = [b₁]) (hb₂ : d₂.blocks = [b₂]) (hA : A.leafRoutes = [[]]) :
    PlainSiteEquivalent
      (blockNet [blockMerge (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])
        (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)) b₁)
        (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)) b₂)])
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) := by
  have e₁ := (leftGNet_stars hMGU Ψ₁ Ψ₂ d₁ h₁).trans
    (named_net d₁ h₁ (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have e₂ := (rightGNet_stars hMGU Δ₁ Δ₂ d₂ h₂).trans
    (named_net d₂ h₂ (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  rw [hb₁, List.map_cons, List.map_nil] at e₁
  rw [hb₂, List.map_cons, List.map_nil] at e₂
  have hpe := fuseBlocks_atomic (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) e₁ e₂ hA
  have hfc := fuseCut_blocks_presents_repComp hMGU d₂ h₂ d₁ h₁
  have hfb : fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks =
      fuseBlocks (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
        ([Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)) b₁] ++
          [Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)) b₂]) := by
    unfold fuseCut
    rw [hb₁, hb₂]
    rfl
  rw [hfb] at hfc
  exact PlainSiteEquivalent.of_equivalent
    (presentationEquivalent_trans (presentationEquivalent_symm (fusionLaws.bridge _ _ hpe)) hfc)

/-- **Three stars in a path: two generalised axioms cut against each other execute to one
star.** Cut the entry `k` of `e₁` against the entry `l` of `e₂`, of dual literals. The execution
of their two stars along the cut is `~ps` the one star of the merge of their two blocks, named at
the composite's roots, along the cut's wire (`blockMerge`, F5): its rays are the entries off the
interface, and the end variable of `e₂` is renamed to the end variable of `e₁`, the other variables
kept apart. -/
theorem repComp_ax_plainSite_blockMerge {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁)
    (h₂ : GAxiom e₂) {L₁ L₂ : List Formula} (hL₁ : GAxiom.sequent e₁ = L₁)
    (hL₂ : GAxiom.sequent e₂ = L₂) {k l : Nat} (hk : k < L₁.length) (hl : l < L₂.length)
    (hd : L₂[l] = L₁[k].dual) :
    PlainSiteEquivalent
      (blockNet [blockMerge (cutIdx (L₁.take k) (L₁.drop (k + 1)) (L₂.take l) (L₂.drop (l + 1)), [])
        (cutIdx (L₁.take k) (L₁.drop (k + 1)) (L₂.take l) (L₂.drop (l + 1)) + 1, [])
        (Block.move (permAddr (leftNames L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k)
          (L₁.drop (k + 1)))) (axBlock e₁))
        (Block.move (permAddr (rightNames L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k)
          (L₁.drop (k + 1)))) (axBlock e₂))])
      (repComp hMGU L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k) (L₁.drop (k + 1))
        (gStar e₂) (gStar e₁)) := by
  subst hL₁ hL₂
  have s₁ := split_at hk
  have s₂ : GAxiom.sequent e₂ = (GAxiom.sequent e₂).take l ++ (GAxiom.sequent e₁)[k].dual ::
      (GAxiom.sequent e₂).drop (l + 1) := by
    rw [← hd]
    exact split_at hl
  have h := fuseCut_single_blocks_plainSite hMGU ((GDeriv.ax e₂ h₂).cast s₂)
    (GDeriv.cutFree_cast s₂ trivial) ((GDeriv.ax e₁ h₁).cast s₁) (GDeriv.cutFree_cast s₁ trivial)
    (by rw [GNetStaticComposition.blocks_cast]; rfl)
      (by rw [GNetStaticComposition.blocks_cast]; rfl) (leafRoutes_sequent hk)
  rw [GDeriv.net_cast, GDeriv.net_cast, GDeriv.net_ax, GDeriv.net_ax] at h
  exact h

end Headline

end TranscendentalSyntax.MLL.LocalisedStellar
