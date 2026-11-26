import Experiments.LocalisedStellar.GNetConditions
import Experiments.LocalisedStellar.GProofIdentity
import TranscendentalSyntax.CellNetWitnesses

/-!
# The localised stellar model: static correctness of G-nets

**The net of every cut-free G-derivation is G-shaped, statically** (`GDeriv.net_gShape`, with no
hypothesis and no `hMGU`). The net is the net of the derivation's cells at the roots
(`GDeriv.net_eq_cellNet`), and those cells cover the roots by layer 2's desequentialisation
(`covers_cellsAt`, from `CellNets.cellsAt_covers_isTree`). The net of covering cells is G-shaped
(`cellNet_gShape`), with no induction of its own:
- the ray of the cell `k` at `p` is the site ray of the cell's entry `p` at its address
  (`rayRef_cellNet`);
- by the covering, the address of each entry is a leaf of the roots with the entry's literal
  (`placedLiteral_of_covers`, through `mem_leaves_iff`), so the ray has the members' sign there
  (`placedSign_of_covers`), and every leaf is some cell's;
- the roots are apart, so the cells' addresses do not repeat (`CellNets.Covers.addrs_nodup`),
  which gives at most one ray at each leaf (`flatMap_getElem_inj`);
- (b) holds by construction; (d) and the polar pairs come from `GAxiom.polar`, and (c) from
  `GAxiom.index` and `GAxiom.positive`.

A star holds exactly the leaves of its cell (`holdsSite_cellNet_iff`), so the star partition is
the main library's cell partition (`starPartition_cellNet_iff`, `starPartition_cellNet`,
`CellNets.cellPart`).

**Condition (e), the tree condition, from Theorem W** (`GDeriv.net_treeCondition_of`,
`netsTreeCondition_of`): Theorem W at the roots for G's cells (`GSig`), read through
`toPlacement_zip_rootAddrs`, the equality of the model's family of dual witnesses with the main
library's (`dualWitFamily_eq`), and `starPartition_cellNet`. With it the G-net of a cut-free
derivation is static (`GDeriv.gnetStatic_of`, its stars the net). Without it, the tree condition is
the hypothesis of `GDeriv.gnetOfTree`.

**The criterion**, for a G-shaped `Ψ` on the root placement of `Γ`, given that the net of every
cut-free derivation of `Γ` satisfies the tree condition (`NetsTreeCondition Γ`):
- the tree condition holds exactly when it holds against the switchings, for every `Γ`
  (`NetsTreeCondition.switchingTreeCondition_iff_treeCondition`); one bound of the keys suffices
  (`NetsTreeCondition.treeCondition_of_switchingTreeCondition`). At `Γ = []` both fail
  (`GShape.not_tree_nil`).
- For `Γ ≠ []`, the tree condition holds exactly when the cell net is correct and connected
  (`NetsTreeCondition.treeCondition_iff_correct`, Danos–Regnier for G), and exactly when `Ψ`
  presents the net of a cut-free derivation (`NetsTreeCondition.treeCondition_iff_derivable`).
- The cycle: Lemma Sw (`switchingTreeCondition_of_treeCondition`); trees against the switchings make
  the cell net correct and connected (`GShape.toCNet_correct`); sequentialisation gives a derivation
  whose net presents `Ψ` (`GShape.exists_gderiv_net`); and the tree condition moves along the
  presentation (`TreeCondition.of_presentationEquiv`).
- A presentation of the net of a cut-free derivation is the stars of a G-net, without assuming
  `GShape` (`NetsTreeCondition.exists_gnet_of_presentationEquivalent`).
- **The static correspondence** (`NetsTreeCondition.net_correspondence`): (i) A2's kernel up to
  presentation, (ii) every G-net presented by the net of a cut-free derivation, and (iii) the net
  of every cut-free derivation the stars of a G-net.

**Theorem W discharged: the primary forms.** The main library proves Theorem W
(`CellNets.witnessOrthogonal`), so these hold with no hypothesis and no `hMGU`:
- static (iii) at every `Γ` (`netsTreeCondition`), and the static G-net of a cut-free derivation
  (`GDeriv.gnetStatic`, whose stars are its net, `GDeriv.gnetStatic_stars`);
- the criterion (`treeCondition_of_switchingTreeCondition`,
  `switchingTreeCondition_iff_treeCondition`, `treeCondition_iff_correct`,
  `treeCondition_iff_derivable`);
- the static correspondence (`GDeriv.net_correspondence_static`): `[d] ↦ [d.net]` is a bijection
  from the cut-free derivations up to `GDeriv.Equiv` onto the G-nets up to presentation.

The parametrised forms keep Theorem W as a hypothesis (`hW : CellNets.WitnessOrthogonal`), as on
the research branch: `GDeriv.net_treeCondition_of`, `netsTreeCondition_of`, `GDeriv.gnetStatic_of`
and `GDeriv.gnetStatic_of_stars`. The criterion and the correspondence are stated for any
`NetsTreeCondition Γ`.

**The import for Theorem W.** The module imports `CellNetWitnesses` for Theorem W only, and uses
it only for `CellNets.witnessOrthogonal`, in `netsTreeCondition` and `GDeriv.gnetStatic`. The
research statement, `CellNets.WitnessOrthogonal`, and everything it unfolds to (192 constants) are
literally `main`'s. The import adds two P modules of syntax and combinatorics to this module's
import closure, `CellNetWitnesses` and `PartitionGluing`. The rest of `CellNetWitnesses`' closure,
which contains execution modules of the main library and, through `CellSequentialisation`, the
Local Yeo theorem, is already in the closure through `LocalisedStellar.GProofIdentity`. Theorem
W's own proof (`CellNets.cellsAt_orth`) is an induction on the derivation that uses no execution
and no sequentialisation: `CellNetWitnesses` imports sequentialisation only for its corollary on
nets.

**Stellar interpretation** (`GDeriv.gnet_eq_gnetStatic`): the executing G-net `GDeriv.gnet` is the
static one, since both have the net for stars. It is the only declaration here that takes `hMGU`,
as its first explicit argument. So `hMGU` is not needed for the G-net of a derivation.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7175241881, the design, route R2; promotion package 7's plan,
issuecomment-7176418038, measures the Lean proofs). Theorem W is the main library's, from #419.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNetConditions`, `LocalisedStellar.GProofIdentity`,
`LocalisedStellar.GSequentialisation` and `LocalisedStellar.GNetCells`, and the main library's
`CellNetWitnesses` (Theorem W), `CellNetPartitions` and `CellNetDesequentialisation`, through their
theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryStaticCorrectness.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5,
unchanged but for these:
- **Theorem W is discharged** (decision 12(b) of package 7's plan). `hW` drops from six
  statements: `treeCondition_of_switchingTreeCondition`, `switchingTreeCondition_iff_treeCondition`,
  `treeCondition_iff_correct`, `treeCondition_iff_derivable` and
  `GDeriv.net_correspondence_static`, each now proved from its `NetsTreeCondition` form with
  `netsTreeCondition`, and `GDeriv.gnet_eq_gnetStatic`, now stated with `GDeriv.gnetStatic`. Three
  declarations are added: `netsTreeCondition`, `GDeriv.gnetStatic` and `GDeriv.gnetStatic_stars`.
- **The names of condition (e)**, as decision 4(d) of package 7's plan sets them: `NetsCondE` is
  `NetsTreeCondition`, so `NetsCondE.condE_of_condSw`, `NetsCondE.condSw_iff_condE`,
  `NetsCondE.condE_iff_correct`, `NetsCondE.condE_iff_derivable`,
  `NetsCondE.exists_gnet_of_presentationEquivalent` and `NetsCondE.net_correspondence` are
  `NetsTreeCondition.treeCondition_of_switchingTreeCondition`,
  `NetsTreeCondition.switchingTreeCondition_iff_treeCondition`,
  `NetsTreeCondition.treeCondition_iff_correct`, `NetsTreeCondition.treeCondition_iff_derivable`,
  `NetsTreeCondition.exists_gnet_of_presentationEquivalent` and
  `NetsTreeCondition.net_correspondence`; `GDeriv.net_condE_of` and `netsCondE_of` are
  `GDeriv.net_treeCondition_of` and `netsTreeCondition_of`; `condE_of_condSw`, `condSw_iff_condE`,
  `condE_iff_correct` and `condE_iff_derivable` are `treeCondition_of_switchingTreeCondition`,
  `switchingTreeCondition_iff_treeCondition`, `treeCondition_iff_correct` and
  `treeCondition_iff_derivable`; and the plan's `netsCondE` is `netsTreeCondition`.
- `getElem_inj_of_nodup` is `main`'s `CellNets.nodup_getElem_inj`, as in
  `LocalisedStellar.GNetCells`; the probe's `erasePlain_eq_of_noPlain` is the model's
  `erasePlain_eq_self_of_not_plain`, whose hypothesis binds its variables explicitly; and
  `ProbeResidual.rayRef_of_some` is the model's `rayRef_of_some`.
- `dualWitFamily_eq` compares the model's `DualWitFamily` (the probe's
  `ProbeFormulaAssociativity.DualWitFamily`) with `SitePartition.DualWitFamily`.
- Not ported, as no promoted result uses them: `GDeriv.gnetOfTree_stars`,
  `GDeriv.net_condE_of_gnet` and `GDeriv.gnet_eq_gnetOfTree`.
- Docstrings and section headings no longer cite research notes or labels, and name condition (e)
  in words where the names no longer do; the header is new.

**Scope.** Cut-free G-derivations and G-shaped constellations on root placements; Theorem W from
the main library; `hMGU` only in `GDeriv.gnet_eq_gnetStatic`. Derivations with cuts, and
composition (package 8's static composition), are not treated here. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Orth Tree)

/-! ## The net of cells covering the roots is G-shaped -/

section Cells

open CellNets (PCell Covers rootAddrs)

/-- **The net of placed G-cells**: one star per cell, the site ray of each entry at its address. -/
def cellNet (cs : List (PCell GSig)) : RawConstellation signature :=
  RawConstellation.ofList (cs.map (netBlockStar ∘ toBlock))

/-- **The rays of the net of placed G-cells**: the ray of the cell `k` at `p` is the site ray of
its entry `p`, at its address. -/
theorem rayRef_cellNet {cs : List (PCell GSig)} {k p : Nat} {x : Term signature} :
    (cellNet cs).rayRef k p = some x ↔
      ∃ (hk : k < cs.length) (hp : p < (cs[k].cell.1.zip cs[k].addrs).length),
        entryRay (cs[k].cell.1.zip cs[k].addrs)[p] = x := by
  by_cases hk : k < cs.length
  · have hs : cellNet cs k =
        some (listStar ((cs[k].cell.1.zip cs[k].addrs).map entryRay)) := by
      show (cs.map (netBlockStar ∘ toBlock))[k]? = _
      rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Function.comp_apply,
        netBlockStar_toBlock]
    rw [rayRef_of_some hs]
    constructor
    · intro h
      split at h
      · rename_i hp
        refine ⟨hk, by simpa [listStar] using hp, ?_⟩
        simpa [listStar] using h
      · cases h
    · rintro ⟨_, hp, rfl⟩
      have hp' : p < (listStar ((cs[k].cell.1.zip cs[k].addrs).map entryRay)).1 := by
        simpa [listStar] using hp
      rw [dite_eq_left hp']
      simp [listStar]
  · have hs : cellNet cs k = none := by
      show (cs.map (netBlockStar ∘ toBlock))[k]? = none
      rw [List.getElem?_eq_none (by simpa using hk)]
    constructor
    · intro h
      unfold RawConstellation.rayRef at h
      rw [hs] at h
      cases h
    · rintro ⟨hk', -⟩
      exact absurd hk' hk

/-- **Positions of a list with no repetition, flattened.** -/
theorem flatMap_getElem_inj {α β : Type} {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup)
    {k k' p p' : Nat} (hk : k < l.length) (hk' : k' < l.length) (hp : p < (f l[k]).length)
    (hp' : p' < (f l[k']).length) (e : (f l[k])[p] = (f l[k'])[p']) : k = k' ∧ p = p' := by
  obtain ⟨h₁, h₂⟩ := List.pairwise_flatMap.mp h
  have hne : ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j →
      ∀ {q q' : Nat} (hq : q < (f l[i]).length) (hq' : q' < (f l[j]).length),
        (f l[i])[q] ≠ (f l[j])[q'] := fun {_ _} hi hj hij {_ _} hq hq' =>
    List.pairwise_iff_getElem.mp h₂ _ _ hi hj hij _ (List.getElem_mem hq) _ (List.getElem_mem hq')
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · exact absurd e (hne hk hk' hlt hp hp')
  · exact ⟨rfl, CellNets.nodup_getElem_inj (h₁ _ (List.getElem_mem hk)) hp hp' e⟩
  · exact absurd e.symm (hne hk' hk hgt hp' hp)

variable {Γ : List Formula} {cs : List (PCell GSig)}

/-- **A covering cell has as many addresses as entries.** -/
theorem length_addrs_of_covers (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) {c : PCell GSig}
    (hcm : c ∈ cs) : c.addrs.length = c.cell.1.length := by
  simpa [GSig, GAxiom.sequent] using hc.1 c hcm

/-- **Each entry of a covering cell is a leaf of the roots, with the entry's literal.** -/
theorem placedLiteral_of_covers (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) {c : PCell GSig}
    (hcm : c ∈ cs) {x : GEntry × CellNets.Addr} (hx : x ∈ c.cell.1.zip c.addrs) :
    PlacedLiteral (rootPlacement Γ 0) (.address x.2.toVertex) (lit x.1.1 x.1.2.1) := by
  have hl : (lit x.1.1 x.1.2.1, x.2) ∈ c.leaves := by
    show (lit x.1.1 x.1.2.1, x.2) ∈ (GAxiom.sequent c.cell.1).zip c.addrs
    rw [GAxiom.sequent, List.zip_map_left]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  exact (mem_leaves_iff Γ 0 _ _).mp (hc.2.subset (List.mem_flatMap.mpr ⟨c, hcm, hl⟩))

/-- **The sign there is the entry's.** -/
theorem placedSign_of_covers (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) {c : PCell GSig}
    (hcm : c ∈ cs) {x : GEntry × CellNets.Addr} (hx : x ∈ c.cell.1.zip c.addrs) :
    placedSign (rootPlacement Γ 0) (.address x.2.toVertex) = x.1.1 := by
  rw [placedSign_eq_literalSign (rootPlacement_apart Γ 0) (placedLiteral_of_covers hc hcm hx),
    literalSign_lit]

/-- **The ray of an entry of a covering cell** is the site ray of the members' sign at its leaf. -/
theorem entryRay_of_covers (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) {c : PCell GSig}
    (hcm : c ∈ cs) {x : GEntry × CellNets.Addr} (hx : x ∈ c.cell.1.zip c.addrs) :
    entryRay x = siteRay (placedSign (rootPlacement Γ 0) (.address x.2.toVertex))
      (.address x.2.toVertex) (.var x.1.2.2) := by
  rw [placedSign_of_covers hc hcm hx]
  rfl

/-- **The net of cells covering the roots is G-shaped**, statically. The covering
(`CellNets.Covers`: each cell's addresses as many as its literals, and the cells' leaves a
permutation of the roots' leaves) gives (a) and the leaf of every entry (`mem_leaves_iff`); the
roots are apart, so the cells' addresses do not repeat (`Covers.addrs_nodup`), which gives at most
one ray at each leaf; (c) and the polar pairs are the cells' `GAxiom` conditions. -/
theorem cellNet_gShape (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) :
    GShape (rootPlacement Γ 0) (cellNet cs) := by
  have hlen : ∀ c ∈ cs, c.addrs.length = c.cell.1.length := fun _ hcm =>
    length_addrs_of_covers hc hcm
  have hzip : ∀ {k : Nat} (hk : k < cs.length) {p : Nat}, p < cs[k].cell.1.length →
      p < (cs[k].cell.1.zip cs[k].addrs).length := fun hk p hp => by
    rw [List.length_zip, hlen _ (List.getElem_mem hk), Nat.min_self]
    exact hp
  have hnd := hc.addrs_nodup (zip_rootAddrs_apart Γ 0)
  refine ⟨?_, ⟨cs.length, fun n hn => by simpa using RawConstellation.ofList_isSome_iff.mp hn⟩,
    ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} hx hx' => ?_⟩, fun ℓ hℓ => ?_,
    fun {k p b ℓ t} hx => ?_, fun k hk => ?_, fun {k p p' b b' ℓ ℓ' z} hx hx' => ?_,
    fun k hk => ?_⟩
  · -- no plain ray
    refine erasePlain_eq_self_of_not_plain fun k p x hx => ?_
    obtain ⟨_, _, rfl⟩ := rayRef_cellNet.mp hx
    exact siteRay_not_plain
  · -- (a) a site ray of the members' sign at a leaf
    obtain ⟨hk, hp, rfl⟩ := rayRef_cellNet.mp hx
    have hm := List.getElem_mem hp
    exact ⟨_, _, placedSites_of_placedLiteral (placedLiteral_of_covers hc (List.getElem_mem hk) hm),
      .var _, entryRay_of_covers hc (List.getElem_mem hk) hm⟩
  · -- (a) at most one at each leaf
    obtain ⟨hk, hp, e₁⟩ := rayRef_cellNet.mp hx
    obtain ⟨hk', hp', e₂⟩ := rayRef_cellNet.mp hx'
    have ha := (siteRay_inj e₁).2.1.trans (siteRay_inj e₂).2.1.symm
    simp only [List.getElem_zip, StableSite.address.injEq] at ha
    have hpa : p < cs[k].addrs.length := by
      have := hp
      rw [List.length_zip] at this
      omega
    have hpa' : p' < cs[k'].addrs.length := by
      have := hp'
      rw [List.length_zip] at this
      omega
    obtain ⟨rfl, rfl⟩ := flatMap_getElem_inj hnd hk hk' hpa hpa' (toVertex_injective ha)
    rfl
  · -- (a) every leaf is held
    obtain ⟨c₀, hc₀, hs⟩ := hℓ
    obtain ⟨L, v, hl⟩ := exists_literalAt c₀.1 c₀.2 ℓ hs
    have hL : PlacedLiteral (rootPlacement Γ 0) ℓ L := ⟨c₀, hc₀, v, hl⟩
    obtain rfl := eq_address_of_literalAt hl
    have hleaf : (L, vertexToAddr v) ∈ CellNets.Plc.leaves (Γ.zip (rootAddrs 0 Γ.length)) :=
      (mem_leaves_iff Γ 0 L (vertexToAddr v)).mpr (by rwa [toVertex_vertexToAddr])
    obtain ⟨c, hcm, hcl⟩ := List.mem_flatMap.mp (hc.2.symm.subset hleaf)
    change (L, vertexToAddr v) ∈ (GAxiom.sequent c.cell.1).zip c.addrs at hcl
    rw [GAxiom.sequent, List.zip_map_left] at hcl
    obtain ⟨y, hy, hyL⟩ := List.mem_map.mp hcl
    simp only [Prod.map, id, Prod.mk.injEq] at hyL
    obtain ⟨hyl, hya⟩ := hyL
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcm
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
    refine ⟨k, p, .var (cs[k].cell.1.zip cs[k].addrs)[p].1.2.2, ?_⟩
    rw [rayRef_cellNet]
    refine ⟨hk, hp, ?_⟩
    rw [entryRay_of_covers hc (List.getElem_mem hk) (List.getElem_mem hp), hya,
      toVertex_vertexToAddr]
  · -- (b) variable payloads
    obtain ⟨_, _, e₁⟩ := rayRef_cellNet.mp hx
    exact ⟨_, (siteRay_inj e₁).2.2.symm⟩
  · -- (d) every star holds a site
    have hk' : k < cs.length := by simpa using RawConstellation.ofList_isSome_iff.mp hk
    obtain ⟨i, z, h₁, -⟩ := cs[k].cell.2.polar
    obtain ⟨p, hp, -⟩ := List.getElem_of_mem h₁
    have hp' := hzip hk' hp
    exact ⟨_, p, _, rayRef_cellNet.mpr ⟨hk', hp',
      entryRay_of_covers hc (List.getElem_mem hk') (List.getElem_mem hp')⟩⟩
  · -- (c) the variable classes, from the cell's conditions
    obtain ⟨hk, hp, e₁⟩ := rayRef_cellNet.mp hx
    obtain ⟨_, hp', e₂⟩ := rayRef_cellNet.mp hx'
    have hm := List.getElem_mem hk
    obtain ⟨rfl, rfl, hz⟩ := siteRay_inj e₁
    obtain ⟨rfl, rfl, hz'⟩ := siteRay_inj e₂
    have hv := (Term.var.inj hz).trans (Term.var.inj hz').symm
    simp only [List.getElem_zip] at hv ⊢
    have hpe : p < cs[k].cell.1.length := by
      have := hp
      rw [List.length_zip] at this
      omega
    have hpe' : p' < cs[k].cell.1.length := by
      have := hp'
      rw [List.length_zip] at this
      omega
    have hgA := cs[k].cell.2
    have l₁ := placedLiteral_of_covers hc hm (List.getElem_mem hp)
    have l₂ := placedLiteral_of_covers hc hm (List.getElem_mem hp')
    simp only [List.getElem_zip] at l₁ l₂
    refine ⟨⟨(cs[k].cell.1[p]).2.1, placedAtom_of_lit l₁, ?_⟩, fun hb hb' => ?_⟩
    · rw [hgA.index _ (List.getElem_mem hpe) _ (List.getElem_mem hpe') hv]
      exact placedAtom_of_lit l₂
    · refine Classical.byContradiction fun hne => ?_
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hgA.positive p p' hpe hpe' hlt hv hb hb'
      · exact List.pairwise_iff_getElem.mp hgA.positive p' p hpe' hpe hlt hv.symm hb' hb
  · -- the polar pair, from the cell's conditions
    have hk' : k < cs.length := by simpa using RawConstellation.ofList_isSome_iff.mp hk
    obtain ⟨i, z, h₁, h₂⟩ := cs[k].cell.2.polar
    obtain ⟨p, hp, e₁⟩ := List.getElem_of_mem h₁
    obtain ⟨p', hp', e₂⟩ := List.getElem_of_mem h₂
    have hq := hzip hk' hp
    have hq' := hzip hk' hp'
    refine ⟨p, p', true, .address ((cs[k].cell.1.zip cs[k].addrs)[p]).2.toVertex,
      .address ((cs[k].cell.1.zip cs[k].addrs)[p']).2.toVertex, z,
      rayRef_cellNet.mpr ⟨hk', hq, ?_⟩, rayRef_cellNet.mpr ⟨hk', hq', ?_⟩⟩
    · simp only [entryRay, List.getElem_zip, e₁]
    · simp only [entryRay, List.getElem_zip, e₂]
      rfl

/-- **A star of the net of covering cells holds exactly the leaves of its cell.** -/
theorem holdsSite_cellNet_iff (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) {k : Nat}
    {ℓ : StableSite} : HoldsSite (cellNet cs) (placedSign (rootPlacement Γ 0)) k ℓ ↔
      ∃ hk : k < cs.length, ℓ ∈ cs[k].addrs.map fun a => .address a.toVertex := by
  constructor
  · rintro ⟨p, t, hx⟩
    obtain ⟨hk, hp, e₁⟩ := rayRef_cellNet.mp hx
    refine ⟨hk, List.mem_map.mpr ⟨cs[k].addrs[p]'(by rw [List.length_zip] at hp; omega),
      List.getElem_mem _, ?_⟩⟩
    have := (siteRay_inj e₁).2.1
    simp only [List.getElem_zip] at this
    exact this
  · rintro ⟨hk, hℓ⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hℓ
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
    have hp' : p < (cs[k].cell.1.zip cs[k].addrs).length := by
      rw [List.length_zip, ← length_addrs_of_covers hc (List.getElem_mem hk), Nat.min_self]
      exact hp
    refine ⟨p, .var (cs[k].cell.1.zip cs[k].addrs)[p].1.2.2, rayRef_cellNet.mpr ⟨hk, hp', ?_⟩⟩
    rw [entryRay_of_covers hc (List.getElem_mem hk) (List.getElem_mem hp')]
    simp only [List.getElem_zip]

/-- **The star partition of the net of covering cells is the partition of the leaves by cells**:
two sites are in one block exactly when they are leaf sites of one cell. -/
theorem starPartition_cellNet_iff (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs)
    {x y : StableSite} : starPartition (cellNet cs) (placedSign (rootPlacement Γ 0)) x y ↔
      ∃ c ∈ cs, x ∈ c.addrs.map (fun a => .address a.toVertex) ∧
        y ∈ c.addrs.map (fun a => .address a.toVertex) := by
  constructor
  · rintro ⟨k, hx, hy⟩
    obtain ⟨hk, hx'⟩ := (holdsSite_cellNet_iff hc).mp hx
    obtain ⟨_, hy'⟩ := (holdsSite_cellNet_iff hc).mp hy
    exact ⟨cs[k], List.getElem_mem hk, hx', hy'⟩
  · rintro ⟨c, hcm, hx, hy⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcm
    exact ⟨k, (holdsSite_cellNet_iff hc).mpr ⟨hk, hx⟩, (holdsSite_cellNet_iff hc).mpr ⟨hk, hy⟩⟩

/-- **The cells of a derivation cover the roots** (`cellsAt_covers_isTree`, layer 2's
desequentialisation). -/
theorem covers_cellsAt (d₀ : CellNets.CDeriv GSig Γ) :
    Covers (Γ.zip (rootAddrs 0 Γ.length)) (d₀.cellsAt (rootAddrs 0 Γ.length)) :=
  (CellNets.cellsAt_covers_isTree d₀ _ (length_rootAddrs Γ) (zip_rootAddrs_apart Γ 0)).1

/-- **The net of a cut-free G-derivation is the net of its cells at the roots** (`blocks_ofCDeriv`,
`GDeriv.ofCDeriv_toCDeriv`). -/
theorem GDeriv.net_eq_cellNet (d : GDeriv Γ) (hd : d.CutFree) :
    d.net = cellNet ((d.toCDeriv hd).cellsAt (rootAddrs 0 Γ.length)) :=
  GDeriv.net_eq_cellsAt d hd

/-- **The net of a cut-free G-derivation is G-shaped**, statically, with no `hMGU`: its stars are
those of its cells at the roots (`GDeriv.net_eq_cellsAt`), which cover the roots by layer 2's
desequentialisation (`cellsAt_covers_isTree`). -/
theorem GDeriv.net_gShape (d : GDeriv Γ) (hd : d.CutFree) : GShape (rootPlacement Γ 0) d.net := by
  rw [GDeriv.net_eq_cellNet d hd]
  exact cellNet_gShape (covers_cellsAt (d.toCDeriv hd))

end Cells

/-! ## The main library's partitions: the cell partition and the dual witnesses -/

section Partitions

open CellNets (PCell Covers rootAddrs)

variable {Γ : List Formula} {cs : List (PCell GSig)}

/-- **The star partition of the net of covering cells is their cell partition** (the main
library's `CellNets.cellPart`). -/
theorem starPartition_cellNet (hc : Covers (Γ.zip (rootAddrs 0 Γ.length)) cs) :
    starPartition (cellNet cs) (placedSign (rootPlacement Γ 0)) = CellNets.cellPart cs :=
  funext fun _ => funext fun _ => propext (starPartition_cellNet_iff hc)

/-- **The model's family of dual witnesses is the main library's**: the two definitions are the
same recursion (`DualWitFamily`, `SitePartition.DualWitFamily`). -/
theorem dualWitFamily_eq : ∀ Θ : Placement,
    DualWitFamily Θ = SitePartition.DualWitFamily Θ
  | [] => rfl
  | (C, w) :: Θ => by
      funext W
      show (∃ W₁ W₂, SitePartition.Wit C.dual w W₁ ∧
          DualWitFamily Θ W₂ ∧ W = SitePartition.union W₁ W₂) =
        (∃ W₁ W₂, SitePartition.Wit C.dual w W₁ ∧ SitePartition.DualWitFamily Θ W₂ ∧
          W = SitePartition.union W₁ W₂)
      rw [dualWitFamily_eq Θ]

/-- **The roots, as a placement of cell nets read in the library, are the root placement.** -/
theorem toPlacement_zip_rootAddrs (Γ : List Formula) :
    CellNets.Plc.toPlacement (Γ.zip (rootAddrs 0 Γ.length)) = rootPlacement Γ 0 :=
  map_zip_rootAddrs Γ 0

end Partitions

/-! ## The G-net of a derivation, with the tree condition as a hypothesis -/

section Assembly

variable {Γ : List Formula}

/-- **The G-net of a cut-free G-derivation, given the tree condition**: its stars are its net.
Every other condition is static (`GDeriv.net_gShape`). -/
def GDeriv.gnetOfTree (d : GDeriv Γ) (hd : d.CutFree)
    (he : TreeCondition (rootPlacement Γ 0) d.net) : GNet (rootPlacement Γ 0) :=
  GNet.ofShape (d.net_gShape hd) he

end Assembly

/-! ## The static criterion, from static (iii) -/

section Criterion

variable {Γ : List Formula} {Ψ : RawConstellation signature}

/-- **Static (iii) at `Γ`**: the net of every cut-free G-derivation of `Γ` satisfies the tree
condition, condition (e). -/
def NetsTreeCondition (Γ : List Formula) : Prop :=
  ∀ d : GDeriv Γ, d.CutFree → TreeCondition (rootPlacement Γ 0) d.net

/-- **At the empty placement, no G-shaped constellation is a tree with the empty switching
partition**: its rays are at leaves, and there are none, so the tree would have no vertex. -/
theorem GShape.not_tree_nil (hG : GShape (rootPlacement [] 0) Ψ) {K : Nat}
    (hT : Tree K SitePartition.empty (starPartition Ψ (placedSign (rootPlacement [] 0)))) :
    False := by
  obtain ⟨x, hx | ⟨k, ⟨p, t, h⟩, -⟩⟩ := hT.nonempty
  · exact hx
  · obtain ⟨ℓ, w, ⟨c, hc, -⟩, -, -⟩ := hG.side.isSiteRay h
    cases hc

/-- **Trees against the switchings, at one bound of the keys, give the tree condition**, given
static (iii) at `Γ`. The cell net is correct and connected (`GShape.toCNet_correct`), so
sequentialisation gives a derivation whose net presents `Ψ` (`GShape.exists_gderiv_net`), and the
tree condition moves along the presentation (`TreeCondition.of_presentationEquiv`). At the empty
placement there is no such tree (`GShape.not_tree_nil`). -/
theorem NetsTreeCondition.treeCondition_of_switchingTreeCondition (hD : NetsTreeCondition Γ)
    (hG : GShape (rootPlacement Γ 0) Ψ)
    (hSw : ∃ K, (∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < K) ∧
      ∀ S, PlacedSwitchPart (rootPlacement Γ 0) S →
        Tree K S (starPartition Ψ (placedSign (rootPlacement Γ 0)))) :
    TreeCondition (rootPlacement Γ 0) Ψ := by
  obtain ⟨K, hK, hT⟩ := hSw
  by_cases hΓ : Γ = []
  · subst hΓ
    exact (hG.not_tree_nil (hT _ .nil)).elim
  · obtain ⟨hC, hC'⟩ := hG.toCNet_correct hK hT
    obtain ⟨d, hd, ⟨e⟩⟩ := hG.exists_gderiv_net hΓ hC hC'
    exact TreeCondition.of_presentationEquiv (hD d hd) e

/-- **The tree condition holds exactly when it holds against the switchings**, given static (iii)
at `Γ`. -/
theorem NetsTreeCondition.switchingTreeCondition_iff_treeCondition (hD : NetsTreeCondition Γ)
    (hG : GShape (rootPlacement Γ 0) Ψ) :
    SwitchingTreeCondition (rootPlacement Γ 0) Ψ ↔ TreeCondition (rootPlacement Γ 0) Ψ := by
  refine ⟨fun h => ?_, switchingTreeCondition_of_treeCondition⟩
  obtain ⟨K, hK⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
  exact hD.treeCondition_of_switchingTreeCondition hG ⟨K, hK, h K hK⟩

/-- **The tree condition is the correctness of the cell net** (Danos–Regnier for G), for a
non-empty conclusion, given static (iii) at `Γ`. -/
theorem NetsTreeCondition.treeCondition_iff_correct (hD : NetsTreeCondition Γ) (hΓ : Γ ≠ [])
    (hG : GShape (rootPlacement Γ 0) Ψ) :
    TreeCondition (rootPlacement Γ 0) Ψ ↔ hG.toCNet.Correct ∧ hG.toCNet.Connected := by
  constructor
  · intro he
    obtain ⟨K, hK⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
    exact hG.toCNet_correct hK (switchingTreeCondition_of_treeCondition he K hK)
  · rintro ⟨hC, hC'⟩
    obtain ⟨d, hd, ⟨e⟩⟩ := hG.exists_gderiv_net hΓ hC hC'
    exact TreeCondition.of_presentationEquiv (hD d hd) e

/-- **The tree condition is derivability**, for a non-empty conclusion, given static (iii) at `Γ`:
a G-shaped constellation satisfies it exactly when it presents the net of a cut-free derivation. -/
theorem NetsTreeCondition.treeCondition_iff_derivable (hD : NetsTreeCondition Γ) (hΓ : Γ ≠ [])
    (hG : GShape (rootPlacement Γ 0) Ψ) :
    TreeCondition (rootPlacement Γ 0) Ψ ↔
      ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent Ψ := by
  constructor
  · intro he
    exact (GNet.ofShape hG he).exists_gderiv_net hΓ
  · rintro ⟨d, hd, ⟨e⟩⟩
    exact TreeCondition.of_presentationEquiv (hD d hd) e

/-- **A presentation of the net of a cut-free derivation is the stars of a G-net**, given static
(iii) at `Γ`, without assuming `GShape`: every condition moves along the presentation
(`GNet.ofPresentationEquivalent`). -/
theorem NetsTreeCondition.exists_gnet_of_presentationEquivalent (hD : NetsTreeCondition Γ)
    {d : GDeriv Γ} (hd : d.CutFree) (h : d.net.PresentationEquivalent Ψ) :
    ∃ N : GNet (rootPlacement Γ 0), N.stars = Ψ :=
  ⟨(d.gnetOfTree hd (hD d hd)).ofPresentationEquivalent h, rfl⟩

/-- **The static correspondence**, given static (iii) at `Γ`: (i) A2's kernel up to presentation
(`GDeriv.net_presentationEquivalent_iff`), (ii) every G-net presented by the net of a cut-free
derivation (`GNet.exists_gderiv_net'`), and (iii) the net of every cut-free derivation is the stars
of a G-net (`GDeriv.gnetOfTree`), with no `hMGU`. So `[d] ↦ [d.net]` is a bijection from the
cut-free derivations up to `GDeriv.Equiv` onto the G-nets up to presentation. -/
theorem NetsTreeCondition.net_correspondence (hD : NetsTreeCondition Γ) :
    (∀ (d d' : GDeriv Γ) (hd : d.CutFree) (hd' : d'.CutFree),
        d.net.PresentationEquivalent d'.net ↔ GDeriv.Equiv d d' hd hd') ∧
      (∀ N : GNet (rootPlacement Γ 0),
        ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars) ∧
      ∀ d : GDeriv Γ, d.CutFree → ∃ N : GNet (rootPlacement Γ 0), N.stars = d.net :=
  ⟨GDeriv.net_presentationEquivalent_iff, GNet.exists_gderiv_net',
    fun d hd => ⟨d.gnetOfTree hd (hD d hd), rfl⟩⟩

end Criterion

/-! ## With Theorem W -/

section TheoremW

variable {Γ : List Formula} {Ψ : RawConstellation signature}

open CellNets (rootAddrs)

/-! ### Theorem W as a hypothesis -/

/-- **The tree condition for the net of a cut-free G-derivation, from Theorem W** (the main
library's `CellNets.WitnessOrthogonal`, as a hypothesis): the theorem at the roots, for `G`'s cells
(`GSig`), read through the roots as the root placement (`toPlacement_zip_rootAddrs`), the two
families of dual witnesses (`dualWitFamily_eq`), the cell partition as the star partition
(`starPartition_cellNet`) and the net as the cells' net (`GDeriv.net_eq_cellNet`). -/
theorem GDeriv.net_treeCondition_of (hW : CellNets.WitnessOrthogonal) (d : GDeriv Γ)
    (hd : d.CutFree) : TreeCondition (rootPlacement Γ 0) d.net := by
  intro N hN
  have h := hW GSig Γ (d.toCDeriv hd) (rootAddrs 0 Γ.length) (length_rootAddrs Γ)
    (zip_rootAddrs_apart Γ 0) N (by rw [toPlacement_zip_rootAddrs]; exact hN)
  rw [toPlacement_zip_rootAddrs, ← dualWitFamily_eq, ← starPartition_cellNet (covers_cellsAt _),
    ← GDeriv.net_eq_cellNet d hd] at h
  exact h

/-- **Static (iii), from Theorem W**, at every `Γ`. -/
theorem netsTreeCondition_of (hW : CellNets.WitnessOrthogonal) (Γ : List Formula) :
    NetsTreeCondition Γ :=
  fun d hd => d.net_treeCondition_of hW hd

/-- **The G-net of a cut-free G-derivation, statically**, from Theorem W: its stars are its net,
and nothing executes. -/
def GDeriv.gnetStatic_of (hW : CellNets.WitnessOrthogonal) (d : GDeriv Γ) (hd : d.CutFree) :
    GNet (rootPlacement Γ 0) :=
  d.gnetOfTree hd (d.net_treeCondition_of hW hd)

theorem GDeriv.gnetStatic_of_stars (hW : CellNets.WitnessOrthogonal) (d : GDeriv Γ)
    (hd : d.CutFree) : (d.gnetStatic_of hW hd).stars = d.net := rfl

/-! ### Theorem W discharged: the primary forms, with no hypothesis -/

/-- **Static (iii)**: the net of every cut-free G-derivation satisfies the tree condition,
condition (e), at every `Γ`, with no hypothesis: Theorem W is the main library's
`CellNets.witnessOrthogonal`. -/
theorem netsTreeCondition (Γ : List Formula) : NetsTreeCondition Γ :=
  netsTreeCondition_of CellNets.witnessOrthogonal Γ

/-- **The G-net of a cut-free G-derivation, statically**: its stars are its net, and nothing
executes. -/
def GDeriv.gnetStatic (d : GDeriv Γ) (hd : d.CutFree) : GNet (rootPlacement Γ 0) :=
  d.gnetStatic_of CellNets.witnessOrthogonal hd

theorem GDeriv.gnetStatic_stars (d : GDeriv Γ) (hd : d.CutFree) :
    (d.gnetStatic hd).stars = d.net := rfl

/-- **Trees against the switchings, at one bound of the keys, give the tree condition.** -/
theorem treeCondition_of_switchingTreeCondition (hG : GShape (rootPlacement Γ 0) Ψ)
    (hSw : ∃ K, (∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < K) ∧
      ∀ S, PlacedSwitchPart (rootPlacement Γ 0) S →
        Tree K S (starPartition Ψ (placedSign (rootPlacement Γ 0)))) :
    TreeCondition (rootPlacement Γ 0) Ψ :=
  (netsTreeCondition Γ).treeCondition_of_switchingTreeCondition hG hSw

/-- **The tree condition holds exactly when it holds against the switchings**, for every `Γ`. -/
theorem switchingTreeCondition_iff_treeCondition (hG : GShape (rootPlacement Γ 0) Ψ) :
    SwitchingTreeCondition (rootPlacement Γ 0) Ψ ↔ TreeCondition (rootPlacement Γ 0) Ψ :=
  (netsTreeCondition Γ).switchingTreeCondition_iff_treeCondition hG

/-- **The tree condition is the correctness of the cell net** (Danos–Regnier for G), for a
non-empty conclusion. -/
theorem treeCondition_iff_correct (hΓ : Γ ≠ []) (hG : GShape (rootPlacement Γ 0) Ψ) :
    TreeCondition (rootPlacement Γ 0) Ψ ↔ hG.toCNet.Correct ∧ hG.toCNet.Connected :=
  (netsTreeCondition Γ).treeCondition_iff_correct hΓ hG

/-- **The tree condition is derivability**, for a non-empty conclusion: a G-shaped constellation
satisfies it exactly when it presents the net of a cut-free derivation. -/
theorem treeCondition_iff_derivable (hΓ : Γ ≠ []) (hG : GShape (rootPlacement Γ 0) Ψ) :
    TreeCondition (rootPlacement Γ 0) Ψ ↔
      ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent Ψ :=
  (netsTreeCondition Γ).treeCondition_iff_derivable hΓ hG

/-- **The static correspondence**, with no hypothesis and no `hMGU`: (i) `[d] ↦ [d.net]` is well
defined and injective up to presentation (A2's kernel); (ii) every G-net is presented by the net
of a cut-free derivation; (iii) the net of every cut-free derivation is the stars of a G-net
(`GDeriv.gnetStatic`). So `[d] ↦ [d.net]` is a bijection from the cut-free derivations up to
`GDeriv.Equiv` onto the G-nets up to presentation. -/
theorem GDeriv.net_correspondence_static (Γ : List Formula) :
    (∀ (d d' : GDeriv Γ) (hd : d.CutFree) (hd' : d'.CutFree),
        d.net.PresentationEquivalent d'.net ↔ GDeriv.Equiv d d' hd hd') ∧
      (∀ N : GNet (rootPlacement Γ 0),
        ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars) ∧
      ∀ d : GDeriv Γ, d.CutFree → ∃ N : GNet (rootPlacement Γ 0), N.stars = d.net :=
  (netsTreeCondition Γ).net_correspondence

/-! ### Stellar interpretation -/

/-- **The executing G-net is the static one**: both have the net for stars. So `hMGU` is not
needed for the G-net of a derivation. -/
theorem GDeriv.gnet_eq_gnetStatic
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (d : GDeriv Γ) (hd : d.CutFree) :
    d.gnet hMGU hd = d.gnetStatic hd :=
  GNet.ext_stars (d.gnet_stars hMGU hd)

end TheoremW

end TranscendentalSyntax.MLL.LocalisedStellar
