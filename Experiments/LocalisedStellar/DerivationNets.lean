import Experiments.LocalisedStellar.GDerivationBlocks
import Experiments.LocalisedStellar.AxiomStars
import Experiments.LocalisedStellar.GNets
import Experiments.LocalisedStellar.Recognition
import Experiments.LocalisedStellar.ErasedArrowClasses

/-!
# The localised stellar model: the net of a G-derivation, and the interpretation as its net

**The net of a derivation** (`GDeriv.blocks`, `GDeriv.net`, defined in
`LocalisedStellar.GDerivationBlocks`), by recursion on the derivation, with
no relocation, no execution and no choice: for a cut-free derivation, one block per axiom occurrence
(`Block`; the cut branch is a placeholder, see `GDeriv.blocks`), each entry
`(sign, address, variable)` with its leaf traced to the conclusion by explicit address maps,
- `par`: `(0, π) ↦ (0, l·π)`, `(1, π) ↦ (0, r·π)`, `(k+2, π) ↦ (k+1, π)` (`parAddr`);
- `tensor`, left premise: `(0, π) ↦ (0, l·π)`, `(k+1, π) ↦ (k+1, π)` (`tensorAddrL`); right
  premise: `(0, π) ↦ (0, r·π)`, `(k+1, π) ↦ (|Γ|+1+k, π)` (`tensorAddrR`);
- `exch Γ₀`: each root moved to its index under `exchIso`, the swap of the roots `|Γ₀|` and
  `|Γ₀|+1` (`permAddr`).

`⟦net d⟧` is the constellation with one star per block, the site ray of each entry at its address
(`netBlockStar`). For a cut-free derivation, every address is below a root of the conclusion
(`GDeriv.blocks_lt`), and no ray is plain (`GDeriv.net_noPlain`).

The net's independence of execution is mathematical: its definitions (`GDeriv.blocks`,
`GDeriv.net`), and `GDeriv.blocks_lt` and `GDeriv.net_noPlain` with their proofs, use no execution,
no `hMGU` and no choice (their axioms are `propext` and `Quot.sound` at most). The definitions
and `GDeriv.blocks_lt` are in `LocalisedStellar.GDerivationBlocks`, which imports only G's syntax
and the model's base: no module of the localised model's execution layer, though the library's
execution infrastructure comes in through `LocalisedStellar.Core`. This module imports
`LocalisedStellar.AxiomStars` and modules of the model whose results execute; it keeps
`GDeriv.net_noPlain`, whose proof uses `rayRef_of_some` from `LocalisedStellar.PlainRayErasure`.

**Proposition I** (`GDeriv.axStars_equiv_net`; the proposition of that name in #58's notes on A2,
issuecomment-7166784177): for cut-free `d`, `axStars d` is a presentation of `net d`. By induction:
each case of `axStars` relocates by a relocation that moves the premise's roots exactly as the
address maps do (`movesPlacement_root`, from `MovesPlacement`), on rays whose addresses are below
the premise's roots (`GDeriv.blocks_lt`); the tensor takes the disjoint union, a presentation of the
appended blocks. Neither side executes, and there is no `hMGU`; the relocations of `GDeriv.axStars`
are chosen (`moveRel`), so this proof, unlike the net, uses choice.

**Stellar interpretation.**
- **The interpretation clause** (`GDeriv.interp_eq_net`): the interpretation of a cut-free `d` is
  the class of `net d`, an equality in Shulman's hom-set, so up to `~ps` (from
  `GDeriv.interp_eq_axStars` and Proposition I). In particular `net d` is sign-tested.
- **The executing G-net** (`GDeriv.gnet`, `GDeriv.gnet_stars`): the G-net whose stars are exactly
  `net d`. Its sign test, and so its correctness, comes from the interpretation, which takes `hMGU`:
  `GNet.ofSignTested` reads it as a G-net by the characterisation, with no induction over
  switchings. Package 7's PR 7G identifies it with the static G-net, built with no `hMGU`.

`hMGU` is explicit, as the first explicit argument, exactly in `GDeriv.interp_eq_net`,
`GDeriv.gnet` and `GDeriv.gnet_stars`. The equalities are kept apart: presentation equivalence for
Proposition I, `~ps` for the interpretation clause, and equality of constellations for
`GDeriv.gnet_stars`. Nothing here is up to `~E`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7166784177). Proposition I by induction on the derivation, with the
relocations' moves; the interpretation clause from it and `GDeriv.interp_eq_axStars`.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GeneralisedAxioms`, `LocalisedStellar.AxiomStars`, `LocalisedStellar.GNets`,
`LocalisedStellar.ArrowStarPolycategory`, `LocalisedStellar.PlacementRelocation`,
`LocalisedStellar.ErasedArrowClasses` and `LocalisedStellar.Recognition`, through their theorems,
and that of `LocalisedStellar.GDerivationBlocks`.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryNetInterp.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, unchanged
but for these:
- the names: `moves_root`, `par_moves`, `tensorRelLeft_moves`, `tensorRelRight_moves` and
  `exch_moves` are `movesPlacement_root`, `par_movesPlacement`, `tensorRelLeft_movesPlacement`,
  `tensorRelRight_movesPlacement` and `exch_movesPlacement`, after `main`'s `MovesPlacement`;
  `SignTestedOver` is `IsSignTestedArrow`; and the probes' names of `main`'s lemmas are `main`'s
  (`movesPlacement_congr`, `rename_relocateRay`, `exists_movesPlacement_apart`);
- three duplicates are dropped for `main`'s: `ray_siteRay` is `relocate_siteRay`,
  `placedApart_children` is `PlacedApart.children`, and `erasePlain_eq_of_noPlain` is
  `erasePlain_eq_self_of_not_plain`, whose hypothesis has explicit binders, so the proof of
  `GDeriv.gnet_stars` passes `fun _ _ _ hx => d.net_noPlain hx`;
- `GDeriv.gnet`'s docstring no longer cites a research file, and two docstrings and a section
  heading no longer name research labels; one line is rewrapped;
- since promotion package 8's PR 8A′, the static net is in `LocalisedStellar.GDerivationBlocks`,
  moved unchanged (names, statements, docstrings and proofs): `Block`, `parAddr`, `tensorAddrL`,
  `tensorAddrR`, `permAddr`, `Block.move`, `GDeriv.blocks`, `netBlockStar`, `GDeriv.net`,
  `GDeriv.blocks_lt` and `presEquivOfEq`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The statements
are about cut-free derivations. Not stated here: the identification of `GDeriv.gnet` with the
static G-net (7G), and any composition of derivations or nets.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Relocating blocks -/

section Relocate

/-- **Relocating the stars of blocks moves their addresses**, when the relocation does so on
them. -/
theorem relocate_blocks {ρ : SiteRelocation} {f : SequentVertex → SequentVertex} {bs : List Block}
    (h : ∀ b ∈ bs, ∀ c ∈ b, ρ.map (.address c.2.1) = .address (f c.2.1)) :
    ρ.relocate (RawConstellation.ofList (bs.map netBlockStar)) =
      RawConstellation.ofList ((bs.map (Block.move f)).map netBlockStar) := by
  funext k
  show ((bs.map netBlockStar)[k]?).map (RawStar.mapRays ρ.ray) = _
  rw [← List.getElem?_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  show RawStar.mapRays ρ.ray (netBlockStar b) = netBlockStar (Block.move f b)
  unfold netBlockStar Block.move
  rw [← listStar_ofFn (RawStar.mapRays ρ.ray _), ofFn_mapRays,
    ofFn_listStar, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  show ρ.ray (siteRay c.1 (.address c.2.1) (.var c.2.2)) = siteRay c.1 (.address (f c.2.1)) _
  rw [relocate_siteRay, h b hb c hc]

theorem rootPlacement_getElem? : ∀ (Γ : List Formula) (m k : Nat) (hk : k < Γ.length),
    (rootPlacement Γ m)[k]? = some (Γ[k], ((m + k, []) : SequentVertex))
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | A :: Γ, m, 0, _ => by simp [rootPlacement]
  | A :: Γ, m, k + 1, hk => by
      have := rootPlacement_getElem? Γ (m + 1) k (by simp at hk; omega)
      simp only [rootPlacement, List.getElem?_cons_succ, this, List.getElem_cons_succ]
      congr 3
      omega

/-- **A relocation moving a root placement**, on the addresses below a root. -/
theorem movesPlacement_root {ρ : SiteRelocation} {Θ₀ : List Formula} {Θ' : Placement}
    (h : MovesPlacement ρ (rootPlacement Θ₀ 0) Θ') {k : Nat} (hk : k < Θ₀.length)
    {c' : Formula × SequentVertex} (hc : Θ'[k]? = some c') (π : List Branch) :
    ρ.map (.address (k, π)) = .address (c'.2.1, c'.2.2 ++ π) := by
  have hb := (moves_getElem? h (rootPlacement_getElem? Θ₀ 0 k hk) hc).2 π
  simpa using hb

end Relocate

/-! ## The moves of the rules -/

section MovesPlacement

theorem par_movesPlacement (A B : Formula) (Γ : List Formula) :
    MovesPlacement (moveRel (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ))
      (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ) :=
  moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootPlacement])
    (rootPlacement_apart _ 0) ((rootPlacement_apart (.par A B :: Γ) 0).children))

theorem tensorRelLeft_movesPlacement (A : Formula) (Γ : List Formula) :
    MovesPlacement (tensorRelLeft A Γ) (rootPlacement (A :: Γ) 0)
      ((A, child (0, []) .left) :: rootPlacement Γ 1) :=
  moveRel_moves (exists_movesPlacement_apart (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt])
    (rootPlacement_apart _ 0) (by
      rw [rootPlacement_eq_rootsAt]
      exact placedApart_append_zipIdx (l := [(A, child (0, []) .left)]) (by simp)
        (by simp [child])))

theorem tensorRelRight_movesPlacement (B : Formula) (Γ Δ : List Formula) :
    MovesPlacement (tensorRelRight B Γ Δ) (rootPlacement (B :: Δ) 0)
      ((B, child (0, []) .right) :: rootPlacement Δ (Γ.length + 1)) :=
  moveRel_moves (exists_movesPlacement_apart (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt])
    (rootPlacement_apart _ 0) (by
      rw [rootPlacement_eq_rootsAt]
      exact placedApart_append_zipIdx (l := [(B, child (0, []) .right)]) (by simp)
        (by simp [child])))

theorem exch_movesPlacement (Γ : List Formula) (A B : Formula) (Δ : List Formula) :
    MovesPlacement (moveRel (rootsAt ((exchIso Γ A B Δ).pos.map Prod.fst).zipIdx)
        (rootsAt (exchIso Γ A B Δ).pos))
      (rootPlacement (Γ ++ A :: B :: Δ) 0) (rootsAt (exchIso Γ A B Δ).pos) :=
  movesPlacement_congr (named_moves' (Γ := Γ ++ A :: B :: Δ) (exchIso Γ A B Δ).fst
    (exchIso Γ A B Δ).nodup) (rootPlacement_eq_rootsAt _ 0).symm rfl

end MovesPlacement

/-! ## Proposition I -/

section PropI

/-- **Proposition I**: the stars of the axioms of a cut-free derivation, relocated, are a
presentation of its net. -/
theorem GDeriv.axStars_equiv_net : ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree →
    d.axStars.PresentationEquivalent d.net
  | _, .ax e _, _ => by
      refine ⟨?_⟩
      show (gStar e).PresentationEquiv (RawConstellation.ofList _)
      rw [show ((GDeriv.ax e ‹_›).blocks).map netBlockStar = [⟨e.length, fun p =>
          siteRay (e.get p).1 (rootSite p.val) (.var (e.get p).2.2)⟩] from by
        simp only [GDeriv.blocks, List.map_cons, List.map_nil, netBlockStar, List.map_ofFn]
        rw [← listStar_ofFn ⟨e.length, _⟩]
        rfl]
      exact RawConstellation.PresentationEquiv.refl _
  | _, .par (A := A) (B := B) (Γ := Γ) d, hd => by
      obtain ⟨e⟩ := GDeriv.axStars_equiv_net d hd
      have hm := par_movesPlacement A B Γ
      refine ⟨(mapRays_equiv (g := (moveRel _ _).ray) (fun π t => rename_relocateRay π.forward t)
        e).trans (presEquivOfEq ?_)⟩
      refine relocate_blocks fun b hb c hc => ?_
      have hlt := GDeriv.blocks_lt d hd b hb c hc
      obtain ⟨s, ⟨k, π⟩, z⟩ := c
      simp only [List.length_cons] at hlt
      match k, hlt with
      | 0, h => exact movesPlacement_root hm h rfl π
      | 1, h => exact movesPlacement_root hm h rfl π
      | k + 2, h =>
          rw [movesPlacement_root hm h (c' := (Γ[k], ((1 + k, []) : SequentVertex)))
            (by simp only [parPlacement, List.getElem?_cons_succ]
                exact rootPlacement_getElem? Γ 1 k (by omega)) π]
          simp only [parAddr, List.nil_append]
          congr 2
          omega
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d d', hd => by
      obtain ⟨e₁⟩ := GDeriv.axStars_equiv_net d hd.1
      obtain ⟨e₂⟩ := GDeriv.axStars_equiv_net d' hd.2
      have hL := tensorRelLeft_movesPlacement A Γ
      have hR := tensorRelRight_movesPlacement B Γ Δ
      have h₁ : (tensorRelLeft A Γ).relocate d.net =
          RawConstellation.ofList ((d.blocks.map (Block.move tensorAddrL)).map netBlockStar) :=
        relocate_blocks fun b hb c hc => by
          have hlt := GDeriv.blocks_lt d hd.1 b hb c hc
          obtain ⟨s, ⟨k, π⟩, z⟩ := c
          simp only [List.length_cons] at hlt
          match k, hlt with
          | 0, h => exact movesPlacement_root hL h rfl π
          | k + 1, h =>
              rw [movesPlacement_root hL h (c' := (Γ[k], ((1 + k, []) : SequentVertex)))
                (by simp only [List.getElem?_cons_succ]
                    exact rootPlacement_getElem? Γ 1 k (by omega)) π]
              simp only [tensorAddrL, List.nil_append]
              congr 2
              omega
      have h₂ : (tensorRelRight B Γ Δ).relocate d'.net =
          RawConstellation.ofList ((d'.blocks.map (Block.move (tensorAddrR Γ.length))).map
            netBlockStar) :=
        relocate_blocks fun b hb c hc => by
          have hlt := GDeriv.blocks_lt d' hd.2 b hb c hc
          obtain ⟨s, ⟨k, π⟩, z⟩ := c
          simp only [List.length_cons] at hlt
          match k, hlt with
          | 0, h => exact movesPlacement_root hR h rfl π
          | k + 1, h =>
              rw [movesPlacement_root hR h (c' := (Δ[k], ((Γ.length + 1 + k, []) : SequentVertex)))
                (by simp only [List.getElem?_cons_succ]
                    exact rootPlacement_getElem? Δ (Γ.length + 1) k (by omega)) π]
              simp only [tensorAddrR, List.nil_append]
      have f₁ := (mapRays_equiv (g := (tensorRelLeft A Γ).ray)
        (fun π t => rename_relocateRay π.forward t) e₁).trans (presEquivOfEq h₁)
      have f₂ := (mapRays_equiv (g := (tensorRelRight B Γ Δ).ray)
        (fun π t => rename_relocateRay π.forward t) e₂).trans (presEquivOfEq h₂)
      have f₃ : ((RawConstellation.ofList ((d.blocks.map (Block.move tensorAddrL)).map
          netBlockStar)).disjointUnion (RawConstellation.ofList
            ((d'.blocks.map (Block.move (tensorAddrR Γ.length))).map
              netBlockStar))).PresentationEquiv (GDeriv.tensor d d').net := by
        unfold GDeriv.net
        simp only [GDeriv.blocks, List.map_append]
        exact (RawConstellation.ofListAppend _ _).symm
      exact ⟨(f₁.disjointUnion f₂).trans f₃⟩
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, hd => by
      obtain ⟨e⟩ := GDeriv.axStars_equiv_net d hd
      have hm := exch_movesPlacement Γ A B Δ
      have hQ : ((exchIso Γ A B Δ).pos).length = (Γ ++ A :: B :: Δ).length := by
        rw [← List.length_map (f := Prod.fst), (exchIso Γ A B Δ).fst]
      have h₁ : (named (exchIso Γ A B Δ).pos) d.net = (GDeriv.exch Γ d).net :=
        relocate_blocks fun b hb c hc => by
          have hlt := GDeriv.blocks_lt d hd b hb c hc
          obtain ⟨s, ⟨k, π⟩, z⟩ := c
          have hk : k < ((exchIso Γ A B Δ).pos).length := hQ ▸ hlt
          rw [movesPlacement_root hm hlt (c' := (((exchIso Γ A B Δ).pos)[k].1,
            ((((exchIso Γ A B Δ).pos)[k].2, []) : SequentVertex)))
            (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk]) π]
          simp [permAddr, List.getElem?_eq_getElem hk]
      exact ⟨(mapRays_equiv (g := (moveRel _ _).ray) (fun π t => rename_relocateRay π.forward t)
        e).trans (presEquivOfEq h₁)⟩
  | _, .cut _ _, hd => hd.elim

end PropI

/-! ## The interpretation clause -/

section Interp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The interpretation clause**: the interpretation of a cut-free derivation is the class of its
net, up to `~ps` (`GDeriv.interp_eq_axStars` and Proposition I). -/
theorem GDeriv.interp_eq_net {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    ∃ h : IsSignTestedArrow (rootPlacement Γ 0) d.net,
      (isSignTestedArrow_closed hMGU).laws.cls h = d.interp hMGU := by
  obtain ⟨h, e⟩ := d.interp_eq_axStars hMGU hd
  have hps := PlainSiteEquivalent.of_equivalent (d.axStars_equiv_net hd)
  exact ⟨(isSignTestedArrow_closed hMGU).congr hps h,
    ((isSignTestedArrow_closed hMGU).laws.cls_eq _ _ hps.symm).trans e⟩

/-- **The net is the stars of a G-net**: sign-tested, so a G-net by the characterisation. Its sign
test comes from the interpretation, which takes `hMGU`. -/
noncomputable def GDeriv.gnet {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    GNet (rootPlacement Γ 0) :=
  GNet.ofSignTested (rootPlacement_apart Γ 0) (d.interp_eq_net hMGU hd).1.2

/-- **The net has no plain ray**: every ray is a site ray. -/
theorem GDeriv.net_noPlain {Γ : List Formula} (d : GDeriv Γ) {k p : Nat} {x : Term signature}
    (hx : d.net.rayRef k p = some x) : ¬ PlainTerm x := by
  have hk := RawConstellation.isSome_of_rayRef hx
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  rw [rayRef_of_some hs] at hx
  split at hx
  · rename_i hp
    obtain ⟨b, -, rfl⟩ : ∃ b ∈ d.blocks, netBlockStar b = s :=
      List.mem_map.mp (List.mem_of_getElem? (show (d.blocks.map netBlockStar)[k]? = some s from hs))
    obtain rfl := Option.some.inj hx
    simp only [netBlockStar, listStar, Fin.getElem_fin, List.getElem_map]
    exact siteRay_not_plain
  · cases hx

/-- **Its stars are the net itself.** -/
theorem GDeriv.gnet_stars {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    (d.gnet hMGU hd).stars = d.net := by
  show erasePlain d.net = d.net
  exact erasePlain_eq_self_of_not_plain fun _ _ _ hx => d.net_noPlain hx

end Interp

end TranscendentalSyntax.MLL.LocalisedStellar
