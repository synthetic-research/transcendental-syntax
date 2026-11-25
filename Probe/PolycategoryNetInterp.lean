import Probe.PolycategoryGNetFusion

/-!
# Probe (research only, #58 C3): the interpretation of a cut-free G-derivation is its net (track D)

Track D. Every result is [Lean]. It removes the hand step of A2's interpretation clause
(`lit/a2-permutations.md` §4, Proposition I).

**The net of a derivation** (`GDeriv.blocks`, `GDeriv.net`), by the recursion of §1.2, with no
relocation and no choice: one block per axiom occurrence, each entry `(sign, address, variable)`
with its leaf traced to the conclusion by explicit address maps,
- `par`: `(0, π) ↦ (0, l·π)`, `(1, π) ↦ (0, r·π)`, `(k+2, π) ↦ (k+1, π)` (`parAddr`);
- `tensor`, left premise: `(0, π) ↦ (0, l·π)`, `(k+1, π) ↦ (k+1, π)` (`tensorAddrL`); right
  premise: `(0, π) ↦ (0, r·π)`, `(k+1, π) ↦ (|Γ|+1+k, π)` (`tensorAddrR`);
- `exch Γ₀`: each root moved to its index under `exchIso`, the swap of the roots `|Γ₀|` and
  `|Γ₀|+1` (`permAddr`).
`⟦net d⟧` is the constellation with one star per block, the site ray of each entry at its address
(`netBlockStar`).

**Proposition I** (`GDeriv.axStars_equiv_net`): for cut-free `d`, `axStars d` is a presentation of
`net d`. By induction: each case of `axStars` relocates by a relocation that moves the premise's
roots exactly as the address maps do (`moves_root`, from `Moves`), on rays whose addresses are below
the premise's roots (`GDeriv.blocks_lt`); the tensor takes the disjoint union, a presentation of the
appended blocks (`RawConstellation.ofListAppend`).

**A2's interpretation clause** (`GDeriv.interp_eq_net`): `d.interp` is the class of `net d`, with
`GDeriv.interp_eq_axStars`. And `net d` is the stars of a G-net (`GDeriv.gnet`,
`GDeriv.gnet_stars`): it is sign-tested, so its correctness comes from the characterisation
(`GNet.ofSignTested`), with no separate induction over switchings.

`hMGU` where the interpretation is. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves mapRays_equiv rename_ray)
open ProbeResidual (erasePlain)
open ProbeFrozenCut (exists_moves)

/-! ## Blocks and their address maps -/

section Blocks

/-- **A block**: for each entry, its sign, its traced leaf and its variable. -/
abbrev Block : Type := List (Bool × SequentVertex × Nat)

def parAddr : SequentVertex → SequentVertex
  | (0, π) => (0, .left :: π)
  | (1, π) => (0, .right :: π)
  | (k + 2, π) => (k + 1, π)

def tensorAddrL : SequentVertex → SequentVertex
  | (0, π) => (0, .left :: π)
  | (k + 1, π) => (k + 1, π)

def tensorAddrR (n : Nat) : SequentVertex → SequentVertex
  | (0, π) => (0, .right :: π)
  | (k + 1, π) => (n + 1 + k, π)

/-- **`exch`**: each root moved to its index in the exchanged list, read off the permutation's
positions (`exchIso`, the swap of the roots `|Γ₀|` and `|Γ₀| + 1`). -/
def permAddr (Q : List (Formula × Nat)) (v : SequentVertex) : SequentVertex :=
  ((Q[v.1]?.map Prod.snd).getD v.1, v.2)

/-- **A block, its addresses moved.** -/
def Block.move (f : SequentVertex → SequentVertex) (b : Block) : Block :=
  b.map fun c => (c.1, f c.2.1, c.2.2)

/-- **The blocks of a derivation**, by the recursion of A2 §1.2. -/
def GDeriv.blocks : {Γ : List Formula} → GDeriv Γ → List Block
  | _, .ax e _ => [List.ofFn fun p : Fin e.length => ((e.get p).1, ((p.val, []) : SequentVertex),
      (e.get p).2.2)]
  | _, .par d => d.blocks.map (Block.move parAddr)
  | _, .tensor (Γ := Γ) d d' =>
      d.blocks.map (Block.move tensorAddrL) ++ d'.blocks.map (Block.move (tensorAddrR Γ.length))
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d =>
      d.blocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos))
  | _, .cut d _ => d.blocks

/-- **The star of a block**: the site ray of each entry at its address. -/
def netBlockStar (b : Block) : RawStar signature :=
  listStar (b.map fun c => siteRay c.1 (.address c.2.1) (.var c.2.2))

/-- **⟦net d⟧**: one star per block. -/
def GDeriv.net {Γ : List Formula} (d : GDeriv Γ) : RawConstellation signature :=
  RawConstellation.ofList (d.blocks.map netBlockStar)

/-- **The addresses of a cut-free derivation's blocks are below the roots of its conclusion.** -/
theorem GDeriv.blocks_lt : ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree →
    ∀ b ∈ d.blocks, ∀ c ∈ b, c.2.1.1 < Γ.length
  | _, .ax e _, _, b, hb, c, hc => by
      simp only [GDeriv.blocks, List.mem_singleton] at hb
      subst hb
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      simp [GAxiom.sequent]
  | _, .par d, hd, b, hb, c, hc => by
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have := GDeriv.blocks_lt d hd b₀ hb₀ c₀ hc₀
      obtain ⟨s, ⟨k, π⟩, z⟩ := c₀
      simp only [List.length_cons] at this ⊢
      match k, this with
      | 0, _ => simp [parAddr]
      | 1, _ => simp [parAddr]
      | k + 2, h => simp only [parAddr]; omega
  | _, .tensor (Γ := Γ) (Δ := Δ) d d', hd, b, hb, c, hc => by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have := GDeriv.blocks_lt d hd.1 b₀ hb₀ c₀ hc₀
        obtain ⟨s, ⟨k, π⟩, z⟩ := c₀
        simp only [List.length_cons, List.length_append] at this ⊢
        match k, this with
        | 0, _ => simp [tensorAddrL]
        | k + 1, h => simp only [tensorAddrL]; omega
      · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have := GDeriv.blocks_lt d' hd.2 b₀ hb₀ c₀ hc₀
        obtain ⟨s, ⟨k, π⟩, z⟩ := c₀
        simp only [List.length_cons, List.length_append] at this ⊢
        match k, this with
        | 0, _ => simp [tensorAddrR]
        | k + 1, h => simp only [tensorAddrR]; omega
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, hd, b, hb, c, hc => by
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hlt := GDeriv.blocks_lt d hd b₀ hb₀ c₀ hc₀
      have hQ : ((exchIso Γ A B Δ).pos).length = (Γ ++ A :: B :: Δ).length := by
        rw [← List.length_map (f := Prod.fst), (exchIso Γ A B Δ).fst]
      have hk : c₀.2.1.1 < ((exchIso Γ A B Δ).pos).length := hQ ▸ hlt
      show (permAddr (exchIso Γ A B Δ).pos c₀.2.1).1 < _
      simp only [permAddr, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      have hm := (exchIso Γ A B Δ).perm.subset (List.getElem_mem hk)
      have := (List.mem_zipIdx hm).2.1
      simp only [List.length_append, List.length_cons, List.get_eq_getElem] at this ⊢
      omega
  | _, .cut _ _, hd, _, _, _, _ => hd.elim

end Blocks

/-! ## Relocating blocks -/

section Relocate

/-- **A site ray, relocated**, is the site ray at the image of its site. -/
theorem ray_siteRay (ρ : SiteRelocation) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ρ.ray (siteRay b ℓ t) = siteRay b (ρ.map ℓ) t :=
  colouredBy_congr (SiteRelocation.colourMap_colour ρ ℓ) b t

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
  rw [← ProbeResidual.listStar_ofFn (RawStar.mapRays ρ.ray _), ProbeResidual.ofFn_mapRays,
    ProbeResidual.ofFn_listStar, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  show ρ.ray (siteRay c.1 (.address c.2.1) (.var c.2.2)) = siteRay c.1 (.address (f c.2.1)) _
  rw [ray_siteRay, h b hb c hc]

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
theorem moves_root {ρ : SiteRelocation} {Θ₀ : List Formula} {Θ' : Placement}
    (h : Moves ρ (rootPlacement Θ₀ 0) Θ') {k : Nat} (hk : k < Θ₀.length)
    {c' : Formula × SequentVertex} (hc : Θ'[k]? = some c') (π : List Branch) :
    ρ.map (.address (k, π)) = .address (c'.2.1, c'.2.2 ++ π) := by
  have hb := (moves_getElem? h (rootPlacement_getElem? Θ₀ 0 k hk) hc).2 π
  simpa using hb

end Relocate

/-! ## The moves of the rules -/

section Moves

def presEquivOfEq {Φ Ψ : RawConstellation signature} (h : Φ = Ψ) : Φ.PresentationEquiv Ψ :=
  h ▸ RawConstellation.PresentationEquiv.refl Φ

theorem par_moves (A B : Formula) (Γ : List Formula) :
    Moves (moveRel (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ))
      (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ) :=
  moveRel_moves (exists_moves (by simp [map_fst_rootPlacement]) (rootPlacement_apart _ 0)
    (placedApart_children (rootPlacement_apart (.par A B :: Γ) 0)))

theorem tensorRelLeft_moves (A : Formula) (Γ : List Formula) :
    Moves (tensorRelLeft A Γ) (rootPlacement (A :: Γ) 0)
      ((A, child (0, []) .left) :: rootPlacement Γ 1) :=
  moveRel_moves (exists_moves (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt])
    (rootPlacement_apart _ 0) (by
      rw [rootPlacement_eq_rootsAt]
      exact placedApart_append_zipIdx (l := [(A, child (0, []) .left)]) (by simp)
        (by simp [child])))

theorem tensorRelRight_moves (B : Formula) (Γ Δ : List Formula) :
    Moves (tensorRelRight B Γ Δ) (rootPlacement (B :: Δ) 0)
      ((B, child (0, []) .right) :: rootPlacement Δ (Γ.length + 1)) :=
  moveRel_moves (exists_moves (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt])
    (rootPlacement_apart _ 0) (by
      rw [rootPlacement_eq_rootsAt]
      exact placedApart_append_zipIdx (l := [(B, child (0, []) .right)]) (by simp)
        (by simp [child])))

theorem exch_moves (Γ : List Formula) (A B : Formula) (Δ : List Formula) :
    Moves (moveRel (rootsAt ((exchIso Γ A B Δ).pos.map Prod.fst).zipIdx)
        (rootsAt (exchIso Γ A B Δ).pos))
      (rootPlacement (Γ ++ A :: B :: Δ) 0) (rootsAt (exchIso Γ A B Δ).pos) :=
  ProbeErasedStar.moves_congr (named_moves' (Γ := Γ ++ A :: B :: Δ) (exchIso Γ A B Δ).fst
    (exchIso Γ A B Δ).nodup) (rootPlacement_eq_rootsAt _ 0).symm rfl

end Moves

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
        rw [← ProbeResidual.listStar_ofFn ⟨e.length, _⟩]
        rfl]
      exact RawConstellation.PresentationEquiv.refl _
  | _, .par (A := A) (B := B) (Γ := Γ) d, hd => by
      obtain ⟨e⟩ := GDeriv.axStars_equiv_net d hd
      have hm := par_moves A B Γ
      refine ⟨(mapRays_equiv (g := (moveRel _ _).ray) (fun π t => rename_ray π.forward t)
        e).trans (presEquivOfEq ?_)⟩
      refine relocate_blocks fun b hb c hc => ?_
      have hlt := GDeriv.blocks_lt d hd b hb c hc
      obtain ⟨s, ⟨k, π⟩, z⟩ := c
      simp only [List.length_cons] at hlt
      match k, hlt with
      | 0, h => exact moves_root hm h rfl π
      | 1, h => exact moves_root hm h rfl π
      | k + 2, h =>
          rw [moves_root hm h (c' := (Γ[k], ((1 + k, []) : SequentVertex)))
            (by simp only [parPlacement, List.getElem?_cons_succ]
                exact rootPlacement_getElem? Γ 1 k (by omega)) π]
          simp only [parAddr, List.nil_append]
          congr 2
          omega
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d d', hd => by
      obtain ⟨e₁⟩ := GDeriv.axStars_equiv_net d hd.1
      obtain ⟨e₂⟩ := GDeriv.axStars_equiv_net d' hd.2
      have hL := tensorRelLeft_moves A Γ
      have hR := tensorRelRight_moves B Γ Δ
      have h₁ : (tensorRelLeft A Γ).relocate d.net =
          RawConstellation.ofList ((d.blocks.map (Block.move tensorAddrL)).map netBlockStar) :=
        relocate_blocks fun b hb c hc => by
          have hlt := GDeriv.blocks_lt d hd.1 b hb c hc
          obtain ⟨s, ⟨k, π⟩, z⟩ := c
          simp only [List.length_cons] at hlt
          match k, hlt with
          | 0, h => exact moves_root hL h rfl π
          | k + 1, h =>
              rw [moves_root hL h (c' := (Γ[k], ((1 + k, []) : SequentVertex)))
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
          | 0, h => exact moves_root hR h rfl π
          | k + 1, h =>
              rw [moves_root hR h (c' := (Δ[k], ((Γ.length + 1 + k, []) : SequentVertex)))
                (by simp only [List.getElem?_cons_succ]
                    exact rootPlacement_getElem? Δ (Γ.length + 1) k (by omega)) π]
              simp only [tensorAddrR, List.nil_append]
      have f₁ := (mapRays_equiv (g := (tensorRelLeft A Γ).ray)
        (fun π t => rename_ray π.forward t) e₁).trans (presEquivOfEq h₁)
      have f₂ := (mapRays_equiv (g := (tensorRelRight B Γ Δ).ray)
        (fun π t => rename_ray π.forward t) e₂).trans (presEquivOfEq h₂)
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
      have hm := exch_moves Γ A B Δ
      have hQ : ((exchIso Γ A B Δ).pos).length = (Γ ++ A :: B :: Δ).length := by
        rw [← List.length_map (f := Prod.fst), (exchIso Γ A B Δ).fst]
      have h₁ : (named (exchIso Γ A B Δ).pos) d.net = (GDeriv.exch Γ d).net :=
        relocate_blocks fun b hb c hc => by
          have hlt := GDeriv.blocks_lt d hd b hb c hc
          obtain ⟨s, ⟨k, π⟩, z⟩ := c
          have hk : k < ((exchIso Γ A B Δ).pos).length := hQ ▸ hlt
          rw [moves_root hm hlt (c' := (((exchIso Γ A B Δ).pos)[k].1,
            ((((exchIso Γ A B Δ).pos)[k].2, []) : SequentVertex)))
            (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk]) π]
          simp [permAddr, List.getElem?_eq_getElem hk]
      exact ⟨(mapRays_equiv (g := (moveRel _ _).ray) (fun π t => rename_ray π.forward t)
        e).trans (presEquivOfEq h₁)⟩
  | _, .cut _ _, hd => hd.elim

end PropI

/-! ## A2's interpretation clause -/

section Interp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A2's interpretation clause**: the interpretation of a cut-free derivation is the class of its
net, up to `~ps` (`GDeriv.interp_eq_axStars` and Proposition I). -/
theorem GDeriv.interp_eq_net {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    ∃ h : SignTestedOver (rootPlacement Γ 0) d.net,
      (signTestedOver_closed hMGU).laws.cls h = d.interp hMGU := by
  obtain ⟨h, e⟩ := d.interp_eq_axStars hMGU hd
  have hps := PlainSiteEquivalent.of_equivalent (d.axStars_equiv_net hd)
  exact ⟨(signTestedOver_closed hMGU).congr hps h,
    ((signTestedOver_closed hMGU).laws.cls_eq _ _ hps.symm).trans e⟩

/-- **The net is the stars of a G-net**: sign-tested, so a G-net by the characterisation. Its sign
test comes from the interpretation, which takes `hMGU`. Given Theorem W, the static G-net
`GDeriv.gnetStatic_of` is the same G-net (`GDeriv.gnet_eq_gnetStatic`,
`Probe/PolycategoryStaticCorrectness.lean`), with no `hMGU`. -/
noncomputable def GDeriv.gnet {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    GNet (rootPlacement Γ 0) :=
  GNet.ofSignTested (rootPlacement_apart Γ 0) (d.interp_eq_net hMGU hd).1.2

/-- **The net has no plain ray**: every ray is a site ray. -/
theorem GDeriv.net_noPlain {Γ : List Formula} (d : GDeriv Γ) {k p : Nat} {x : Term signature}
    (hx : d.net.rayRef k p = some x) : ¬ PlainTerm x := by
  have hk := RawConstellation.isSome_of_rayRef hx
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  rw [ProbeResidual.rayRef_of_some hs] at hx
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
  exact ProbeGNetFusion.erasePlain_eq_of_noPlain fun hx => d.net_noPlain hx

end Interp

end TranscendentalSyntax.MLL.ProbeMultiplicative
