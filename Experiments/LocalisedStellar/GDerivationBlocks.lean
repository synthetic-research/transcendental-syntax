import Experiments.LocalisedStellar.GeneralisedAxiomSyntax
import Experiments.LocalisedStellar.Core

/-!
# The localised stellar model: the net of a G-derivation, statically

**The net of a derivation** (`GDeriv.blocks`, `GDeriv.net`), by recursion on the derivation, with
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
(`GDeriv.blocks_lt`). An equality of constellations is read as an equivalence of presentations by
`presEquivOfEq`.

The net is independent of execution. At the level of constants, its definitions and
`GDeriv.blocks_lt` use no execution, no `hMGU` and no choice. At the level of imports, the module
imports only G's syntax (`LocalisedStellar.GeneralisedAxiomSyntax`) and the model's base
(`LocalisedStellar.Core`): no module of the localised model's execution layer. The library's
execution infrastructure (`ExecutionLinkPaths`, `LocatedSwitchingConnectivity`,
`LocatedSwitchingTests` and the modules below them) comes in through `LocalisedStellar.Core`.
That the net has no plain ray (`GDeriv.net_noPlain`), Proposition I and the
interpretation as the net are in `LocalisedStellar.DerivationNets`. `GDeriv.net_noPlain` stays
there because its proof uses `rayRef_of_some`, from `LocalisedStellar.PlainRayErasure`, whose
imports include the model's execution.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Moved, unchanged** (#58, C3, promotion package 8, PR 8A′). These declarations were in
`LocalisedStellar.DerivationNets` (promotion package 7, PR 7C), with the same names, statements,
docstrings and proofs. They come from the probe `Probe/PolycategoryNetInterp.lean` of branch
`research/c3-v0-multiplicative` at d10a4f5, whose changes are listed in
`LocalisedStellar.DerivationNets`.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GeneralisedAxiomSyntax` and `LocalisedStellar.Core`, through their definitions.

**Scope.** The static net of a cut-free derivation; the cut branch of `GDeriv.blocks` is a
placeholder, never the static net of a derivation with cuts (its docstring).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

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

/-- **The blocks of a derivation**, by recursion on it: one block per axiom, whose addresses each
rule moves by its address map. This describes cut-free derivations only: the definition is total,
but its cut branch returns only the left premise's blocks. That branch is a placeholder, never to be
read as the static interpretation of a derivation with cuts; the static treatment of cuts is
package 8's. The statements here are about cut-free derivations. -/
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

/-! ## Equal constellations -/

def presEquivOfEq {Φ Ψ : RawConstellation signature} (h : Φ = Ψ) : Φ.PresentationEquiv Ψ :=
  h ▸ RawConstellation.PresentationEquiv.refl Φ

end TranscendentalSyntax.MLL.LocalisedStellar
