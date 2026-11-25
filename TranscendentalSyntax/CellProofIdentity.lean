import TranscendentalSyntax.ODerivations
import TranscendentalSyntax.CoxeterPresentation
import TranscendentalSyntax.CellDerivationExchange
import TranscendentalSyntax.CellDerivationCommutation

/-!
# Cell derivations: proof identity

Two derivations placed at an apart placement have the same cells, up to order, exactly when the
exchange moves and the MLL commutations relate them (`ProofIdentity`). This is A2's kernel for
cell derivations (#58, C3), for any cell signature. `proofIdentity_of` assembles it from its two
layers, given as propositions: Theorem X (`ExchangeLayer`, the exchange moves and erasure) and
Theorem K (`CommutationLayer`, the commutations and the cells of o-derivations). `proofIdentity`
instantiates them, with Fact C (`Coxeter.presentation`), and `CDeriv.cellsAt_perm_iff` states the
result for one placement.

- **Same proof, same cells** (⟸). The exchange moves keep the erasure, a commutation keeps the
  cells of the erasure up to order (`ODeriv.StepIn.cells_perm`), and an erasure has the
  derivation's cells (`CDeriv.cells_erase`).
- **Same cells, same proof** (⟹). The erasures of the two derivations derive one apart placement
  (`CDeriv.erase_of`) and have the same cells, so Theorem K relates them by commutations. Along
  the chain:
  - each o-derivation derives the placement (`ODeriv.Equiv.of_iff`);
  - so each is an erasure (`ODeriv.exists_cderiv`);
  - one commutation between two erasures is a move of `CDeriv.Equiv`;
  - two derivations with one erasure are related by exchange moves (Theorem X).

**Sources and labels.** The assembly is §4.3 of the design (`lit/proof-identity-design.md`)
[derived there]. It needs no choice of lifts of the commutations: a commutation between any two
erasures is a move [Lean].
-/

namespace TranscendentalSyntax.MLL.CellNets

variable {S : CellSig}

/-- **Commutation chains lift to derivations**: along a chain of commutations between
o-derivations of an apart placement, any two derivations erasing to its ends are related by the
moves. -/
private theorem equiv_of_oequiv (hX : ExchangeLayer) {Γ : List Formula} {ws : List Addr}
    (hl : ws.length = Γ.length) (hA : Plc.Apart (Γ.zip ws)) {T T' : ODeriv S}
    (h : ODeriv.Equiv T T') :
    T.Of (Γ.zip ws) → ∀ d d' : CDeriv S Γ, d.erase ws = T → d'.erase ws = T' →
      CDeriv.Equiv ws d d' := by
  induction h with
  | refl =>
      intro _ d d' e e'
      exact .exch ((hX S Γ ws hl hA d d').1 (e.trans e'.symm))
  | symm h ih =>
      intro hT d d' e e'
      exact (ih ((h.of_iff hA).2 hT) d' d e' e).symm
  | trans h₁ _ ih₁ ih₂ =>
      intro hT d d'' e e''
      have hT' := (h₁.of_iff hA).1 hT
      obtain ⟨d', e'⟩ := ODeriv.exists_cderiv hT' hl
      exact (ih₁ hT d d' e e').trans (ih₂ hT' d' d'' e' e'')
  | step hs =>
      intro _ d d' e e'
      exact .comm (by rw [e, e']; exact hs)

/-- **Proof identity from its two layers**: Theorem X and Theorem K give that derivations with
the same cells are the same proof up to the moves. -/
theorem proofIdentity_of (hX : ExchangeLayer) (hK : CommutationLayer) : ProofIdentity := by
  intro S Γ ws hl hA d d'
  constructor
  · intro hc
    have hcells : (d.erase ws).cells.Perm (d'.erase ws).cells := by
      rw [CDeriv.cells_erase d ws hl, CDeriv.cells_erase d' ws hl]
      exact hc
    exact equiv_of_oequiv hX hl hA ((hK S (Γ.zip ws) hA (d.erase ws) (d'.erase ws)
      (CDeriv.erase_of d ws hl) (CDeriv.erase_of d' ws hl)).1 hcells)
      (CDeriv.erase_of d ws hl) d d' rfl rfl
  · intro h
    induction h with
    | @exch d d' hx =>
        rw [← CDeriv.cells_erase d ws hl, ← CDeriv.cells_erase d' ws hl,
          (hX S Γ ws hl hA d d').2 hx]
    | @comm d d' hs =>
        rw [← CDeriv.cells_erase d ws hl, ← CDeriv.cells_erase d' ws hl]
        exact hs.cells_perm
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Proof identity for cell derivations**: Theorem X, with Fact C, and Theorem K. -/
theorem proofIdentity : ProofIdentity :=
  proofIdentity_of (exchangeLayer Coxeter.presentation) commutationLayer

/-- **Same cells, same proof**: two derivations placed at an apart placement have the same cells,
up to order, exactly when the exchange moves and the MLL commutations relate them. -/
theorem CDeriv.cellsAt_perm_iff {Γ : List Formula} {ws : List Addr} (hl : ws.length = Γ.length)
    (hA : Plc.Apart (Γ.zip ws)) (d d' : CDeriv S Γ) :
    (d.cellsAt ws).Perm (d'.cellsAt ws) ↔ CDeriv.Equiv ws d d' :=
  proofIdentity S Γ ws hl hA d d'

end TranscendentalSyntax.MLL.CellNets
