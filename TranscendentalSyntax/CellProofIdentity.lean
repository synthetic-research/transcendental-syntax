import TranscendentalSyntax.ODerivations
import TranscendentalSyntax.CoxeterPresentation
import TranscendentalSyntax.CellDerivationExchange
import TranscendentalSyntax.CellDerivationCommutation

/-!
# Cell derivations: proof identity

Two derivations of one conclusion, placed at an apart placement of the conclusion's length, have
the same cells, up to order, exactly when the exchange moves and the multiplicative rule
commutations relate them (`CDeriv.cellsAt_perm_iff`, and `proofIdentity : ProofIdentity`). This
holds for any cell signature. `proofIdentity_of` assembles it from its two layers, given as
propositions: Theorem X (`ExchangeLayer`, the exchange moves and erasure) and Theorem K
(`CommutationLayer`, the commutations and the cells of o-derivations). `proofIdentity`
instantiates them, with Fact C (`Coxeter.presentation`).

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

**Its place.** Public theory (role P) in the main library, for its own mathematical content: for
cut-free derivations without MIX whose axioms are cells of any arity, having the same cells is
being the same proof up to exchange and the rule commutations. It is A2's kernel at the generic
cell-net level, without the decoration moves that G's cells need (#58, C3; promotion package 6).

**Scope.**
- One placement at a time: `ws` must be apart and have the conclusion's length, and
  `CDeriv.Equiv ws` is relative to it. Nothing is claimed for other address lists.
- The moves are the generic ones only: the Coxeter moves on exchanges and an exchange moving past
  ⅋ or ⊗ (M3a, M3b), and the multiplicative commutations without MIX (M1). Variable renaming (M2)
  and an exchange into an axiom (M3c), which symmetric cells such as G's need, are not moves.
- With `desequentialises` and `sequentialisation`, it bears on the reading of correct, connected
  cell nets as proofs modulo the moves. That correspondence is not stated as a theorem here.

**Imports.** `ODerivations`, `CoxeterPresentation`, and the two layers. The import closure
contains no stellar module, no `PartitionTreeGraph` or `PartitionOrthogonality`, no module of
the Local Yeo theorem (`LocalYeo`, `ParametrisedLocalYeo`, `CuspCounting`), not
`CellSequentialisation`, and no G module.

**Sources.** The assembly is the one #58 records (issuecomment-7171231671) [derived there]. It
needs no choice of lifts of the commutations: a commutation between any two erasures is a move
[Lean].

**Changes from the research proofs.** The research module
`TranscendentalSyntax/CellProofIdentity.lean` of branch `research/c3-cell-identity` at 9e170ce,
whole and unchanged. The header is new.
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
