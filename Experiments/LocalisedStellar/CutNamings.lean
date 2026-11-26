import TranscendentalSyntax.ProofStructures

/-!
# The localised stellar model: the namings of a composite's entries

**The namings of the entries of a composite** along an occurrence of `A`, of `f` over
`Δ₁, A, Δ₂` and `g` over `Ψ₁, A•, Ψ₂`: the entries of the composite are named by their indices
`0, 1, …`, in the order `Δ₁, Δ₂, Ψ₁, Ψ₂`, and the two cut entries by the next two indices.
- `cutIdx`: the index of the first cut entry, past the indices of the composite's entries.
- `leftNames`: `f`'s entries with their names, `A` at the first cut index.
- `rightNames`: `g`'s entries with their names, `A•` at the second.

`LocalisedStellar.ArrowStarPolycategory` composes arrows at these namings. The namings are lists
of formulas with indices and nothing else: the module imports only the library's formulas
(`ProofStructures`), so a static construction can use them without the model's execution.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Moved, unchanged** (#58, C3, promotion package 8, PR 8A′). These declarations were in
`LocalisedStellar.ArrowStarPolycategory` (layer 10b of the promotion of the frozen-cut package),
with the same names, statements, docstrings and definitions.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of the library's
`ProofStructures`, through `Formula`.

**Scope.** Definitions only, on lists of formulas.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

section Names

/-- **The index of the first cut entry of a composite**, past the indices of its entries. -/
def cutIdx (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) : Nat :=
  Δ₁.length + Δ₂.length + Ψ₁.length + Ψ₂.length

/-- **The naming of `f`'s entries in a composite**: `Δ₁` and `Δ₂` at the first roots, `A` at the
first cut index. -/
def leftNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) : List (Formula × Nat) :=
  Δ₁.zipIdx ++ (A, cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) :: Δ₂.zipIdx Δ₁.length

/-- **The naming of `g`'s entries**: `Ψ₁` and `Ψ₂` after `Δ₁, Δ₂`, and `A•` at the next cut
index. -/
def rightNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) : List (Formula × Nat) :=
  Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++ (A.dual, cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1) ::
    Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)

end Names

end TranscendentalSyntax.MLL.LocalisedStellar
