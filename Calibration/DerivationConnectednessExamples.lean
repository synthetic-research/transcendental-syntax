import TranscendentalSyntax.DerivationConnectedness

/-!
# MIX is needed for `CorrectMLL` to fail: two axioms side by side

A calibration of `DerivationConnectedness` (#58, C3), on the syntax alone: no constellation,
behaviour, orthogonality or basis is used. The structures are #315's (`structureOf`), the
derivations #321's cut-free MLL+MIX calculus (`Derivation`), and correctness the library's
Danos–Regnier criterion on the switching graphs (`ProofStructure.CorrectMIX`, every switching
graph a forest; `ProofStructure.CorrectMLL`, every one a tree).

- **MIX of two axioms** (`mixAxioms`, a derivation of `⊢ X₀, X₀^⊥, X₁, X₁^⊥`): its structure is
  `CorrectMIX` (`mixAxioms_correctMIX`, by #325's `Derivation.correctMIX`) and not `CorrectMLL`
  (`mixAxioms_not_correctMLL`, by `decide` on its one switching graph, two disjoint edges). So
  `Derivation.correctMLL` needs its hypothesis `MixFree`, which `mixAxioms` fails
  (`mixAxioms_not_mixFree`). Its linking is no MIX-free derivation's, up to orientation and
  order (`mixAxioms_linking_not_mixFree`).
- **The two axioms joined by ⊗** (`tensorAxioms`, the tensor rule on the two axioms, of
  `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`) is MIX-free, so its structure is `CorrectMLL` by
  `Derivation.correctMLL`, with no computation (`tensorAxioms_correctMLL`).
- **The η-expanded derivation** (`Derivation.etaExpansion`) of `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` links
  each leaf of `X₀ ⊗ X₁` to the same leaf of its dual (`etaExpansion_tensor_linking`), and the leaf
  of `Xᵢ` comes first on either side (`etaExpansion_par_linking`, for `X₀ ⅋ X₁^⊥`). For every `C`
  the η-expansion is MIX-free, so its structure is `CorrectMLL` (`etaExpansion_correctMLL`).

**Not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability, Def 4.24), which ES2022 cites and the
library does not prove; that `structureOf Γ d.linking` is Figure 24's translation of `d`.
-/

namespace TranscendentalSyntax.MLL.DerivationConnectednessExamples

open ProofLikeStructure

/-- `⊢ X₀, X₀^⊥, X₁, X₁^⊥`. -/
def Γmix : List Formula := [.atom 0, .negAtom 0, .atom 1, .negAtom 1]

/-- **MIX of the axioms on `X₀` and `X₁`.** -/
def mixAxioms : Derivation Γmix := .mix (.ax 0) (.ax 1)

/-- Its linking: each atom with its dual. -/
theorem mixAxioms_linking : mixAxioms.linking = [((0, []), (1, [])), ((2, []), (3, []))] := by
  decide

theorem mixAxioms_not_mixFree : ¬ mixAxioms.MixFree := id

/-- **Its structure is `CorrectMIX`**, by #325's theorem. -/
theorem mixAxioms_correctMIX : (structureOf Γmix mixAxioms.linking).CorrectMIX = true :=
  mixAxioms.correctMIX

/-- **Its structure is not `CorrectMLL`**: its one switching graph is two disjoint edges, not
connected. By computation. -/
theorem mixAxioms_not_correctMLL : (structureOf Γmix mixAxioms.linking).CorrectMLL = false := by
  decide

/-- **No MIX-free derivation has its linking**, up to orientation and order. -/
theorem mixAxioms_linking_not_mixFree (d : Derivation Γmix)
    (hdL : LinkEquiv d.linking mixAxioms.linking) : ¬ d.MixFree := fun hm => by
  have h := d.correctMLL_of_linkEquiv hm mixAxioms.isLinking mixAxioms.joinsDual hdL
  rw [mixAxioms_not_correctMLL] at h
  cases h

/-- `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`. -/
def Γtensor : List Formula := [.tensor (.atom 0) (.atom 1), .negAtom 0, .negAtom 1]

/-- **The tensor of the axioms on `X₀` and `X₁`.** -/
def tensorAxioms : Derivation Γtensor :=
  .tensor (Γ := [.negAtom 0]) (Δ := [.negAtom 1]) (.ax 0) (.ax 1)

/-- **Its structure is `CorrectMLL`**, by `Derivation.correctMLL`, with no computation. -/
theorem tensorAxioms_correctMLL : (structureOf Γtensor tensorAxioms.linking).CorrectMLL = true :=
  tensorAxioms.correctMLL ⟨trivial, trivial⟩

/-! ## The η-expanded derivation -/

/-- **The η-expansion of `X₀ ⊗ X₁`** links each leaf of `X₀ ⊗ X₁` to the same leaf of its dual
`X₀^⊥ ⅋ X₁^⊥`. By computation. -/
theorem etaExpansion_tensor_linking :
    (Derivation.etaExpansion (.tensor (.atom 0) (.atom 1))).linking =
      [((0, [.left]), (1, [.left])), ((0, [.right]), (1, [.right]))] := by
  decide

/-- **The leaf of `Xᵢ` comes first, on either side**: in the η-expansion of `X₀ ⅋ X₁^⊥`, the
link at the right leaf starts in the dual `X₀^⊥ ⊗ X₁`. By computation. -/
theorem etaExpansion_par_linking :
    (Derivation.etaExpansion (.par (.atom 0) (.negAtom 1))).linking =
      [((0, [.left]), (1, [.left])), ((1, [.right]), (0, [.right]))] := by
  decide

/-- **The structure of every formula's η-expansion is `CorrectMLL`**: the η-expansion is MIX-free
(`Derivation.etaExpansion_mixFree`), so `Derivation.correctMLL` applies, with no computation. -/
theorem etaExpansion_correctMLL (C : Formula) :
    (structureOf [C, C.dual] (Derivation.etaExpansion C).linking).CorrectMLL = true :=
  (Derivation.etaExpansion C).correctMLL (Derivation.etaExpansion_mixFree C)

end TranscendentalSyntax.MLL.DerivationConnectednessExamples
