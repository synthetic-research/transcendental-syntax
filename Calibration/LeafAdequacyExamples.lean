import Calibration.AxiomRealisationExamples
import TranscendentalSyntax.LeafAdequacy

/-!
# Leaf adequacy from root adequacy: #303's `posBasis`

A calibration of `LeafAdequacy` (#58, C3), in #292's linear base at the stable sites (counting
classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for. A
reconstruction (#58's evidence label 6), with the readings of `LocatedBasis`, `AxiomRealisation`
and `EtaExpansion`.

- **Root adequacy is #303's** (`posBasis_root`): the hypothesis of
  `LocatedBasis.leafAdequate_of_root` for #303's `posBasis` is `posBasis_adequate`, for every atom.
- **Leaf adequacy, derived** (`posBasis_linkAdequate_of_root`): at any two distinct addresses,
  from the root by relocation. #305's `posBasis_linkAdequate` proves this directly, by #303's
  argument repeated at the leaves (and also at `u = u'`); here it is not used.
- **Every η-expansion, from the axiom alone** (`posBasis_eta_of_root`): `ξ_A ∈ ⟦⊢ A, A^⊥⟧` for
  every formula `A`, from `posBasis_axiom`, without #305's uniform hypothesis.

`posBasis` is a very weak witness, as #303 says: it has no selected link at all, and it does not
tell atoms apart. Not treated: which other bases realise the atomic axiom, Lemma 6.8, cut,
Thm 6.7 in full, and the normalising bases.
-/

namespace TranscendentalSyntax.MLL.LeafAdequacyExamples

open AxiomRealisationExamples

/-- **`posBasis` is adequate at the root, for every atom**: #303's `posBasis_adequate`. -/
theorem posBasis_root (i : Nat) :
    ConnectorAdequate (posBasis.behaviour i (0, [])).carrier
      (posBasis.behaviour i (1, [])).carrier :=
  posBasis_adequate

/-- **So at every pair of distinct addresses**, by relocation from the root. -/
theorem posBasis_linkAdequate_of_root (i : Nat) {u u' : SequentVertex} (hu : u ≠ u') :
    LinkAdequate u u' (posBasis.behaviour i u).carrier (posBasis.behaviour i u').carrier :=
  posBasis.linkAdequate_of_root (posBasis_root i) hu

/-- **Every η-expansion is realised over `posBasis`**, from its atomic axiom alone. -/
theorem posBasis_eta_of_root (A : Formula) :
    (posBasis.sequent [A, A.dual]).carrier (etaVehicle A (0, []) (1, [])) :=
  posBasis.etaVehicle_mem_of_root posBasis_axiom A

end TranscendentalSyntax.MLL.LeafAdequacyExamples
