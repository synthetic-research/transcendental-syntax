import Calibration.AxiomRealisationExamples
import TranscendentalSyntax.EtaExpansion

/-!
# η-expansion over located bases: the vehicle, and a basis that realises it

A calibration of `EtaExpansion` (#58, C3), in #292's linear base at the stable sites (counting
classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for. A
reconstruction (#58's evidence label 6), with the readings of `LocatedBasis`, `AxiomRealisation`
and `EtaExpansion`.

- **The vehicle, matched** (`etaStructure`, `eta_typed`, `eta_addresses`, `eta_stableVehicle`).
  The η-expansion of the axiom on `X₀ ⊗ X₁` is a structure with the axioms `(0, 2)` and `(1, 3)`,
  the tensor `4 = 0 ⊗ 1` and the par `5 = 2 ⅋ 3`. It is well formed and well typed with the
  conclusions `X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`; its atoms are at `(0, l)`, `(0, r)`, `(1, l)`, `(1, r)`; and #294's
  stable vehicle is `ξ_{X₀ ⊗ X₁}` (`etaVehicle`), equal as a constellation. So `ξ_A` is the
  library's encoding here, not a new one. For other formulas the match is by hand (`EtaExpansion`).
- **A basis that realises every η-expansion** (`posBasis_linkAdequate`, `posBasis_eta`,
  `posBasis_eta_tensor`). #303's `posBasis`, `{[+s(X)] + [+s(X)]}^⊥` at every address, is
  link-adequate at every pair of addresses, by #303's argument for the root (no negative ray, so
  no link); so `ξ_A ∈ ⟦⊢ A, A^⊥⟧` for every formula `A`, and #294's stable vehicle of
  `etaStructure` lies in `⟦⊢ X₀ ⊗ X₁, (X₀ ⊗ X₁)^⊥⟧`. The theorem's hypothesis has an instance.
- **And the mismatched sequent** (`posBasis_eta_mismatched`): `ξ_{X₀ ⊗ X₁}` lies in
  `⟦⊢ X₀ ⊗ X₁, (X₁ ⊗ X₀)^⊥⟧`. `posBasis` ignores atom indices (#303's `posBasis_mismatched`), and
  the η-expansion theorem does not look at them. This is not a typed identity link: the result is
  about correctly typed links, with the typing left to the syntax, not about telling atoms apart.
  `posBasis` is a very weak witness, as #303 says: it has no selected link at all.

Not treated: Lemma 6.8, cut, Thm 6.7 in full, the normalising bases, and which other bases are
link-adequate.
-/

namespace TranscendentalSyntax.MLL.EtaExpansionExamples

open SourceStellar ProofStructure AxiomRealisationExamples

/-! ## The vehicle, matched -/

/-- The formula `X₀ ⊗ X₁`. -/
def tensorFormula : Formula := .tensor (.atom 0) (.atom 1)

/-- **The η-expansion of the axiom on `X₀ ⊗ X₁`**: the axioms `(0, 2)` and `(1, 3)`, the tensor
`4 = 0 ⊗ 1` and the par `5 = 2 ⅋ 3`. -/
def etaStructure : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(0, 2), (1, 3)]
  tensors := [⟨4, 0, 1⟩]
  pars := [⟨5, 2, 3⟩]
  cuts := []

/-- Its labels: `X₀`, `X₁`, `X₀^⊥`, `X₁^⊥`, `X₀ ⊗ X₁`, `X₀^⊥ ⅋ X₁^⊥`. -/
def etaLabel (v : Fin 6) : Formula :=
  match v.val with
  | 0 => .atom 0
  | 1 => .atom 1
  | 2 => .negAtom 0
  | 3 => .negAtom 1
  | 4 => tensorFormula
  | _ => tensorFormula.dual

/-- **`etaStructure` is a well-typed structure with the conclusions `X₀ ⊗ X₁, (X₀ ⊗ X₁)^⊥`.** -/
theorem eta_typed :
    etaStructure.WellFormed = true ∧ etaStructure.WellTyped etaLabel = true ∧
      etaStructure.conclusions.map etaLabel = [tensorFormula, tensorFormula.dual] := by
  decide

/-- **Its atoms are at the leaves `(k, l)` and `(k, r)` of the two conclusions.** -/
theorem eta_addresses :
    etaStructure.address? 0 = some (4, [.left]) ∧ etaStructure.address? 1 = some (4, [.right]) ∧
      etaStructure.address? 2 = some (5, [.left]) ∧ etaStructure.address? 3 = some (5, [.right]) ∧
      etaStructure.conclusions = [4, 5] := by
  decide

/-- **Its stable vehicle (#294) is `ξ_{X₀ ⊗ X₁}`**, star for star. -/
theorem eta_stableVehicle :
    etaStructure.stableVehicle? = some (etaVehicle tensorFormula (0, []) (1, [])) := by
  obtain ⟨h0, h1, h2, h3, hc⟩ := eta_addresses
  have e₁ : etaStructure.stableAxiomStar? (0, 2) = some (linkStar (0, [.left]) (1, [.left])) := by
    simp only [stableAxiomStar?, h0, h2, addressSiteOf, hc]
    rfl
  have e₂ : etaStructure.stableAxiomStar? (1, 3) = some (linkStar (0, [.right]) (1, [.right])) := by
    simp only [stableAxiomStar?, h1, h3, addressSiteOf, hc]
    rfl
  simp only [stableVehicle?, show etaStructure.axioms = [(0, 2), (1, 3)] from rfl, List.mapM_cons,
    List.mapM_nil, e₁, e₂]
  refine congrArg some (funext fun n => ?_)
  rcases n with _ | _ | n
  · rfl
  · rfl
  · show (RawConstellation.ofList [_, _]) (n + 2) =
      ((linkVehicle (0, [.left]) (1, [.left])).disjointUnion
        (linkVehicle (0, [.right]) (1, [.right]))) (n + 2)
    have e : ∀ u u' : SequentVertex, linkVehicle u u' ((n + 2) / 2) = none := fun _ _ =>
      List.getElem?_eq_none (by simp)
    rw [show (RawConstellation.ofList [linkStar (0, [.left]) (1, [.left]),
      linkStar (0, [.right]) (1, [.right])]) (n + 2) = none from List.getElem?_eq_none (by simp)]
    rcases Nat.mod_two_eq_zero_or_one (n + 2) with h | h
    · rw [RawConstellation.disjointUnion_of_even _ _ h, e]
    · rw [RawConstellation.disjointUnion_of_odd _ _ h, e]

/-! ## A basis that realises every η-expansion -/

theorem signed_linkVehicle (u u' : SequentVertex) : Signed true (linkVehicle u u') :=
  fun _ r _ => by rcases (linkVehicle_ray r).2 with e | e <;> exact ⟨_, _, 0, e⟩

/-- **`P` is link-adequate at every pair of addresses**: as `posBasis_adequate`, at `u`, `u'`. -/
theorem posBasis_linkAdequate (i : Nat) (u u' : SequentVertex) :
    LinkAdequate u u' (posBasis.behaviour i u).carrier (posBasis.behaviour i u').carrier := by
  intro a ha b hb
  have hsa : Signed true a := signed_of_double ha.1.2 (ha.2 _ (positive_double _)).1.2.1
  obtain ⟨hbU, hsb⟩ := positive_iff.mp hb
  obtain ⟨Na, hNa⟩ := ha.1.1.1
  obtain ⟨Nb, hNb⟩ := hbU.1.1
  exact linear_of_signed (L := sitesUnion (addressSite u) (addressSite u'))
    (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.mono (fun _ => Or.inl) ha.1.2)
      (Locations.LocatedAt.mono (fun _ => Or.inr) hbU.2)) linkVehicle_locatedAt)
    (ProofStructure.supportBelow_disjointUnion (ProofStructure.supportBelow_disjointUnion hNa hNb)
      linkVehicle_support)
    (Signed.disjointUnion (Signed.disjointUnion hsa hsb) (signed_linkVehicle u u'))

/-- **Every η-expansion is realised over `P`**: `ξ_A ∈ ⟦⊢ A, A^⊥⟧` for every formula `A`. -/
theorem posBasis_eta (A : Formula) :
    (posBasis.sequent [A, A.dual]).carrier (etaVehicle A (0, []) (1, [])) :=
  posBasis.etaVehicle_mem A (posBasis.leafAdequate_of_uniform posBasis_linkAdequate A _ _)

/-- **In particular `ξ_{X₀ ⊗ X₁}`**, #294's stable vehicle of `etaStructure`. -/
theorem posBasis_eta_tensor :
    ∃ Ψ, etaStructure.stableVehicle? = some Ψ ∧
      (posBasis.sequent [tensorFormula, tensorFormula.dual]).carrier Ψ :=
  ⟨_, eta_stableVehicle, posBasis_eta tensorFormula⟩

/-- **And, mismatched, in `⟦⊢ X₀ ⊗ X₁, (X₁ ⊗ X₀)^⊥⟧`**: `P` ignores atom indices, so the leaves of
`X₀ ⊗ X₁` and `X₁ ⊗ X₀` are adequate pairwise. Not a typed identity link. -/
theorem posBasis_eta_mismatched :
    (posBasis.sequent [tensorFormula, (Formula.tensor (.atom 1) (.atom 0)).dual]).carrier
      (etaVehicle tensorFormula (0, []) (1, [])) :=
  posBasis.etaVehicle_mem_mismatched _ _
    ⟨posBasis_linkAdequate 0 _ _, posBasis_linkAdequate 0 _ _⟩

end TranscendentalSyntax.MLL.EtaExpansionExamples
